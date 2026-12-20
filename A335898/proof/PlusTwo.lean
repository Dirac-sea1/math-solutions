import Windows

/-!
# An exact adjacent rise at every dyadic height

For each k, the original A335898 has an adjacent pair 2^k+1, 2^k+2.
The final corollary gives the first-visit bound of R1 at this family.
These statements leave general surjectivity open.
-/

namespace BookerAlkanOffsets

open OMA.S_oeis_a335898 BookerAlkan

def Rise (r : ℕ) : Prop := ∃ i : ℕ, 1 ≤ i ∧ a i = r ∧ a (i+1) = r+1

theorem rise_of_window (k u : ℕ) (hl : 2*P k*M k+2 ≤ u)
    (hu : u+4 ≤ (2*P k+2)*M k)
    (h : ∀ j, u ≤ j → j < u+4 →
      Good k (j/(2*P k)) ∧ Good k (j/(2*P k+1))) :
    Rise (2*P k+1) := by
  have rule (j : ℕ) (lo : u ≤ j) (hi : j < u+4) : Rule (P k) 1 j := by
    obtain ⟨x,y⟩ := h j lo hi
    refine ⟨fun he => ?_,fun he => ?_,fun hx hy => ?_⟩
    · rw [b,he]
      exact x.value
    · rw [b,he]
      exact y.value
    · have e := (transition_bounds k j (by omega) (by omega)).1
      apply sample_low k j (by omega) (by omega)
      rw [Nat.mul_comm (M k)]
      exact (hi.trans_le hu).trans_le (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨n,lo,hi,target⟩ := binary_hit (by omega : 1 ≤ u) rule
  have b1 := rule (n-1) (by omega) (by omega)
  have b2 := (rule (n-2) (by omega) (by omega)).range
  have b3 := sample_ge k (n-3) (by omega) (by omega)
  have e1 := sum_pair (show 1 ≤ n-2 by omega)
  have e2 := sum_pair (show 1 ≤ n-3 by omega)
  rw [show n-2+2=n by omega,show n-2+1=n-1 by omega] at e1
  rw [show n-3+2=n-1 by omega,show n-3+1=n-2 by omega] at e2
  refine ⟨n-1,by omega,?_,by rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)]⟩
  have := b1.range
  have := b1.2.2
  omega

theorem wide_rise (k w : ℕ) (e : 8*w = 2*P k)
    (hw : w = 2 ∨ w = 4 ∨ 8 ≤ w) : Rise (2*P k+1) := by
  have := M_ge k
  obtain ⟨u,hl,hu,h⟩ := all_windows k w hw e.ge (by omega)
  have hm : 2 ≤ margin k w := by unfold margin; split <;> omega
  rw [e] at hl hu h
  apply rise_of_window k u
  · rw [Nat.add_mul,one_mul] at hl
    omega
  · omega
  · exact fun j l r => h j l (by omega)

theorem indexed_rise (k : ℕ) : Rise (2*P k+1) := by
  cases k with
  | zero =>
    apply rise_of_window 0 261 (by decide) (by decide)
    intro j lo hi
    rw [show P 0 = 4 by rfl]
    constructor <;> apply good_base <;> omega
  | succ k =>
    apply wide_rise (k+1) (2^(k+1))
    · unfold P; ring
    · by_cases h : 3 ≤ k+1
      · exact .inr (.inr (Nat.pow_le_pow_right (by decide : 0 < 2) h))
      have : k ≤ 1 := by omega
      interval_cases k <;> decide

set_option maxRecDepth 4096 in
theorem plus_two_rise (k : ℕ) : Rise (2^k+1) := by
  match k with
  | 0 => exact ⟨6,by decide +kernel⟩
  | 1 => exact ⟨10,by decide +kernel⟩
  | 2 => exact ⟨35,by decide +kernel⟩
  | k+3 =>
    rw [show (2 : ℕ)^(k+3) = 2*P k by unfold P; rw [pow_add]; ring]
    exact indexed_rise k

theorem plus_two (k : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ a n = 2^k+2 := by
  obtain ⟨i,hi,_,h⟩ := plus_two_rise k
  exact ⟨i+1,by omega,h⟩

theorem plus_two_first (k e n : ℕ) (_hn : 0 < n) (hr : a n % 2^e = 2^k+2)
    (first : ∀ j, 0 < j → j < n → a j % 2^e ≠ a n % 2^e) :
    5*n ≤ 2*5^(a n % 2^e) := by
  obtain ⟨m,hm,hit⟩ := plus_two k
  have hlt := Nat.mod_lt (a n) (show 0 < 2^e by positivity)
  have hle : n ≤ m := by
    by_contra! h
    exact first m hm h (by rw [hit,← hr,Nat.mod_eq_of_lt hlt])
  have hb := index_bound m
  rw [hit,← hr] at hb
  omega

end BookerAlkanOffsets
