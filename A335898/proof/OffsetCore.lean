import OMAReductions.R_oeis_a335898_R1

/-!
# Transitions for the Booker–Alkan sequence

The registered statement is by @eltociear. We use the recurrence and basic
bounds of @jh005479-sudo from the accepted reduction R1. These lemmas
concern the actual sequence. The window lemma is conditional on the listed
quotient samples. It is used to separate the dynamics from finding windows.
-/

namespace BookerAlkanOffsets

open OMA.S_oeis_a335898 BookerAlkan

def b (j : ℕ) : ℕ := a (j / a j)

theorem sum_pair {j : ℕ} (hj : 1 ≤ j) : a (j+2) = b j + b (j+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  exact (recurrence k).trans (Nat.add_comm _ _)

/-- The value at a denominator of interest is specified only when the
denominator is actually used. -/
def Rule (c x j : ℕ) : Prop :=
  (a j = 2*c → b j = c+1) ∧
  (a j = 2*c+1 → b j = c+x) ∧
  (a j ≠ 2*c → a j ≠ 2*c+1 → b j = c)

theorem Rule.range {c x j : ℕ} (ht : Rule c x j) :
    b j = c ∨ b j = c+1 ∨ b j = c+x := by
  by_cases h : a j = 2*c
  · exact .inr (.inl (ht.1 h))
  by_cases h' : a j = 2*c+1
  · exact .inr (.inr (ht.2.1 h'))
  exact .inl (ht.2.2 h h')

/-- A pair of baseline samples gives the target two steps after the next
baseline term. -/
theorem from_zero_pair {c x j : ℕ} (hj : 1 ≤ j)
    (h0 : b j = c) (h1 : b (j+1) = c)
    (h2 : Rule c x (j+2)) (h3 : Rule c x (j+3)) :
    a (j+4) = 2*c+x+1 := by
  have hb2 := h2.1 (by rw [sum_pair hj, h0, h1]; omega)
  have hb3 := h3.2.1 (by
    rw [show j+3 = j+1+2 by omega, sum_pair (by omega : 1 ≤ j+1)]
    change b (j+1) + b (j+2) = _
    omega)
  rw [show j+4 = j+2+2 by omega, sum_pair (by omega : 1 ≤ j+2)]
  change b (j+2) + b (j+3) = _
  omega

/-- For a binary rule the waiting time is at most four. -/
theorem binary_hit {c u : ℕ} (hu : 1 ≤ u)
    (ht : ∀ j, u ≤ j → j < u+4 → Rule c 1 j) :
    ∃ n, u+2 ≤ n ∧ n ≤ u+4 ∧ a n = 2*c+2 := by
  have hb (j : ℕ) (hj : u ≤ j) (hj' : j < u+4) : c ≤ b j ∧ b j ≤ c+1 := by
    have := (ht j hj hj').range
    omega
  by_contra! hn
  have full (j : ℕ) (hj : u ≤ j) (hj' : j ≤ u+1) : b (j+2) = c+1 := by
    have h := hn (j+2) (by omega) (by omega)
    have e := sum_pair (show 1 ≤ j by omega)
    have := hb j hj (by omega)
    have := hb (j+1) (by omega) (by omega)
    have f := ht (j+2) (by omega) (by omega)
    rcases (show a (j+2) = 2*c ∨ a (j+2) = 2*c+1 by omega) with h0|h1
    · exact f.1 h0
    · exact f.2.1 h1
  have b2 := full u le_rfl (by omega)
  have b3 : b (u+3) = c+1 := full (u+1) (by omega) le_rfl
  apply hn (u+4) (by omega) le_rfl
  have e : a (u+4) = b (u+2) + b (u+3) := sum_pair (show 1 ≤ u+2 by omega)
  omega

/-- For larger offsets suppression of all baseline pairs would force a
tail of baseline samples, a contradiction. -/
theorem window_hit {c x u : ℕ} (hx : 1 ≤ x) (hu : 1 ≤ u)
    (ht : ∀ j, u ≤ j → j < u+8 → Rule c x j) :
    ∃ n, u+2 ≤ n ∧ n ≤ u+8 ∧ a n = 2*c+x+1 := by
  by_cases hx1 : x = 1
  · subst x
    obtain ⟨n,hn,hn',he⟩ := binary_hit hu (fun j h h' => ht j h (by omega))
    exact ⟨n,hn,by omega,he⟩
  by_contra! hn
  have nonzero (j : ℕ) (hj : u ≤ j) (hj' : j ≤ u+4) : a (j+2) ≠ 2*c := by
    intro ha
    have h := sum_pair (show 1 ≤ j by omega)
    have := (ht j hj (by omega)).range
    have := (ht (j+1) (by omega) (by omega)).range
    apply hn (j+4) (by omega) (by omega)
    exact from_zero_pair (by omega : 1 ≤ j) (by omega) (by omega)
      (ht _ (by omega) (by omega)) (ht _ (by omega) (by omega))
  have either (j : ℕ) (hj : u+2 ≤ j) (hj' : j ≤ u+6) :
      b j = c ∨ b j = c+x := by
    have nz := nonzero (j-2) (by omega) (by omega)
    rw [Nat.sub_add_cancel (show 2 ≤ j by omega)] at nz
    have f := ht j (by omega) (by omega)
    by_cases h : a j = 2*c+1
    · exact .inr (f.2.1 h)
    exact .inl (f.2.2 nz h)
  have zero (j : ℕ) (hj : u+2 ≤ j) (hj' : j ≤ u+3) : b (j+2) = c := by
    have := either j hj (by omega)
    have := either (j+1) (by omega) (by omega)
    have e := sum_pair (show 1 ≤ j by omega)
    exact (ht (j+2) (by omega) (by omega)).2.2
      (nonzero j (by omega) (by omega)) (by omega)
  have z4 : b (u+4) = c := zero (u+2) le_rfl (by omega)
  have z5 : b (u+5) = c := zero (u+3) (by omega) le_rfl
  apply nonzero (u+4) (by omega) le_rfl
  rw [sum_pair (show 1 ≤ u+4 by omega)]
  change b (u+4) + b (u+5) = _
  omega

/-- Every fixed positive offset above arbitrarily high powers implies
the exact H1 of the registered reduction. -/
theorem h1_of_offsets
    (hit : ∀ r K : ℕ, 1 ≤ r → ∃ k n : ℕ, K ≤ k ∧ 1 ≤ n ∧ a n = 2^k + r) :
    OMA.R_oeis_a335898_R1.H1 := by
  intro K r hr hr'
  obtain ⟨k,n,hk,hn,he⟩ := hit r K hr
  refine ⟨n,hn,?_⟩
  have hd : 2^K ∣ 2^k := pow_dvd_pow 2 hk
  rw [he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt hr']

end BookerAlkanOffsets
