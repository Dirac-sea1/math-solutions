import Plateau

/-!
# A local propagation rule in the first strip

We use a preceding zero offset to reset the two samples. This is enough
to propagate a run through any part of its first two blocks. The initial
period and the two-sample construction were also used in the earlier
finite approach of PythonProgrammer77 (58bad4144a3f24d8150320c23a6f207d28db74fc).
-/

namespace BookerAlkanOffsets

open OMA.S_oeis_a335898

def Good (k x : ℕ) : Prop :=
  ∃ z, M k ≤ z+1 ∧ z%3 = (M k-1)%3 ∧ a z = P k ∧ a (z+1) = P k+1 ∧
    (x = z+1 ∨ (x = z+2 ∧ a (z+2) = P k+1))

theorem Good.value {k x : ℕ} (h : Good k x) : a x = P k+1 := by
  obtain ⟨z,_,_,_,hz,rfl|⟨rfl,hz'⟩⟩ := h
  · exact hz
  · exact hz'

theorem Good.lo {k x : ℕ} (h : Good k x) : M k ≤ x := by
  obtain ⟨z,lo,_,_,_,ha⟩ := h
  omega

set_option maxRecDepth 4096 in
theorem good_base (x : ℕ) (hx : x = 29 ∨ x = 30 ∨ x = 32 ∨ x = 33) : Good 0 x := by
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨28, by decide +kernel⟩
  · exact ⟨28, by decide +kernel⟩
  · exact ⟨31, by decide +kernel⟩
  · exact ⟨31, by decide +kernel⟩

lemma strip_rule (k j : ℕ) (lo : 2*P k*M k ≤ j+2) (hi : j < (2*P k+1)*M k) :
    b j = if a j = 2*P k then a (j/(2*P k)) else P k := by
  split
  next e => exact congrArg a (by rw [e] : j/a j = j/(2*P k))
  next e =>
    have hp := P_ge k
    have hl := (bands k).hlm
    have enough : 2*P k*L k+2 ≤ j := by
      nlinarith [Nat.mul_le_mul_left (2*P k) hl]
    have above : 2*P k*M k ≤ j := by
      by_contra! h
      exact e ((bands k).next.flat j enough (by omega))
    have high : j < (2*P k+2)*M k :=
      hi.trans_le (Nat.mul_le_mul_right _ (by omega))
    have lower := (transition_bounds k j above high).1
    apply sample_low k j above high
    rw [Nat.mul_comm (M k)]
    exact hi.trans_le (Nat.mul_le_mul_right _ (by omega))

lemma pulse_tile {c t x : ℕ} (ht : 3 ≤ t)
    (r0 : b (t-2) = c) (r1 : b (t-1) = c)
    (rule : ∀ j, t ≤ j → j ≤ x → b j = if a j = 2*c then c+1 else c) :
    ∀ j, t ≤ j → j ≤ x → a j = if j%3 = t%3 then 2*c else 2*c+1 := by
  have aux : ∀ j, t ≤ j+2 → j ≤ x →
      b j = if j%3 = t%3 then c+1 else c := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro lo hi
      by_cases before : j < t
      · rcases (show j = t-2 ∨ j = t-1 by omega) with rfl|rfl
        · rw [r0, if_neg (by omega)]
        · rw [r1, if_neg (by omega)]
      have h := sum_pair (show 1 ≤ j-2 by omega)
      rw [Nat.sub_add_cancel (show 2 ≤ j by omega),
        ih (j-2) (by omega) (by omega) (by omega),
        ih (j-2+1) (by omega) (by omega) (by omega)] at h
      rw [rule j (by omega) hi]
      split_ifs at * <;> omega
  intro j lo hi
  have h := sum_pair (show 1 ≤ j-2 by omega)
  rw [Nat.sub_add_cancel (show 2 ≤ j by omega),
    aux (j-2) (by omega) (by omega), aux (j-2+1) (by omega) (by omega)] at h
  split_ifs at * <;> omega

theorem good_step (k x : ℕ) (inside : x < (2*P k+1)*M k)
    (source : Good k (x/(2*P k))) (phase : x%3 ≠ (M (k+1)-1)%3) :
    Good (k+1) x := by
  obtain ⟨z,lower,congr,zero,one,pos⟩ := source
  have hp := P_ge k
  have pp : 0 < 2*P k := by omega
  let t := (z+1)*(2*P k)
  have tx : t ≤ x := (Nat.le_div_iff_mul_le pp).mp (by omega)
  have tm : 2*P k*M k ≤ t := by
    unfold t
    rw [Nat.mul_comm (z+1)]
    exact Nat.mul_le_mul_left _ lower
  have mt : M (k+1) ≤ t+1 := by rw [M]; omega
  have ht : 3 ≤ t := by unfold t; nlinarith
  have pt : t%3 = (M (k+1)-1)%3 := by
    rw [M,Nat.add_sub_cancel]
    have a1 : (z+1)%3 = M k%3 := by have := M_ge k; omega
    unfold t
    rw [Nat.mul_comm (2*P k),Nat.mul_mod, a1, ← Nat.mul_mod]
  have reset (j : ℕ) (lo : t ≤ j+2) (hi : j < t) : b j = P k := by
    have q : j/(2*P k) = z := Nat.div_eq_of_lt_le
      (by unfold t at lo; nlinarith) hi
    rw [strip_rule k j (by omega) (by omega), q, zero]
    split <;> rfl
  have samples (j : ℕ) (lo : t ≤ j) (hi : j ≤ x) :
      b j = if a j = 2*P k then P k+1 else P k := by
    have zl : z+1 ≤ j/(2*P k) := (Nat.le_div_iff_mul_le pp).mpr lo
    have zh : j/(2*P k) ≤ x/(2*P k) := Nat.div_le_div_right hi
    have value : a (j/(2*P k)) = P k+1 := by
      rcases pos with pos|⟨pos,pos'⟩
      · rwa [show j/(2*P k) = z+1 by omega]
      · rcases (show j/(2*P k) = z+1 ∨ j/(2*P k) = z+2 by omega) with h|h
        · rwa [h]
        · rwa [h]
    rw [strip_rule k j (by omega) (by omega), value]
  have tile := pulse_tile ht (reset _ (by omega) (by omega))
    (reset _ (by omega) (by omega)) samples
  rw [pt] at tile
  unfold Good
  rw [P_succ]
  by_cases h : (x-1)%3 = (M (k+1)-1)%3
  · have h0 := tile (x-1) (by omega) (by omega)
    have h1 := tile x tx le_rfl
    rw [if_pos h] at h0
    rw [if_neg phase] at h1
    exact ⟨x-1,by omega,h,h0,by rwa [Nat.sub_add_cancel (show 1 ≤ x by omega)],.inl (by omega)⟩
  · have h0 := tile (x-2) (by omega) (by omega)
    have h1 := tile (x-1) (by omega) (by omega)
    have h2 := tile x tx le_rfl
    rw [if_pos (by omega)] at h0
    rw [if_neg h] at h1
    rw [if_neg phase] at h2
    exact ⟨x-2,by omega,by omega,h0,by rwa [show x-2+1=x-1 by omega],
      .inr ⟨by omega, by rwa [Nat.sub_add_cancel (show 2 ≤ x by omega)]⟩⟩

theorem initial_pair (k x : ℕ) (hx : x = M k ∨ x = M k+1) : Good k x := by
  induction k generalizing x with
  | zero =>
    rw [show M 0 = 29 by rfl] at hx
    exact good_base _ (by omega)
  | succ k ih =>
    have hp := P_ge k
    have hm := M_ge k
    rw [M] at hx
    have q : x/(2*P k) = M k := Nat.div_eq_of_lt_le (by nlinarith [show 2*P k*M k ≤ x by omega])
      (by nlinarith [show x ≤ 2*P k*M k + 2 by omega])
    apply good_step
    · rw [Nat.add_mul,one_mul]; omega
    · exact ih _ (.inl q)
    · rw [M]; omega

end BookerAlkanOffsets
