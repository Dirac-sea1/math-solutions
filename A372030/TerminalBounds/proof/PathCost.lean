import IntegerInputs

/-!
# A372030. A cap proportional to the ideal input weight

For a downward error, each summand receives the same fraction of its
ideal value. For an upward error, only inputs below the cutoff can cost.
-/

namespace A372030
open Finset OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2
noncomputable section

def ideal : ℕ → ℚ
  | 0 => 0
  | 1 => 200000/321339
  | k+2 =>
    let j := (k+2)/2
    if (k+2)%2 = 0 then j else (j:ℚ) + ideal j
termination_by x => x

lemma ideal_even {i : ℕ} (hi : 1 ≤ i) : ideal (2*i) = i := by
  rw [show 2*i = (2*i-2)+2 by omega, ideal]
  simp only [show (2*i-2+2)%2 = 0 by omega, if_true, show (2*i-2+2)/2 = i by omega]

lemma ideal_odd {i : ℕ} (hi : 1 ≤ i) : ideal (2*i+1) = i + ideal i := by
  rw [show 2*i+1 = (2*i-1)+2 by omega, ideal]
  simp only [show (2*i-1+2)%2 ≠ 0 by omega, if_false, show (2*i-1+2)/2 = i by omega]

lemma ideal_lower {k : ℕ} (hk : 1 ≤ k) : (k:ℚ)/2 ≤ ideal k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases ho : k = 1
    · rw [ho, ideal]
      norm_num
    let i := k/2
    have hi : 1 ≤ i := by unfold i; omega
    have prev := ih i (by unfold i; omega) hi
    have hp : (1:ℚ) ≤ i := by exact_mod_cast hi
    rcases (show k = 2*i ∨ k = 2*i+1 by unfold i; omega) with h|h
    · rw [h,ideal_even hi]
      push_cast
      linarith
    · rw [h,ideal_odd hi]
      push_cast
      linarith

lemma normal_recur {i : ℕ} (hi : 1 ≤ i) :
    normal (a (2*i+1)) = normal (a (2*i)) + normal (a i) := by
  rw [a_recurrence hi]
  unfold normal
  push_cast
  ring

def cost (up : Bool) (X b u v : ℚ) : ℚ :=
  if up then (if u+b < X then max 0 (v-u) else 0)
  else max 0 (min u (X*u/(u+b)) - v)

lemma cost_nonneg (up : Bool) (X b u v : ℚ) : 0 ≤ cost up X b u v := by
  unfold cost
  split_ifs <;> first | exact le_rfl | exact le_max_left ..

lemma cost_zero (up : Bool) (X b u : ℚ) : cost up X b u u = 0 := by
  unfold cost
  split_ifs <;> simp [sub_nonpos.mpr (min_le_left u (X*u/(u+b)))]

lemma cost_mono_b {X b b' u : ℚ} (up : Bool) (v : ℚ) (hX : 0 ≤ X)
    (hu : 0 < u) (hb : 0 ≤ b) (hbb : b ≤ b') :
    cost up X b' u v ≤ cost up X b u v := by
  cases up
  · simp only [cost, Bool.false_eq_true, if_false]
    have hd : 0 < u+b := by linarith
    have hf := div_le_div_of_nonneg_left (mul_nonneg hX hu.le) hd
      (show u+b ≤ u+b' by linarith)
    gcongr
  · simp only [cost, if_true]
    split_ifs <;> first | exact le_rfl | exact le_max_left .. | linarith

lemma split_cap {u v b : ℚ} (X : ℚ) (hu : 0 < u) (hv : 0 < v) (hb : 0 ≤ b) :
    min (u+v) (X*(u+v)/(u+v+b)) =
      min u (X*u/(u+v+b)) + min v (X*v/(u+v+b)) := by
  have h : 0 < u+v+b := by linarith
  by_cases ht : X ≤ u+v+b
  · have h1 := (div_le_iff₀ h).mpr (by nlinarith : X*u ≤ u*(u+v+b))
    have h2 := (div_le_iff₀ h).mpr (by nlinarith : X*v ≤ v*(u+v+b))
    have h3 := (div_le_iff₀ h).mpr (by nlinarith : X*(u+v) ≤ (u+v)*(u+v+b))
    rw [min_eq_right h1, min_eq_right h2, min_eq_right h3]
    ring
  have h1 := (le_div_iff₀ h).mpr (by nlinarith : u*(u+v+b) ≤ X*u)
  have h2 := (le_div_iff₀ h).mpr (by nlinarith : v*(u+v+b) ≤ X*v)
  have h3 := (le_div_iff₀ h).mpr (by nlinarith : (u+v)*(u+v+b) ≤ X*(u+v))
  rw [min_eq_left h1, min_eq_left h2, min_eq_left h3]

lemma cost_split {u v b : ℚ} (up : Bool) (X x y : ℚ) (hu : 0 < u)
    (hv : 0 < v) (hb : 0 ≤ b) :
    cost up X b (u+v) (x+y) ≤ cost up X (b+v) u x + cost up X (b+u) v y := by
  have h1 : u+(b+v) = u+v+b := by ring
  have h2 : v+(b+u) = u+v+b := by ring
  cases up
  · simp only [cost, Bool.false_eq_true, if_false, h1, h2, split_cap X hu hv hb]
    apply max_le
    · exact add_nonneg (le_max_left ..) (le_max_left ..)
    linarith only [le_max_right (0:ℚ) (min u (X*u/(u+v+b)) - x),
      le_max_right (0:ℚ) (min v (X*v/(u+v+b)) - y)]
  · simp only [cost, if_true, h1,h2]
    split_ifs
    · apply max_le
      · exact add_nonneg (le_max_left ..) (le_max_left ..)
      linarith only [le_max_right (0:ℚ) (x-u),le_max_right (0:ℚ) (y-v)]
    · simp

def evenLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
  cost up X 0 i (normal (a (2*i)))

lemma cost_even {i : ℕ} (hi : 1 ≤ i) {X b c : ℚ} (up : Bool) (hX : 0 ≤ X)
    (hb : 0 ≤ b) (hc : 0 < c) (h : (i:ℚ) ≤ c*(i+b)) :
    cost up X b i (normal (a (2*i))) ≤ evenLoss up (c*X) i := by
  have hh : (0:ℚ) < i := by exact_mod_cast (by omega : 0 < i)
  have hp : 0 < (i:ℚ)+b := by linarith
  cases up
  · simp only [cost, evenLoss, Bool.false_eq_true, if_false, add_zero]
    have he : c*X*(i:ℚ)/i = c*X := mul_div_cancel_right₀ _ hh.ne'
    have hf : X*(i:ℚ)/(i+b) ≤ c*X := by
      apply (div_le_iff₀ hp).mpr
      linarith only [mul_le_mul_of_nonneg_left h hX]
    rw [he]
    gcongr
  · simp only [cost, evenLoss, if_true, add_zero]
    by_cases lt : (i:ℚ)+b < X
    · rw [if_pos lt, if_pos (h.trans_lt (mul_lt_mul_of_pos_left lt hc))]
    rw [if_neg lt]
    split <;> first | exact le_max_left .. | exact le_rfl

end
end A372030
