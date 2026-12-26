import IdealCount

/-!
# A372030. Eliminate the analytic input of the rank transfer

Twenty-two dyadic levels give an explicit discrepancy bound at the
rational scale used in the Lean theorem. No limiting slope is assumed.
-/

namespace A372030
open Finset
noncomputable section

def targetRate (m : ℕ) : ℚ := ∑ s ∈ range m, 1/width s

lemma model_iteration {t N : ℕ} (hN : 2*t+2 ≤ N) {x : ℚ}
    (hx : 0 ≤ x) (hxt : x < t) (m : ℕ) :
    |modelCount N 0 x - modelCount N m x - x*targetRate m| ≤ (m:ℚ) := by
  induction m with
  | zero => simp [targetRate]
  | succ m ih =>
    have he := progression_error hN hx hxt m
    have hs := model_step hN hxt m
    have hm : targetRate (m+1) = targetRate m + 1/width m := by
      unfold targetRate
      rw [sum_range_succ]
    have div : x/width m = x*(1/width m) := by ring
    rw [hm]
    push_cast
    rw [abs_le] at ih he ⊢
    constructor <;> linarith only [ih.1,ih.2,he.1,he.2,hs,div]

lemma model_tail (N m : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ modelCount N m x ∧ modelCount N m x ≤ x/(slope m+1/2) := by
  have hpos : 0 < slope m+1/2 := by linarith [slope_nonneg m]
  let K := ⌊x/(slope m+1/2)⌋₊
  have sub : ((Icc 1 N).filter fun k => model m k ≤ x) ⊆ Icc 1 K := by
    intro i hi
    obtain ⟨hp,hq⟩ := mem_filter.mp hi
    have hi1 := (mem_Icc.mp hp).1
    apply mem_Icc.mpr
    refine ⟨hi1,Nat.le_floor ((le_div_iff₀ hpos).mpr ?_)⟩
    rw [mul_comm]
    exact (model_lower m hi1).trans hq
  have he := card_le_card sub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at he
  unfold modelCount countAt
  constructor
  · positivity
  apply le_trans _ (Nat.floor_le (div_nonneg hx hpos.le))
  exact_mod_cast he

set_option maxHeartbeats 2000000 in
lemma rate_margin :
    baseline - 1/1000000 ≤ targetRate 22 ∧
    targetRate 22 + 1/(slope 22+1/2) ≤ baseline+1/1000000 := by
  norm_num [baseline, targetRate, width, slope, sum_range_succ]

lemma ideal_error {t N : ℕ} (hN : 2*t+2 ≤ N) {x : ℚ} (hx : 0 ≤ x) (hxt : x < t) :
    |modelCount N 0 x - (⌊baseline*x⌋₊:ℚ)| ≤ levelError x := by
  have hi := model_iteration hN hx hxt 22
  norm_num only [Nat.cast_ofNat] at hi
  rw [abs_le] at hi
  obtain ⟨h0,h1⟩ := model_tail N 22 hx
  obtain ⟨lo,hi'⟩ := rate_margin
  have small := mul_le_mul_of_nonneg_left lo hx
  have large := mul_le_mul_of_nonneg_left hi' hx
  have fl := Nat.floor_le (show 0 ≤ baseline*x by unfold baseline; positivity)
  have fh := Nat.lt_floor_add_one (baseline*x)
  have div : x/(slope 22+1/2) = x*(1/(slope 22+1/2)) := by ring
  unfold levelError
  rw [abs_le]
  constructor <;> linarith only [hi.1,hi.2,h0,h1,small,large,fl,fh,div,hx]

lemma ideal_level {t N : ℕ} (hN : 2*t+2 ≤ N) {x : ℚ} (hxt : x < t) :
    modelCount N 0 x =
      countAt (Icc 1 N) line x + countAt (Icc 1 N) oddReference x +
        (if normal 1 ≤ x then (1:ℚ) else 0) := by
  rw [model_expand hN hxt 0]
  unfold modelCount
  rw [count_as_sum,split_indices]
  have hroot : model 0 1 = normal 1 := by norm_num [model,ideal,normal,shift,slope]
  rw [hroot,add_comm]
  congr 1
  rw [count_as_sum,count_as_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have he : model 0 (2*i) = line i := by
    rw [model_even _ (mem_Icc.mp hi).1]
    norm_num [linear,shift,slope,width,line]
  have ho : model 0 (2*i+1) = oddReference i := by
    norm_num [model,shift,slope,oddReference]
  rw [he,ho]

theorem all_comparisons (t : ℕ) : ∃ N, ComparisonsAt t N := by
  obtain ⟨M,hM⟩ := odd_horizon (2*t)
  let N := max M (2*t+2)
  have hN : 2*t+2 ≤ N := le_max_right .. 
  have ho : ∀ j : ℕ, OMA.S_oeis_a372030.a (2*j+1) ≤ 2*t → j ≤ N :=
    fun j hj => (hM j hj).trans (le_max_left ..)
  refine ⟨N,comparisons_of_levels hN ?_⟩
  intro x hx hxt
  have h := ideal_error hN hx hxt
  rw [ideal_level hN hxt, ← physical_level t N hN ho x hx hxt, add_sub_add_right_eq_sub] at h
  exact h

theorem analytic_input : TwoPathInput :=
  paths_of_comparisons fun t _ => all_comparisons t

theorem two_input_transfer (h1 : IntegerRanks) (h2 : IntegerBase) :
    OMA.R_oeis_a372030_R2_H2_R1.H3 :=
  transfer h1 h2 analytic_input

end
end A372030
