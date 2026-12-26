import RemoveDescent

/-!
# Rank bounds only beyond 1150 suffice

The first hypothesis proposed by GTXFerrari in PR 371063 is reproduced
in the last theorem. Its second hypothesis is absent. No file from the
proposal is imported. IntegerBase is still a separate finite premise.
-/

namespace A372030
open Finset OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2
noncomputable section

def shortWeight (x : ℚ) : ℚ := if x ≤ 1/3000 then x else 0

lemma short_nonneg (x : ℚ) (hx : 0 ≤ x) : 0 ≤ shortWeight x := by
  unfold shortWeight
  split <;> simp [hx]

lemma short_upper (x : ℚ) (hx : 0 ≤ x) : shortWeight x ≤ x := by
  unfold shortWeight
  split <;> simp [hx]

set_option maxHeartbeats 1500000 in
lemma short_tail (m : ℕ) : loads m shortWeight ≤ 6/4095 := by
  have major (j : ℕ) (hj : 10 ≤ j) : loads j shortWeight + 6*scale j ≤ 6/4095 := by
    induction j, hj using Nat.le_induction with
    | base => norm_num [shortWeight, loads, scale, sum_range_succ]
    | succ j _ ih =>
      rw [loads_next]
      have hp := scale_pos j
      linarith only [ih, scale_step j, short_upper _ hp.le, short_upper (2*scale j) (by positivity)]
  have h : loads m shortWeight ≤ loads (max m 10) shortWeight := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left m 10))
    intro j _ _
    have hp := scale_pos j
    exact add_nonneg (short_nonneg _ hp.le) (short_nonneg (2*scale j) (by positivity))
  linarith only [h, major _ (le_max_right m 10), scale_pos (max m 10)]

lemma small_rank_loss (hr : ∀ n : ℕ, 1150 < n → RankBudget n)
    {t : ℕ} (ht : 4000000 < t) (x : ℚ) (hx : 0 ≤ x) :
    rankSum ⌊x*t⌋₊ ≤ (1/6272)*(x*t)^2 + x*t + (1363*t)*shortWeight x := by
  have hy : 0 ≤ x*(t:ℚ) := by positivity
  have hp : 0 ≤ (1363*(t:ℚ))*shortWeight x :=
    mul_nonneg (by positivity) (short_nonneg x hx)
  have hs := Nat.floor_le hy
  by_cases hbig : 1150 < ⌊x*t⌋₊
  · have h := hr _ hbig
    unfold RankBudget at h
    have sq := pow_le_pow_left₀ (by positivity) hs 2
    linarith only [h,hp,hs,sq]
  by_cases hzero : ⌊x*t⌋₊ = 0
  · rw [hzero, show rankSum 0 = 0 by simp [rankSum]]
    exact add_nonneg (by positivity) hp
  have low : 1 ≤ x*(t:ℚ) := (Nat.le_floor_iff hy).mp (by omega : 1 ≤ ⌊x*t⌋₊) |>.trans' (by simp)
  have hi := Nat.lt_floor_add_one (x*t)
  have hu : (⌊x*t⌋₊:ℚ) ≤ 1150 := by exact_mod_cast (by omega : ⌊x*t⌋₊ ≤ 1150)
  have ht' : (4000000:ℚ) < t := by exact_mod_cast ht
  have tiny : x ≤ 1/3000 := by
    linarith only [hi,hu,mul_le_mul_of_nonneg_left ht'.le hx]
  have hmono : rankSum ⌊x*t⌋₊ ≤ rankSum 1151 :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega))
      (fun i _ _ => rankCost_nonneg i)
  have budget := hr 1151 (by omega)
  unfold RankBudget at budget
  norm_num only [Nat.cast_ofNat] at budget
  rw [shortWeight, if_pos tiny]
  linarith only [low, hmono, budget, sq_nonneg (x*(t:ℚ))]

lemma late_single_bound (hr : ∀ n : ℕ, 1150 < n → RankBudget n)
    {t : ℕ} (ht : 4000000 < t) (m : ℕ) (hm : 4 ≤ m) :
    loads m (fun x => rankSum ⌊x*t⌋₊ + err (x*t)) ≤
      ((1/6272+29/50000000) * (t:ℚ)^2)*(687/1000) + (28*t)*(1821/1000) + 2*t := by
  let F := fun x : ℚ => rankSum ⌊x*t⌋₊ + err (x*t)
  let a : ℚ := (1/6272+29/50000000) * (t:ℚ)^2
  let b : ℚ := 28*t
  let c : ℚ := 1363*t
  have h : loads m F ≤ loads m (fun x => a*x^2 + b*x + c*shortWeight x) := by
    apply loads_le
    intro x hx _
    unfold F a b c err
    linarith only [small_rank_loss hr ht x hx]
  rw [loads_add m (fun x => a*x^2+b*x) (fun x => c*shortWeight x),
      loads_add m (fun x => a*x^2) (fun x => b*x),
      loads_cmul m a (fun x => x^2), loads_cmul m b (fun x => x),
      loads_cmul m c shortWeight] at h
  have bounds := moment_bounds m hm
  have hc : c*loads m shortWeight ≤ 2*t := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_left (short_tail m) (Nat.cast_nonneg (α:=ℚ) t),
      Nat.cast_nonneg (α:=ℚ) t]
  exact h.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left bounds.2 (by unfold a; positivity))
    (mul_le_mul_of_nonneg_left bounds.1 (by unfold b; positivity))) hc)

theorem late_clip (hr : ∀ n : ℕ, 1150 < n → RankBudget n) : ConditionalClip := by
  intro n hn hist t ht hu
  have ht' := lt_of_lt_of_le hn ht
  obtain ⟨m,hm,step⟩ := analytic_input t ht'
  have one := late_single_bound hr ht' m hm
  have two := double_majorant hn ht hu hist m hm
  have low : (n:ℚ) ≤ t := by exact_mod_cast ht
  unfold err at *
  linarith only [step,one,two,low,sq_nonneg (t:ℚ),Nat.cast_nonneg (α:=ℚ) t]

theorem late_transfer (hr : ∀ n : ℕ, 1150 < n → RankBudget n)
    (hf : IntegerBase) : OMA.R_oeis_a372030_R2_H2_R1.H3 := by
  apply exact_target_of_progress
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 4000000
    · exact finite_from_integer hf n small
    exact progress_of_clip n (by omega) (hr n (by omega)) (late_clip hr n (by omega) ih)

theorem skipped_transfer (hs : ∀ n : ℕ, 1150 < n →
    64 * 98 * (∑ i ∈ Icc 1 n,
      ((Ico 1 (a (2*i))).filter fun v => v ∉ terms (i-1)).card) ≤ n * (n+976))
    (hf : IntegerBase) : OMA.R_oeis_a372030_R2_H2_R1.H3 :=
  late_transfer (rank_of_skips hs) hf

end
end A372030
