import RankBudget

/-!
# A372030. Two descendant paths and a quadratic contraction

At depth j+1 the two caps are 1/(2^(j+2)-1) and twice this number.
These finite sums include multiplicities. No asymptotic constant is
used by the arithmetic argument.
-/

namespace A372030
open Finset
noncomputable section

def scale (j : ℕ) : ℚ := 1 / ((2:ℚ)^(j+2)-1)

def loads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
  ∑ j ∈ range m, (F (scale j) + F (2*scale j))

def doubleLoads (m : ℕ) (F : ℚ → ℚ) : ℚ :=
  loads m (fun x => loads m (fun y => F (x*y)))

def retain (x : ℚ) : ℚ := if 3/40 ≤ x then x else 0

lemma scale_den (j : ℕ) : 0 < (2:ℚ)^(j+2)-1 := by
  exact sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))

lemma scale_pos (j : ℕ) : 0 < scale j :=
  div_pos one_pos (scale_den j)

lemma scale_step (j : ℕ) : scale (j+1) ≤ scale j / 2 := by
  have h := scale_den j
  have h' := scale_den (j+1)
  unfold scale
  field_simp
  rw [show j + 1 + 2 = (j+2) + 1 by omega, pow_succ (2:ℚ) (j+2)]
  linarith

lemma scale_upper (j : ℕ) : scale j ≤ 1/3 := by
  induction j with
  | zero => norm_num [scale]
  | succ j ih => linarith only [scale_step j, ih]

lemma loads_le (m : ℕ) (F G : ℚ → ℚ)
    (h : ∀ x : ℚ, 0 ≤ x → x ≤ 2/3 → F x ≤ G x) : loads m F ≤ loads m G := by
  unfold loads
  apply sum_le_sum
  intro j _
  have a := scale_pos j
  have b := scale_upper j
  exact add_le_add (h _ a.le (by linarith)) (h _ (by positivity) (by linarith))

lemma doubleLoads_le (m : ℕ) (F G : ℚ → ℚ)
    (h : ∀ x : ℚ, 0 ≤ x → x ≤ 4/9 → F x ≤ G x) :
    doubleLoads m F ≤ doubleLoads m G := by
  unfold doubleLoads
  apply loads_le
  intro x hx hx'
  apply loads_le
  intro y hy hy'
  exact h _ (mul_nonneg hx hy) (by linarith only [mul_le_mul hx' hy' hy (by norm_num : (0:ℚ) ≤ 2/3)])

lemma loads_next (m : ℕ) (F : ℚ → ℚ) :
    loads (m+1) F = loads m F + (F (scale m) + F (2*scale m)) := by
  unfold loads
  rw [sum_range_succ]

lemma sums_mono {m k : ℕ} (h : m ≤ k) (F : ℚ → ℚ)
    (hn : ∀ x : ℚ, 0 ≤ F x) : loads m F ≤ loads k F :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => add_nonneg (hn _) (hn _))

lemma retain_nonneg (x : ℚ) : 0 ≤ retain x := by
  unfold retain
  split <;> linarith

set_option maxHeartbeats 1500000 in
lemma retained (m : ℕ) (hm : 3 ≤ m) : 4457/2205 ≤ doubleLoads m retain := by
  have explicit : doubleLoads 3 retain = 4457/2205 := by
    norm_num [doubleLoads, loads, sum_range_succ, retain, scale]
  rw [← explicit]
  unfold doubleLoads
  refine (sums_mono hm (fun x => loads 3 (fun y => retain (x*y))) ?_).trans ?_
  · intro x
    unfold loads
    exact sum_nonneg (fun _ _ => add_nonneg (retain_nonneg _) (retain_nonneg _))
  · apply loads_le
    intro x _ _
    exact sums_mono hm _ (fun _ => retain_nonneg _)

lemma moment_bounds (m : ℕ) (hm : 4 ≤ m) :
    loads m (fun x => x) ≤ 1821/1000 ∧ loads m (fun x => x^2) ≤ 687/1000 := by
  have strong : loads m (fun x => x) + 6*scale m ≤ 1821/1000 ∧
      loads m (fun x => x^2) + 20/3*(scale m)^2 ≤ 687/1000 := by
    induction m, hm using Nat.le_induction with
    | base => norm_num [scale, loads, sum_range_succ]
    | succ j _ ih =>
      rw [loads_next, loads_next]
      have h := scale_step j
      have h2 := pow_le_pow_left₀ (scale_pos (j+1)).le h 2
      constructor
      · linarith only [h, ih.1]
      · linarith only [h2, ih.2]
  exact ⟨by linarith only [strong.1, scale_pos m],
          by linarith only [strong.2, sq_nonneg (scale m)]⟩

lemma moment_nonneg (m : ℕ) :
    0 ≤ loads m (fun x => x) ∧ 0 ≤ loads m (fun x => x^2) := by
  unfold loads
  constructor
  · exact sum_nonneg fun j _ => add_nonneg (scale_pos j).le (by have := scale_pos j; positivity)
  · exact sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma loads_cmul (m : ℕ) (c : ℚ) (F : ℚ → ℚ) :
    loads m (fun x => c * F x) = c * loads m F := by
  simp only [loads, mul_add, mul_sum]

lemma loads_add (m : ℕ) (F G : ℚ → ℚ) :
    loads m (fun x => F x + G x) = loads m F + loads m G := by
  unfold loads
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro _ _
  ring

lemma doubleLoads_add (m : ℕ) (F G : ℚ → ℚ) :
    doubleLoads m (fun x => F x + G x) = doubleLoads m F + doubleLoads m G := by
  unfold doubleLoads
  simp only [loads_add]

lemma doubleLoads_cmul (m : ℕ) (c : ℚ) (F : ℚ → ℚ) :
    doubleLoads m (fun x => c * F x) = c * doubleLoads m F := by
  unfold doubleLoads
  simp only [loads_cmul]

lemma doubleLoads_square (m : ℕ) :
    doubleLoads m (fun x => x^2) = (loads m (fun x => x^2))^2 := by
  unfold doubleLoads
  simp only [mul_pow, loads_cmul]
  rw [sq]
  conv_lhs => arg 2; ext x; rw [mul_comm]
  rw [loads_cmul]

lemma doubleLoads_first (m : ℕ) :
    doubleLoads m (fun x => x) = (loads m (fun x => x))^2 := by
  unfold doubleLoads
  have step (x : ℚ) : loads m (fun y => x*y) = x*loads m (fun y => y) :=
    loads_cmul m x (fun y => y)
  simp only [step]
  rw [sq]
  conv_lhs => arg 2; ext x; rw [mul_comm]
  exact loads_cmul m _ (fun y => y)

end
end A372030
