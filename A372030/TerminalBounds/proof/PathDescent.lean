import PathCost

/-!
# Tracing actual odd labels through their even inputs

One potential remains after each level. At row cutoff N, at most N
successive halvings suffice, so a common finite length can be used at
all cutoffs.
-/

namespace A372030
open Finset OMA.S_oeis_a372030
noncomputable section

def width (s : ℕ) : ℚ := (2:ℚ)^(s+1)-1

lemma width_next (s : ℕ) : width (s+1) = 2*width s+1 := by
  unfold width
  rw [pow_succ (2:ℚ) (s+1)]
  ring

lemma width_pos (s : ℕ) : 0 < width s :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))

lemma scale_eq (s : ℕ) : scale s = 1/width (s+1) := by
  rfl

def branch (up : Bool) (X : ℚ) (s k : ℕ) : ℚ :=
  cost up X (width s*k) (ideal k) (normal (a k))

def oddLoss (up : Bool) (X : ℚ) (i : ℕ) : ℚ :=
  cost up X 0 (ideal (2*i+1)) (normal (a (2*i+1)))

lemma branch_root (up : Bool) (X : ℚ) (s : ℕ) : branch up X s 1 = 0 := by
  unfold branch
  rw [OMA.R_oeis_a372030_R2.a_one, ideal]
  have h : normal 1 = 200000/321339 := by norm_num [normal]
  rw [h, cost_zero]

lemma branch_even (up : Bool) {X : ℚ} (hX : 0 ≤ X) (s i : ℕ) (hi : 1 ≤ i) :
    branch up X s (2*i) ≤ evenLoss up (scale s*X) i := by
  unfold branch
  rw [ideal_even hi]
  have h := width_pos s
  apply cost_even hi up hX (by positivity) (scale_pos s)
  rw [scale_eq,one_div,le_inv_mul_iff₀ (width_pos _),width_next]
  push_cast
  linarith

lemma branch_odd (up : Bool) {X : ℚ} (hX : 0 ≤ X) (s i : ℕ) (hi : 1 ≤ i) :
    branch up X s (2*i+1) ≤
      evenLoss up (2*scale (s+1)*X) i + branch up X (s+1) i := by
  unfold branch
  rw [ideal_odd hi, normal_recur hi]
  have hi' : 0 < (i:ℚ) := by exact_mod_cast (by omega : 0 < i)
  have hp := ideal_lower hi
  have hb : 0 < ideal i := by linarith
  have hw := width_pos s
  refine (cost_split up X _ _ hi' hb (by positivity)).trans (add_le_add ?_ ?_)
  · refine cost_even hi up hX (by positivity)
      (mul_pos (by norm_num) (scale_pos _)) ?_
    rw [scale_eq, ← mul_div_assoc, mul_one, div_mul_eq_mul_div,
      le_div_iff₀ (width_pos _), width_next (s+1), width_next]
    push_cast
    linarith
  · apply cost_mono_b up _ hX hb (by have := width_pos (s+1); positivity)
    rw [width_next]
    push_cast
    linarith

lemma odd_split (up : Bool) {X : ℚ} (hX : 0 ≤ X) (i : ℕ) (hi : 1 ≤ i) :
    oddLoss up X i ≤ evenLoss up (2*scale 0*X) i + branch up X 0 i := by
  unfold oddLoss branch
  rw [ideal_odd hi, normal_recur hi]
  have hi' : 0 < (i:ℚ) := by exact_mod_cast (by omega : 0 < i)
  have hp := ideal_lower hi
  have hb : 0 < ideal i := by linarith
  refine (cost_split up X _ _ hi' hb le_rfl).trans (add_le_add ?_ ?_)
  · refine cost_even hi up hX (by positivity)
      (mul_pos (by norm_num) (scale_pos _)) ?_
    norm_num [scale]
    linarith
  · norm_num [width]

lemma split_indices (f : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ Icc 1 (2*n+1), f i =
      f 1 + ∑ i ∈ Icc 1 n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega]
    rw [sum_Icc_succ_top (by omega : 1 ≤ 2*n+1+1+1),
        sum_Icc_succ_top (by omega : 1 ≤ 2*n+1+1),
        sum_Icc_succ_top (by omega : 1 ≤ n+1), ih]
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    ring

def evenTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
  ∑ i ∈ Icc 1 N, evenLoss up X i

def oddTotal (up : Bool) (N : ℕ) (X : ℚ) : ℚ :=
  ∑ i ∈ Icc 1 N, oddLoss up X i

def potential (up : Bool) (X : ℚ) (s N : ℕ) : ℚ :=
  evenTotal up N (2*scale s*X) + ∑ k ∈ Icc 1 N, branch up X s k

lemma even_nonneg (up : Bool) (N : ℕ) (X : ℚ) : 0 ≤ evenTotal up N X :=
  sum_nonneg fun _ _ => cost_nonneg .. 

lemma even_mono (up : Bool) {N M : ℕ} (h : N ≤ M) (X : ℚ) :
    evenTotal up N X ≤ evenTotal up M X :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun _ _ _ => cost_nonneg ..)

lemma descend_once (up : Bool) {X : ℚ} (hX : 0 ≤ X) (s N : ℕ) :
    potential up X s N ≤
      (evenTotal up N (scale s*X) + evenTotal up N (2*scale s*X)) +
        potential up X (s+1) (N/2) := by
  have he : (∑ i ∈ Icc 1 N, branch up X s i) ≤
      ∑ i ∈ Icc 1 (2*(N/2)+1), branch up X s i :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega))
      (fun _ _ _ => cost_nonneg ..)
  rw [split_indices, branch_root, zero_add] at he
  have h := sum_le_sum (s:=Icc 1 (N/2)) fun i hi =>
    add_le_add (branch_even up hX s i (mem_Icc.mp hi).1)
      (branch_odd up hX s i (mem_Icc.mp hi).1)
  simp only [sum_add_distrib] at he h
  have hl := even_mono up (Nat.div_le_self N 2) (scale s*X)
  unfold potential evenTotal at *
  linarith only [he,h,hl]

lemma telescope (up : Bool) {X : ℚ} (hX : 0 ≤ X) (N m : ℕ)
    (s K : ℕ) (hK : K ≤ N) (hl : s+K ≤ m) :
    loads s (fun c => evenTotal up N (c*X)) + potential up X s K ≤
      loads m (fun c => evenTotal up N (c*X)) := by
  induction K using Nat.strong_induction_on generalizing s with
  | h K ih =>
    by_cases z : K = 0
    · subst K
      simp only [potential, evenTotal, Icc_eq_empty_of_lt (by omega : 0 < (1:ℕ)),
        sum_empty, add_zero]
      exact sums_mono (by omega : s ≤ m) _ (fun _ => even_nonneg ..)
    have h := ih (K/2) (by omega) (s+1) (by omega) (by omega)
    rw [loads_next] at h
    have step := descend_once up hX s K
    have h1 := even_mono up hK (scale s*X)
    have h2 := even_mono up hK (2*scale s*X)
    linarith only [h,h1,h2,step]

theorem path_bound (up : Bool) {X : ℚ} (hX : 0 ≤ X) (N m : ℕ) (hm : N ≤ m) :
    oddTotal up N X ≤ loads m (fun c => evenTotal up N (c*X)) := by
  have h := telescope up hX N m 0 N le_rfl (by omega)
  rw [show loads 0 (fun c => evenTotal up N (c*X)) = 0 by simp [loads], zero_add] at h
  apply le_trans _ h
  unfold oddTotal potential evenTotal
  rw [← sum_add_distrib]
  exact sum_le_sum fun i hi => odd_split up hX i (mem_Icc.mp hi).1

lemma up_even_total {X : ℚ} (N : ℕ) :
    evenTotal true N X ≤ posSum ⌊X⌋₊ := by
  let T := (Icc 1 N).filter fun i : ℕ => (i:ℚ) < X
  have sub : T ⊆ Icc 1 ⌊X⌋₊ := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp h1).1, Nat.le_floor h2.le⟩
  have h : ∑ i ∈ T, evenCost i ≤ posSum ⌊X⌋₊ :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_left ..)
  unfold T at h
  rw [sum_filter] at h
  simpa only [evenTotal, evenLoss, evenCost, cost, if_true, add_zero] using h

end
end A372030
