import PathClosure

/-!
# A372030. Integrating finite level-crossing inequalities over the rationals

Cut the interval at each of the finitely many endpoints and use its
midpoint on every resulting cell. This gives the exact integral of a
linear upper error and avoids rounding a rational inner cutoff.
-/

namespace A372030
open Finset
noncomputable section

def countAt (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ) : ℚ :=
  ((S.filter (fun i => a i ≤ x)).card : ℚ)

def crossings (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) : ℚ :=
  ((S.filter (fun i => a i ≤ x ∧ x < b i)).card : ℚ)

def area (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) : ℚ :=
  ∑ i ∈ S, max 0 (min x (b i) - a i)

def cuts (S : Finset ℕ) (a b : ℕ → ℚ) : Finset ℚ := S.image a ∪ S.image b

lemma hits_as_sum (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) :
    crossings S a b x = ∑ i ∈ S, if a i ≤ x ∧ x < b i then (1:ℚ) else 0 := by
  rw [← sum_filter, sum_const]
  simp [crossings]

lemma count_as_sum (S : Finset ℕ) (a : ℕ → ℚ) (x : ℚ) :
    countAt S a x = ∑ i ∈ S, if a i ≤ x then (1:ℚ) else 0 := by
  rw [← sum_filter, sum_const]
  simp [countAt]

lemma count_difference (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) :
    countAt S a x - countAt S b x = crossings S a b x - crossings S b a x := by
  rw [count_as_sum,count_as_sum,hits_as_sum,hits_as_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> grind

lemma crossings_nonneg (S : Finset ℕ) (a b : ℕ → ℚ) (x : ℚ) :
    0 ≤ crossings S a b x := by unfold crossings; positivity

lemma cell_step (S : Finset ℕ) (a b : ℕ → ℚ) {l r : ℚ} (hl : l < r)
    (h : ∀ y ∈ cuts S a b, y ≤ l ∨ r ≤ y) :
    area S a b r - area S a b l = (r-l) * crossings S a b ((l+r)/2) := by
  rw [area,area,hits_as_sum, ← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have ha := h (a i) (mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩))
  have hb := h (b i) (mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩))
  rcases hb with hbl|hbr
  · rw [min_eq_right (hbl.trans hl.le), min_eq_right hbl]
    rw [if_neg (by intro hx; linarith [hx.2])]
    ring
  · rw [min_eq_left hbr, min_eq_left (hl.le.trans hbr)]
    rcases ha with hal|har
    · rw [max_eq_right (sub_nonneg.mpr (hal.trans hl.le)), max_eq_right (sub_nonneg.mpr hal)]
      rw [if_pos (by constructor <;> linarith)]
      ring
    · rw [max_eq_left (sub_nonpos.mpr har), max_eq_left (sub_nonpos.mpr (hl.le.trans har))]
      rw [if_neg (by intro hx; linarith [hx.1])]
      ring

lemma cells (F : ℚ → ℚ) (S : Finset ℚ) (a b : ℚ) (hab : a ≤ b)
    (h : ∀ l r : ℚ, a ≤ l → l < r → r ≤ b → (∀ y ∈ S, y ≤ l ∨ r ≤ y) → F r ≤ F l) :
    F b ≤ F a := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    rcases hab.eq_or_lt with eq|lt
    · rw [eq]
    exact h a b le_rfl lt le_rfl (by simp)
  | @insert x S _ ih =>
    have use (u v : ℚ) (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v)
        (hx : x ≤ u ∨ v ≤ x) : F v ≤ F u := by
      apply ih u v huv
      intro l r ul lr rv sep
      apply h l r (hu.trans ul) lr (rv.trans hv)
      intro y hy
      rcases mem_insert.mp hy with eq|hy
      · subst y
        rcases hx with hxu|hvx
        · exact Or.inl (hxu.trans ul)
        · exact Or.inr (rv.trans hvx)
      exact sep y hy
    by_cases outside : x ≤ a ∨ b ≤ x
    · exact use a b le_rfl le_rfl hab outside
    push Not at outside
    exact (use x b outside.1.le le_rfl outside.2.le (Or.inl le_rfl)).trans
      (use a x le_rfl outside.2.le outside.1.le (Or.inr le_rfl))

def levelError (x : ℚ) : ℚ := 27 + 29/25000000*x

lemma area_zero (S : Finset ℕ) (a b : ℕ → ℚ) (ha : ∀ i ∈ S, 0 ≤ a i) :
    area S a b 0 = 0 := by
  apply sum_eq_zero
  intro i hi
  exact max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (ha i hi)))

lemma integrate_levels {S T U : Finset ℕ} {a b c d e f : ℕ → ℚ} {X : ℚ} (hX : 0 ≤ X)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hc : ∀ i ∈ T, 0 ≤ c i) (he : ∀ i ∈ U, 0 ≤ e i)
    (levels : ∀ x : ℚ, 0 ≤ x → x < X →
      crossings S a b x ≤ crossings T c d x + crossings U e f x + levelError x) :
    area S a b X ≤ area T c d X + area U e f X + err X := by
  let F := fun x : ℚ => area S a b x - area T c d x - area U e f x - err x
  have hf : F X ≤ F 0 := by
    refine cells F ((cuts S a b ∪ cuts T c d) ∪ cuts U e f) 0 X hX ?_
    intro l r hl hr htop hcut
    have h1 := cell_step S a b hr (fun y hy =>
      hcut y (mem_union_left _ (mem_union_left _ hy)))
    have h2 := cell_step T c d hr (fun y hy =>
      hcut y (mem_union_left _ (mem_union_right _ hy)))
    have h3 := cell_step U e f hr (fun y hy =>
      hcut y (mem_union_right _ hy))
    have step := mul_le_mul_of_nonneg_left
      (levels ((l+r)/2) (by linarith) (by linarith)) (sub_nonneg.mpr hr.le)
    unfold levelError at step
    unfold F err
    linarith only [h1,h2,h3,step]
  unfold F at hf
  rw [area_zero _ _ _ ha, area_zero _ _ _ hc, area_zero _ _ _ he, show err 0 = 0 by norm_num [err]] at hf
  linarith only [hf]

end
end A372030
