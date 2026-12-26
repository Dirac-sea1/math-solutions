import PhysicalCount

/-!
# Counting the ideal classes by repeated halving

At level s, a pair contributes a progression with spacing 2^(s+1)-1
and the next level. The root at that level compensates the shift to
within one unit. The remainder is controlled by one more progression.
-/

namespace A372030
open Finset
noncomputable section

def slope (s : ℕ) : ℚ := (2:ℚ)^s - 1
def shift (s : ℕ) : ℚ := slope s - s
def model (s k : ℕ) : ℚ := slope s*k + ideal k + shift s
def linear (s i : ℕ) : ℚ := width s*i + shift s
def modelCount (N s : ℕ) (x : ℚ) : ℚ := countAt (Icc 1 N) (model s) x

lemma slope_next (s : ℕ) : slope (s+1) = 2*slope s + 1 := by
  unfold slope
  rw [pow_succ]
  ring

lemma slope_ge (s : ℕ) : (s:ℚ) ≤ slope s := by
  induction s with
  | zero => norm_num [slope]
  | succ s ih =>
    rw [slope_next]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℚ) s]

lemma slope_nonneg (s : ℕ) : 0 ≤ slope s := (Nat.cast_nonneg s).trans (slope_ge s)

lemma shift_nonneg (s : ℕ) : 0 ≤ shift s := sub_nonneg.mpr (slope_ge s)

lemma slope_width (s : ℕ) : width s = 2*slope s+1 := slope_next s

lemma model_even (s : ℕ) {i : ℕ} (hi : 1 ≤ i) : model s (2*i) = linear s i := by
  unfold model linear
  rw [ideal_even hi,slope_width]
  push_cast
  ring

lemma model_odd (s : ℕ) {i : ℕ} (hi : 1 ≤ i) : model s (2*i+1) = model (s+1) i := by
  unfold model shift
  rw [ideal_odd hi,slope_next]
  push_cast
  ring

lemma model_root (s : ℕ) : shift s ≤ model s 1 ∧ model s 1 ≤ width s := by
  unfold model
  rw [ideal,slope_width]
  norm_num [shift]
  constructor <;> linarith [slope_nonneg s,Nat.cast_nonneg (α:=ℚ) s]

lemma model_lower (s : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (slope s + 1/2)*k ≤ model s k := by
  unfold model
  linarith only [ideal_lower hk,shift_nonneg s]

lemma model_expand {t N : ℕ} (hN : 2*t+2 ≤ N) {x : ℚ} (hxt : x < t) (s : ℕ) :
    modelCount N s x = modelCount (2*N+1) s x := by
  unfold modelCount
  rw [count_as_sum,count_as_sum]
  apply sum_subset (Icc_subset_Icc le_rfl (by omega))
  intro i hi hnot
  obtain ⟨hi1,_⟩ := mem_Icc.mp hi
  have hin : N < i := by
    by_contra! h
    exact hnot (mem_Icc.mpr ⟨hi1,h⟩)
  have ho : (2:ℚ)*t < i := by exact_mod_cast (by omega : 2*t < i)
  have ht := model_lower s hi1
  rw [if_neg]
  linarith only [ho,ht,hxt,mul_nonneg (slope_nonneg s) (Nat.cast_nonneg (α:=ℚ) i)]

lemma model_step {t N : ℕ} (hN : 2*t+2 ≤ N) {x : ℚ} (hxt : x < t) (s : ℕ) :
    modelCount N s x = (if model s 1 ≤ x then (1:ℚ) else 0) +
      countAt (Icc 1 N) (linear s) x + modelCount N (s+1) x := by
  rw [model_expand hN hxt s]
  unfold modelCount
  rw [count_as_sum, split_indices, count_as_sum, count_as_sum, add_assoc,
      ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := (mem_Icc.mp hi).1
  rw [model_even s hi',model_odd s hi']

lemma count_progression {N : ℕ} {r v : ℚ} (hr : 0 < r) (hv : 0 ≤ v) (hN : v/r ≤ N) :
    countAt (Icc 1 N) (fun i => r*i) v = ⌊v/r⌋₊ := by
  have hpos : 0 ≤ v/r := div_nonneg hv hr.le
  have hn : ⌊v/r⌋₊ ≤ N := by exact_mod_cast ((Nat.floor_le hpos).trans hN)
  have eq : (Icc 1 N).filter (fun i : ℕ => r*i ≤ v) = Icc 1 ⌊v/r⌋₊ := by
    ext i
    rw [mem_filter,mem_Icc,mem_Icc,Nat.le_floor_iff hpos,le_div_iff₀ hr,mul_comm (i:ℚ)]
    constructor
    · rintro ⟨⟨a,_⟩,b⟩
      exact ⟨a,b⟩
    rintro ⟨a,b⟩
    have hh : i ≤ ⌊v/r⌋₊ := Nat.le_floor ((le_div_iff₀ hr).mpr (by linarith))
    exact ⟨⟨a,hh.trans hn⟩,b⟩
  unfold countAt
  rw [eq,Nat.card_Icc]
  simp

lemma progression_error {t N : ℕ} (hN : 2*t+2 ≤ N) {x : ℚ} (hx : 0 ≤ x)
    (hxt : x < t) (s : ℕ) :
    |(if model s 1 ≤ x then (1:ℚ) else 0) +
      countAt (Icc 1 N) (linear s) x - x/width s| ≤ 1 := by
  have hw := width_pos s
  have hn : x ≤ N := hxt.le.trans (by exact_mod_cast (by omega : t ≤ N))
  have hd := shift_nonneg s
  have hwidth : 1 ≤ width s := by rw [slope_width]; linarith [slope_nonneg s]
  have root := model_root s
  by_cases hy : shift s ≤ x
  · have hv : (x-shift s)/width s ≤ N := by
      rw [div_le_iff₀ hw]
      linarith [mul_le_mul_of_nonneg_left hwidth (Nat.cast_nonneg (α:=ℚ) N)]
    have he : countAt (Icc 1 N) (linear s) x = ⌊(x-shift s)/width s⌋₊ := by
      rw [← count_progression hw (sub_nonneg.mpr hy) hv, count_as_sum, count_as_sum]
      apply sum_congr rfl
      intro i _
      unfold linear
      split_ifs <;> first | rfl | linarith
    rw [he]
    have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hy) hw.le)
    have hfloor := Nat.lt_floor_add_one ((x-shift s)/width s)
    have diff : x / width s - 1 ≤ (x-shift s)/width s := by
      rw [sub_div]
      linarith [(div_le_one hw).mpr (root.1.trans root.2)]
    have lop : (x-shift s)/width s ≤ x/width s :=
      div_le_div_of_nonneg_right (sub_le_self _ hd) hw.le
    rw [abs_le]
    split
    · constructor <;> linarith
    · rename_i ht
      have small := (div_le_one hw).mpr ((lt_of_not_ge ht).le.trans root.2)
      constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) ⌊(x-shift s)/width s⌋₊]
  · have he : countAt (Icc 1 N) (linear s) x = 0 := by
      rw [count_as_sum]
      apply sum_eq_zero
      intro i _
      rw [if_neg]
      unfold linear
      linarith [mul_nonneg hw.le (Nat.cast_nonneg (α:=ℚ) i)]
    rw [he,if_neg (by linarith)]
    rw [abs_le]
    have hu := (div_le_one hw).mpr (show x ≤ width s by linarith)
    constructor <;> linarith [div_nonneg hx hw.le]

end
end A372030
