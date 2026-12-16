import Mathlib

/-!
# OEIS A382055 at base 41

Source: https://oeis.org/A382055
This file checks three witnesses and reduces all possible smaller solutions
to four offsets from an affine function of the high 19 digits. The two C
programs check the remaining finite exclusion.
-/

namespace Pronic41

def Good (b m : ℕ) : Prop :=
  (Nat.digits b (m * (m + 1))).Perm (List.range' 1 (b - 2))

def witness : ℕ := 4504194573910524879040209669995
def product : ℕ := 20287768759645014767337843244102892519659181953650147012970020

theorem multiply : witness * (witness + 1) = product := by decide +kernel

private theorem witness_of_digits (m : ℕ) (L : List ℕ)
    (prod : m * (m+1) = Nat.ofDigits 41 L)
    (small : ∀ x ∈ L, x < 41)
    (last : ∀ h : L ≠ [], L.getLast h ≠ 0)
    (permutation : L.Perm (List.range' 1 39)) : Good 41 m := by
  unfold Good
  rw [prod, Nat.digits_ofDigits 41 (by decide) L small last]
  exact permutation

theorem attained : Good 41 witness := by
  apply witness_of_digits witness [19,26,34,28,39,24,33,17,32,31,16,25,27,36,12,15,37,14,35,11,
    18,38,20,29,13,22,30,23,21,10,9,8,7,6,5,4,3,2,1]
  · decide +kernel
  · decide +kernel
  · exact fun _ => (by decide : (1 : ℕ) ≠ 0)
  · decide +kernel

theorem second : Good 41 4504194573910527451917122968364 := by
  apply witness_of_digits _ [20,36,12,18,17,32,34,29,38,23,24,26,27,16,13,39,31,15,30,33,
    21,14,25,22,19,35,11,28,37,10,9,8,7,6,5,4,3,2,1]
  · decide +kernel
  · decide +kernel
  · exact fun _ => (by decide : (1 : ℕ) ≠ 0)
  · decide +kernel

theorem third : Good 41 4504194573910527610160351904620 := by
  apply witness_of_digits _ [20,14,18,23,12,28,13,21,32,36,19,30,29,33,39,24,15,35,34,25,
    31,26,11,16,17,22,37,27,38,10,9,8,7,6,5,4,3,2,1]
  · decide +kernel
  · decide +kernel
  · exact fun _ => (by decide : (1 : ℕ) ≠ 0)
  · decide +kernel

theorem restriction (m : ℕ) (hm : Good 41 m) :
    m % 40 = 4 ∨ m % 40 = 19 ∨ m % 40 = 20 ∨ m % 40 = 35 := by
  have h := Nat.modEq_digits_sum 40 41 (by decide) (m * (m + 1))
  unfold Good at hm
  rw [hm.sum_eq] at h
  have he : m * (m + 1) ≡ 20 [MOD 40] :=
    h.trans (by decide : (List.range' 1 (41-2)).sum ≡ 20 [MOD 40])
  have red : (m % 40) * (m % 40 + 1) % 40 = 20 := by
    have hm' := Nat.mod_modEq m 40
    exact (hm'.mul (hm'.add (Nat.ModEq.refl 1))).trans he
  have tab : ∀ q : Fin 40, q.val * (q.val + 1) % 40 = 20 →
      q.val = 4 ∨ q.val = 19 ∨ q.val = 20 ∨ q.val = 35 := by decide +kernel
  exact tab ⟨m % 40, Nat.mod_lt _ (by decide)⟩ red

/-- Digits by position from the most significant end of a 39-place expansion. -/
def atPos (x j : ℕ) := x / 41^(38 - j) % 41

/-- Any smaller valid product must share an initial ascending run with a given bound. -/
private theorem forced (x ceiling size : ℕ)
    (hg : (Nat.digits 41 x).Perm (List.range' 1 39))
    (le : x ≤ ceiling) (n : size ≤ 39)
    (hzero0 : ceiling / 41^39 = 0)
    (known : ∀ i < size, atPos ceiling i = i+1) :
    x / 41^(39-size) = ceiling / 41^(39-size) ∧ ∀ i < size, atPos x i = i+1 := by
  have len : (Nat.digits 41 x).length = 39 := by simpa using hg.length_eq
  have nod := hg.nodup_iff.mpr (List.nodup_range' 1)
  have pos (i : ℕ) (hi : i < size) : 38-i < (Nat.digits 41 x).length := by omega
  have atget (i : ℕ) (hi : i < size) :
      atPos x i = (Nat.digits 41 x)[38-i]'(pos i hi) := by
    rw [atPos, ← Nat.getD_digits _ _ (by decide : 2 ≤ 41)]
    exact List.getD_eq_getElem _ _ (pos i hi)
  have step (j : ℕ) (hj : j ≤ size) :
      x / 41^(39-j) = ceiling / 41^(39-j) ∧ ∀ i < j, atPos x i = i+1 := by
    induction j with
    | zero =>
      have hzero : ceiling / 41^(39-0) = 0 := hzero0
      have hx : x / 41^(39-0) ≤ ceiling / 41^(39-0) := Nat.div_le_div_right le
      exact ⟨by omega, by simp⟩
    | succ j ih =>
      obtain ⟨he,hd⟩ := ih (by omega)
      have hj' : j < size := hj
      have hp : 1 ≤ atPos x j := by
        rw [atget j hj']
        obtain ⟨i,_,e⟩ := List.mem_range'.mp (hg.mem_iff.mp (List.getElem_mem (pos j hj')))
        omega
      have hl : j+1 ≤ atPos x j := by
        by_contra! h
        let k := atPos x j - 1
        have hk : k < j := by dsimp [k]; omega
        have hh : atPos x k = atPos x j := (hd k hk).trans (by dsimp [k]; omega)
        rw [atget k (by omega), atget j hj'] at hh
        have hn := nod.getElem_inj_iff.mp hh
        omega
      have ref : atPos ceiling j = j+1 := known j hj'
      have base (y : ℕ) :
          atPos y j + 41 * (y / 41^(39-j)) = y / 41^(38-j) := by
        unfold atPos
        rw [show 39-j = (38-j)+1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.mod_add_div _ _
      have b := base x
      have v := base ceiling
      rw [he] at b
      rw [ref] at v
      have hq : x / 41^(38-j) ≤ ceiling / 41^(38-j) := Nat.div_le_div_right le
      have exactDigit : atPos x j = j+1 := by omega
      constructor
      · rw [show 39-(j+1) = 38-j by omega]
        omega
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
        · exact h.symm ▸ exactDigit
        · exact hd i h
  exact step size le_rfl

theorem fixed_prefix (m : ℕ) (hg : Good 41 m) (hle : m ≤ witness) :
    m * (m+1) / 41^29 = product / 41^29 ∧
    ∀ j < 10, atPos (m*(m+1)) j = j+1 := by
  have le : m*(m+1) ≤ product := multiply ▸ Nat.mul_le_mul hle (Nat.succ_le_succ hle)
  have t : ∀ q : Fin 10, atPos product q.val = q.val+1 := by decide +kernel
  exact forced _ product 10 hg le (by decide) (by decide +kernel) (fun j h => t ⟨j,h⟩)

/-- The product whose digits read 1, 2, ..., 39. -/
def sortedValue : ℕ := 20287768759644999980387183551270522194906849545147118815931980
def lower : ℕ := 4504194573910523237575746151620

theorem sorted_lower_bound (m : ℕ) (hg : Good 41 m) :
    sortedValue ≤ m*(m+1) := by
  by_contra! h
  have t : ∀ q : Fin 39, atPos sortedValue q.val = q.val+1 := by decide +kernel
  have e := (forced _ sortedValue 39 hg h.le le_rfl (by decide +kernel)
    (fun j hj => t ⟨j,hj⟩)).1
  have w : m*(m+1) = sortedValue := by simpa using e
  exact h.ne w

theorem lower_bound (m : ℕ) (hg : Good 41 m) : lower ≤ m := by
  by_contra! h
  have a : m ≤ lower - 1 := by omega
  have b : m+1 ≤ lower := h
  have c : (lower-1)*lower < sortedValue := by decide +kernel
  exact (not_lt_of_ge (sorted_lower_bound m hg)) ((Nat.mul_le_mul a b).trans_lt c)

def offsetBase : ℕ := (41^20-1)/80

private theorem left_estimate (p : ℕ)
    (h0 : 112604864347762990704747986455 ≤ p)
    (h1 : p ≤ 112604864347763318086682380415) :
    (2252097286955261618787873075804 + 20*p) *
      (2252097286955261618787873075805 + 20*p) < 41^20*p := by
  zify at h0 h1 ⊢
  nlinarith only [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1), h0, h1]

private theorem right_estimate (p : ℕ) :
    41^20*(p+1) ≤ (2252097286955261618787873075830 + 20*p) *
      (2252097286955261618787873075831 + 20*p) := by
  zify
  nlinarith only [sq_nonneg (40 * (20 * (p : ℤ) - 2252097286955261618787873075810 + 20) + 19)]

/-- Four offsets cover every valid product beginning with the ten
ascending digits. P denotes the leading 19-digit block. -/
theorem offsets_for_block (m : ℕ) (hg : Good 41 m)
    (hp : m*(m+1) / 41^20 / 41^9 = 343955644822655) :
    ∃ d : ℕ, (d = 5 ∨ d = 9 ∨ d = 10 ∨ d = 14) ∧
      m = offsetBase + 20*(m*(m+1)/41^20) + d := by
  let p := m*(m+1)/41^20
  change p / 41^9 = 343955644822655 at hp
  have h1 : 41^20*p ≤ m*(m+1) := Nat.mul_div_le _ _
  have h2 : m*(m+1) < 41^20*(p+1) := by
    have h := Nat.mod_add_div (m*(m+1)) (41^20)
    have hrem := Nat.mod_lt (m*(m+1)) (by decide : 0 < 41^20)
    rw [Nat.mul_succ (41^20) p]
    unfold p
    omega
  have lo : 2252097286955261618787873075804 + 20*p < m := by
    by_contra! bad
    have hb : m+1 ≤ 2252097286955261618787873075805 + 20*p := by omega
    exact (not_lt.mpr h1) ((Nat.mul_le_mul bad hb).trans_lt
      (left_estimate p (by omega) (by omega)))
  have hi : m < 2252097286955261618787873075830 + 20*p := by
    by_contra! bad
    have hb : 2252097286955261618787873075831 + 20*p ≤ m+1 := by omega
    exact (not_lt.mpr ((right_estimate p).trans (Nat.mul_le_mul bad hb))) h2
  refine ⟨m - (offsetBase+20*p), ?_⟩
  have he : offsetBase = 2252097286955261618787873075810 := by decide +kernel
  have hr := restriction m hg
  change (_ ∨ _ ∨ _ ∨ _) ∧ m = offsetBase + 20*p + _
  omega

/-- An exhaustive four-way restriction on every potential improvement.
P is the 19-digit leading block of the product in base 41. -/
theorem four_offsets (m : ℕ) (hg : Good 41 m) (hle : m ≤ witness) :
    let p := m*(m+1)/41^20
    p / 41^9 = 343955644822655 ∧
    ∃ d : ℕ, (d = 5 ∨ d = 9 ∨ d = 10 ∨ d = 14) ∧
      m = offsetBase + 20*p + d := by
  let p := m*(m+1)/41^20
  have hp : p / 41^9 = 343955644822655 := by
    unfold p
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    exact (fixed_prefix m hg hle).1.trans (by decide +kernel)
  exact ⟨hp, offsets_for_block m hg hp⟩

/-- The twenty trailing digits are recovered by this exact integer identity. -/
theorem residual_identity (p d : ℤ) :
    let m := (offsetBase : ℤ) + 20*p + d
    let t := 20*p - (offsetBase : ℤ) + d
    20 * (m*(m+1) - p*41^20) =
      39*(offsetBase : ℤ) + t*(20*t+19) + d*41^20 := by
  norm_num [offsetBase]
  ring

/-- Adding a digit to the prefix changes both the next low digit and the carry.
The identity is in natural numbers and is valid for every position. -/
theorem carry_identity (a j x : ℕ) :
    (a + 20*x*41^j) * (a + 20*x*41^j + 1) =
    a*(a+1) + (20*(2*a+1)*x + 400*x*x*41^j)*41^j := by ring

#print axioms attained
#print axioms second
#print axioms third
#print axioms lower_bound
#print axioms offsets_for_block
#print axioms four_offsets
#print axioms residual_identity
#print axioms carry_identity

end Pronic41
