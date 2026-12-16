import Mathlib

/-!
# OEIS A382055, base 40

Source: https://oeis.org/A382055
This is a certificate of attainment and necessary conditions. Global
minimality is established computationally by two separate searches.
Digits in Nat.digits start at the least significant end.
-/

namespace Pronic40

def Good (b m : ℕ) : Prop :=
  (Nat.digits b (m * (m + 1))).Perm (List.range' 1 (b - 2))

def witness : ℕ := 445764238155309790654088642933
def product : ℕ := 198705756018183744993839822076428264324605690744587659485422
def digits : List ℕ :=
  [22, 15, 18, 19, 34, 13, 20, 23, 35, 25, 11, 21, 16, 28, 12, 14, 31, 30, 26,
   32, 24, 36, 33, 29, 37, 27, 38, 17, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]

theorem multiply : witness * (witness + 1) = product := by decide +kernel

theorem expansion : Nat.digits 40 product = digits := by
  have he : Nat.ofDigits 40 digits = product := by decide +kernel
  rw [← he]
  exact Nat.digits_ofDigits 40 (by decide) digits (by decide +kernel)
    (fun _ => (by decide : (1 : ℕ) ≠ 0))

theorem attained : 1 ≤ witness ∧ Good 40 witness := by
  refine ⟨by decide, ?_⟩
  unfold Good
  rw [multiply, expansion]
  decide +kernel

/-- Every possible answer belongs to one of four congruence classes. -/
theorem restriction (m : ℕ) (hm : Good 40 m) :
    m % 39 = 0 ∨ m % 39 = 12 ∨ m % 39 = 26 ∨ m % 39 = 38 := by
  have h := Nat.modEq_digits_sum 39 40 (by decide) (m * (m + 1))
  unfold Good at hm
  rw [hm.sum_eq] at h
  have he : m * (m + 1) % 39 = 0 := h.trans (by decide : (List.range' 1 (40-2)).sum ≡ 0 [MOD 39])
  have red : (m % 39) * (m % 39 + 1) % 39 = 0 := by
    have hm' := Nat.mod_modEq m 39
    exact (hm'.mul (hm'.add (Nat.ModEq.refl 1))).trans (show m * (m+1) ≡ 0 [MOD 39] from he)
  have tab : ∀ q : Fin 39, q.val * (q.val + 1) % 39 = 0 →
      q.val = 0 ∨ q.val = 12 ∨ q.val = 26 ∨ q.val = 38 := by decide +kernel
  exact tab ⟨m % 39, Nat.mod_lt _ (by decide)⟩ red

/-- Digits by position from the most significant end of a 38-place expansion. -/
def atPos (x j : ℕ) := x / 40^(37 - j) % 40

/-- Any smaller valid product must share an initial ascending run with a given bound. -/
private theorem forced (x ceiling size : ℕ)
    (hg : (Nat.digits 40 x).Perm (List.range' 1 38))
    (le : x ≤ ceiling) (n : size ≤ 38)
    (hzero0 : ceiling / 40^38 = 0)
    (known : ∀ i < size, atPos ceiling i = i+1) :
    x / 40^(38-size) = ceiling / 40^(38-size) ∧ ∀ i < size, atPos x i = i+1 := by
  have len : (Nat.digits 40 x).length = 38 := by simpa using hg.length_eq
  have nod := hg.nodup_iff.mpr (List.nodup_range' 1)
  have pos (i : ℕ) (hi : i < size) : 37-i < (Nat.digits 40 x).length := by omega
  have atget (i : ℕ) (hi : i < size) :
      atPos x i = (Nat.digits 40 x)[37-i]'(pos i hi) := by
    rw [atPos, ← Nat.getD_digits _ _ (by decide : 2 ≤ 40)]
    exact List.getD_eq_getElem _ _ (pos i hi)
  have step (j : ℕ) (hj : j ≤ size) :
      x / 40^(38-j) = ceiling / 40^(38-j) ∧ ∀ i < j, atPos x i = i+1 := by
    induction j with
    | zero =>
      have hzero : ceiling / 40^(38-0) = 0 := hzero0
      have hx : x / 40^(38-0) ≤ ceiling / 40^(38-0) := Nat.div_le_div_right le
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
          atPos y j + 40 * (y / 40^(38-j)) = y / 40^(37-j) := by
        unfold atPos
        rw [show 38-j = (37-j)+1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.mod_add_div _ _
      have b := base x
      have v := base ceiling
      rw [he] at b
      rw [ref] at v
      have hq : x / 40^(37-j) ≤ ceiling / 40^(37-j) := Nat.div_le_div_right le
      have exactDigit : atPos x j = j+1 := by omega
      constructor
      · rw [show 38-(j+1) = 37-j by omega]
        omega
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
        · exact h.symm ▸ exactDigit
        · exact hd i h
  exact step size le_rfl

theorem fixed_prefix (m : ℕ) (hg : Good 40 m) (hle : m ≤ witness) :
    m * (m+1) / 40^28 = product / 40^28 ∧
    ∀ j < 10, atPos (m*(m+1)) j = j+1 := by
  have le : m*(m+1) ≤ product := multiply ▸ Nat.mul_le_mul hle (Nat.succ_le_succ hle)
  have t : ∀ q : Fin 10, atPos product q.val = q.val+1 := by decide +kernel
  exact forced _ product 10 hg le (by decide) (by decide +kernel) (fun j h => t ⟨j,h⟩)

/-- The product whose digits read 1, 2, ..., 38. -/
def sortedValue : ℕ := 198705756018183625033888231426692965154503616042077580539118
def lower : ℕ := 445764238155309656098710123701

theorem sorted_lower_bound (m : ℕ) (hg : Good 40 m) :
    sortedValue ≤ m*(m+1) := by
  by_contra! h
  have t : ∀ q : Fin 38, atPos sortedValue q.val = q.val+1 := by decide +kernel
  have e := (forced _ sortedValue 38 hg h.le le_rfl (by decide +kernel)
    (fun j hj => t ⟨j,hj⟩)).1
  have w : m*(m+1) = sortedValue := by simpa using e
  exact h.ne w

theorem lower_bound (m : ℕ) (hg : Good 40 m) : lower ≤ m := by
  by_contra! h
  have a : m ≤ lower - 1 := by omega
  have b : m+1 ≤ lower := h
  have c : (lower-1)*lower < sortedValue := by decide +kernel
  exact (not_lt_of_ge (sorted_lower_bound m hg)) ((Nat.mul_le_mul a b).trans_lt c)

theorem search_window (m : ℕ) (hg : Good 40 m) (hle : m ≤ witness) :
    lower ≤ m ∧ m ≤ witness ∧
    m*(m+1) / 40^28 = 275759631821170 ∧
    (m % 39 = 0 ∨ m % 39 = 12 ∨ m % 39 = 26 ∨ m % 39 = 38) := by
  exact ⟨lower_bound m hg, hle,
    (fixed_prefix m hg hle).1.trans (by decide +kernel), restriction m hg⟩

#print axioms attained
#print axioms restriction
#print axioms fixed_prefix
#print axioms lower_bound
#print axioms search_window

end Pronic40
