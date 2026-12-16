import Mathlib

/-!
# OEIS A382055 at base 42

Source: https://oeis.org/A382055
Check the witness, lower bound, forced prefix and residue condition.
The two independent C traversals supply the finite exclusion.
-/

namespace Pronic42

def Good (b m : ℕ) : Prop :=
  (Nat.digits b (m * (m + 1))).Perm (List.range' 1 (b - 2))

def witness : ℕ := 46113341807998386308985972720559
def product : ℕ := 2126440292701291883493395326485046473755541372004339501873993040

theorem multiply : witness * (witness + 1) = product := by decide +kernel

private theorem witness_of_digits (m : ℕ) (L : List ℕ)
    (prod : m * (m+1) = Nat.ofDigits 42 L)
    (small : ∀ x ∈ L, x < 42)
    (last : ∀ h : L ≠ [], L.getLast h ≠ 0)
    (permutation : L.Perm (List.range' 1 40)) : Good 42 m := by
  unfold Good
  rw [prod, Nat.digits_ofDigits 42 (by decide) L small last]
  exact permutation

theorem attained : Good 42 witness := by
  apply witness_of_digits witness [26,23,28,18,39,34,24,33,14,36,16,17,29,40,19,12,22,25,32,31,
    13,38,20,27,11,21,37,35,30,15,10,9,8,7,6,5,4,3,2,1]
  · decide +kernel
  · decide +kernel
  · exact fun _ => (by decide : (1 : ℕ) ≠ 0)
  · decide +kernel

theorem restriction (m : ℕ) (hm : Good 42 m) :
    m % 41 = 0 ∨ m % 41 = 40 := by
  have h := Nat.modEq_digits_sum 41 42 (by decide) (m * (m + 1))
  unfold Good at hm
  rw [hm.sum_eq] at h
  have he : m * (m + 1) ≡ 0 [MOD 41] :=
    h.trans (by decide : (List.range' 1 (42-2)).sum ≡ 0 [MOD 41])
  have red : (m % 41) * (m % 41 + 1) % 41 = 0 := by
    have hm' := Nat.mod_modEq m 41
    exact (hm'.mul (hm'.add (Nat.ModEq.refl 1))).trans he
  have tab : ∀ q : Fin 41, q.val * (q.val + 1) % 41 = 0 →
      q.val = 0 ∨ q.val = 40 := by decide +kernel
  exact tab ⟨m % 41, Nat.mod_lt _ (by decide)⟩ red

/-- Digits by position from the most significant end of a 40-place expansion. -/
def atPos (x j : ℕ) := x / 42^(39 - j) % 42

/-- Any smaller valid product must share an initial ascending run with a given bound. -/
private theorem forced (x ceiling size : ℕ)
    (hg : (Nat.digits 42 x).Perm (List.range' 1 40))
    (le : x ≤ ceiling) (n : size ≤ 40)
    (hzero0 : ceiling / 42^40 = 0)
    (known : ∀ i < size, atPos ceiling i = i+1) :
    x / 42^(40-size) = ceiling / 42^(40-size) ∧ ∀ i < size, atPos x i = i+1 := by
  have len : (Nat.digits 42 x).length = 40 := by simpa using hg.length_eq
  have nod := hg.nodup_iff.mpr (List.nodup_range' 1)
  have pos (i : ℕ) (hi : i < size) : 39-i < (Nat.digits 42 x).length := by omega
  have atget (i : ℕ) (hi : i < size) :
      atPos x i = (Nat.digits 42 x)[39-i]'(pos i hi) := by
    rw [atPos, ← Nat.getD_digits _ _ (by decide : 2 ≤ 42)]
    exact List.getD_eq_getElem _ _ (pos i hi)
  have step (j : ℕ) (hj : j ≤ size) :
      x / 42^(40-j) = ceiling / 42^(40-j) ∧ ∀ i < j, atPos x i = i+1 := by
    induction j with
    | zero =>
      have hzero : ceiling / 42^(40-0) = 0 := hzero0
      have hx : x / 42^(40-0) ≤ ceiling / 42^(40-0) := Nat.div_le_div_right le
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
          atPos y j + 42 * (y / 42^(40-j)) = y / 42^(39-j) := by
        unfold atPos
        rw [show 40-j = (39-j)+1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.mod_add_div _ _
      have b := base x
      have v := base ceiling
      rw [he] at b
      rw [ref] at v
      have hq : x / 42^(39-j) ≤ ceiling / 42^(39-j) := Nat.div_le_div_right le
      have exactDigit : atPos x j = j+1 := by omega
      constructor
      · rw [show 40-(j+1) = 39-j by omega]
        omega
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
        · exact h.symm ▸ exactDigit
        · exact hd i h
  exact step size le_rfl

theorem fixed_prefix (m : ℕ) (hg : Good 42 m) (hle : m ≤ witness) :
    m * (m+1) / 42^30 = product / 42^30 ∧
    ∀ j < 10, atPos (m*(m+1)) j = j+1 := by
  have le : m*(m+1) ≤ product := multiply ▸ Nat.mul_le_mul hle (Nat.succ_le_succ hle)
  have t : ∀ q : Fin 10, atPos product q.val = q.val+1 := by decide +kernel
  exact forced _ product 10 hg le (by decide) (by decide +kernel) (fun j h => t ⟨j,h⟩)

/-- The product whose digits read 1, 2, ..., 40. -/
def sortedValue : ℕ := 2126440292701291356573071190111533070083679932137032622813709710
def lower : ℕ := 46113341807998380595668487183446

theorem sorted_lower_bound (m : ℕ) (hg : Good 42 m) :
    sortedValue ≤ m*(m+1) := by
  by_contra! h
  have t : ∀ q : Fin 40, atPos sortedValue q.val = q.val+1 := by decide +kernel
  have e := (forced _ sortedValue 40 hg h.le le_rfl (by decide +kernel)
    (fun j hj => t ⟨j,hj⟩)).1
  have w : m*(m+1) = sortedValue := by simpa using e
  exact h.ne w

theorem lower_bound (m : ℕ) (hg : Good 42 m) : lower ≤ m := by
  by_contra! h
  have a : m ≤ lower - 1 := by omega
  have b : m+1 ≤ lower := h
  have c : (lower-1)*lower < sortedValue := by decide +kernel
  exact (not_lt_of_ge (sorted_lower_bound m hg)) ((Nat.mul_le_mul a b).trans_lt c)

/-- Forward and backward intervals can be checked by their endpoint gaps. -/
theorem forward_delta (a h : ℕ) :
    (a+h)*(a+h+1) = a*(a+1) + h*(2*a+1+h) := by ring

theorem reverse_delta (a h : ℤ) :
    (a-h)*(a-h+1) = a*(a+1) - h*(2*a+1-h) := by ring

theorem lift (a x j : ℕ) :
    (a+x*42^j)*(a+x*42^j+1) =
      a*(a+1)+42^j*((2*a+1)*x+42^j*x*x) := by ring

theorem inverse_wheel : (41*(42^5-(42^5-1)/41) : ℕ) % (42^5) = 1 := by decide +kernel

#print axioms attained
#print axioms restriction
#print axioms fixed_prefix
#print axioms lower_bound
#print axioms forward_delta
#print axioms reverse_delta
#print axioms lift
#print axioms inverse_wheel

end Pronic42
