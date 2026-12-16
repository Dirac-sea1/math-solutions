import Mathlib

/-!
# OEIS A382055 at base 45

Source: https://oeis.org/A382055
This file checks a witness and reduces all possible smaller solutions
to three offsets from an affine function of the high 21 digits. The two C
programs check the remaining finite exclusion.
-/

namespace Pronic45

def Good (b m : ℕ) : Prop :=
  (Nat.digits b (m * (m + 1))).Perm (List.range' 1 (b - 2))

def witness : ℕ := 53360836190722814158642535518619762
def product : ℕ := 2847378838973153651930796481458585799822575075799882917162333055556406

theorem multiply : witness * (witness + 1) = product := by decide +kernel

private theorem witness_of_digits (m : ℕ) (L : List ℕ)
    (prod : m * (m+1) = Nat.ofDigits 45 L)
    (small : ∀ x ∈ L, x < 45)
    (last : ∀ h : L ≠ [], L.getLast h ≠ 0)
    (permutation : L.Perm (List.range' 1 43)) : Good 45 m := by
  unfold Good
  rw [prod, Nat.digits_ofDigits 45 (by decide) L small last]
  exact permutation

theorem attained : Good 45 witness := by
  apply witness_of_digits witness [36,31,19,38,21,39,43,20,15,30,14,32,17,13,28,24,22,41,42,37,26,23,
    34,12,18,33,40,27,35,29,25,16,11,10,9,8,7,6,5,4,3,2,1]
  · decide +kernel
  · decide +kernel
  · exact fun _ => (by decide : (1 : ℕ) ≠ 0)
  · decide +kernel

theorem restriction (m : ℕ) (hm : Good 45 m) :
    m % 44 = 10 ∨ m % 44 = 21 ∨ m % 44 = 22 ∨ m % 44 = 33 := by
  have h := Nat.modEq_digits_sum 44 45 (by decide) (m * (m + 1))
  unfold Good at hm
  rw [hm.sum_eq] at h
  have he : m * (m + 1) ≡ 22 [MOD 44] :=
    h.trans (by decide : (List.range' 1 (45-2)).sum ≡ 22 [MOD 44])
  have red : (m % 44) * (m % 44 + 1) % 44 = 22 := by
    have hm' := Nat.mod_modEq m 44
    exact (hm'.mul (hm'.add (Nat.ModEq.refl 1))).trans he
  have tab : ∀ q : Fin 44, q.val * (q.val + 1) % 44 = 22 →
      q.val = 10 ∨ q.val = 21 ∨ q.val = 22 ∨ q.val = 33 := by decide +kernel
  exact tab ⟨m % 44, Nat.mod_lt _ (by decide)⟩ red

/-- Digits by position from the most significant end of a 43-place expansion. -/
def atPos (x j : ℕ) := x / 45^(42 - j) % 45

/-- Any smaller valid product must share an initial ascending run with a given bound. -/
private theorem forced (x ceiling size : ℕ)
    (hg : (Nat.digits 45 x).Perm (List.range' 1 43))
    (le : x ≤ ceiling) (n : size ≤ 43)
    (hzero0 : ceiling / 45^43 = 0)
    (known : ∀ i < size, atPos ceiling i = i+1) :
    x / 45^(43-size) = ceiling / 45^(43-size) ∧ ∀ i < size, atPos x i = i+1 := by
  have len : (Nat.digits 45 x).length = 43 := by simpa using hg.length_eq
  have nod := hg.nodup_iff.mpr (List.nodup_range' 1)
  have pos (i : ℕ) (hi : i < size) : 42-i < (Nat.digits 45 x).length := by omega
  have atget (i : ℕ) (hi : i < size) :
      atPos x i = (Nat.digits 45 x)[42-i]'(pos i hi) := by
    rw [atPos, ← Nat.getD_digits _ _ (by decide : 2 ≤ 45)]
    exact List.getD_eq_getElem _ _ (pos i hi)
  have step (j : ℕ) (hj : j ≤ size) :
      x / 45^(43-j) = ceiling / 45^(43-j) ∧ ∀ i < j, atPos x i = i+1 := by
    induction j with
    | zero =>
      have hzero : ceiling / 45^(43-0) = 0 := hzero0
      have hx : x / 45^(43-0) ≤ ceiling / 45^(43-0) := Nat.div_le_div_right le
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
          atPos y j + 45 * (y / 45^(43-j)) = y / 45^(42-j) := by
        unfold atPos
        rw [show 43-j = (42-j)+1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.mod_add_div _ _
      have b := base x
      have v := base ceiling
      rw [he] at b
      rw [ref] at v
      have hq : x / 45^(42-j) ≤ ceiling / 45^(42-j) := Nat.div_le_div_right le
      have exactDigit : atPos x j = j+1 := by omega
      constructor
      · rw [show 43-(j+1) = 42-j by omega]
        omega
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
        · exact h.symm ▸ exactDigit
        · exact hd i h
  exact step size le_rfl

theorem fixed_prefix (m : ℕ) (hg : Good 45 m) (hle : m ≤ witness) :
    m * (m+1) / 45^32 = product / 45^32 ∧
    ∀ j < 11, atPos (m*(m+1)) j = j+1 := by
  have le : m*(m+1) ≤ product := multiply ▸ Nat.mul_le_mul hle (Nat.succ_le_succ hle)
  have t : ∀ q : Fin 11, atPos product q.val = q.val+1 := by decide +kernel
  exact forced _ product 11 hg le (by decide) (by decide +kernel) (fun j h => t ⟨j,h⟩)

/-- The product whose digits read 1, 2, ..., 43. -/
def sortedValue : ℕ := 2847378838973153644337111827311899560887632937243505100111577136457458
def lower : ℕ := 53360836190722814087488434531471946

theorem sorted_lower_bound (m : ℕ) (hg : Good 45 m) :
    sortedValue ≤ m*(m+1) := by
  by_contra! h
  have t : ∀ q : Fin 43, atPos sortedValue q.val = q.val+1 := by decide +kernel
  have e := (forced _ sortedValue 43 hg h.le le_rfl (by decide +kernel)
    (fun j hj => t ⟨j,hj⟩)).1
  have w : m*(m+1) = sortedValue := by simpa using e
  exact h.ne w

theorem lower_bound (m : ℕ) (hg : Good 45 m) : lower ≤ m := by
  by_contra! h
  have a : m ≤ lower - 1 := by omega
  have b : m+1 ≤ lower := h
  have c : (lower-1)*lower < sortedValue := by decide +kernel
  exact (not_lt_of_ge (sorted_lower_bound m hg)) ((Nat.mul_le_mul a b).trans_lt c)


def offsetBase : ℕ := (45^22-1)/88

/-- The 22nd digit cannot be zero, and repeats of the initial 1 are forbidden. -/
theorem residual_bound (m : ℕ) (hg : Good 45 m) (hle : m ≤ witness) :
    45^22*(m*(m+1)/45^22) + 2*45^21 ≤ m*(m+1) := by
  have first : atPos (m*(m+1)) 0 = 1 := (fixed_prefix m hg hle).2 0 (by decide)
  unfold Good at hg
  let L := Nat.digits 45 (m*(m+1))
  have hl : L.length = 43 := by simpa [L] using hg.length_eq
  have hn : L.Nodup := hg.nodup_iff.mpr (List.nodup_range' 1)
  have h21 : 21 < L.length := by omega
  have h42 : 42 < L.length := by omega
  have pos : 1 ≤ L[21] := by
    obtain ⟨i,_,e⟩ := List.mem_range'.mp (hg.mem_iff.mp (List.getElem_mem h21))
    omega
  have ne : L[21] ≠ L[42] := by
    intro e
    have contra := hn.getElem_inj_iff.mp e
    omega
  have key (i : ℕ) (hi : i < L.length) : m*(m+1) / 45^i % 45 = L[i] := by
    rw [← Nat.getD_digits _ _ (by decide : 2 ≤ 45)]
    exact List.getD_eq_getElem _ _ hi
  change m*(m+1)/45^42 % 45 = 1 at first
  rw [key _ h42] at first
  have two : 2 ≤ m*(m+1)/45^21 % 45 := by rw [key _ h21]; omega
  have qr := Nat.mod_add_div (m*(m+1)/45^21) 45
  rw [Nat.div_div_eq_div_mul, ← pow_succ] at qr
  have le := Nat.mul_div_le (m*(m+1)) (45^21)
  omega

private theorem left_estimate (p : ℕ)
    (h0 : 1212746277061882129047886582031250 ≤ p)
    (h1 : p ≤ 1212746277061882141911457505859374) :
    (26680418095361407043744217265735973 + 22*p) *
      (26680418095361407043744217265735974 + 22*p) < 45^22*p + 2*45^21 := by
  zify at h0 h1 ⊢
  nlinarith only [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1), h0, h1]

private theorem right_estimate (p : ℕ) :
    45^22*(p+1) ≤ (26680418095361407043744217265735995 + 22*p) *
      (26680418095361407043744217265735996 + 22*p) := by
  zify
  nlinarith only [sq_nonneg (44 * (22 * (p : ℤ) - 26680418095361407043744217265735973 + 22) + 21)]

/-- Every potential improvement lies in these five 12-place blocks and
admits one of only three offsets. The high block p has 21 digits. -/
theorem three_offsets (m : ℕ) (hg : Good 45 m) (hle : m ≤ witness) :
    let p := m*(m+1)/45^22
    1602718780977233382 ≤ p / 45^9 ∧ p / 45^9 ≤ 1602718780977233386 ∧
    ∃ d : ℕ, ((d = 10 ∨ d = 11) ∧ p % 2 = 1 ∨ d = 21 ∧ p % 2 = 0) ∧
      m = offsetBase + 22*p + d := by
  let p := m*(m+1)/45^22
  have hp0 : sortedValue / 45^22 ≤ p := Nat.div_le_div_right (sorted_lower_bound m hg)
  have hp1 : p ≤ product / 45^22 :=
    Nat.div_le_div_right (multiply ▸ Nat.mul_le_mul hle (Nat.succ_le_succ hle))
  norm_num [sortedValue, product] at hp0 hp1
  have h2 : m*(m+1) < 45^22*(p+1) := by
    have h := Nat.mod_add_div (m*(m+1)) (45^22)
    have hrem := Nat.mod_lt (m*(m+1)) (by decide : 0 < 45^22)
    rw [Nat.mul_succ (45^22) p]
    unfold p
    omega
  have lo : 26680418095361407043744217265735973 + 22*p < m := by
    by_contra! bad
    have hb : m+1 ≤ 26680418095361407043744217265735974 + 22*p := by omega
    exact (not_lt.mpr (residual_bound m hg hle)) ((Nat.mul_le_mul bad hb).trans_lt
      (left_estimate p (by omega) (by omega)))
  have hi : m < 26680418095361407043744217265735995 + 22*p := by
    by_contra! bad
    have hb : 26680418095361407043744217265735996 + 22*p ≤ m+1 := by omega
    exact (not_lt.mpr ((right_estimate p).trans (Nat.mul_le_mul bad hb))) h2
  change _ ≤ p / 45^9 ∧ p / 45^9 ≤ _ ∧ _
  refine ⟨by omega, by omega, m - (offsetBase+22*p), ?_⟩
  have he : offsetBase = 26680418095361407043744217265735973 := by decide +kernel
  have hr := restriction m hg
  change ((_ ∨ _) ∧ p % 2 = 1 ∨ _ ∧ p % 2 = 0) ∧ m = offsetBase + 22*p + _
  omega

/-- Exact residual after stripping the leading block. -/
theorem residual_identity (p d : ℤ) :
    let m := (offsetBase : ℤ) + 22*p + d
    let t := 22*p - (offsetBase : ℤ) + d
    22 * (m*(m+1) - p*45^22) =
      43*(offsetBase : ℤ) + t*(22*t+21) + d*45^22 := by
  norm_num [offsetBase]
  ring

theorem carry_identity (a j x : ℕ) :
    (a + 22*x*45^j) * (a + 22*x*45^j + 1) =
    a*(a+1) + (22*(2*a+1)*x + 484*x*x*45^j)*45^j := by ring

/-- The difference used by the independent interval calculation. -/
theorem difference (p d : ℤ) :
    let m := (offsetBase : ℤ) + 22*p + d
    (m+22)*(m+23) - (p+1)*45^22 - (m*(m+1) - p*45^22) =
      44*m + 506 - 45^22 := by ring


/-- The actual root runs through a noninvertible derivative. There are
five possible second digits at the first lift from the residue 17. -/
theorem five_lifts :
    witness % 45^2 = 17+45*11 ∧ product % 45^2 = 36+45*31 ∧
    ∀ v : Fin 45,
      ((17+45*v.val)*(18+45*v.val)/45 % 45 = 31 ↔
        v.val = 2 ∨ v.val = 11 ∨ v.val = 20 ∨ v.val = 29 ∨ v.val = 38) := by
  decide +kernel

#print axioms five_lifts
#print axioms attained
#print axioms lower_bound
#print axioms residual_bound
#print axioms three_offsets
#print axioms residual_identity
#print axioms carry_identity
#print axioms difference

end Pronic45
