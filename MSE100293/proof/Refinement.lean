-- SPDX-License-Identifier: Apache-2.0
import Periods

/-!
Refining a tiling and isolating the residual for the corrected polyomino question.
No assertion of existence of a periodic tiling for an arbitrary plane tile.
-/

namespace PolyominoPeriods

open OMA.S_mse_100293_c2

variable {P Q A B : Tile} {R : Set Pt} {n : ℤ}

def Motion (k : ℕ) (v x : Pt) : Pt := rot90^[k] x + v

theorem rot_add (k : ℕ) (x y : Pt) :
    rot90^[k] (x + y) = rot90^[k] x + rot90^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    ext <;> simp [rot90, add_comm]

theorem motion_inj (k : ℕ) (v : Pt) : Function.Injective (Motion k v) := by
  intro x y h
  have hr : Function.Injective rot90 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ e
    simp only [rot90, Prod.mk.injEq, neg_inj] at e
    exact Prod.ext e.2 e.1
  exact (hr.iterate k) (add_right_cancel (show rot90^[k] x + v = rot90^[k] y + v from h))

theorem copy_compose (hA : IsCopy P A) (hB : IsCopy A B) : IsCopy P B := by
  obtain ⟨k, v, rfl⟩ := hA
  obtain ⟨l, w, rfl⟩ := hB
  exact ⟨l + k, rot90^[l] v + w, by
    simp only [Finset.image_image, Function.comp_def, rot_add, Function.iterate_add_apply, add_assoc]⟩

theorem tiles_copy (ht : TilesBy P ↑Q) (hc : IsCopy Q A) : TilesBy P ↑A := by
  obtain ⟨k, v, rfl⟩ := hc
  obtain ⟨T, hT, hu⟩ := ht
  let t := Motion k v
  refine ⟨{B | ∃ D ∈ T, B = D.image t}, ?_, ?_⟩
  · rintro _ ⟨D, hd, rfl⟩
    refine ⟨copy_compose (hT _ hd).1 ⟨k, v, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem t ((hT _ hd).2 hy)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨D, ⟨hd, i⟩, uniq⟩ := hu _ hy
  refine ⟨D.image t, ⟨⟨D, hd, rfl⟩, Finset.mem_image_of_mem t i⟩, ?_⟩
  rintro _ ⟨⟨C, hc, rfl⟩, h⟩
  obtain ⟨z, hz, e⟩ := Finset.mem_image.mp h
  have ez : z = y := motion_inj k v e
  rw [uniq C ⟨hc, ez ▸ hz⟩]

theorem refine_tiling (ht : TilesBy P ↑Q) (hu : TilesBy Q R) : TilesBy P R := by
  obtain ⟨T, hT, unique⟩ := hu
  choose S hS us using fun (A : Tile) (h : A ∈ T) => tiles_copy ht (hT _ h).1
  refine ⟨{B | ∃ (A : Tile) (h : A ∈ T), B ∈ S A h}, ?_, ?_⟩
  · rintro B ⟨A, h, i⟩
    exact ⟨(hS A h B i).1, (hS A h B i).2.trans (hT A h).2⟩
  intro x hx
  obtain ⟨A, ⟨ha, i⟩, uniq⟩ := unique x hx
  obtain ⟨B, ⟨hb, j⟩, uniq'⟩ := us A ha x i
  refine ⟨B, ⟨⟨A, ha, hb⟩, j⟩, ?_⟩
  rintro C ⟨⟨D, hd, hc⟩, h⟩
  have e := uniq D ⟨hd, (hS D hd C hc).2 h⟩
  subst D
  exact uniq' C ⟨hc, h⟩

theorem tiles_self (Q : Tile) : TilesBy Q ↑Q := by
  refine ⟨{Q}, ?_, ?_⟩
  · intro A h
    obtain rfl : A = Q := h
    exact ⟨⟨0, 0, by simp⟩, Set.Subset.rfl⟩
  · intro x hx
    exact ⟨Q, ⟨rfl, hx⟩, fun _ h => h.1⟩

theorem repeat_patch (hn : 0 < n) (hq : Complete n Q) (ht : TilesBy P ↑Q) :
    HasPeriod P := by
  obtain ⟨T, hT, hu⟩ := ht
  let S := {B : Tile | ∃ A ∈ T, ∃ w : Pt, Shift A (n • w) = B}
  let v : Pt := (1, 0)
  have hv : n • v ≠ 0 := by
    intro e
    have i := congrArg Prod.fst e
    simp [v] at i
    omega
  refine ⟨S, n • v, hv, ?_, ?_, ?_⟩
  · rintro _ ⟨A, ha, w, rfl⟩
    exact shift_copy (hT _ ha).1 _
  · intro x
    obtain ⟨a, i, e⟩ := hq.2 x
    obtain ⟨w, rfl⟩ := lift_residue e
    obtain ⟨A, ⟨ha, h⟩, uniq⟩ := hu a i
    refine ⟨Shift A (n • w), ⟨⟨A, ha, w, rfl⟩, (shift_mem _).mpr ⟨a, h, rfl⟩⟩, ?_⟩
    rintro _ ⟨⟨B, hb, u, rfl⟩, h'⟩
    obtain ⟨b, j, he⟩ := (shift_mem _).mp h'
    have hr := congrArg (Residue n) he
    rw [residue_shift, residue_shift] at hr
    have eq : b = a := hq.1 ((hT _ hb).2 j) i hr
    subst b
    rw [uniq B ⟨hb, j⟩, add_left_cancel he]
  · intro A
    constructor
    · rintro ⟨B, h, w, rfl⟩
      exact ⟨B, h, w + v, by rw [shift_add, smul_add]⟩
    · rintro ⟨B, h, w, e⟩
      refine ⟨B, h, w - v, ?_⟩
      rw [smul_sub, sub_eq_add_neg, ← shift_add, e, shift_add, add_neg_cancel, shift_zero]

theorem period_descends (hQ : IsPolyomino Q) (ht : TilesBy P ↑Q) (hp : HasPeriod Q) :
    HasPeriod P := by
  obtain ⟨f, n, hf, hn, hs⟩ := pump hp
  obtain ⟨A, _, he, hc⟩ := fundamental hQ hf hn hs
  exact repeat_patch hn hc (refine_tiling ht he)

theorem period_iff_larger_periodic (hP : IsPolyomino P) :
    HasPeriod P ↔ ∃ Q : Tile, IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧ HasPeriod Q := by
  constructor
  · intro h
    obtain ⟨n, hn, hm⟩ := all_multiples hP h
    let k := (P.card : ℤ) + 1
    have hk : 0 < k := by dsimp [k]; omega
    obtain ⟨Q, hQ, ht, hc, area, _⟩ := hm k hk
    have hkn : k ≤ k * n := by nlinarith
    have hl : (k * n).toNat ≤ Q.card := by
      rw [area]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have lower : k ≤ (Q.card : ℤ) := by omega
    dsimp [k] at lower
    exact ⟨Q, hQ, by omega, ht, repeat_patch (mul_pos hk hn) hc (tiles_self Q)⟩
  · rintro ⟨Q, hQ, _, ht, hp⟩
    exact period_descends hQ ht hp

/-- The source proposition, without importing its placeholder. -/
def Corrected : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPolyomino P → TilesBy P Set.univ →
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ

def Aperiodic (P : Tile) : Prop := IsPolyomino P ∧ TilesBy P Set.univ ∧ ¬ HasPeriod P

/-- The residual asks for a larger *aperiodic* tile. -/
theorem corrected_iff :
    Corrected ↔ ∀ P : Tile, Aperiodic P →
      ∃ Q : Tile, Aperiodic Q ∧ P.card < Q.card ∧ TilesBy P ↑Q := by
  constructor
  · intro h P hP
    obtain ⟨Q, hQ, hlt, ht, hp⟩ := h P hP.1 hP.2.1
    exact ⟨Q, ⟨hQ, hp, fun hper => hP.2.2 (period_descends hQ ht hper)⟩, hlt, ht⟩
  · intro h P hP hplane
    by_cases hp : HasPeriod P
    · exact one_period_case P hP hp
    obtain ⟨Q, hQ, hlt, ht⟩ := h P ⟨hP, hplane, hp⟩
    exact ⟨Q, hQ.1, hlt, ht, hQ.2.1⟩

end PolyominoPeriods
