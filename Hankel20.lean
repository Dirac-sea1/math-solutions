import Mathlib

/-!
# Attainment certificates for Hankel determinants of order 20

We use the OEIS definition in A034917 and A034918: H(i,j) = w(i+j).
All indices are zero based. Each certificate supplies a lower triangular
integer matrix L. The kernel checks that L*H is upper triangular and checks
both diagonal products. The negative case first permutes rows and columns
together. No external elimination code is part of the trusted calculation.

Scope: explicit determinants and entry constraints only. The universal
bounds and enumeration counts are checked by the accompanying searches.
-/

namespace Hankel20
open Matrix

abbrev Mat := Matrix (Fin 20) (Fin 20) ℤ

def hankel (w : List ℤ) : Mat := Matrix.of fun i j => w[i.val+j.val]?.getD 0
def rows (a : List (List ℤ)) : Mat := Matrix.of fun i j => ((a[i.val]?).getD [])[j.val]?.getD 0
def ternary (w : List ℤ) : Prop :=
  w.length = 39 ∧ ∀ a ∈ w, a = -1 ∨ a = 0 ∨ a = 1

instance (w : List ℤ) : Decidable (ternary w) := by unfold ternary; infer_instance

def lower (L : Mat) : Bool :=
  (List.finRange 20).all fun i => (List.finRange 20).all fun j => decide (i < j → L i j = 0)
def upper (U : Mat) : Bool :=
  (List.finRange 20).all fun i => (List.finRange 20).all fun j => decide (j < i → U i j = 0)

private theorem verify (L A : Mat) (l u d : ℤ)
    (hl : lower L = true) (hu : upper (L * A) = true)
    (dl : (∏ i, L i i) = l) (du : (∏ i, (L * A) i i) = u)
    (hn : l ≠ 0) (he : l * d = u) : A.det = d := by
  simp only [lower, upper, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at hl hu
  have hL : L.IsLowerTriangular := by intro i j h; exact hl i j h
  have hU : (L * A).IsUpperTriangular := by intro i j h; exact hu i j h
  have H := Matrix.det_of_isUpperTriangular hU
  rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, dl, du] at H
  exact mul_left_cancel₀ hn (H.trans he.symm)

/-- ++-+++++-0--+-+---++--+-----+0++-+-+++- -/
def conference : List ℤ := [1, 1, -1, 1, 1, 1, 1, 1, -1, 0, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 0, 1, 1, -1, 1, -1, 1, 1, 1, -1]
private def conferenceL : Mat := rows [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 2, 2, -5, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-7, 11, 11, -5, -8, 2, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-22, 3, 37, 28, -30, -18, 42, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [81, 9, -134, -112, 204, 44, -168, -94, 98, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 9, 1, -13, -3, 17, 3, -13, -1, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-17, -3, 45, 27, -67, -17, 67, 27, -45, -3, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10, 660, 90, -756, -68, 926, 158, -558, 126, 408, -17, 153, 0, 0, 0, 0, 0, 0, 0, 0],
  [62, -172, 30, 140, 10, -214, 20, 108, -56, -60, 76, -47, 49, 0, 0, 0, 0, 0, 0, 0],
  [46, -30, -26, 26, 48, -48, -40, 22, 10, -16, 35, 9, 21, 17, 0, 0, 0, 0, 0, 0],
  [-10, -6, 8, 10, -12, -6, 4, -4, -10, -2, -8, 0, 6, 1, 9, 0, 0, 0, 0, 0],
  [-2, -2, 0, 2, 0, -2, 0, 0, -2, -2, -2, -2, 0, 1, 1, 2, 0, 0, 0, 0],
  [-2, -2, 2, 2, -4, 0, 0, -2, -2, 0, -3, 1, 1, -1, 4, -2, 2, 0, 0, 0],
  [2, 0, -2, 0, 2, -2, 0, 0, 0, 0, 2, -1, 1, 0, -2, 2, -2, 2, 0, 0],
  [2, 0, -2, 0, 0, -2, -2, -2, -2, 0, 1, 1, 2, 0, 0, 0, 0, 2, 2, 0],
  [-1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 0, -1, -1, 1, -1, 1, -1, -1, -1, 1]]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem conference_certificate : ternary conference ∧ (hankel conference).det = 6131066257801 := by
  refine ⟨by decide, ?_⟩
  apply verify conferenceL _ (336819982254336) (2065065628152691047326075136)
  all_goals decide +kernel

#print axioms conference_certificate

/-- ++-+++--+-++++--+---0-+---++-+----++-++ -/
def corner : List ℤ := [1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 0, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1]
private def cornerL : Mat := rows [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 1, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2, 1, 2, -1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2, 1, -1, 1, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10, 1, -4, 3, 1, -1, -6, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-15, -6, -6, 2, 4, 1, -9, 7, 11, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-73, -38, -34, 6, 20, 7, -43, 29, 57, 31, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [285, 260, 490, -470, 172, 321, 217, -207, -227, 71, -422, 652, 0, 0, 0, 0, 0, 0, 0, 0],
  [-190, 85, 190, 55, -63, 251, 62, 138, 48, 56, -132, 82, 310, 0, 0, 0, 0, 0, 0, 0],
  [38, -17, 19, -11, 24, -16, 37, -20, -2, 4, -4, 14, -24, 38, 0, 0, 0, 0, 0, 0],
  [0, 4, -1, 2, -1, 3, -1, 4, -2, 0, 0, 0, 2, -2, 4, 0, 0, 0, 0, 0],
  [38, -5, 24, -7, 25, -9, 40, -10, 0, 0, -4, 14, -18, 36, 8, 8, 0, 0, 0, 0],
  [-19, 7, -3, 17, -8, 0, -20, 14, 18, 0, 2, -16, 0, -18, -4, 14, 18, 0, 0, 0],
  [-19, -17, -11, -7, 0, 0, -20, -18, 2, 16, 2, 0, 0, -18, -20, -18, 2, 16, 0, 0],
  [0, 1, -1, 2, -2, 0, 0, 2, 0, -2, 2, -2, 0, 0, 0, 2, 0, -2, 2, 0],
  [-19, 1, -20, 20, -18, -18, -20, 18, 20, -20, 20, -18, -18, -18, -20, 18, 20, -20, 18, 18]]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem corner_certificate : ternary corner ∧ (hankel corner).det = 6131066257801 := by
  refine ⟨by decide, ?_⟩
  apply verify cornerL _ (815432151859200) (4999468551790002088653619200)
  all_goals decide +kernel

#print axioms corner_certificate

/-- ++---+-+-++++-++-++---+++-+------+--+-- -/
def binary : List ℤ := [1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1]
private def binaryL : Mat := rows [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, 1, 0, -3, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 1, -1, 3, 3, -2, -1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, -1, -1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 1, 3, 1, -3, 0, 1, -1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2, 1, 2, -2, 0, 1, -1, -2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-98, 31, 101, -81, -13, 48, -41, -103, 30, 6, 96, 16, 0, 0, 0, 0, 0, 0, 0, 0],
  [3, 7, 13, 5, -6, -10, 3, -11, 8, -6, 18, 3, 19, 0, 0, 0, 0, 0, 0, 0],
  [-263, 151, 431, 99, 92, -12, -356, -193, -195, 216, 96, 481, 60, 465, 0, 0, 0, 0, 0, 0],
  [-57, -210, -148, 80, 139, 200, -64, 45, -210, 33, -216, -1, -135, 35, 173, 0, 0, 0, 0, 0],
  [-21, 30, -8, -60, 19, 20, 48, -55, 30, -63, 60, -29, 29, -5, -15, 68, 0, 0, 0, 0],
  [408, 2325, 2209, -1775, -2587, -1670, 1696, -180, 1635, -501, 1890, 892, 1293, 130, -2255, 486, 1380, 0, 0, 0],
  [-32663, 9085, 42341, 49345, -230, -48440, -40708, 5295, -1609, -758, 16716, 24265, 46330, 43237, 29030, -17740, -6160, 55096, 0, 0],
  [164893, 93745, 109574, -217805, -93770, 2515, 155063, -186990, 198599, -56147, 135354, 65050, 52870, 21418, -189775, 223265, 104660, -227606, 200565, 0],
  [1247317, 1406560, 1620328, -1283625, -1485685, -640890, 1098481, -1230620, 1276081, 45955, 1219115, 1182663, 1050160, 701223, -1444280, 1362795, 1549075, -1340676, 1191170, 573391]]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem binary_certificate : ternary binary ∧ (hankel binary).det = 6016228392960 := by
  refine ⟨by decide, ?_⟩
  apply verify binaryL _ (174488968201394308553634816000) (1049765484751523022580924771030385295360000)
  all_goals decide +kernel

#print axioms binary_certificate

/-- +++-+++---+-+++-++-++++-+++---+-+++-++- -/
def negative : List ℤ := [1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1]
private def negativeL : Mat := rows [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2, -1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2, -1, 1, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2, -1, 1, 4, 3, 2, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [3, 4, 1, 4, -2, 2, 3, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, -3, 0, -3, 1, -1, -2, -1, -3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, -3, -6, -9, -5, -1, -8, -7, -3, 1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-36, 13, 4, 28, 7, 8, 42, -10, 2, -30, -15, 33, 0, 0, 0, 0, 0, 0, 0, 0],
  [-38, 12, -13, 2, -15, -26, 34, -14, -22, -42, -21, 40, 31, 0, 0, 0, 0, 0, 0, 0],
  [-10, -2, 15, 16, 13, 2, 6, 14, 6, -14, -21, -2, 3, 14, 0, 0, 0, 0, 0, 0],
  [5, 4, -6, -2, -5, -4, 0, -4, 0, 4, 3, -2, 0, -4, 3, 0, 0, 0, 0, 0],
  [-1, 0, 6, 2, 1, 0, 0, 4, 0, -4, -7, -2, 0, 4, 1, 4, 0, 0, 0, 0],
  [2, 0, -9, 0, -1, 0, 0, -6, 2, 6, 9, 0, -1, -6, 0, -6, 2, 0, 0, 0],
  [2, -2, 9, 6, 5, 4, 0, 6, 2, -2, -9, -6, -7, 4, 0, 6, 2, 4, 0, 0],
  [1, 5, 3, 3, -2, -1, 3, 3, 1, -4, -6, -3, 1, -1, 3, 3, 1, -1, 3, 0],
  [1, -1, -1, -1, -2, -1, -1, -1, 1, 2, 2, -1, 1, -1, -1, -1, 1, -1, -1, 2]]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem negative_certificate : ternary negative ∧ (hankel negative).det = -5566277615616 := by
  refine ⟨by decide, ?_⟩
  rw [← Matrix.det_reindex_self (Equiv.swap (0 : Fin 20) 4) (hankel negative)]
  apply verify negativeL _ (989936640) (-5510262160110114570240)
  all_goals decide +kernel

#print axioms negative_certificate

/-- The condition in OEIS. -/
def bySum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j k l, i.val + j.val = k.val + l.val → A i j = A k l

theorem bySum_hankel (w : List ℤ) : bySum (hankel w) := by
  intro i j k l h
  simp only [hankel, Matrix.of_apply, h]

/-- The reflected-entry predicate in the registered statements. -/
def byReflection {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, A i j = A j.rev i.rev

private def topLeft : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if i.val + j.val = 0 then 1 else 0
private def topRight : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 2 then 1 else 0

theorem definitions_differ :
    (∃ A : Matrix (Fin 3) (Fin 3) ℤ, bySum A ∧ ¬ byReflection A) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℤ, byReflection A ∧ ¬ bySum A) := by
  constructor
  · refine ⟨topLeft, ?_, ?_⟩
    · intro i j k l h
      simp only [topLeft, Matrix.of_apply, h]
    · intro he
      have hf := he 0 0
      exact (by decide : topLeft 0 0 ≠ topLeft (0 : Fin 3).rev (0 : Fin 3).rev) hf
  · refine ⟨topRight, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · intro he
      exact (by decide : topRight 0 2 ≠ topRight 1 1) (he 0 2 1 1 rfl)

private def same (A B : Mat) : Bool :=
  (List.finRange 20).all fun i => (List.finRange 20).all fun j => decide (A i j = B i j)

private theorem matrix_eq (A B : Mat) (h : same A B = true) : A = B := by
  simp only [same, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq] at h
  exact Matrix.ext h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem conference_structure :
    0 ∈ conference ∧ hankel conference * (hankel conference)ᵀ = (19 : ℤ) • (1 : Mat) := by
  refine ⟨by decide, ?_⟩
  apply matrix_eq
  decide +kernel

def minGram : Mat := Matrix.of fun i j =>
  (if i = j then 16 else 0) + (if i.val % 4 = j.val % 4 then 4 else 0)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem minimum_structure :
    0 ∉ negative ∧ hankel negative * (hankel negative)ᵀ = minGram := by
  refine ⟨by decide, ?_⟩
  apply matrix_eq
  decide +kernel

theorem binary_signs : 0 ∉ binary := by decide

theorem corner_nonorthogonal :
    0 ∈ corner ∧ (hankel corner * (hankel corner)ᵀ) 0 1 ≠ 0 := by
  decide +kernel

#print axioms definitions_differ
#print axioms conference_structure
#print axioms minimum_structure
#print axioms corner_nonorthogonal

end Hankel20
