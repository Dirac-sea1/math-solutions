-- The definitions in this file come from statements/mse-100293-c2.lean.
-- https://github.com/lefttosolve2/open-math-agents/blob/a3dd926d60804c1b3d2a1ff02c5c17ff121277ac/statements/mse-100293-c2.lean
-- SPDX-License-Identifier: Apache-2.0
import Mathlib

namespace OMA.S_mse_100293_c2

/-- Two cells share a side. -/
def Adj (a b : ℤ × ℤ) : Prop :=
  |a.1 - b.1| + |a.2 - b.2| = 1

/-- A polyomino: a nonempty finite set of cells, connected side to side. -/
def IsPolyomino (P : Finset (ℤ × ℤ)) : Prop :=
  P.Nonempty ∧ ∀ a ∈ P, ∀ b ∈ P,
    Relation.ReflTransGen (fun c d => c ∈ P ∧ d ∈ P ∧ Adj c d) a b

/-- Rotation of the lattice by a quarter turn about the origin. -/
def rot90 (c : ℤ × ℤ) : ℤ × ℤ := (-c.2, c.1)

/-- `A` is a copy of `P`: a rotation of `P` by `k` quarter turns, then a translation by `v`. -/
def IsCopy (P A : Finset (ℤ × ℤ)) : Prop :=
  ∃ (k : ℕ) (v : ℤ × ℤ), A = P.image (fun c => rot90^[k] c + v)

/-- The region `R` is tiled exactly by copies of `P`. -/
def TilesBy (P : Finset (ℤ × ℤ)) (R : Set (ℤ × ℤ)) : Prop :=
  ∃ T : Set (Finset (ℤ × ℤ)), (∀ A ∈ T, IsCopy P A ∧ (↑A : Set (ℤ × ℤ)) ⊆ R) ∧
    ∀ c ∈ R, ∃! A, A ∈ T ∧ c ∈ A

end OMA.S_mse_100293_c2

/-!
A connected fundamental patch of whole tiles from one nonzero period.
This is a subcase of the corrected question, with an additional hypothesis.
-/

namespace PolyominoPeriods

open OMA.S_mse_100293_c2

abbrev Pt := ℤ × ℤ
abbrev Tile := Finset Pt

def Shift (A : Tile) (x : Pt) : Tile := A.image fun y => y + x

/-- The exact conclusion for a fixed tile, with an optional extra size threshold. -/
def Larger (P : Tile) (N : ℕ) : Prop :=
  ∃ Q : Tile, IsPolyomino Q ∧ P.card < Q.card ∧ N < Q.card ∧ TilesBy P ↑Q ∧
    TilesBy Q Set.univ

/-- A period is a symmetry of the set of whole copies. -/
def HasPeriod (P : Tile) : Prop :=
  ∃ (T : Set Tile) (v : Pt), v ≠ 0 ∧ (∀ A ∈ T, IsCopy P A) ∧
    (∀ x : Pt, ∃! A, A ∈ T ∧ x ∈ A) ∧
    ∀ A : Tile, A ∈ T ↔ Shift A v ∈ T

/-- At x, store the entire tile relative to x. -/
def Field (P : Tile) (f : Pt → Tile) : Prop :=
  ∀ x, IsCopy P (f x) ∧ 0 ∈ f x ∧ ∀ d ∈ f x, f (x + d) = Shift (f x) (-d)

variable {P A B : Tile} {f : Pt → Tile} {x y z : Pt}

theorem shift_mem (a : Pt) : y ∈ Shift A a ↔ ∃ b ∈ A, b + a = y :=
  Finset.mem_image

theorem shift_add (A : Tile) (a b : Pt) : Shift (Shift A a) b = Shift A (a + b) := by
  simp only [Shift, Finset.image_image, Function.comp_def, add_assoc]

theorem shift_zero (A : Tile) : Shift A 0 = A := by simp [Shift]

theorem shift_copy (h : IsCopy P A) (x : Pt) : IsCopy P (Shift A x) := by
  obtain ⟨k, v, rfl⟩ := h
  exact ⟨k, v + x, by simp [Shift, Finset.image_image, Function.comp_def, add_assoc]⟩

theorem zero_copy (A : Tile) (v : Pt) : IsCopy A (Shift A v) :=
  ⟨0, v, rfl⟩

def taxicab (x y : Pt) : ℤ := |x.1 - y.1| + |x.2 - y.2|

theorem taxicab_add (x y v : Pt) : taxicab (x + v) (y + v) = taxicab x y := by
  simp [taxicab]

theorem taxicab_rot (x y : Pt) (n : ℕ) :
    taxicab (rot90^[n] x) (rot90^[n] y) = taxicab x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp only [taxicab, rot90]
    rw [show -(rot90^[n] x).2 - -(rot90^[n] y).2 =
        -((rot90^[n] x).2 - (rot90^[n] y).2) by abel, abs_neg, add_comm]

theorem adj_add (h : Adj x y) (v : Pt) : Adj (x + v) (y + v) :=
  (taxicab_add x y v).trans h

theorem adj_symm (h : Adj x y) : Adj y x := by
  unfold Adj at *
  rwa [abs_sub_comm y.1, abs_sub_comm y.2]

def Chain (A : Tile) (x y : Pt) : Prop :=
  Relation.ReflTransGen (fun c d => c ∈ A ∧ d ∈ A ∧ Adj c d) x y

theorem chain_include (h : A ⊆ B) (p : Chain A x y) : Chain B x y := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact Relation.ReflTransGen.tail ih ⟨h e.1, h e.2.1, e.2.2⟩

theorem copy_poly (hP : IsPolyomino P) (h : IsCopy P A) : IsPolyomino A := by
  obtain ⟨k, v, rfl⟩ := h
  let t := fun z => rot90^[k] z + v
  refine ⟨hP.1.image t, ?_⟩
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have p := hP.2 x hx y hy
  clear hy ha hb
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    refine ih.tail ⟨Finset.mem_image_of_mem t e.1, Finset.mem_image_of_mem t e.2.1, ?_⟩
    exact adj_add ((taxicab_rot _ _ k).trans e.2.2) v

theorem poly_join (ha : IsPolyomino A) (hb : IsPolyomino B)
    (hx : x ∈ A) (hy : y ∈ B) (he : Adj x y) : IsPolyomino (A ∪ B) := by
  have la : ∀ a ∈ A, ∀ b ∈ A, Chain (A ∪ B) a b :=
    fun a i b j => chain_include Finset.subset_union_left (ha.2 a i b j)
  have lb : ∀ a ∈ B, ∀ b ∈ B, Chain (A ∪ B) a b :=
    fun a i b j => chain_include Finset.subset_union_right (hb.2 a i b j)
  have ix := Finset.mem_union_left B hx
  have iy := Finset.mem_union_right A hy
  have xy : Chain (A ∪ B) x y := .single ⟨ix, iy, he⟩
  have yx : Chain (A ∪ B) y x := .single ⟨iy, ix, adj_symm he⟩
  refine ⟨⟨x, ix⟩, ?_⟩
  intro a i b j
  rcases Finset.mem_union.mp i with i | i <;> rcases Finset.mem_union.mp j with j | j
  · exact la _ i _ j
  · exact Relation.ReflTransGen.trans (la _ i _ hx) (Relation.ReflTransGen.trans xy (lb _ hy _ j))
  · exact Relation.ReflTransGen.trans (lb _ i _ hy) (Relation.ReflTransGen.trans yx (la _ hx _ j))
  · exact lb _ i _ j

theorem grid_induction (S : Pt → Prop) (h0 : S 0)
    (step : ∀ a b, S a → Adj a b → S b) (a : Pt) : S a := by
  obtain ⟨i, j⟩ := a
  have hi : S (i, 0) := by
    induction i using Int.induction_on with
    | zero => exact h0
    | succ k ih => exact step _ _ ih (by simp [Adj])
    | pred k ih => exact step _ _ ih (by simp [Adj])
  induction j using Int.induction_on with
  | zero => exact hi
  | succ k ih => exact step _ _ ih (by simp [Adj])
  | pred k ih => exact step _ _ ih (by simp [Adj])

def AtCell (f : Pt → Tile) (x : Pt) : Tile := Shift (f x) x

theorem at_mem (hf : Field P f) (x : Pt) : x ∈ AtCell f x :=
  (shift_mem x).mpr ⟨0, (hf x).2.1, zero_add x⟩

theorem at_copy (hf : Field P f) (x : Pt) : IsCopy P (AtCell f x) :=
  shift_copy (hf x).1 x

theorem at_eq (hf : Field P f) (h : y ∈ AtCell f x) : AtCell f y = AtCell f x := by
  obtain ⟨d, hd, rfl⟩ := (shift_mem x).mp h
  unfold AtCell
  rw [add_comm d x, (hf x).2.2 _ hd, shift_add, show -d + (x + d) = x by abel]

theorem at_period (hp : Function.Periodic f z) (x : Pt) :
    AtCell f (x + z) = Shift (AtCell f x) z := by
  rw [AtCell, AtCell, hp x, shift_add]

theorem extract_field (h : HasPeriod P) :
    ∃ (f : Pt → Tile) (v : Pt), v ≠ 0 ∧ Field P f ∧ Function.Periodic f v := by
  classical
  obtain ⟨T, v, hv, hc, hall, hp⟩ := h
  choose t h1 h2 using fun x => (hall x).exists
  have unique (x : Pt) (A : Tile) (hA : A ∈ T) (hx : x ∈ A) : t x = A :=
    (hall x).unique ⟨h1 x, h2 x⟩ ⟨hA, hx⟩
  refine ⟨fun x => Shift (t x) (-x), v, hv, ?_, ?_⟩
  · intro x
    refine ⟨shift_copy (hc _ (h1 x)) _, (shift_mem _).mpr ⟨x, h2 x, add_neg_cancel x⟩, ?_⟩
    intro d hd
    obtain ⟨b, hb, rfl⟩ := (shift_mem (-x)).mp hd
    dsimp only
    rw [shift_add, show x + (b + -x) = b by abel,
      unique b (t x) (h1 x) hb, show -x + -(b + -x) = -b by abel]
  · intro x
    have ht : t (x + v) = Shift (t x) v :=
      unique _ _ ((hp _).mp (h1 x)) ((shift_mem _).mpr ⟨x, h2 x, rfl⟩)
    dsimp only
    rw [ht, shift_add, show v + -(x + v) = -x by abel]

theorem field_radius (hf : Field P f) :
    ∃ R : ℤ, 0 ≤ R ∧ ∀ x d, d ∈ f x → |d.1| + |d.2| ≤ R := by
  obtain ⟨R, hR⟩ :=
    ((P ×ˢ P).image fun p => taxicab p.1 p.2).finite_toSet.bddAbove
  refine ⟨max R 0, le_max_right .., ?_⟩
  intro x d hd
  obtain ⟨⟨k, v, hk⟩, hz, _⟩ := hf x
  rw [hk] at hd hz
  obtain ⟨a, ha, ea⟩ := Finset.mem_image.mp hd
  obtain ⟨b, hb, eb⟩ := Finset.mem_image.mp hz
  have hh : taxicab a b ≤ R :=
    hR (Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩)
  rw [← taxicab_rot a b k, ← taxicab_add _ _ v, ea, eb] at hh
  exact (show |d.1| + |d.2| ≤ R by simpa [taxicab] using hh).trans (le_max_left ..)

theorem field_finite (hf : Field P f) : (Set.range f).Finite := by
  obtain ⟨R, _, hR⟩ := field_radius hf
  let box : Tile := Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R
  refine box.powerset.finite_toSet.subset ?_
  rintro _ ⟨x, rfl⟩
  apply Finset.mem_powerset.mpr
  intro d hd
  have h := hR x d hd
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  have h1 := abs_nonneg d.1
  have h2 := abs_nonneg d.2
  exact ⟨abs_le.mp (by omega), abs_le.mp (by omega)⟩

theorem field_band (hf : Field P f) (h : Pt →+ ℤ) :
    ∃ R : ℤ, 0 ≤ R ∧ ∀ x d, d ∈ f x → |h d| ≤ R := by
  have hu : (⋃ A ∈ Set.range f, (A : Set Pt)).Finite :=
    (field_finite hf).biUnion fun A _ => A.finite_toSet
  obtain ⟨R, hR⟩ := (hu.image fun d => |h d|).bddAbove
  refine ⟨max R 0, le_max_right .., ?_⟩
  intro x d hd
  exact (hR ⟨d, Set.mem_iUnion₂.mpr ⟨f x, ⟨x, rfl⟩, hd⟩, rfl⟩).trans (le_max_left ..)

/-! ## Repeating a strip without cutting tiles -/

def Wrap (h : Pt →+ ℤ) (u x : Pt) : Pt := x - (h x / h u) • u

theorem wrap_band (h : Pt →+ ℤ) (u x : Pt) (hu : 0 < h u) :
    0 ≤ h (Wrap h u x) ∧ h (Wrap h u x) < h u := by
  have e : h (Wrap h u x) = h x % h u := by
    simp only [Wrap, map_sub, map_zsmul, zsmul_eq_mul (h u), Int.cast_id]
    rw [mul_comm]
    have := Int.emod_add_mul_ediv (h x) (h u)
    omega
  rw [e]
  exact ⟨Int.emod_nonneg _ hu.ne', Int.emod_lt_of_pos _ hu⟩

theorem wrap_shift (h : Pt →+ ℤ) (u x : Pt) (hu : 0 < h u) (k : ℤ) :
    Wrap h u (x + k • u) = Wrap h u x := by
  simp only [Wrap, map_add, map_zsmul, zsmul_eq_mul (h u), Int.cast_id,
    Int.add_mul_ediv_right _ _ hu.ne', add_smul]
  abel

theorem wrap_id (h : Pt →+ ℤ) (u x : Pt) (lo : 0 ≤ h x) (hi : h x < h u) :
    Wrap h u x = x := by
  simp [Wrap, Int.ediv_eq_zero_of_lt lo hi]

theorem wrap_collar {h : Pt →+ ℤ} {u : Pt} {R : ℤ} (hu : 0 < h u)
    (gap : R ≤ h u) (matchF : ∀ x, |h x| ≤ R → f (x + u) = f x)
    (lo : -R ≤ h x) (hi : h x < h u + R) : f (Wrap h u x) = f x := by
  have sh (y : Pt) : Wrap h u (y + u) = Wrap h u y := by
    simpa using wrap_shift h u y hu 1
  by_cases a : h x < 0
  · rw [← sh x, wrap_id h u (x + u) (by rw [map_add]; omega) (by rw [map_add]; omega)]
    exact matchF x (abs_le.mpr (by omega))
  by_cases b : h x < h u
  · rw [wrap_id h u x (by omega) b]
  have t := sh (x - u)
  rw [sub_add_cancel] at t
  rw [t, wrap_id h u (x - u) (by rw [map_sub]; omega) (by rw [map_sub]; omega)]
  have m := matchF (x - u) (by rw [map_sub, abs_le]; omega)
  rwa [sub_add_cancel, eq_comm] at m

/-- Agreement in a collar of tile width across one seam suffices. The old
    field can be completely nonperiodic away from the two collars. -/
theorem repeat_strip {h : Pt →+ ℤ} {u : Pt} {R : ℤ} (hf : Field P f)
    (hu : 0 < h u) (gap : R ≤ h u) (band : ∀ x d, d ∈ f x → |h d| ≤ R)
    (matchF : ∀ x, |h x| ≤ R → f (x + u) = f x) :
    Field P (fun x => f (Wrap h u x)) ∧ Function.Periodic (fun x => f (Wrap h u x)) u := by
  constructor
  · intro x
    obtain ⟨hc, hz, he⟩ := hf (Wrap h u x)
    refine ⟨hc, hz, ?_⟩
    intro d hd
    have eq : Wrap h u (x + d) = Wrap h u (Wrap h u x + d) := by
      have e : Wrap h u x + d = (x + d) + (-(h x / h u)) • u := by
        rw [Wrap, neg_smul]
        abel
      rw [e, wrap_shift h u _ hu]
    have a := wrap_band h u x hu
    have b := abs_le.mp (band _ d hd)
    dsimp only
    rw [eq, wrap_collar hu gap matchF (by rw [map_add]; omega) (by rw [map_add]; omega)]
    exact he d hd
  · intro x
    simpa using congrArg f (wrap_shift h u x hu 1)

theorem wrap_preserves {h : Pt →+ ℤ} {u v : Pt} (hp : Function.Periodic f v)
    (hv : h v = 0) : Function.Periodic (fun x => f (Wrap h u x)) v := by
  intro x
  have e : Wrap h u (x + v) = Wrap h u x + v := by
    simp only [Wrap, map_add, hv, add_zero]
    abel
  exact (congrArg f e).trans (hp _)

/-! ## One period gives a square period lattice -/

def Along (v : Pt) : Pt →+ ℤ where
  toFun x := v.1 * x.1 + v.2 * x.2
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring

def Height (v : Pt) : Pt →+ ℤ where
  toFun x := v.1 * x.2 - v.2 * x.1
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring

theorem height_self (v : Pt) : Height v v = 0 := by simp [Height, mul_comm]

theorem along_pos {v : Pt} (hv : v ≠ 0) : 0 < Along v v := by
  change 0 < v.1 * v.1 + v.2 * v.2
  by_cases h : v.1 = 0
  · have h' : v.2 ≠ 0 := fun e => hv (Prod.ext h e)
    nlinarith [sq_pos_of_ne_zero h']
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.2]

theorem reconstruct (v x : Pt) :
    Along v v • x = Along v x • v + Height v x • rot90 v := by
  ext <;> simp [Along, Height, rot90, zsmul_eq_mul] <;> ring

theorem chart_inj {v : Pt} (hv : v ≠ 0) (a : Along v x = Along v y)
    (b : Height v x = Height v y) : x = y := by
  have e : Along v v • x = Along v v • y := by rw [reconstruct v x, reconstruct v y, a, b]
  have i := congrArg Prod.fst e
  have j := congrArg Prod.snd e
  simp only [zsmul_eq_mul] at i j
  exact Prod.ext (mul_left_cancel₀ (along_pos hv).ne' i) (mul_left_cancel₀ (along_pos hv).ne' j)

def Window (v : Pt) (R : ℤ) := {x // |Height v x| ≤ R ∧ 0 ≤ Along v x ∧ Along v x < Along v v}

theorem window_finite {v : Pt} (hv : v ≠ 0) (R : ℤ) : Finite (Window v R) := by
  let c : Window v R → Set.Icc (-R) R × Set.Ico 0 (Along v v) :=
    fun x => (⟨Height v x.1, abs_le.mp x.2.1⟩, ⟨Along v x.1, x.2.2⟩)
  refine Finite.of_injective c ?_
  intro x y e
  exact Subtype.ext (chart_inj hv (congrArg (fun z => z.2.val) e) (congrArg (fun z => z.1.val) e))

theorem two_repetitions {v : Pt} (hv : v ≠ 0) (hf : Field P f)
    (hp : Function.Periodic f v) (R : ℤ) (hR : 0 ≤ R) :
    ∃ a k : ℤ, 0 < k ∧ R < Height v (k • rot90 v) ∧
      ∀ x, |Height v x| ≤ R → f (x + k • rot90 v + a • rot90 v) = f (x + a • rot90 v) := by
  classical
  let _ := window_finite hv R
  let _ : Finite (Set.range f) := field_finite hf
  let scale := R + 1
  let code : ℤ → Window v R → Set.range f :=
    fun i x => ⟨f (x.1 + (i * scale) • rot90 v), ⟨_, rfl⟩⟩
  obtain ⟨i, j, hij, e⟩ : ∃ i j : ℤ, i < j ∧ code i = code j := by
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite code
    rcases hij.lt_or_gt with lt | gt
    · exact ⟨i, j, lt, e⟩
    · exact ⟨j, i, gt, e.symm⟩
  let k := j * scale - i * scale
  have hk : R < k := by
    dsimp [k, scale]
    nlinarith [mul_nonneg (show 0 ≤ j - i - 1 by omega) hR]
  refine ⟨i * scale, k, by omega, ?_, ?_⟩
  · have e1 : Height v (rot90 v) = Along v v := by simp [Height, Along, rot90]
    rw [map_zsmul, zsmul_eq_mul, Int.cast_id, e1]
    have ha := along_pos hv
    nlinarith [mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ Along v v - 1 by omega)]
  intro x hx
  let z := Wrap (Along v) v x
  have hz : |Height v z| ≤ R := by
    simpa only [z, Wrap, map_sub, map_zsmul, height_self, smul_zero, sub_zero] using hx
  let c : Window v R := ⟨z, hz, wrap_band _ _ _ (along_pos hv)⟩
  have ec : f (z + (i * scale) • rot90 v) = f (z + (j * scale) • rot90 v) :=
    congrArg Subtype.val (congrFun e c)
  have tr (y : Pt) : f (z + y) = f (x + y) := by
    dsimp only [z, Wrap]
    rw [sub_add_eq_add_sub, (hp.zsmul _).sub_eq]
  rw [tr, tr] at ec
  rw [add_assoc, ← add_smul, show k + i * scale = j * scale by dsimp [k]; abel]
  exact ec.symm

def Square (f : Pt → Tile) (n : ℤ) : Prop := ∀ x : Pt, Function.Periodic f (n • x)

theorem pump (h : HasPeriod P) :
    ∃ (g : Pt → Tile) (n : ℤ), Field P g ∧ 0 < n ∧ Square g n := by
  obtain ⟨f, v, hv, hf, hp⟩ := extract_field h
  obtain ⟨R, hR, band⟩ := field_band hf (Height v)
  obtain ⟨a, k, hk, gap, rep⟩ := two_repetitions hv hf hp R hR
  let t := a • rot90 v
  let f' : Pt → Tile := fun x => f (x + t)
  have hf' : Field P f' := by
    intro x
    obtain ⟨hc, hz, he⟩ := hf (x + t)
    refine ⟨hc, hz, ?_⟩
    intro d hd
    exact (congrArg f (add_right_comm x d t)).trans (he d hd)
  have hp' : Function.Periodic f' v := fun x =>
    (congrArg f (add_right_comm x v t)).trans (hp _)
  obtain ⟨hg, hq⟩ := repeat_strip hf' (hR.trans_lt gap) gap.le (fun x => band (x + t)) rep
  have hs := wrap_preserves (u := k • rot90 v) hp' (height_self v)
  refine ⟨_, k * Along v v, hg, mul_pos hk (along_pos hv), ?_⟩
  intro x
  rw [← smul_smul, reconstruct v x, smul_add, smul_smul, smul_comm k (Height v x)]
  exact (hs.zsmul (k * Along v x)).add_period (hq.zsmul (Height v x))

/-! ## Connected representatives, grouped by entire copies -/

variable {n : ℤ}

def Residue (n : ℤ) (x : Pt) : Pt := (x.1 % n, x.2 % n)

noncomputable def Torus (n : ℤ) : Tile := Finset.Ico 0 n ×ˢ Finset.Ico 0 n

theorem residue_mem (hn : 0 < n) (x : Pt) : Residue n x ∈ Torus n := by
  simp only [Torus, Residue, Finset.mem_product, Finset.mem_Ico]
  exact ⟨⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩,
         ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩⟩

theorem residue_self (h : x ∈ Torus n) : Residue n x = x := by
  simp only [Torus, Finset.mem_product, Finset.mem_Ico] at h
  exact Prod.ext (Int.emod_eq_of_lt h.1.1 h.1.2) (Int.emod_eq_of_lt h.2.1 h.2.2)

theorem residue_shift (n : ℤ) (x w : Pt) : Residue n (x + n • w) = Residue n x := by
  simp only [Residue, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [zsmul_eq_mul, Int.cast_id, Int.add_mul_emod_self_left]

theorem lift_residue (h : Residue n x = Residue n y) : ∃ w : Pt, y = x + n • w := by
  obtain ⟨i, hi⟩ := Int.modEq_iff_dvd.mp (show x.1 ≡ y.1 [ZMOD n] from congrArg Prod.fst h)
  obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp (show x.2 ≡ y.2 [ZMOD n] from congrArg Prod.snd h)
  refine ⟨(i, j), ?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;>
    simp only [zsmul_eq_mul, Int.cast_id] <;> omega

theorem tile_has_no_period (hne : A.Nonempty) (he : Shift A x = A) : x = 0 := by
  by_contra h
  obtain ⟨a, ha, hm⟩ := A.exists_max_image (Along x) hne
  have hx : a + x ∈ A := he ▸ (show a + x ∈ Shift A x from (shift_mem _).mpr ⟨a, ha, rfl⟩)
  have m := hm (a + x) hx
  rw [map_add] at m
  have := along_pos h
  omega

/-- Each single tile injects, even if a period is shorter than its diameter. -/
theorem residue_inj_tile (hf : Field P f) (hs : Square f n) (z : Pt) :
    Set.InjOn (Residue n) (↑(AtCell f z) : Set Pt) := by
  intro a ha b hb eq
  obtain ⟨w, rfl⟩ := lift_residue eq
  have e : Shift (AtCell f a) (n • w) = AtCell f a := by
    rw [← at_period (hs w), at_eq hf hb, at_eq hf ha]
  have h := tile_has_no_period ⟨a, at_mem hf a⟩ e
  rw [h, add_zero]

def Whole (f : Pt → Tile) (A : Tile) : Prop := ∀ x ∈ A, AtCell f x ⊆ A

theorem whole_tile (hf : Field P f) (x : Pt) : Whole f (AtCell f x) := by
  intro y hy
  rw [at_eq hf hy]

theorem whole_union (ha : Whole f A) (hb : Whole f B) : Whole f (A ∪ B) := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact (ha _ h).trans Finset.subset_union_left
  · exact (hb _ h).trans Finset.subset_union_right

theorem whole_tiled (hf : Field P f) (ha : Whole f A) : TilesBy P ↑A := by
  refine ⟨{B | ∃ x ∈ A, B = AtCell f x}, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨at_copy hf x, ha x hx⟩
  intro x hx
  refine ⟨AtCell f x, ⟨⟨x, hx, rfl⟩, at_mem hf x⟩, ?_⟩
  rintro _ ⟨⟨y, _, rfl⟩, hy⟩
  exact (at_eq hf hy).symm

theorem no_partial_collision (hf : Field P f) (hs : Square f n)
    (ha : Whole f A) (hz : ¬ ∃ a ∈ A, Residue n a = Residue n z)
    (hx : x ∈ A) (hy : y ∈ AtCell f z) : Residue n x ≠ Residue n y := by
  intro h
  obtain ⟨w, rfl⟩ := lift_residue h
  have e := (at_eq hf hy).symm.trans (at_period (hs w) x)
  have hm := at_mem hf z
  rw [e] at hm
  obtain ⟨a, ha', ea⟩ := (shift_mem _).mp hm
  apply hz
  exact ⟨a, ha _ hx ha', by rw [← ea, residue_shift]⟩

def Patch (f : Pt → Tile) (n : ℤ) (A : Tile) : Prop :=
  0 ∈ A ∧ IsPolyomino A ∧ Whole f A ∧ Set.InjOn (Residue n) (↑A : Set Pt)

theorem patch_grow (hP : IsPolyomino P) (hf : Field P f) (hs : Square f n)
    (ha : Patch f n A) (hx : x ∈ A) (he : Adj x z)
    (hz : ¬ ∃ a ∈ A, Residue n a = Residue n z) :
    Patch f n (A ∪ AtCell f z) ∧ A.card < (A ∪ AtCell f z).card := by
  have hm := at_mem hf z
  have hb := copy_poly hP (at_copy hf z)
  have disj := fun {a b : Pt} => no_partial_collision (x := a) (y := b) hf hs ha.2.2.1 hz
  constructor
  · refine ⟨Finset.mem_union_left _ ha.1, poly_join ha.2.1 hb hx hm he,
      whole_union ha.2.2.1 (whole_tile hf z), ?_⟩
    intro a ha' b hb' e
    rcases Finset.mem_union.mp ha' with i | i <;> rcases Finset.mem_union.mp hb' with j | j
    · exact ha.2.2.2 i j e
    · exact (disj i j e).elim
    · exact (disj j i e.symm).elim
    · exact residue_inj_tile hf hs z i j e
  · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr ?_)
    exact ⟨z, Finset.mem_union_right _ hm, fun i => hz ⟨z, i, rfl⟩⟩

theorem maximal_patch (hP : IsPolyomino P) (hf : Field P f) (hn : 0 < n)
    (hs : Square f n) : ∃ A, Patch f n A ∧ ∀ B, Patch f n B → B.card ≤ A.card := by
  let s := {k : ℕ | ∃ A, Patch f n A ∧ A.card = k}
  have h0 : s.Nonempty :=
    ⟨_, AtCell f 0, ⟨at_mem hf 0, copy_poly hP (at_copy hf 0), whole_tile hf 0,
      residue_inj_tile hf hs 0⟩, rfl⟩
  have hbd : BddAbove s := by
    refine ⟨(Torus n).card, ?_⟩
    rintro _ ⟨A, ha, rfl⟩
    exact Finset.card_le_card_of_injOn (Residue n) (fun x _ => residue_mem hn x) ha.2.2.2
  obtain ⟨A, ha, e⟩ := Nat.sSup_mem h0 hbd
  refine ⟨A, ha, ?_⟩
  intro B hb
  rw [e]
  exact le_csSup hbd ⟨B, hb, rfl⟩

/-- A cell transversal modulo n in both directions. -/
def Complete (n : ℤ) (A : Tile) : Prop :=
  Set.InjOn (Residue n) (↑A : Set Pt) ∧ ∀ x, ∃ a ∈ A, Residue n a = Residue n x

theorem fundamental (hP : IsPolyomino P) (hf : Field P f) (hn : 0 < n) (hs : Square f n) :
    ∃ A, IsPolyomino A ∧ TilesBy P ↑A ∧ Complete n A := by
  obtain ⟨A, ha, hmax⟩ := maximal_patch hP hf hn hs
  refine ⟨A, ha.2.1, whole_tiled hf ha.2.2.1, ha.2.2.2, ?_⟩
  refine grid_induction (fun x => ∃ a ∈ A, Residue n a = Residue n x) ⟨0, ha.1, rfl⟩ ?_
  rintro b c ⟨a, i, e⟩ adj
  obtain ⟨w, hw⟩ := lift_residue e.symm
  by_contra miss
  have hz : ¬ ∃ p ∈ A, Residue n p = Residue n (c + n • w) := by
    rwa [residue_shift]
  have he : Adj a (c + n • w) := hw.symm ▸ adj_add adj (n • w)
  obtain ⟨hb, hlt⟩ := patch_grow hP hf hs ha i he hz
  exact hlt.not_ge (hmax _ hb)

theorem complete_area (hn : 0 < n) (ha : Complete n A) : A.card = n.toNat * n.toNat := by
  have e : A.image (Residue n) = Torus n := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact residue_mem hn y
    intro hx
    obtain ⟨a, i, he⟩ := ha.2 x
    exact Finset.mem_image.mpr ⟨a, i, he.trans (residue_self hx)⟩
  rw [← Finset.card_image_iff.mpr ha.1, e, Torus, Finset.card_product, Int.card_Ico, sub_zero]

theorem complete_tiling (ha : Complete n A) : TilesBy A Set.univ := by
  refine ⟨Set.range (fun w : Pt => Shift A (n • w)), ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨zero_copy A _, Set.subset_univ _⟩
  intro x _
  obtain ⟨a, i, e⟩ := ha.2 x
  obtain ⟨w, rfl⟩ := lift_residue e
  refine ⟨Shift A (n • w), ⟨⟨w, rfl⟩, (shift_mem _).mpr ⟨a, i, rfl⟩⟩, ?_⟩
  rintro _ ⟨⟨v, rfl⟩, hv⟩
  obtain ⟨b, j, he⟩ := (shift_mem _).mp hv
  have hr := congrArg (Residue n) he
  rw [residue_shift, residue_shift] at hr
  rw [ha.1 j i hr] at he
  exact congrArg (Shift A) (add_left_cancel he)

/-- From any single nonzero period, every positive multiple
    of a fixed square lattice works. In particular the sizes are unbounded. -/
theorem all_multiples (hP : IsPolyomino P) (h : HasPeriod P) :
    ∃ n : ℤ, 0 < n ∧ ∀ k : ℤ, 0 < k → ∃ Q,
      IsPolyomino Q ∧ TilesBy P ↑Q ∧ Complete (k * n) Q ∧
      Q.card = (k * n).toNat * (k * n).toNat ∧ TilesBy Q Set.univ := by
  obtain ⟨g, n, hg, hn, hs⟩ := pump h
  refine ⟨n, hn, ?_⟩
  intro k hk
  have hks : Square g (k * n) := by
    intro x
    rw [← smul_smul]
    exact (hs x).zsmul k
  obtain ⟨Q, hQ, he, hc⟩ := fundamental hP hg (mul_pos hk hn) hks
  exact ⟨Q, hQ, he, hc, complete_area (mul_pos hk hn) hc, complete_tiling hc⟩

theorem arbitrarily_large (hP : IsPolyomino P) (h : HasPeriod P) (N : ℕ) : Larger P N := by
  obtain ⟨n, hn, hm⟩ := all_multiples hP h
  let k : ℤ := P.card + (N : ℤ) + 1
  have hk : 0 < k := by dsimp [k]; omega
  obtain ⟨Q, hQ, ht, _, area, hp⟩ := hm k hk
  have hkn : k ≤ k * n := by nlinarith
  have hl : (k * n).toNat ≤ Q.card := by
    rw [area]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have lower : k ≤ (Q.card : ℤ) := by omega
  dsimp [k] at lower
  exact ⟨Q, hQ, by omega, by omega, ht, hp⟩

theorem one_period_case (P : Tile) (hP : IsPolyomino P) (h : HasPeriod P) :
    ∃ Q : Tile, IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧ TilesBy Q Set.univ := by
  obtain ⟨Q, hQ, hlt, _, ht, hp⟩ := arbitrarily_large hP h 0
  exact ⟨Q, hQ, hlt, ht, hp⟩

end PolyominoPeriods
