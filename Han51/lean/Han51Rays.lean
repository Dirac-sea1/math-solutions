import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# Shifted Stern determinants on dyadic orders

The recurrence is copied from the OMA statement credited to @cenyejinxi,
blob fc4d5e4e3242ff2e4f7631cb89cde4cd60f33c60.
This file imports no upstream theorem. OpenAI Codex using GPT-6.3 Astra
formalized the simultaneous doubling argument and the two-column test.

The final theorem paired_iff covers odd parts 1 through 31 for both orders.
The full conjecture and the density argument are outside its scope.
-/

namespace OMA.S_stern_shifted_hankel_determinants_nonvanishing

def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) =>
    if (n + 2) % 2 = 0 then stern ((n + 2) / 2)
    else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
decreasing_by all_goals omega

open Finset

theorem stern_even (n : ℕ) : stern (2*n) = stern n := by
  cases n with
  | zero => simp [stern]
  | succ k =>
    rw [Nat.mul_succ, stern.eq_3, if_pos (by omega : (2*k+2)%2 = 0)]
    rw [show (2*k+2)/2 = k.succ by omega]

theorem stern_odd (n : ℕ) : stern (2*n+1) = stern n + stern (n+1) := by
  cases n with
  | zero => simp [stern]
  | succ k =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, stern.eq_3,
      if_neg (by omega : ¬ (2*k+1+2)%2 = 0), show (2*k+1+2)/2 = k+1 by omega]

section Propagation

variable {K : Type*} [Field K]

/-- Apply the vector to consecutive moments starting at index i. -/
def test (n : ℕ) (v : ℕ → K) (i : ℕ) : K :=
  ∑ j ∈ range n, v j * (stern (i+j) : K)

def regular (K : Type*) [Field K] (n shift : ℕ) : Prop :=
  ∀ v : ℕ → K, (∀ i < n, test n v (i+shift) = 0) → ∀ j < n, v j = 0

/-- Coordinates of X^j in K[X]/(1+X+X^2). -/
def ca (K : Type*) [Field K] (j : ℕ) : K :=
  if j%3 = 0 then 1 else if j%3 = 1 then 0 else -1

def cb (K : Type*) [Field K] (j : ℕ) : K :=
  if j%3 = 0 then 0 else if j%3 = 1 then 1 else -1

def pairWith (m : ℕ) (q f : ℕ → K) : K :=
  ∑ i ∈ range (m+1), q i * f i

def residueNorm (m : ℕ) (q : ℕ → K) : K :=
  let a := pairWith m q (ca K)
  let b := pairWith m q (cb K)
  a^2 - a*b + b^2

theorem residue_laws (K : Type*) [Field K] (i : ℕ) :
    ca K (i+1) = -cb K i ∧ cb K (i+1) = ca K i - cb K i ∧
    ca K (2*i) = ca K i - cb K i ∧ cb K (2*i) = -cb K i := by
  have t : i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 := by omega
  rcases t with h | h | h
  · have u : (i+1)%3 = 1 := by omega
    have w : 2*i%3 = 0 := by omega
    simp [ca, cb, h, u, w]
  · have u : (i+1)%3 = 2 := by omega
    have w : 2*i%3 = 2 := by omega
    simp [ca, cb, h, u, w]
  · have u : (i+1)%3 = 0 := by omega
    have w : 2*i%3 = 1 := by omega
    simp [ca, cb, h, u, w]

def doubled (q : ℕ → K) (i : ℕ) : K := if i%2 = 0 then q (i/2) else 0

theorem split_sum (m : ℕ) (f : ℕ → K) :
    ∑ i ∈ range (2*m), f i =
      (∑ i ∈ range m, f (2*i)) + ∑ i ∈ range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => f (2*i)), sum_range_succ (fun i => f (2*i+1))]
    ring

theorem test_even (m i : ℕ) (v : ℕ → K) :
    test (2*m) v (2*i) =
      test m (fun j => v (2*j)) i + test m (fun j => v (2*j+1)) i +
        test m (fun j => v (2*j+1)) (i+1) := by
  unfold test
  rw [split_sum]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← Nat.mul_add, stern_even, show 2*i+(2*j+1) = 2*(i+j)+1 by omega,
    stern_odd, show i+1+j = i+j+1 by omega, Nat.cast_add, mul_add]
  exact (add_assoc _ _ _).symm

theorem test_odd (m i : ℕ) (v : ℕ → K) :
    test (2*m) v (2*i+1) =
      test m (fun j => v (2*j)) i + test m (fun j => v (2*j)) (i+1) +
        test m (fun j => v (2*j+1)) (i+1) := by
  unfold test
  rw [split_sum]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [show 2*i+1+2*j = 2*(i+j)+1 by omega, stern_odd,
    show 2*i+1+(2*j+1) = 2*(i+1+j) by omega, stern_even,
    show i+1+j = i+j+1 by omega, Nat.cast_add, mul_add]

/-- A monic recurrence, with one extra orthogonality equation. -/
structure Certificate (m : ℕ) (q : ℕ → K) : Prop where
  reg : regular K m 0
  monic : q m = 1
  first : q 0 ≠ 0
  orth : ∀ i ≤ m, test (m+1) q i = 0
  extra : test (m+1) q (m+1) ≠ 0
  norm : residueNorm m q ≠ 0

variable {m : ℕ} {q : ℕ → K}

theorem sum_test (h : ∀ i ≤ m, test (m+1) q i = 0) (v : ℕ → K) :
    ∑ i ∈ range (m+1), q i * test m v i = 0 := by
  unfold test
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  have hj' : j ≤ m := (mem_range.mp hj).le
  calc
    _ = v j * test (m+1) q j := by
      rw [test, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Nat.add_comm j i]
      ring
    _ = 0 := by rw [h j hj', mul_zero]

theorem recurrence_pair {u v : ℕ → K}
    (hs : ∀ i < m, u (i+1) = v i ∧ v (i+1) = -(u i + v i))
    (i : ℕ) (hi : i ≤ m) :
    u i = ca K i * u 0 + cb K i * v 0 ∧
    v i = -(cb K i) * u 0 + (ca K i-cb K i) * v 0 := by
  induction i with
  | zero => simp [ca, cb]
  | succ i ih =>
    obtain ⟨iu,iv⟩ := ih (by omega)
    obtain ⟨gu,gv⟩ := hs i (by omega)
    obtain ⟨ea,eb,_,_⟩ := residue_laws K i
    rw [gu, gv, ea, eb, iu, iv]
    exact ⟨rfl, by ring⟩

theorem coordinate_zero {u v : ℕ → K}
    (hou : ∑ i ∈ range (m+1), q i * u i = 0)
    (hov : ∑ i ∈ range (m+1), q i * v i = 0)
    (hs : ∀ i < m, u (i+1) = v i ∧ v (i+1) = -(u i + v i))
    (hn : residueNorm m q ≠ 0) (i : ℕ) (hi : i ≤ m) :
    u i = 0 ∧ v i = 0 := by
  let a := pairWith m q (ca K)
  let b := pairWith m q (cb K)
  have e : a*u 0 + b*v 0 = 0 := by
    apply Eq.trans _ hou
    dsimp [a, b, pairWith]
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [(recurrence_pair hs j (by have := mem_range.mp hj; omega)).1]
    ring
  have f : -b*u 0 + (a-b)*v 0 = 0 := by
    apply Eq.trans _ hov
    dsimp [a, b, pairWith]
    rw [neg_mul, sum_mul, ← sum_sub_distrib, sum_mul, ← sum_neg_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [(recurrence_pair hs j (by have := mem_range.mp hj; omega)).2]
    ring
  change a^2-a*b+b^2 ≠ 0 at hn
  have hu : (a^2-a*b+b^2)*u 0 = 0 := by linear_combination (a-b)*e - b*f
  have hv : (a^2-a*b+b^2)*v 0 = 0 := by linear_combination b*e + a*f
  obtain ⟨ru,rv⟩ := recurrence_pair hs i hi
  rw [ru, rv, (mul_eq_zero.mp hu).resolve_left hn, (mul_eq_zero.mp hv).resolve_left hn]
  simp

theorem Certificate.double_regular (h : Certificate m q) :
    regular K (2*m) 0 := by
  intro w hw
  let e := fun j => w (2*j)
  let o := fun j => w (2*j+1)
  let u := test m e
  let v := test m o
  have hs (i : ℕ) (hi : i < m) : u (i+1) = v i ∧ v (i+1) = -(u i + v i) := by
    have he : u i + v i + v (i+1) = 0 := (test_even m i w).symm.trans (hw (2*i) (by omega))
    have ho : u i + u (i+1) + v (i+1) = 0 := (test_odd m i w).symm.trans (hw (2*i+1) (by omega))
    exact ⟨add_left_cancel (add_right_cancel (ho.trans he.symm)),
      eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)⟩
  have hu := sum_test h.orth e
  have hv := sum_test h.orth o
  have hz : ∀ i ≤ m, u i = 0 ∧ v i = 0 := coordinate_zero hu hv hs h.norm
  have even := h.reg e (fun i hi => (hz i hi.le).1)
  have odd := h.reg o (fun i hi => (hz i hi.le).2)
  intro j hj
  by_cases hpar : j % 2 = 0
  · simpa only [e, show 2*(j/2) = j by omega] using even (j/2) (by omega)
  · simpa only [o, show 2*(j/2)+1 = j by omega] using odd (j/2) (by omega)

theorem doubled_even (q : ℕ → K) (i : ℕ) : doubled q (2*i) = q i := by
  rw [doubled, if_pos (by omega : 2*i%2 = 0), show 2*i/2 = i by omega]

theorem doubled_odd (q : ℕ → K) (i : ℕ) : doubled q (2*i+1) = 0 := by
  rw [doubled, if_neg (by omega : ¬ (2*i+1)%2 = 0)]

theorem doubled_sum (m : ℕ) (q f : ℕ → K) :
    (∑ j ∈ range (2*m+1), doubled q j * f j) =
      ∑ j ∈ range (m+1), q j * f (2*j) := by
  rw [sum_range_succ, split_sum, sum_range_succ (fun j => q j * f (2*j))]
  simp only [doubled_even, doubled_odd, zero_mul, sum_const_zero, add_zero]

theorem doubled_test_even (m i : ℕ) (q : ℕ → K) :
    test (2*m+1) (doubled q) (2*i) = test (m+1) q i := by
  unfold test
  rw [doubled_sum m q (fun j => (stern (2*i+j) : K))]
  apply sum_congr rfl
  intro j _
  rw [← Nat.mul_add, stern_even]

theorem doubled_test_odd (m i : ℕ) (q : ℕ → K) :
    test (2*m+1) (doubled q) (2*i+1) =
      test (m+1) q i + test (m+1) q (i+1) := by
  unfold test
  rw [doubled_sum m q (fun j => (stern (2*i+1+j) : K)), ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [show 2*i+1+2*j = 2*(i+j)+1 by omega, stern_odd, Nat.cast_add,
    show i+1+j = i+j+1 by omega, mul_add]

theorem doubled_norm (m : ℕ) (q : ℕ → K) :
    residueNorm (2*m) (doubled q) = residueNorm m q := by
  have ea : pairWith (2*m) (doubled q) (ca K) =
      pairWith m q (ca K) - pairWith m q (cb K) := by
    unfold pairWith
    rw [doubled_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [(residue_laws K i).2.2.1, mul_sub]
  have eb : pairWith (2*m) (doubled q) (cb K) = -pairWith m q (cb K) := by
    unfold pairWith
    rw [doubled_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [(residue_laws K i).2.2.2, mul_neg]
  simp only [residueNorm, ea, eb]
  ring

theorem Certificate.double (h : Certificate m q) :
    Certificate (2*m) (doubled q) where
  reg := h.double_regular
  monic := (doubled_even q m).trans h.monic
  first := by simpa only [doubled, Nat.zero_mod, ↓reduceIte, Nat.zero_div] using h.first
  orth i hi := by
    by_cases hp : i%2 = 0
    · rw [show i = 2*(i/2) by omega, doubled_test_even]
      exact h.orth (i/2) (by omega)
    · rw [show i = 2*(i/2)+1 by omega, doubled_test_odd]
      rw [h.orth (i/2) (by omega), h.orth (i/2+1) (by omega), add_zero]
  extra := by
    rw [doubled_test_odd, h.orth m le_rfl, zero_add]
    exact h.extra
  norm := by rw [doubled_norm]; exact h.norm

theorem Certificate.shift (h : Certificate m q) : regular K m 1 := by
  intro v hv
  have hh := sum_test h.orth v
  rw [sum_range_succ'] at hh
  have hz : (∑ i ∈ range m, q (i+1) * test m v (i+1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [hv i (mem_range.mp hi), mul_zero]
  rw [hz, zero_add] at hh
  have h0 := (mul_eq_zero.mp hh).resolve_left h.first
  apply h.reg v
  intro i hi
  cases i with
  | zero => exact h0
  | succ k => exact hv k (by omega)

theorem Certificate.shift_next (h : Certificate m q) : regular K (m+1) 1 := by
  intro v hv
  let u : ℕ → K := fun j => v j - v m * q j
  have relation (i : ℕ) :
      test m u i = test (m+1) v i - v m * test (m+1) q i := by
    simp only [test, u, sub_mul, sum_sub_distrib, sum_range_succ, h.monic, one_mul,
      mul_assoc, ← mul_sum]
    ring
  have hu : ∀ j < m, u j = 0 := by
    apply h.shift u
    intro i hi
    rw [relation, hv i (by omega), h.orth (i+1) hi, mul_zero, sub_zero]
  have hev : test m u (m+1) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [hu i (mem_range.mp hi), zero_mul]
  rw [relation, hv m (by omega), zero_sub, neg_eq_zero] at hev
  have hvm := (mul_eq_zero.mp hev).resolve_right h.extra
  intro j hj
  by_cases hjm : j = m
  · exact hjm.symm ▸ hvm
  · simpa only [u, hvm, zero_mul, sub_zero] using hu j (by omega)

theorem Certificate.iterate (h : Certificate m q)
    (k : ℕ) :
    ∃ t : ℕ → K, Certificate (2^k*m) t := by
  induction k with
  | zero => rw [pow_zero, one_mul]; exact ⟨q,h⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    rw [pow_succ', mul_assoc]
    exact ⟨doubled t, ht.double⟩

def shifted (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (stern (i.val + j.val + 1) : ℤ)

theorem regular.integer_det (h : regular K m 1) : (shifted m).det ≠ 0 := by
  let f := Int.castRingHom K
  let A := f.mapMatrix (shifted m)
  have hk (w : Fin m → K) (hw : A.mulVec w = 0) : w = 0 := by
    let v : ℕ → K := fun j => if hj : j < m then w ⟨j,hj⟩ else 0
    have hv (i : ℕ) (hi : i < m) : test m v (i+1) = 0 := by
      rw [test, sum_range]
      have hw' := congrFun hw ⟨i,hi⟩
      change (∑ j : Fin m, f (stern (i+j.val+1) : ℤ) * w j) = 0 at hw'
      rw [← hw']
      apply sum_congr rfl
      intro j _
      simp only [v, dif_pos j.isLt, f, Int.coe_castRingHom, Int.cast_natCast]
      rw [show i+1+j.val = i+j.val+1 by omega, mul_comm]
    funext j
    simpa only [v, dif_pos j.isLt, Pi.zero_apply] using h v hv j.val j.isLt
  have hunit : IsUnit A := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    apply sub_eq_zero.mp
    apply hk
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hd := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  intro hz
  apply hd.ne_zero
  exact (f.map_det (shifted m)).symm.trans (by rw [hz, map_zero])

theorem Certificate.rays (h : Certificate m q)
    (k : ℕ) :
    (shifted (2^k*m)).det ≠ 0 ∧ (shifted (2^k*m+1)).det ≠ 0 := by
  obtain ⟨t, ht⟩ := h.iterate k
  exact ⟨ht.shift.integer_det, ht.shift_next.integer_det⟩

theorem test_comm (m d : ℕ) (u v : ℕ → K) :
    ∑ i ∈ range m, u i * test m v (i+d) =
      ∑ i ∈ range m, v i * test m u (i+d) := by
  simp only [test, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show j+d+i = i+d+j by omega, mul_left_comm]

/-- Two short rows suffice. A putative kernel vector loses its last entry
and stays in the kernel on shifting. Iteration eliminates all its entries. -/
theorem column_regular (n d : ℕ) (x q : ℕ → K)
    (hp : ∀ i < n+1, test (n+1) x (i+d) = if i = n then 1 else 0)
    (hr : ∀ i < n+1, test (n+1) q (i+d) = -(stern (n+1+d+i) : K)) :
    regular K (n+1) d := by
  let ker : (ℕ → K) → Prop := fun v => ∀ i < n+1, test (n+1) v (i+d) = 0
  have orth (v : ℕ → K) (hv : ker v) (w : ℕ → K) :
      ∑ i ∈ range (n+1), v i * test (n+1) w (i+d) = 0 := by
    rw [test_comm]
    apply sum_eq_zero
    intro i hi
    rw [hv i (mem_range.mp hi), mul_zero]
  have last (v : ℕ → K) (hv : ker v) : v n = 0 := by
    have h := orth v hv x
    rw [sum_congr rfl (g := fun i => v i * (if i = n then 1 else 0))
        (fun i hi => by rw [hp i (mem_range.mp hi)])] at h
    simpa [mul_ite] using h
  have extra (v : ℕ → K) (hv : ker v) : test (n+1) v (n+1+d) = 0 := by
    apply neg_eq_zero.mp
    rw [test, ← sum_neg_distrib]
    apply Eq.trans _ (orth v hv q)
    apply sum_congr rfl
    intro i hi
    rw [hr i (mem_range.mp hi), mul_neg]
  let slide := fun (v : ℕ → K) (i : ℕ) => if i = 0 then 0 else v (i-1)
  have stay (v : ℕ → K) (hv : ker v) : ker (slide v) := by
    intro i hi
    have he : test (n+1) v (i+1+d) = 0 := by
      by_cases hj : i+1 = n+1
      · rw [hj]; exact extra v hv
      · exact hv (i+1) (by omega)
    rw [test, sum_range_succ']
    simp only [slide, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
      Nat.add_sub_cancel, if_true, zero_mul, add_zero]
    rw [test, sum_range_succ, last v hv, zero_mul, add_zero] at he
    apply Eq.trans _ he
    apply sum_congr rfl
    intro j _
    rw [show i+d+(j+1) = i+1+d+j by omega]
  have tail (k : ℕ) : ∀ v, ker v → ∀ j, j+k=n → v j = 0 := by
    induction k with
    | zero =>
      intro v hv j hj
      rw [show j=n by omega]
      exact last v hv
    | succ k ih =>
      intro v hv j hj
      have e := ih (slide v) (stay v hv) (j+1) (by omega)
      simpa [slide] using e
  intro v hv i hi
  exact tail (n-i) v hv i (by omega)

end Propagation

/-- A pair contains two consecutive orders. Only the order four is exempt. -/
def Pair (n : ℕ) : Prop :=
  (n ≠ 4 → (shifted n).det ≠ 0) ∧ (n+1 ≠ 4 → (shifted (n+1)).det ≠ 0)

def Ray (m : ℕ) : Prop := ∀ k : ℕ, Pair (2^k*m)

theorem descend {m : ℕ} (h : Pair m) (r : Ray (2*m)) : Ray m := by
  intro k
  cases k with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ k => rw [pow_succ, mul_assoc]; exact r k

theorem start {K : Type*} [Field K] (n : ℕ) (x q : ℕ → K)
    (h : ∀ i : Fin (n+1),
      test (n+1) x i.val = (if i.val = n then 1 else 0) ∧
      test (n+1) q i.val = -(stern (n+1+i.val) : K))
    (hb : q (n+1) = 1 ∧ q 0 ≠ 0 ∧ test (n+2) q (n+1) = 0 ∧
      test (n+2) q (n+2) ≠ 0 ∧ residueNorm (n+1) q ≠ 0) :
    Ray (n+1) := by
  obtain ⟨hm, h0, hh, he, hn⟩ := hb
  have cert : Certificate (n+1) q := by
    refine ⟨column_regular n 0 x q (fun i hi => (h ⟨i,hi⟩).1)
      (fun i hi => (h ⟨i,hi⟩).2), hm, h0, ?_, he, hn⟩
    intro i hi
    by_cases htop : i = n+1
    · rw [htop]; exact hh
    · have hrow : test (n+1) q i = -(stern (n+1+i) : K) :=
        (h ⟨i,by omega⟩).2
      rw [test, sum_range_succ, hm, one_mul]
      rw [test] at hrow
      rw [hrow, Nat.add_comm i (n+1), neg_add_cancel]
  intro k
  exact ⟨fun _ => (cert.rays k).1, fun _ => (cert.rays k).2⟩

theorem single {K : Type*} [Field K] (n : ℕ) (x q : ℕ → K)
    (h : ∀ i : Fin (n+1),
      test (n+1) x (i.val+1) = (if i.val = n then 1 else 0) ∧
      test (n+1) q (i.val+1) = -(stern (n+1+1+i.val) : K)) :
    (shifted (n+1)).det ≠ 0 := by
  exact (column_regular n 1 x q (fun i hi => (h ⟨i,hi⟩).1)
    (fun i hi => (h ⟨i,hi⟩).2)).integer_det

private def coeffs (p : ℕ) (row : List ℕ) (j : ℕ) : ZMod p :=
  (row.getD j 0 : ℕ)

/- Each seed supplies the last inverse column followed by the monic
recurrence coefficients. All finite equalities are checked by the kernel. -/
private theorem seed5 : Ray 5 := by
  let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply start 4
    (coeffs 3 [0,2,1,2,2])
    (coeffs 3 [2,2,1,1,1,1])
  · decide +kernel
  · decide +kernel

private theorem seed9 : Ray 9 := by
  let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply start 8
    (coeffs 7 [4,3,4,4,1,4,5,3,2])
    (coeffs 7 [6,3,2,1,6,3,0,0,2,1])
  · decide +kernel
  · decide +kernel

private theorem seed13 : Ray 13 := by
  let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply start 12
    (coeffs 7 [6,4,3,1,0,0,2,2,4,5,6,2,3])
    (coeffs 7 [2,4,6,5,0,0,2,4,6,5,5,3,4,1])
  · decide +kernel
  · decide +kernel

private theorem seed14 : Ray 14 := by
  let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply start 13
    (coeffs 3 [1,1,2,1,2,1,2,2,1,1,0,1,2,1])
    (coeffs 3 [1,2,2,2,2,2,0,1,0,2,2,2,2,2,1])
  · decide +kernel
  · decide +kernel

private theorem seed15 : Ray 15 := by
  let _ : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  apply start 14
    (coeffs 31 [26,21,20,5,4,23,30,25,16,5,5,6,21,19,27])
    (coeffs 31 [21,12,8,9,4,20,28,16,2,10,9,14,13,3,25,1])
  · decide +kernel
  · decide +kernel

private theorem seed16 : Ray 16 := by
  let _ : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  apply start 15
    (coeffs 37 [34,22,21,12,20,24,27,5,19,3,12,4,13,29,35,28])
    (coeffs 37 [14,23,25,26,33,15,5,17,32,25,28,21,21,32,6,36,1])
  · decide +kernel
  · decide +kernel

private theorem seed17 : Ray 17 := by
  let _ : Fact (Nat.Prime 241) := ⟨by norm_num⟩
  apply start 16
    (coeffs 241 [33,88,6,26,163,173,98,91,203,127,186,49,109,143,117,101,80])
    (coeffs 241 [225,15,49,180,173,124,201,158,163,43,212,223,103,39,99,103,15,1])
  · decide +kernel
  · decide +kernel

private theorem seed19 : Ray 19 := by
  let _ : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  apply start 18
    (coeffs 79 [60,53,42,40,12,39,27,58,36,58,68,10,42,66,50,42,33,55,69])
    (coeffs 79 [49,9,18,42,0,0,78,24,2,31,50,64,68,27,63,68,56,78,23,1])
  · decide +kernel
  · decide +kernel

private theorem seed21 : Ray 21 := by
  let _ : Fact (Nat.Prime 241) := ⟨by norm_num⟩
  apply start 20
    (coeffs 241 [138,15,193,202,215,0,46,171,109,170,52,115,205,106,197,179,14,112,187,159,26])
    (coeffs 241 [35,43,133,67,16,240,30,209,223,212,47,223,222,197,48,238,191,214,92,175,225,1])
  · decide +kernel
  · decide +kernel

private theorem seed23 : Ray 23 := by
  let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply start 22
    (coeffs 7 [3,4,3,5,6,6,1,3,6,6,2,6,2,2,1,3,4,2,3,3,6,1,5])
    (coeffs 7 [3,6,0,0,5,3,3,6,5,3,6,5,4,1,3,6,0,0,6,5,6,5,4,1])
  · decide +kernel
  · decide +kernel

private theorem seed25 : Ray 25 := by
  let _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply start 24
    (coeffs 3 [2,0,0,2,1,2,1,0,2,0,2,1,1,2,1,1,0,1,1,0,0,2,1,1,1])
    (coeffs 3 [2,2,1,1,2,2,1,1,2,2,1,1,2,2,0,0,2,2,1,1,1,1,0,0,1,1])
  · decide +kernel
  · decide +kernel

private theorem seed27 : Ray 27 := by
  let _ : Fact (Nat.Prime 409) := ⟨by norm_num⟩
  apply start 26
    (coeffs 409 [266,202,117,207,373,208,149,198,211,205,407,207,263,202,322,206,376,2,352,201,355,204,290,3,114,204,29])
    (coeffs 409 [183,343,249,51,195,104,336,261,167,389,370,61,107,357,257,28,264,59,312,330,402,378,135,72,159,3,53,1])
  · decide +kernel
  · decide +kernel

private theorem seed29 : Ray 29 := by
  let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply start 28
    (coeffs 7 [0,6,3,3,6,2,4,2,0,5,5,4,3,6,6,0,3,1,3,4,5,6,0,3,1,1,4,5,2])
    (coeffs 7 [4,1,1,2,4,1,0,0,1,2,1,2,3,6,5,3,2,4,4,1,0,0,2,4,5,3,2,4,4,1])
  · decide +kernel
  · decide +kernel

private theorem seed31 : Ray 31 := by
  let _ : Fact (Nat.Prime 8521) := ⟨by norm_num⟩
  apply start 30
    (coeffs 8521 [8124,3558,2527,1199,3479,7279,5142,498,5295,2316,4929,7735,1126,5295,6624,3474,3290,3681,5525,4675,757,7487,7678,2564,7295,6908,5079,3681,4155,7694,1789])
    (coeffs 8521 [5555,7366,3125,2978,4875,3964,2183,1824,5532,2815,1214,4219,2114,5213,5687,4217,1572,3554,1890,7200,5982,3312,7261,3721,7554,6866,3596,3555,8364,2648,2024,1])
  · decide +kernel
  · decide +kernel

private theorem seed44 : Ray 44 := by
  let _ : Fact (Nat.Prime 373) := ⟨by norm_num⟩
  apply start 43
    (coeffs 373 [36,71,215,18,81,116,139,46,81,69,58,308,260,100,332,219,83,372,359,107,249,370,90,214,269,55,308,141,6,243,269,123,240,117,147,1,152,281,142,333,326,363,222,99])
    (coeffs 373 [61,312,129,305,299,142,239,365,20,361,98,287,298,161,169,43,119,211,359,176,310,260,134,352,63,331,326,89,83,201,15,157,285,304,280,162,195,16,123,234,267,245,129,372,1])
  · decide +kernel
  · decide +kernel

private theorem seed48 : Ray 48 := by
  let _ : Fact (Nat.Prime 74821) := ⟨by norm_num⟩
  apply start 47
    (coeffs 74821 [65003,47283,13718,51175,61922,73966,2126,36185,56026,1185,51542,22180,67794,41005,64766,43742,60839,26495,34953,13361,22313,1695,7541,28228,58377,6914,41841,26020,44490,60448,58048,31171,70574,10413,61888,2569,72532,18445,69721,61407,49395,1521,23333,12533,14531,29013,64637,18644])
    (coeffs 74821 [30378,44443,47866,57333,15975,1513,43705,29603,69630,50409,19469,4943,14238,55640,57557,36445,16566,21810,32637,20374,66635,62633,9284,2904,53786,18131,25726,30964,38900,4957,20187,49677,54597,45368,46513,57761,48825,43056,54583,52003,51500,46139,35196,68307,47879,33456,41366,74820,1])
  · decide +kernel
  · decide +kernel

/- Direct positive-order tests before the first applicable seed. -/
section Bridges

local instance : Fact (Nat.Prime 37) := ⟨by norm_num⟩

private theorem good1 : (shifted 1).det ≠ 0 := by
  apply single 0
    (coeffs 37 [1])
    (coeffs 37 [36,1])
  decide +kernel

private theorem good2 : (shifted 2).det ≠ 0 := by
  apply single 1
    (coeffs 37 [36,1])
    (coeffs 37 [34,1,1])
  decide +kernel

private theorem good3 : (shifted 3).det ≠ 0 := by
  apply single 2
    (coeffs 37 [20,18,18])
    (coeffs 37 [35,36,1,1])
  decide +kernel

private theorem good5 : (shifted 5).det ≠ 0 := by
  apply single 4
    (coeffs 37 [19,28,9,9,0])
    (coeffs 37 [19,26,28,28,18,1])
  decide +kernel

private theorem good6 : (shifted 6).det ≠ 0 := by
  apply single 5
    (coeffs 37 [1,15,19,19,36,2])
    (coeffs 37 [36,3,35,0,1,35,1])
  decide +kernel

private theorem good7 : (shifted 7).det ≠ 0 := by
  apply single 6
    (coeffs 37 [19,17,1,0,18,1,18])
    (coeffs 37 [0,35,0,36,0,1,0,1])
  decide +kernel

private theorem good8 : (shifted 8).det ≠ 0 := by
  apply single 7
    (coeffs 37 [0,19,0,28,0,9,0,9])
    (coeffs 37 [2,33,2,1,34,3,36,36,1])
  decide +kernel

private theorem good9 : (shifted 9).det ≠ 0 := by
  apply single 8
    (coeffs 37 [1,35,1,19,17,20,18,18,19])
    (coeffs 37 [6,26,2,23,29,25,0,15,2,1])
  decide +kernel

private theorem good11 : (shifted 11).det ≠ 0 := by
  apply single 10
    (coeffs 37 [17,36,25,31,7,7,25,13,1,7,25])
    (coeffs 37 [5,11,11,14,0,11,21,32,16,10,21,1])
  decide +kernel

private theorem good12 : (shifted 12).det ≠ 0 := by
  apply single 11
    (coeffs 37 [9,5,5,3,0,5,23,28,14,18,23,24])
    (coeffs 37 [29,26,34,34,6,33,4,0,4,15,3,18,1])
  decide +kernel

private theorem good13 : (shifted 13).det ≠ 0 := by
  apply single 12
    (coeffs 37 [10,23,13,13,11,5,32,0,32,9,24,33,8])
    (coeffs 37 [28,32,23,22,11,13,4,19,23,9,33,5,8,1])
  decide +kernel

private theorem good22 : (shifted 22).det ≠ 0 := by
  apply single 21
    (coeffs 37 [21,19,16,22,21,3,3,8,14,22,1,5,0,13,15,36,20,26,0,27,16,12])
    (coeffs 37 [13,27,12,12,20,19,31,25,14,35,25,28,4,25,34,12,0,5,6,32,18,7,1])
  decide +kernel

private theorem good23 : (shifted 23).det ≠ 0 := by
  apply single 22
    (coeffs 37 [2,7,36,36,23,20,19,1,5,31,1,10,12,1,28,36,0,15,18,22,17,21,3])
    (coeffs 37 [0,25,12,32,30,15,29,1,7,35,32,9,33,34,7,0,30,13,31,0,6,32,36,1])
  decide +kernel

private theorem good24 : (shifted 24).det ≠ 0 := by
  apply single 23
    (coeffs 37 [0,27,10,2,25,31,18,7,12,23,2,26,9,16,12,0,25,17,32,0,5,2,30,7])
    (coeffs 37 [5,24,16,23,27,21,36,14,2,27,14,29,35,14,0,23,30,25,15,12,30,35,20,0,1])
  decide +kernel

private theorem good25 : (shifted 25).det ≠ 0 := by
  apply single 24
    (coeffs 37 [17,15,10,19,3,27,4,18,29,3,18,32,8,18,0,19,28,11,14,26,28,8,31,0,33])
    (coeffs 37 [21,33,16,28,15,36,25,17,18,12,16,35,21,9,17,30,35,19,22,21,19,11,34,31,19,1])
  decide +kernel

end Bridges

private theorem seed22 : Ray 22 :=
  descend ⟨fun _ => good22, fun _ => good23⟩ seed44

private theorem seed11 : Ray 11 :=
  descend ⟨fun _ => good11, fun _ => good12⟩ seed22

private theorem seed7 : Ray 7 :=
  descend ⟨fun _ => good7, fun _ => good8⟩ seed14

private theorem seed24 : Ray 24 :=
  descend ⟨fun _ => good24, fun _ => good25⟩ seed48

private theorem seed12 : Ray 12 :=
  descend ⟨fun _ => good12, fun _ => good13⟩ seed24

private theorem seed6 : Ray 6 :=
  descend ⟨fun _ => good6, fun _ => good7⟩ seed12

private theorem seed3 : Ray 3 :=
  descend ⟨fun _ => good3, fun h => (h rfl).elim⟩ seed6

private theorem seed8 : Ray 8 :=
  descend ⟨fun _ => good8, fun _ => good9⟩ seed16

private theorem seed4 : Ray 4 :=
  descend ⟨fun h => (h rfl).elim, fun _ => good5⟩ seed8

private theorem seed2 : Ray 2 :=
  descend ⟨fun _ => good2, fun _ => good3⟩ seed4

private theorem seed1 : Ray 1 :=
  descend ⟨fun _ => good1, fun _ => good2⟩ seed2

theorem odd_starts (m : ℕ) (hodd : m%2 = 1) (hm : m ≤ 31) : Ray m := by
  have cases31 :
      m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 ∨
      m = 17 ∨ m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 25 ∨ m = 27 ∨ m = 29 ∨ m = 31 := by omega
  rcases cases31 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed1
  · exact seed3
  · exact seed5
  · exact seed7
  · exact seed9
  · exact seed11
  · exact seed13
  · exact seed15
  · exact seed17
  · exact seed19
  · exact seed21
  · exact seed23
  · exact seed25
  · exact seed27
  · exact seed29
  · exact seed31

private def column4 (i : Fin 4) : ℤ :=
  if i.val = 0 then -2 else if i.val = 1 then -1 else 1

theorem at_four : (shifted 4).det = 0 := by
  have mul : (shifted 4).mulVec column4 = 0 := by
    have h : ∀ i : Fin 4, (shifted 4).mulVec column4 i = 0 := by decide +kernel
    exact funext h
  by_contra h
  have hh := Matrix.mulVec_injective_of_det_ne_zero h
  have hn : column4 (0 : Fin 4) ≠ 0 := by decide +kernel
  exact hn (congrFun (hh (mul.trans (Matrix.mulVec_zero _).symm)) 0)

/-- The sole zero in the pairs m 2^k, m 2^k + 1 for odd m from 1 to 31. -/
theorem paired_iff (n m k : ℕ) (hodd : m%2 = 1) (hm : m ≤ 31)
    (hn : n = 2^k*m ∨ n = 2^k*m+1) :
    (Matrix.of fun i j : Fin n => (stern (i.val + j.val + 1) : ℤ)).det = 0 ↔ n = 4 := by
  change (shifted n).det = 0 ↔ n = 4
  have h := odd_starts m hodd hm k
  constructor
  · intro hz
    by_contra h4
    rcases hn with rfl | rfl
    · exact h.1 h4 hz
    · exact h.2 h4 hz
  · intro h4
    rw [h4]
    exact at_four

/-- In particular this settles all powers of two and their successors. -/
theorem dyadic_iff (n : ℕ) (hn : ∃ k : ℕ, n = 2^k ∨ n = 2^k+1) :
    (Matrix.of fun i j : Fin n => (stern (i.val + j.val + 1) : ℤ)).det = 0 ↔ n = 4 := by
  obtain ⟨k, hk⟩ := hn
  exact paired_iff n 1 k rfl (by decide) (by simpa only [mul_one] using hk)

#print axioms Certificate.rays
#print axioms column_regular
#print axioms at_four
#print axioms paired_iff
#print axioms dyadic_iff

end OMA.S_stern_shifted_hankel_determinants_nonvanishing
