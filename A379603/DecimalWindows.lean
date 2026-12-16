import Mathlib

/-!
# Exact interval and overlap tests for OEIS A379603

The application sets d=2n+1, M=10^d, y=M-x, q=floor(y^2/M) and A=2y-q-1.
The two C programs use different variables, different decimal recursions
and different overlaps. These theorems prove the arithmetic filters,
not the traversal of the remaining finite lists.
-/

namespace DecimalWindows

/-- The leading half of the square is the nine's complement of A. -/
theorem split_square (M y q A R : ℤ) (hA : A = 2*y-q-1) (hr : y^2 = q*M+R) :
    (M-y)^2 = (M-1-A)*M+R := by
  rw [hA]
  linear_combination hr

/-- With S=10^(n+2), a root closer to M than the conjectured one
has y<S/6 and hence quotient at most 27. -/
theorem quotient_bound (S M y q : ℤ) (h : S^2 = 1000*M)
    (hM : 0 < M) (hy : 0 ≤ y) (ht : 6*y ≤ S)
    (hq : q*M ≤ y^2) : q ≤ 27 := by
  by_contra! b
  have v := mul_le_mul_of_nonneg_right (show 28 ≤ q by omega) hM.le
  nlinarith only [h,hM,hq,v,mul_self_le_mul_self (show 0 ≤ 6*y by omega) ht]

/-- If H is the unfilled width in powers of ten, then 2y=XH+c with
0 ≤ c ≤ 0.36H. Here b is the unfilled tail of A, made of digits 0..3. -/
theorem small_correction (H b q : ℤ)
    (hw : 10000 ≤ H) (hb : 3*b ≤ H-1) (hq : q ≤ 27) :
    25*(b+q+1) ≤ 9*H := by omega

/-- For p=10^i the target interval on the normalized square forces
a unique leading block v. The inequalities used in overlap.c have
integer coefficients and allow all boundary cases. -/
theorem leading_A (p H X c v : ℤ)
    (hp : 100 ≤ p) (hh : 1 ≤ H) (hx : 0 ≤ X) (hxp : 3*X ≤ p)
    (hc : 0 ≤ c) (hc' : 25*c ≤ 9*H)
    (low : (100*p*v+66*p)*H^2 ≤ 250*(X*H+c)^2)
    (high : 250*(X*H+c)^2 < (100*p*v+100*p)*H^2) :
    let R := 250*X^2 - 100*p*v
    0 ≤ R ∧ R < 100*p ∧ 66*p ≤ R+180*X+33 := by
  let R := 250*X^2 - 100*p*v
  have hh2 : 0 < H^2 := by positivity
  have a := mul_self_le_mul_self (show 0 ≤ 25*c by omega) hc'
  have b := mul_le_mul_of_nonneg_left hc' (show 0 ≤ X*H by positivity)
  have u : 66*p ≤ R+180*X+33 := by
    apply le_of_mul_le_mul_right _ hh2
    dsimp [R]
    nlinarith only [low,a,b,hh2]
  have z : R < 100*p := by
    apply lt_of_mul_lt_mul_right _ hh2.le
    dsimp [R]
    nlinarith only [high,mul_self_le_mul_self (show 0 ≤ X*H by positivity)
      (show X*H ≤ X*H+c by omega)]
  exact ⟨by change 0 ≤ R; omega,z,u⟩

/-- The only possible q from the two leading digits in the first test. -/
theorem quotient_table :
    ∀ a b : Fin 4, ∀ q : Fin 28,
      let X : ℤ := 10*(a.val:ℤ)+b.val
      let R := 250*X^2-10000*(q.val:ℤ)
      0 ≤ R → R < 10000 → 6600 ≤ R+180*X+33 →
        q.val = 2 ∨ q.val = 3 ∨ q.val = 22 ∨ q.val = 25 ∨ q.val = 27 := by
  decide +kernel

theorem append_A (X v p d e : ℤ) :
    250*(10*X+d)^2-100*(10*p)*(10*v+e) =
    100*(250*X^2-100*p*v)+5000*X*d+250*d^2-1000*p*e := by ring

/-- Alternative high test for the digits of y itself. -/
theorem leading_y (p H X c v : ℤ)
    (hp : 1000 ≤ p) (hh : 1 ≤ H) (hx : 0 ≤ X) (hxp : 5*X ≤ p)
    (hc : 0 ≤ c) (hc' : c ≤ H)
    (low : (100*p*v+66*p)*H^2 ≤ 100*(X*H+c)^2)
    (high : (X*H+c)^2 < (p*v+p)*H^2) :
    let R := X^2 - p*v
    0 ≤ R ∧ R < p ∧ 66*p ≤ 100*(R+2*X+1) := by
  let R := X^2 - p*v
  have hh2 : 0 < H^2 := by positivity
  have u : 66*p ≤ 100*(R+2*X+1) := by
    apply le_of_mul_le_mul_right _ hh2
    dsimp [R]
    have b := mul_le_mul_of_nonneg_left hc' (show 0 ≤ X*H by positivity)
    nlinarith only [low,b,mul_self_le_mul_self hc hc']
  have z : R < p := by
    apply lt_of_mul_lt_mul_right _ hh2.le
    dsimp [R]
    nlinarith only [high,mul_self_le_mul_self (show 0 ≤ X*H by positivity)
      (show X*H ≤ X*H+c by omega)]
  exact ⟨by change 0 ≤ R; omega,z,u⟩

theorem append_y (X v p d e : ℤ) :
    (10*X+d)^2-(10*p)*(10*v+e) =
    100*(X^2-p*v)+20*X*d+d^2-10*p*e := by ring

/-- D denotes all remaining high digits. Z=10^i with i≥2. -/
theorem join_A (u D C r Z z : ℤ) (hZ : Z = 100*z) (hu : u^2 = C*Z+r) :
    (u+50*z*D)^2 = (C+u*D+25*z*D^2)*Z+r := by
  rw [hZ] at hu ⊢
  linear_combination hu

theorem join_y (u D C r Z : ℤ) (hu : u^2 = C*Z+r) :
    (u+Z*D)^2 = (C+2*u*D+Z*D^2)*Z+r := by
  linear_combination hu

#print axioms split_square
#print axioms quotient_bound
#print axioms small_correction
#print axioms leading_A
#print axioms quotient_table
#print axioms append_A
#print axioms leading_y
#print axioms append_y
#print axioms join_A
#print axioms join_y

end DecimalWindows
