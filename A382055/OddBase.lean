import Mathlib

/-!
# A uniform prefix restriction for OEIS A382055 at b = 4r+1

This file gives a conditional restriction on roots. It does not assert
that any admissible product starts with the specified prefix.
-/

namespace OddBase

/-- Append the digits 1 through n in order, most significant first. -/
def ascending (b : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => b * ascending b n + (n+1 : ℕ)

theorem ascending_eq (b : ℤ) (n : ℕ) :
    (b-1)^2 * ascending b n = b^(n+1) - (n+1 : ℤ)*b + n := by
  induction n with
  | zero => simp [ascending]
  | succ n ih =>
    rw [ascending, pow_succ b (n+1)]
    push_cast
    linear_combination b * ih

theorem center (h b : ℤ) (hb : b = 2*h+1) (n : ℕ) :
    ∃ F : ℤ, 4*h*F + 1 = (b^n)^2 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨F*b^2+(h+1), ?_⟩
    rw [pow_succ b n, mul_pow]
    have eq : b^2 = 4*h*(h+1)+1 := by rw [hb]; ring
    linear_combination b^2 * hF - eq

/-- Exact change of coordinates, with no hypothesis on the digits. -/
theorem residual (h q F P d : ℤ) (hk : 4*h*F + 1 = q^2) :
    let m := F+h*P+d
    let t := h*P-F+d
    h*(m*(m+1)-P*q^2) = (2*h-1)*F + t*(h*t+h-1) + d*q^2 := by
  dsimp
  linear_combination (h*P+d) * hk

private theorem prefix_bounds {r h b q S C F P : ℤ}
    (hr : 1 ≤ r) (hh : h = 2*r) (hb : b = 2*h+1)
    (hs : 1 ≤ S) (hq : q = b*S)
    (hc : 4*h^2*C = b*q - (r+1)*b+r)
    (hk : 4*h*F + 1 = q^2)
    (pl : C*S ≤ P) (pu : P < (C+1)*S) :
    -q < 4*(h*P-F) ∧ 2*(h*P-F) < q := by
  have hp : 0 < h := by omega
  have bp : 5 ≤ b := by omega
  have mid : 4*h*(h*(C*S)-F) = 1 - ((r+1)*b-r)*S := by
    linear_combination S*hc - hk - q*hq
  have ge : 5 ≤ (r+1)*b-r := by nlinarith
  have le : (r+1)*b-r ≤ h*b := by
    nlinarith only [hr, mul_le_mul_of_nonneg_right (show r+1 ≤ h by omega)
      (show 0 ≤ b by omega)]
  have left : -q < 4*(h*(C*S)-F) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [← mul_assoc]
    nlinarith only [mid, mul_le_mul_of_nonneg_right le (show 0 ≤ S by omega),
      congrArg (fun x : ℤ => h*x) hq]
  have right : h*(C*S) - F < 0 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*h by omega)
    nlinarith only [mid, mul_le_mul_of_nonneg_right ge (show 0 ≤ S by omega), hs]
  have step : 2*h*S < q := by rw [hq,hb]; nlinarith
  constructor
  · nlinarith only [left, mul_le_mul_of_nonneg_left pl hp.le]
  · nlinarith only [right, step, mul_lt_mul_of_pos_left pu hp]

private theorem quad {h q t : ℤ} (hh : 2 ≤ h)
    (low : -q < 2*t) (up : 2*(t+1) ≤ q) :
    4*(t*(h*t+h-1)) ≤ h*q^2 := by
  by_cases hs : t < 0
  · have e : 4*t^2 ≤ q^2 := by nlinarith [mul_nonneg (show 0 ≤ q+2*t by omega) (show 0 ≤ q-2*t by omega)]
    nlinarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ h by omega),
      mul_nonpos_of_nonpos_of_nonneg hs.le (show 0 ≤ h-1 by omega)]
  · have e : 4*t*(t+1) ≤ q^2 := by
      nlinarith [mul_nonneg (show 0 ≤ q-2*t-2 by omega) (show 0 ≤ q+2*t+2 by omega)]
    nlinarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ h by omega), hs]

private theorem quad_nonneg {h t : ℤ} (hh : 2 ≤ h) : 0 ≤ t*(h*t+h-1) := by
  by_cases ht : 0 ≤ t
  · exact mul_nonneg ht (by nlinarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega)
      (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ h by omega) (show t+1 ≤ 0 by omega)])

private theorem locate {r h q F P m : ℤ} (hr : 1 ≤ r) (hh : h = 2*r)
    (hq : 2*h+1 ≤ q) (hk : 4*h*F + 1 = q^2)
    (p0 : 0 ≤ P) (m0 : 0 ≤ m)
    (left : -q < 4*(h*P-F)) (right : 2*(h*P-F) < q)
    (lower : P*q^2 ≤ m*(m+1)) (upper : m*(m+1) < (P+1)*q^2) :
    -(h/4) ≤ m-F-h*P ∧ m-F-h*P < h := by
  have hp : 2 ≤ h := by omega
  have hpos : 0 < h := by omega
  have hf : h+1 ≤ F := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*h by omega)
    nlinarith only [hk, mul_self_le_mul_self (show 0 ≤ 2*h+1 by omega) hq]
  let D := h/4+1
  have hd : 2*D ≤ h ∧ h+2 ≤ 4*D ∧ 1 ≤ D := by unfold D; omega
  have v := quad (q:=q) (t:=h*P-F-D) hp (by omega) (by omega)
  have below : (F+h*P-D)*(F+h*P-D+1) < P*q^2 := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    have a := residual h q F P (-D) hk
    dsimp at a
    nlinarith only [a, hk, v, hf, hp, mul_le_mul_of_nonneg_right hd.2.1 (sq_nonneg q)]
  have above : (P+1)*q^2 ≤ (F+h*P+h)*(F+h*P+h+1) := by
    apply le_of_mul_le_mul_left _ hpos
    have a := residual h q F P h hk
    dsimp at a
    nlinarith only [a, quad_nonneg (t:=h*P-F+h) hp,
      mul_nonneg (show 0 ≤ 2*h-1 by omega) (show 0 ≤ F by omega)]
  have lo : F+h*P-D < m := by
    by_contra! ht
    exact (not_lt.mpr lower) ((mul_le_mul ht (add_le_add_left ht 1)
      (by omega) (by omega)).trans_lt below)
  have hi : m < F+h*P+h := by
    by_contra! ht
    exact (not_lt.mpr (above.trans (mul_le_mul ht (by omega)
      (by have := mul_nonneg hpos.le p0; omega) m0))) upper
  unfold D at lo
  omega

/-- For b = 4r+1 let h = 2r, q = b^r. A product whose leading r
digits are 1,...,r has high block P in the indicated interval.
Whenever that product is m(m+1), this theorem bounds the offset d. -/
theorem prefix_restriction (r : ℕ) (hr : 1 ≤ r) (h b q F P m : ℤ)
    (hh : h = 2*r) (hb : b = 2*h+1) (hq : q = b^r)
    (hk : 4*h*F+1 = q^2) (p0 : 0 ≤ P) (m0 : 0 ≤ m)
    (pl : ascending b r * b^(r-1) ≤ P)
    (pu : P < (ascending b r+1) * b^(r-1))
    (lower : P*q^2 ≤ m*(m+1)) (upper : m*(m+1) < (P+1)*q^2) :
    ∃ d : ℤ, -(h/4) ≤ d ∧ d < h ∧ m = F+h*P+d := by
  have rh : 1 ≤ (r : ℤ) := by exact_mod_cast hr
  have bp : 1 ≤ b := by omega
  have bs : q = b*b^(r-1) := by
    rw [hq, ← pow_succ', Nat.sub_add_cancel hr]
  have hs : 1 ≤ b^(r-1) := one_le_pow₀ bp
  have hq' : 2*h+1 ≤ q := by
    rw [← hb, bs]
    exact le_mul_of_one_le_right (by omega) hs
  have hc : 4*h^2*ascending b r = b*q - ((r:ℤ)+1)*b+r := by
    rw [show 4*h^2 = (b-1)^2 by rw [hb]; ring, ascending_eq, hq, pow_succ']
  have parts := prefix_bounds rh hh hb hs bs hc hk pl pu
  have hloc := locate rh hh hq' hk p0 m0 parts.1 parts.2 lower upper
  exact ⟨m-F-h*P, hloc.1, hloc.2, by ring⟩

/-- The required digit sum gives m(m+1) = h mod 2h. The result
both filters offsets modulo h and encodes the required parity of P. -/
theorem parity_filter (r h F P m d : ℤ) (hh : h = 2*r)
    (hm : m = F+h*P+d) (sum : ∃ z : ℤ, m*(m+1) = h+2*h*z) :
    h ∣ (F+d)*(F+d+1) ∧ ∃ u : ℤ, (F+d)*(F+d+1)+h*P = h+2*h*u := by
  obtain ⟨z,hz⟩ := sum
  let u := z-P*(F+d)-r*P^2
  have e : (F+d)*(F+d+1)+h*P = h+2*h*u := by
    rw [hm] at hz
    dsimp [u]
    linear_combination hz - h*P^2*hh
  exact ⟨⟨1+2*u-P, by linear_combination e⟩,u,e⟩

private theorem twice_sum (n : ℕ) :
    2 * (List.range' 1 n).sum = n * (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.sum_append, List.sum_singleton]
    nlinarith only [ih]

/-- Apply the actual digit-permutation hypothesis of the sequence. -/
theorem digit_sum (r m : ℕ) (hr : 1 ≤ r)
    (hg : (Nat.digits (4*r+1) (m*(m+1))).Perm (List.range' 1 ((4*r+1)-2))) :
    ∃ z : ℤ, (m:ℤ)*(m+1) = 2*(r:ℤ)+2*(2*(r:ℤ))*z := by
  have md : (4*r+1) % (4*r) = 1 := by
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have eq := Nat.modEq_digits_sum (4*r) (4*r+1) md (m*(m+1))
  have sm : (List.range' 1 (4*r-1)).sum = 2*r*(4*r-1) := by
    have a := twice_sum (4*r-1)
    rw [show 4*r-1+1 = 4*r by omega] at a
    nlinarith only [a]
  rw [hg.sum_eq, show 4*r+1-2 = 4*r-1 by omega, sm] at eq
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp eq.symm
  push_cast [Nat.cast_sub (show 1 ≤ 4*r by omega)] at hz
  refine ⟨2*(r:ℤ)-1+z, ?_⟩
  linear_combination hz

/-- A conditional search theorem for every r. The high block P is
specified by the two product inequalities. It starts with the ascending
r-digit prefix precisely when it is in the prefix interval below. -/
theorem uniform (r m : ℕ) (hr : 1 ≤ r)
    (hg : (Nat.digits (4*r+1) (m*(m+1))).Perm (List.range' 1 ((4*r+1)-2)))
    (P : ℤ) (hp : 0 ≤ P) :
    let h := 2*(r:ℤ)
    let b := 4*(r:ℤ)+1
    let q := b^r
    ascending b r * b^(r-1) ≤ P →
    P < (ascending b r+1) * b^(r-1) →
    P*q^2 ≤ (m:ℤ)*(m+1) →
    (m:ℤ)*(m+1) < (P+1)*q^2 →
    ∃ F d : ℤ, 4*h*F+1 = q^2 ∧ -(h/4) ≤ d ∧ d < h ∧ (m:ℤ) = F+h*P+d ∧
      h ∣ (F+d)*(F+d+1) ∧ ∃ u : ℤ, (F+d)*(F+d+1)+h*P = h+2*h*u := by
  intro h b q pl pu lower upper
  have hb : b = 2*h+1 := by dsimp [b,h]; ring
  obtain ⟨F,hF⟩ := center h b hb r
  obtain ⟨d,dl,du,he⟩ := prefix_restriction r hr h b q F P m rfl hb rfl hF hp
    (Int.natCast_nonneg _) pl pu lower upper
  exact ⟨F,d,hF,dl,du,he,parity_filter r h F P m d rfl he (digit_sum r m hr hg)⟩

#print axioms digit_sum
#print axioms uniform

#print axioms ascending_eq
#print axioms center
#print axioms residual
#print axioms prefix_restriction
#print axioms parity_filter

end OddBase
