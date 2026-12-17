import BlockFacts

/-!
# A length bound for the squares ending in 89, OEIS A379603

For the branch z,v in digits 0..3 and 25z^2+17z+3+v=k*10^(2n-1),
if the first i digits of the last 2i digits of z vanish, then
7*i ≤ 2*n. The prior bound 3*i+2 ≤ n remains in force.

The high square gets two more blocks, of width i each. The first is
incompatible with carry 1. The second is incompatible with carry 2.
There is no upper limit on n, and other digit patterns remain open.
Source: https://oeis.org/A379603
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace CarryStrip

private theorem tiny (A T q D : ℕ)
    (p : 100 ≤ A) (wide : 10*A^2 ≤ T) (sm : q ≤ 6*A) (d : D ≤ A) :
    3*(36*q+D^2) ≤ T := by
  nlinarith only [wide,sm,Nat.pow_le_pow_left d 2,Nat.mul_le_mul_right A p,
    Nat.zero_le A]

private theorem value_h (A T q D V : ℕ)
    (p : 100 ≤ A) (wide : 10*A^2 ≤ T) (sm : q ≤ 6*A) (d : D ≤ A)
    (pos : 0 < q) (lim : 3*V+1 ≤ T)
    (dv : T ∣ 36*q+D^2+36*V) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 12 ∧ 36*q+D^2+36*V=T*h := by
  obtain ⟨h,r⟩ := dv
  have bound := tiny _ _ _ _ p wide sm d
  refine ⟨h,?_,?_,r⟩
  · by_contra! b
    rw [show h=0 by omega,mul_zero] at r
    omega
  · by_contra! b
    have hg := Nat.mul_le_mul_left T (show 13 ≤ h by omega)
    omega

private theorem low_impossible (A T q Z L D V W R : ℕ)
    (p : 100 ≤ A) (wide : 10*A^2 ≤ T) (sm : q ≤ 6*A)
    (pos : 0 < q) (lim : 3*V+1 ≤ T)
    (md : T%9=1) (gap : 30*V ≤ 7*T ∨ 3*T ≤ 10*V)
    (eq : (30*Z)^2+36*q+36*V+36*T*W=36*R*T^2)
    (z : 30*Z=L*T+D) (d : D ≤ A) (div : 3 ∣ D) : False := by
  have dv : T ∣ 36*q+D^2+36*V := by
    have e : 36*q+D^2+36*V+T*(L^2*T+2*L*D+36*W)=T*(36*R*T) := by
      rw [z] at eq
      linear_combination eq
    have t : T ∣ 36*q+D^2+36*V+T*(L^2*T+2*L*D+36*W) := ⟨_,e⟩
    exact div_part t
  obtain ⟨h,hp,hu,e⟩ := value_h _ _ _ _ _ p wide sm d pos lim dv
  have dh : h%9=0 := by
    have dsq : 9 ∣ D^2 := by simpa using pow_dvd_pow_of_dvd div 2
    have z9 : (T*h)%9=0 := by
      rw [← e]
      omega
    rw [Nat.mul_mod,md,one_mul,Nat.mod_mod] at z9
    exact z9
  have bound := tiny _ _ _ _ p wide sm d
  rw [show h=9 by omega] at e
  omega

private theorem high_impossible (A T q Z L D V W R : ℕ)
    (p : 100 ≤ A) (wide : 10*A^2 ≤ T) (sm : q ≤ 6*A)
    (pos : 0 < q) (lim : 3*V+1 ≤ T) (top : 3*W+1 ≤ T)
    (gap : 30*W ≤ 4*T ∨ 2*T ≤ 10*W)
    (eq : (30*Z)^2+36*q+36*V+36*T*W=36*R*T^2)
    (z : 30*Z+D=L*T) (d0 : 1 ≤ D) (d : D ≤ A)
    (l : L%9=7) (l2 : L ≤ 11*A) : False := by
  have t : 36*q+D^2+36*V+T*(L^2*T+36*W)=T*(36*R*T+2*L*D) := by
    have b := congrArg (fun x : ℕ => x^2) z
    have c := congrArg (fun x : ℕ => 2*x*D) z
    linear_combination eq - b + c
  have dv : T ∣ 36*q+D^2+36*V := by
    have g : T ∣ 36*q+D^2+36*V+T*(L^2*T+36*W) := ⟨_,t⟩
    exact div_part g
  obtain ⟨h,hp,hu,e⟩ := value_h _ _ _ _ _ p wide sm d pos lim dv
  rw [e,←mul_add] at t
  have key := Nat.eq_of_mul_eq_mul_left (by omega : 0 < T) t
  have sq : L^2%9=4 := by rw [Nat.pow_mod,l]
  have low : 14 ≤ 2*L*D := by
    have g : 7 ≤ L := by omega
    nlinarith only [Nat.mul_le_mul g d0]
  have high : 10*(2*L*D) ≤ 22*T := by nlinarith only [Nat.mul_le_mul l2 d,wide]
  have bound1 : L^2 ≤ 36*R+2 := by
    by_contra! r
    have b := Nat.mul_le_mul_right T (show 36*R+3 ≤ L^2 by omega)
    rw [add_mul] at b
    omega
  have bound2 : 36*R ≤ L^2+12 := by
    by_contra! r
    have b := Nat.mul_le_mul_right T (show L^2+13 ≤ 36*R by omega)
    rw [add_mul] at b
    omega
  rw [show 36*R=L^2+5 by omega,add_mul] at key
  omega
/-- Uniform obstruction on the c=17 branch. If i places just above
the last i digits vanish, the whole word must have at least 7i/2 places. -/
theorem seven (n z v k : ℕ) (hn : 10 < n) (hz : z < 10^n) (dz : Small n z)
    (hv : v < 10^(2*n-1)) (dv : Small (2*n-1) v)
    (hk : k=3 ∨ k=4 ∨ k=23 ∨ k=26)
    (e : 25*z^2+17*z+3+v=k*10^(2*n-1))
    (i : ℕ) (hi : 0 < i) (lt : i < n) (block : z%10^(2*i) < 10^i) :
    7*i ≤ 2*n := by
  have base := DecimalZeroBlock.short_zero_block n z v 17 3 k hn hz dz hv dv
    (by decide) (by decide) (by decide) (by decide) hk e i hi lt block
  by_contra! bad
  let j := n-3*i
  have hj : 2 ≤ j := by unfold j; omega
  have hi' : 2*j+1 ≤ i := by unfold j; omega
  have span : n=3*i+j := by unfold j;omega
  let T := 10^i
  let A := 10^j
  let Z := z/T^2
  let X := Z%T
  let Y := Z/T
  let V := v/T^2%T
  let W := v/T^3%T
  let H := v/T^4%T
  let J := v/T^5%T
  have pt : 0 < T := by unfold T;positivity
  have pa : 100 ≤ A := Nat.pow_le_pow_right (by decide : (0:ℕ)<10) hj
  have wide : 10*A^2 ≤ T := by
    unfold T A
    rw [←pow_mul,mul_comm j 2,←pow_succ']
    exact Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hi'
  have dx : Small i X := extract_small dz (i:=i) 2 i (by omega)
  have dy : 3*Y+1 ≤ A := by
    have y : Y=z/T^3 := by unfold Y Z;rw [Nat.div_div_eq_div_mul,pow_succ T 2]
    have ym : Y < A := by
      rw [y]
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      have p : A*T^3=10^n := by
        unfold A T
        rw [←pow_mul,←pow_add,show j+i*3=n by omega]
      rwa [p]
    have md := extract_small dz (i:=i) 3 j (by omega)
    rw [←y,Nat.mod_eq_of_lt ym] at md
    exact limit md ym
  have dV : Small i V := extract_small dv (i:=i) 2 i (by omega)
  have dW : Small i W := extract_small dv (i:=i) 3 i (by omega)
  have dH : Small i H := extract_small dv (i:=i) 4 i (by omega)
  have dJ : Small i J := extract_small dv (i:=i) 5 i (by omega)
  obtain ⟨ru,low⟩ := start (by decide : 13 ≤ (17:ℕ) ∧ 17 ≤ (17:ℕ))
    (by decide : 2 ≤ (3:ℕ) ∧ 3 ≤ (3:ℕ)) hi lt dz dv e block
  have eq : 25*z^2+17*z+3+v=k*10^(2*j-1)*T^6 := by
    rw [e,mul_assoc]
    unfold T
    rw [← pow_mul,←pow_add,show 2*j-1+i*6=2*n-1 by omega]
  obtain ⟨q,P,pos,g0,r0⟩ := stack T _ z (z%T^2) Z v (v%T^2) V W H J (v/T^6) 17 3 pt
    (Nat.mod_add_div z (T^2)).symm (packets _ _) low eq
  have g : 9+(50*T+1)*Z+3*(V+T*W)=3*q*T^2 := by
    linear_combination 3*g0-50*Z*ru
  have r : (30*Z)^2+36*q+36*H+36*T*J=36*P*T^2 := by
    linear_combination 36*r0
  obtain ⟨l,s⟩ := dichotomy i j Z X Y V W q hj (by omega) dx dV dW
    (Nat.mod_lt _ pt) (Nat.mod_lt _ pt) (Nat.mod_lt _ pt)
    dy (Nat.mod_add_div Z T).symm g
  have lim := limit dH (Nat.mod_lt _ pt)
  rcases s with ⟨L,D,t,d,w⟩ | ⟨L,D,t,o,d,w,u⟩
  · have md : T%9=1 := by
      have y := Nat.ModEq.pow i (by decide : 10 ≡ 1 [MOD 9])
      exact (show 10^i%9=1^i%9 from y).trans (by rw [one_pow];decide)
    exact low_impossible A T q Z L D H J P pa wide l pos lim md
      (gaps hi dH (Nat.mod_lt _ pt)).2 r t d w
  · exact high_impossible A T q Z L D H J P pa wide l pos lim (limit dJ (Nat.mod_lt _ pt))
      (gaps hi dJ (Nat.mod_lt _ pt)).1 r t o d w u

#print axioms seven

end CarryStrip
