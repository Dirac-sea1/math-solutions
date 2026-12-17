import BlockFacts

/-!
# The c=14 branch needs at least 4i places

The restricted-digit quadratic for a square ending in 96 forces two
short carries. Reading just the first two digits in a later block gives
five possible carry values. The leading digit gaps exclude every one.
The result applies without a cutoff on the number of places.

Source: https://oeis.org/A379603
Background: https://github.com/lefttosolve2/open-math-agents/pull/303037
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace SquareDecode

open CarryStrip

/-- Only the displayed equations and digit bounds are needed.
The tag a is a shifted carry in 0..3, and q is the next block carry. -/
structure Packet (i Y a q X V W H : ℕ) : Prop where
  digitsX : Small i X
  digitsV : Small i V
  digitsW : Small i W
  digitsH : Small i H
  xlt : X < 10^i
  wlt : W < 10^i
  vlt : V < 10^i
  hlt : H < 10^i
  small : a ≤ 3
  first : 3*V+9+2*10^i=8*X+a*10^i
  second : 50*X+3*W+a+50*Y*10^i=8*Y+2+3*q*10^i
  high : 10^i ∣ 25*X^2+q+H

theorem left_res {i Y a q X V W H : ℕ} (h : Packet i Y a q X V W H) :
    3*V+9 ≡ 8*X [MOD 10^i] := by
  have t := congrArg (fun z : ℕ => z % 10^i) h.first
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right] at t
  exact t

theorem right_res {i Y a q X V W H : ℕ} (h : Packet i Y a q X V W H) :
    50*X+3*W+a ≡ 8*Y+2 [MOD 10^i] := by
  have t := congrArg (fun z : ℕ => z % 10^i) h.second
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right] at t
  exact t

private theorem low_one {i Y a q X V W H : ℕ} (h : Packet i Y a q X V W H) (hi : 0 < i) :
    X%10=1 := by
  have r := Nat.ModEq.of_dvd (dvd_pow_self 10 (by omega : i≠0)) (left_res h)
  have u := h.digitsX 0 hi
  have v := h.digitsV 0 hi
  simp only [pow_zero,Nat.div_one] at u v
  have z := (((Nat.mod_modEq V 10).mul_left 3).add_right 9).trans
    (r.trans ((Nat.mod_modEq X 10).mul_left 8).symm)
  unfold Nat.ModEq at z
  have m : X%10=0 ∨ X%10=1 ∨ X%10=2 ∨ X%10=3 := by omega
  rcases m with g|g|g|g <;> rw [g] at z <;> omega


/-- The top two allowed digits rule out a second digit of 4..9. -/
private theorem bands {i X : ℕ} (big : 3 ≤ i) (dx : Small i X) (lt : X < 10^i) :
    (300*X ≤ 37*10^i ∨ 13*10^i ≤ 100*X ∨ 100*X < 10*10^i) ∧
    (300*X ≤ 97*10^i ∨ 33*10^i ≤ 100*X ∨ 100*X < 30*10^i) := by
  let p := 10^(i-1)
  have e : 10^i=p*10 := by unfold p; rw [←pow_succ,show i-1+1=i by omega]
  have d : Small (i-1) (X%p) := by
    simpa only [p,pow_zero,Nat.div_one] using cut dx 0 (i-1) (by omega)
  have g := (gaps (by omega : 0 < i-1) d (Nat.mod_lt X (by unfold p; positivity))).2
  change 30*(X%p) ≤ 7*p ∨ 3*p ≤ 10*(X%p) at g
  have m := Nat.mod_add_div X p
  have r : X/p < 10 := (Nat.div_lt_iff_lt_mul (by unfold p;positivity)).mpr (by omega)
  have x : X/p%10 ≤ 3 := dx (i-1) (by omega)
  rw [Nat.mod_eq_of_lt r] at x
  have h : X%p < p := Nat.mod_lt _ (by unfold p;positivity)
  rcases (show X/p=0 ∨ X/p=1 ∨ X/p=2 ∨ X/p=3 by have a:=Nat.zero_le (X/p);omega)
    with w|w|w|w <;> rw [w] at m <;> omega

private theorem choices (q Y H R : ℕ) (small : R ≤ 17)
    (e : 3*q=50*Y+R) (r : (25+q+H)%100=0)
    (h0 : H%10 ≤ 3) (h1 : H/10%10 ≤ 3) :
    (R=6 ∧ Y%2=1) ∨ R=9 ∨ R=12 ∨ R=15 ∨ R=16 := by
  have fd : H%100 = H%10+10*(H/10%10) := by
    simpa only [pow_one,show (10:ℕ)^(1+1)=100 by decide] using (show H%10^(1+1)=H%10^1+10^1*(H/10^1%10) from Nat.mod_pow_succ)
  have low : H%100≤3 ∨ (10 ≤ H%100 ∧ H%100 ≤ 13) ∨
      (20 ≤ H%100 ∧ H%100 ≤ 23) ∨ (30 ≤ H%100 ∧ H%100 ≤ 33) := by omega
  have md : (R+75+3*(H%100))%50=0 := by omega
  have high : R+75+3*(H%100)=100 ∨ R+75+3*(H%100)=150 := by omega
  have y : R=6 → H%100=23 := by omega
  have o : R=6 → Y%2=1 := by intro u; have v := y u;omega
  rcases high with k|k <;> rcases low with t|t|t|t <;> omega

private theorem no_two (Y W a : ℕ) (dy : Y%10 ≤ 3) (dw : W%10 ≤ 3)
    (md : (3*W+a)%10=(8*Y+2)%10) (odd : Y%2=1) : a≠2 := by
  intro h
  subst a
  have p : Y%10=1 ∨ Y%10=3 := by omega
  have t : (3*(W%10)+2)%10=(8*(Y%10)+2)%10 := by omega
  rcases p with p|p <;> rw [p] at t <;> omega

set_option maxHeartbeats 1300000 in
private theorem near_top (T X V W Y R a : ℕ)
    (big : 1000 ≤ T) (iy : 30*Y+10 ≤ T) (ah : a ≤ 3)
    (av : 3*V+1 ≤ T) (aw : 3*W+1 ≤ T)
    (one : 3*V+9+2*T=8*X+a*T)
    (two : 50*X+3*W+a=8*Y+2+R*T)
    (gx : (30*X ≤ 4*T ∨ 2*T ≤ 10*X) ∧ (30*X ≤ 7*T ∨ 3*T ≤ 10*X))
    (gv : (30*V ≤ 4*T ∨ 2*T ≤ 10*V) ∧ (30*V ≤ 7*T ∨ 3*T ≤ 10*V))
    (l1 : 300*X ≤ 37*T ∨ 13*T ≤ 100*X ∨ 100*X < 10*T)
    (l3 : 300*X ≤ 97*T ∨ 33*T ≤ 100*X ∨ 100*X < 30*T)
    (menu : (R=6 ∧ a≠2) ∨ R=9 ∨ R=12 ∨ R=15 ∨ R=16) :
    3*T ≤ 10*X ∧ 10*X ≤ 3*T+12 := by
  have g : 0 < T := by omega
  rcases menu with ⟨r,c⟩|r|r|r|r
  · subst R
    have l : 10*X ≥ T := by omega
    have u : 300*X ≤ 37*T := by omega
    have p : (a ≤ 1 ∨ a=3) := by omega
    rcases p with p|p
    · have b := Nat.mul_le_mul_right T p
      omega
    · rw [p] at one; omega
  · subst R;omega
  · subst R
    have l : 10*X ≥ 2*T ∧ 30*X ≤ 7*T ∧ 50*X ≥ 11*T := by omega
    have x : a=1 := by
      by_contra h
      rcases (show a=0 ∨ 2 ≤ a by omega) with v|v
      · rw [v] at one;omega
      · have p := Nat.mul_le_mul_right T v
        omega
    rw [x] at one; omega
  · subst R
    have w : 3*T ≤ 10*X ∧ 300*X ≤ 97*T := by omega
    have a0 : a=0 := by
      by_contra! d
      have l := Nat.mul_le_mul_right T (show 1 ≤ a by omega)
      omega
    rw [a0] at one;omega
  · subst R
    have w : 3*T ≤ 10*X ∧ 300*X ≤ 97*T := by omega
    have a0 : a=0 := by
      by_contra! d
      have l := Nat.mul_le_mul_right T (show 1 ≤ a by omega)
      omega
    rw [a0] at one;omega

/-- With one leading zero in Y, the five possible carries are all
impossible. X must equal 0.3T+1, and the square then overruns its
remaining digit allowance. -/
theorem no_packet {i Y a q X V W H : ℕ} (h : Packet i Y a q X V W H)
    (hi : 3 ≤ i) (sy : 30*Y+10 ≤ 10^i) (dy : Y%10 ≤ 3) : False := by
  let T := 10^i
  have big : 1000 ≤ T := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hi
  have ax := limit h.digitsX h.xlt
  have av := limit h.digitsV h.vlt
  have aw := limit h.digitsW h.wlt
  have ah := limit h.digitsH h.hlt
  have a0 := h.small
  have w := h.second
  change 50*X+3*W+a+50*Y*T=8*Y+2+3*q*T at w
  change 30*Y+10 ≤ T at sy
  change 3*X+1 ≤ T at ax
  change 3*W+1 ≤ T at aw
  have lb : 50*Y ≤ 3*q := by
    by_contra! z
    have g := Nat.mul_le_mul_right T (show 3*q+1 ≤ 50*Y by omega)
    rw [add_mul,one_mul] at g
    omega
  let R := 3*q-50*Y
  have defR : 3*q=50*Y+R := by unfold R; omega
  have f : 50*X+3*W+a=8*Y+2+R*T := by rw [defR,add_mul] at w; omega
  have ru : R ≤ 17 := by
    by_contra! z
    have g := Nat.mul_le_mul_right T (show 18 ≤ R by omega)
    omega
  have one := low_one h (by omega)
  have t10 : 10 ∣ T := dvd_pow_self _ (by omega)
  have t100 : 100 ∣ T := pow_dvd_pow 10 (show 2 ≤ i by omega)
  have sq : 25*X^2 ≡ 25 [MOD 100] := by
    have e : 25*X^2=25+(25*(X/10)^2+5*(X/10))*100 := by
      have s := Nat.mod_add_div X 10
      rw [one] at s
      linear_combination (congrArg (fun x : ℕ => 25*x^2) s).symm
    rw [e,Nat.ModEq,Nat.add_mul_mod_self_right]
  have g := (((sq.add_right q).add_right H).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_trans t100 h.high)))
  have h0 := h.digitsH 0 (by omega)
  have h1 := h.digitsH 1 (by omega)
  have w0 := h.digitsW 0 (by omega)
  simp only [pow_zero,Nat.div_one,pow_one] at h0 h1 w0
  have m := choices q Y H R ru defR g h0 h1
  have md : (3*W+a)%10=(8*Y+2)%10 := by
    have d := Nat.ModEq.of_dvd t10 (right_res h)
    unfold Nat.ModEq at d; omega
  have cases : (R=6 ∧ a≠2) ∨ R=9 ∨ R=12 ∨ R=15 ∨ R=16 := by
    rcases m with ⟨l,o⟩|m
    · exact Or.inl ⟨l,no_two Y W a dy w0 md o⟩
    · exact Or.inr m
  obtain ⟨bb,cc⟩ := bands hi h.digitsX h.xlt
  have near := near_top T X V W Y R a big sy a0 av aw h.first f
    (gaps (by omega) h.digitsX h.xlt) (gaps (by omega) h.digitsV h.vlt) bb cc cases
  have zz : 10*X=3*T+10 := by
    have md0 : 100 ∣ T := t100
    omega
  have next : 25*X^2 ≡ 25 [MOD T] := by
    obtain ⟨t,ht⟩ := t100
    have e : X=30*t+1 := by omega
    have y : 25*X^2=25+(225*t+15)*T := by rw [e,ht];ring
    rw [y,Nat.ModEq,Nat.add_mul_mod_self_right]
  have good := ((next.add_right q).add_right H).symm.trans (Nat.modEq_zero_iff_dvd.mpr h.high)
  have sm : 25+q+H < T := by change 3*H+1 ≤ T at ah;omega
  change (25+q+H)%T=0%T at good
  rw [Nat.mod_eq_of_lt sm,Nat.zero_mod] at good
  omega

#print axioms no_packet

theorem tag {x y P upper : ℕ} (p : 0<P) (con : x ≡ y [MOD P])
    (lo : y<x+P) (hi : x < P*(upper+1)) :
    ∃ c ≤ upper, x=y+P*c := by
  have a := Nat.mod_add_div x P
  have b := Nat.mod_add_div y P
  rw [show x%P=y%P from con] at a
  have sm : y/P ≤ x/P := by
    by_contra! bad
    have g := Nat.mul_le_mul_left P (show x/P+1 ≤ y/P by omega)
    rw [mul_add,mul_one] at g
    omega
  have big : x/P < upper+1 := (Nat.div_lt_iff_lt_mul p).mpr (by rwa [mul_comm])
  refine ⟨x/P-y/P,(Nat.sub_le _ _).trans (Nat.le_of_lt_succ big),?_⟩
  have g := Nat.mul_le_mul_left P sm
  rw [Nat.mul_sub]
  omega


theorem make_packet (i u Z X Y V W H J q P : ℕ)
    (big : 2 ≤ i) (ru : 3*u+1=10^i) (zx : Z=X+10^i*Y)
    (dx : Small i X) (dv : Small i V) (dw : Small i W) (dh : Small i H)
    (xx : X < 10^i) (vv : V < 10^i) (ww : W < 10^i) (hh : H < 10^i)
    (mid : 3+(50*u+14)*Z+V+10^i*W=(10^i)^2*q)
    (high : q+(25*Z^2+H+10^i*J)=(10^i)^2*P) :
    ∃ a : ℕ, Packet i Y a q X V W H := by
  let T := 10^i
  have large : 100 ≤ T := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) big
  change Z=X+T*Y at zx
  change 3*u+1=T at ru
  change 3+(50*u+14)*Z+V+T*W=T^2*q at mid
  change q+(25*Z^2+H+T*J)=T^2*P at high
  have b : 3*V+9+2*T+(50*Z+3*W)*T=8*X+(2+3*q*T+8*Y)*T := by
    linear_combination 3*mid-50*Z*ru+8*zx
  have c : 3*V+9+2*T ≡ 8*X [MOD T] := by
    have v := congrArg (fun n : ℕ => n%T) b
    rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right (8*X)] at v
    exact v
  have l := limit dx xx
  have r := limit dv vv
  change 3*X+1 ≤ T at l
  change 3*V+1 ≤ T at r
  obtain ⟨a,s,eq⟩ := tag (upper:=3) (by omega) c (by omega) (by omega)
  rw [mul_comm T a] at eq
  refine ⟨a,dx,dv,dw,dh,xx,ww,vv,hh,s,eq,?_,?_⟩
  · change 50*X+3*W+a+50*Y*T=8*Y+2+3*q*T
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < T)
    linear_combination b-eq-50*T*zx
  · have p : Z ≡ X [MOD T] := by rw [zx,Nat.ModEq,Nat.add_mul_mod_self_left]
    have y : 25*Z^2+q+H+J*T=(T*P)*T := by linear_combination high
    have d := congrArg (fun n : ℕ => n%T) y
    rw [Nat.add_mul_mod_self_right,Nat.mul_mod_left] at d
    exact Nat.modEq_zero_iff_dvd.mp (((((p.symm.pow 2).mul_left 25).add_right q).add_right H).trans
      (show 25*Z^2+q+H ≡ 0 [MOD T] by simpa [Nat.ModEq] using d))

/-- Length obstruction for the c=14 branch. A block of i zeroes
directly before the last i digits forces at least 4i places in all. -/
theorem four (n z v k : ℕ) (hn : 10 < n) (hz : z < 10^n) (dz : Small n z)
    (hv : v < 10^(2*n-1)) (dv : Small (2*n-1) v)
    (hk : k=3 ∨ k=4 ∨ k=23 ∨ k=26)
    (e : 25*z^2+14*z+2+v=k*10^(2*n-1))
    (i : ℕ) (hi : 0 < i) (lt : i < n) (block : z%10^(2*i) < 10^i) :
    4*i ≤ n := by
  have base := DecimalZeroBlock.short_zero_block n z v 14 2 k hn hz dz hv dv
    (by decide) (by decide) (by decide) (by decide) hk e i hi lt block
  by_contra! bad
  let j := n-3*i
  have hj : 2 ≤ j := by unfold j; omega
  have hi' : j+1 ≤ i := by unfold j; omega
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
  have wide : 10*A ≤ T := by
    unfold T A
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hi'
  have dx : Small i X := extract_small dz (i:=i) 2 i (by omega)
  have dy : 3*Y+1 ≤ A ∧ Y%10 ≤ 3 := by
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
    have yu := md 0 (by omega)
    simp only [pow_zero,Nat.div_one] at yu
    exact ⟨limit md ym,yu⟩
  have dV : Small i V := extract_small dv (i:=i) 2 i (by omega)
  have dW : Small i W := extract_small dv (i:=i) 3 i (by omega)
  have dH : Small i H := extract_small dv (i:=i) 4 i (by omega)
  have dJ : Small i J := extract_small dv (i:=i) 5 i (by omega)
  obtain ⟨ru,low⟩ := start (by decide : 13 ≤ (14:ℕ) ∧ 14 ≤ (17:ℕ))
    (by decide : 2 ≤ (2:ℕ) ∧ 2 ≤ (3:ℕ)) hi lt dz dv e block
  have eq : 25*z^2+14*z+2+v=k*10^(2*j-1)*T^6 := by
    rw [e,mul_assoc]
    unfold T
    rw [← pow_mul,←pow_add,show 2*j-1+i*6=2*n-1 by omega]
  obtain ⟨q,P,_,g,r⟩ := stack T _ z (z%T^2) Z v (v%T^2) V W H J (v/T^6) 14 2 pt
    (Nat.mod_add_div z (T^2)).symm (packets _ _) low eq
  have ii : 3 ≤ i := by omega
  obtain ⟨a,packet⟩ := make_packet i _ Z X Y V W H J q P (by omega) ru
    (Nat.mod_add_div Z T).symm dx dV dW dH
    (Nat.mod_lt _ pt) (Nat.mod_lt _ pt) (Nat.mod_lt _ pt) (Nat.mod_lt _ pt) g r
  exact no_packet packet ii (by change 30*Y+10 ≤ T;omega) dy.2

#print axioms four

end SquareDecode
