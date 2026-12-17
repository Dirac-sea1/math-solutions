import DigitBands

/-!
# Four extra places in the 96 branch of OEIS A379603

The right-hand multiplier 26 and an i-place zero block imply n ≥ 4i+4.
When 4i ≤ n ≤ 4i+3, the same six-place test works for every
j=n-3i≥10. The shorter cases are separately verified in DigitBands.

Source: https://oeis.org/A379603
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace SquareDecode
open CarryStrip

theorem part_code {i r X Y V W a : ℕ}
    (lower : 1 ≤ r) (upper : r+6 ≤ i)
    (dx : Small i X) (dy : Small i Y) (dv : Small i V) (dw : Small i W)
    (u : a ≤ 3) (e : 3*V+9 ≡ 8*X [MOD 10^i])
    (f : 50*X+3*W+a ≡ 8*Y+2 [MOD 10^i]) :
    ∃ c ≤ 3, ∃ b ≤ 19,
      c+3*(V/10^r) ≡ 8*(X/10^r)+2 [MOD 10^6] ∧
      50*(X/10^r)+3*(W/10^r)+b ≡ 8*(Y/10^r)+2 [MOD 10^6] := by
  let P := 10^r
  have l : 10 ≤ P := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) lower
  have hp : 0 < P := by omega
  have dvP : P ∣ 10^i := pow_dvd_pow 10 (by omega)
  have dt : P*10^6 ∣ 10^i := by unfold P;rw [←pow_add];exact pow_dvd_pow _ upper
  have x : 3*(X%P)+1 ≤ P := cap dx r (by omega)
  have y : 3*(Y%P)+1 ≤ P := cap dy r (by omega)
  have v : 3*(V%P)+1 ≤ P := cap dv r (by omega)
  have w : 3*(W%P)+1 ≤ P := cap dw r (by omega)
  have md : 2*P ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have a1 : 3*(V%P)+9+2*P ≡ 8*(X%P) [MOD P] := by
    have t := (((Nat.mod_modEq V P).mul_left 3).add_right 9).add md
    rw [add_zero] at t
    exact t.trans ((Nat.ModEq.of_dvd dvP e).trans ((Nat.mod_modEq X P).mul_left 8).symm)
  have a2 : 50*(X%P)+3*(W%P)+a+2*P ≡ 8*(Y%P)+2 [MOD P] := by
    have t := ((((Nat.mod_modEq X P).mul_left 50).add
        ((Nat.mod_modEq W P).mul_left 3)).add_right a).add md
    rw [add_zero] at t
    exact t.trans ((Nat.ModEq.of_dvd dvP f).trans
      (((Nat.mod_modEq Y P).mul_left 8).add_right 2).symm)
  obtain ⟨c,sc,ce⟩ := tag (upper:=3) hp a1 (by omega) (by omega)
  obtain ⟨b,sb,be⟩ := tag (upper:=19) hp a2 (by omega) (by omega)
  refine ⟨c,sc,b,sb,?_,?_⟩
  · have t := (Nat.ModEq.of_dvd dt e).add_right (2*P)
    rw [show 3*V+9+2*P=8*(X%P)+P*(c+3*(V/P)) by
          linear_combination ce - 3*(Nat.mod_add_div V P),
        show 8*X+2*P=8*(X%P)+P*(8*(X/P)+2) by
          linear_combination 8*(Nat.mod_add_div X P).symm] at t
    exact Nat.ModEq.mul_left_cancel' hp.ne' (Nat.ModEq.add_left_cancel' _ t)
  · have t := (Nat.ModEq.of_dvd dt f).add_right (2*P)
    rw [show 50*X+3*W+a+2*P=8*(Y%P)+2+P*(50*(X/P)+3*(W/P)+b) by
          linear_combination be - 50*(Nat.mod_add_div X P) - 3*(Nat.mod_add_div W P),
        show 8*Y+2+2*P=8*(Y%P)+2+P*(8*(Y/P)+2) by
          linear_combination 8*(Nat.mod_add_div Y P).symm] at t
    exact Nat.ModEq.mul_left_cancel' hp.ne' (Nat.ModEq.add_left_cancel' _ t)

#print axioms part_code

private theorem scan {r s n x : ℕ} (h : Small n x) (l : r+s ≤ n) :
    Small s (x/10^r) := by
  intro j hj
  rw [Nat.div_div_eq_div_mul,←pow_add]; exact h _ (by omega)

private theorem complement {y x w b : ℕ} (d : Small 6 w)
    (eq : 50*x+3*w+b ≡ 8*y+2 [MOD 10^6]) :
    guardSix y x b = false := by
  let T := (10:ℕ)^6
  let n := 8*y+2
  have f : 50*x+b+(T-n%T)+3*w ≡ 0 [MOD T] := by
    have z : (n%T)+(T-n%T) ≡ 0 [MOD T] := by
      rw [Nat.add_sub_of_le (Nat.mod_lt _ (show 0<T by decide)).le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    rw [show 50*x+b+(T-n%T)+3*w=50*x+3*w+b+(T-n%T) by omega]
    exact ((eq.trans (Nat.mod_modEq n T).symm).add_right _).trans z
  have hit : pass 6 (w%T)=true := accepts (by
    simpa only [T,pow_zero,Nat.div_one] using cut d 0 6 (by omega))
  change (!pass 6 (third T (50*x+b+(T-n%T)))) = false
  rw [recover (by decide : 0<T) (by decide) f,hit];rfl

private theorem impossible_six {i r X Y V W a w : ℕ}
    (l : 1 ≤ r) (h : r+6 ≤ i)
    (dx : Small i X) (dy : Small i Y) (dv : Small i V) (dw : Small i W)
    (u : a ≤ 3) (e : 3*V+9 ≡ 8*X [MOD 10^i])
    (f : 50*X+3*W+a ≡ 8*Y+2 [MOD 10^i])
    (p : (Y/10^r,w) ∈ startPairs 9) : False := by
  obtain ⟨c,sc,b,sb,ev,ew⟩ := part_code l h dx dy dv dw u e f
  have i1 := List.all_eq_true.mp long_ok _ p
  have i2 := List.all_eq_true.mp i1 c (List.mem_range.mpr (by omega))
  have i3 := List.all_eq_true.mp i2 _ (belongs (scan dx h) (scan dv h) ev)
  have i4 := List.all_eq_true.mp i3 b (List.mem_range.mpr (by omega))
  have new := ((((Nat.mod_modEq (X/10^r) (10^6)).mul_left 50).add_right (3*(W/10^r))).add_right b).trans ew
  have k := complement (scan dw h) new
  change guardSix (Y/10^r) (X/10^r%10^6) b = true at i4
  rw [i4] at k
  contradiction

private theorem impossible_short {i j X Y V w z v : ℕ} (n : ℕ)
    (n0 : n=3*i+j) (hn : 10 < n) (l : i ≤ j) (h : j ≤ i+3) (b : j < 10)
    (dx : Small i X) (dy : Small j Y) (dV : Small i V)
    (dv : Small (2*n-1) v) (xl : X<10^i)
    (s : 3*V+9 ≡ 8*X [MOD 10^i])
    (p : (Y/10,w) ∈ startPairs (j-1))
    (root : z=10^i/3+(10^i)^2*(X+10^i*Y))
    (eq : 25*z^2+14*z+2+v=26*10^(2*n-1)) : False := by
  have sub := List.all_eq_true.mp short_ok i (List.mem_range.mpr (by omega))
  have g := List.all_eq_true.mp sub j (List.mem_range.mpr b)
  have t : localTest i j=true := by
    simp only [show 10 < 3*i+j by omega,l,h,decide_true,Bool.true_and,Bool.not_true,
      Bool.false_or] at g
    exact g
  have xv : 11+3*V ≡ 8*X+2 [MOD 10^i] := by
    rw [show 11+3*V=3*V+9+2 by omega];exact s.add_right 2
  have mem := belongs dx dV xv
  rw [Nat.mod_eq_of_lt xl] at mem
  have y := dy 0 (by omega)
  simp only [pow_zero,Nat.div_one] at y
  have c := List.all_eq_true.mp t _ p
  have zt := List.all_eq_true.mp c (Y%10) (List.mem_range.mpr (Nat.lt_succ_of_le y))
  have o := List.all_eq_true.mp zt X mem
  change finishShort i j (Y/10) (Y%10) X=true at o
  have r : 25*z^2+14*z+2 ≤ 26*10^(2*n-1) := by omega
  have plus : 26*10^(2*n-1)-(25*z^2+14*z+2)=v := by omega
  have vpass : pass (2*n-1-3*i) (v/(10^i)^3)=true := by
    rw [←pow_mul,mul_comm i 3]
    exact accepts (scan dv (by omega))
  unfold finishShort at o
  dsimp only at o
  rw [show 10*(Y/10)+Y%10=Y by omega,←root,←n0,plus,vpass] at o
  have no := Nat.not_lt_of_ge r
  simp only [no,decide_false,Bool.not_true,Bool.or_self] at o
  contradiction


theorem four_plus_four (n z v : ℕ) (hn : 10 < n) (hz : z < 10^n) (dz : Small n z)
    (hv : v < 10^(2*n-1)) (dv : Small (2*n-1) v)
    (e : 25*z^2+14*z+2+v=26*10^(2*n-1))
    (i : ℕ) (hi : 0 < i) (lt : i < n) (block : z%10^(2*i) < 10^i) :
    4*i+4 ≤ n := by
  have base := four n z v 26 hn hz dz hv dv (by decide) e i hi lt block
  by_contra! bad
  let j := n-3*i
  have hj : i ≤ j := by unfold j;omega
  have h' : j ≤ i+3 := by unfold j;omega
  have ii : 2 ≤ i := by omega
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
  have dx : Small i X := extract_small dz (i:=i) 2 i (by omega)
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
  have dV : Small i V := extract_small dv (i:=i) 2 i (by omega)
  have dW : Small i W := extract_small dv (i:=i) 3 i (by omega)
  have dH : Small i H := extract_small dv (i:=i) 4 i (by omega)
  obtain ⟨ru,low⟩ := start (by decide : 13 ≤ (14:ℕ) ∧ 14 ≤ (17:ℕ))
    (by decide : 2 ≤ (2:ℕ) ∧ 2 ≤ (3:ℕ)) hi lt dz dv e block
  have eq : 25*z^2+14*z+2+v=26*10^(2*j-1)*T^6 := by
    rw [e,mul_assoc]
    unfold T
    rw [← pow_mul,←pow_add,show 2*j-1+i*6=2*n-1 by omega]
  obtain ⟨q,P,_,g,r⟩ := stack T _ z (z%T^2) Z v (v%T^2) V W H J (v/T^6) 14 2 pt
    (Nat.mod_add_div z (T^2)).symm (packets _ _) low eq
  obtain ⟨a,packet⟩ := make_packet i _ Z X Y V W H J q P (by omega) ru
    (Nat.mod_add_div Z T).symm dx dV dW dH
    (Nat.mod_lt _ pt) (Nat.mod_lt _ pt) (Nat.mod_lt _ pt) (Nat.mod_lt _ pt) g r
  have e1 := left_res packet
  have e2 := right_res packet
  by_cases big : 10 ≤ j
  · have r6 : j-9+6 ≤ i := by omega
    have full := fronts dz dv hz hv e 9 (by omega)
    have f : front n z 9=Y/10^(j-9) := by
      unfold front
      rw [y,Nat.div_div_eq_div_mul]
      unfold T
      rw [←pow_mul,←pow_add,show i*3+(j-9)=n-9 by omega]
    rw [f] at full
    exact impossible_six (by omega) r6 dx (fun l t => md l (by omega)) dV dW
      packet.small e1 e2 full
  · have minBound : 2*(j-1)+3 ≤ n := by omega
    have full := fronts dz dv hz hv e (j-1) minBound
    have f : front n z (j-1)=Y/10 := by
      unfold front
      rw [y,Nat.div_div_eq_div_mul]
      unfold T
      rw [←pow_mul,←pow_succ,show i*3+1=n-(j-1) by omega]
    rw [f] at full
    have root : z=T/3+T^2*(X+T*Y) := by
      change 3*(z%T^2)+1=T at ru
      have r : z%T^2=T/3 := by omega
      have g : X+T*Y=Z := Nat.mod_add_div Z T
      rw [g,←r];exact (Nat.mod_add_div z (T^2)).symm
    exact impossible_short n span hn hj h' (by omega) dx md dV dv
      (Nat.mod_lt _ pt) e1 full root e

#print axioms four_plus_four

end SquareDecode
