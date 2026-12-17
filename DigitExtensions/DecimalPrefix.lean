import BlockFacts
import LowWindows
import PrefixTests

/-!
# Combining the leading and trailing restrictions for OEIS A379603

If a zero block has width more than n/4 in the 89 case, the coefficient
is 23. Its width i satisfies 7i+30 ≤ 2n and the first thirteen digits
of z have only two possibilities. All lengths are covered by the
implication, which makes no assertion of existence.
Source: https://oeis.org/A379603
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace CarryStrip

private theorem strip_top {T Z q H J P : ℕ} (h : q+(25*Z^2+H+T*J)=T^2*P) :
    T ∣ 25*Z^2+q+H := by
  apply div_part (c:=J)
  rw [show 25*Z^2+q+H+T*J=T^2*P by linear_combination h]
  exact dvd_mul_of_dvd_left (dvd_pow_self T (by decide : 2≠0)) _

private theorem split_top {T Z X Y q H J P : ℕ} (p : 0<T)
    (h : q+(25*Z^2+H+T*J)=T^2*P) (z : Z=X+T*Y) (hq : 0<q) :
    ∃ G : ℕ, 0<G ∧ 25*X^2+q+H=T*G ∧ G+J+50*X*Y+T*(25*Y^2)=T*P := by
  rw [z] at h
  have u : 25*X^2+q+H+T*(J+50*X*Y+T*(25*Y^2))=T^2*P := by
    linear_combination h
  have d : T ∣ 25*X^2+q+H := by
    apply div_part (c:=J+50*X*Y+T*(25*Y^2))
    rw [u]
    exact dvd_mul_of_dvd_left (dvd_pow_self T (by decide : 2≠0)) _
  obtain ⟨G,g⟩ := d
  refine ⟨G,?_,g,?_⟩
  · by_contra! bad
    rw [show G=0 by omega,mul_zero] at g; omega
  · apply Nat.eq_of_mul_eq_mul_left p
    linear_combination u-g

private theorem carry_min {i X Y G J P : ℕ} (l : 4 ≤ i) (p : 0<G)
    (a : X%10=2) (b : Y%100=0) (dj : Small i J)
    (h : G+J+50*X*Y+10^i*(25*Y^2)=10^i*P) : 6667 ≤ G := by
  have t : 10000 ∣ (10:ℕ)^i := pow_dvd_pow 10 l
  have u : 10000 ∣ 50*X*Y := by
    obtain ⟨s,hs⟩ : 2 ∣ X := by omega
    obtain ⟨r,hr⟩ : 100 ∣ Y := Nat.dvd_of_mod_eq_zero b
    refine ⟨s*r,?_⟩
    rw [hs,hr];ring
  have gg : 10000 ∣ G+J := by
    have z : 10000 ∣ G+J+50*X*Y+10^i*(25*Y^2) := by rw [h]; exact dvd_mul_of_dvd_left t _
    have f : 10000 ∣ G+J+50*X*Y := by
      have tt : 10000 ∣ (10:ℕ)^i*(25*Y^2) := dvd_mul_of_dvd_left t _
      have pp := Nat.dvd_sub z tt
      rw [Nat.add_sub_cancel] at pp
      exact pp
    have pp := Nat.dvd_sub f u
    rw [Nat.add_sub_cancel] at pp
    exact pp
  have m := cap dj 4 l
  change 3*(J%10000)+1 ≤ 10000 at m
  omega

private theorem magnitude {i j X Y Z q H J P : ℕ} (l : 4 ≤ i) (ji : j < i)
    (hq : 0<q) (qe : q ≤ 6*10^j) (a : X%10=2) (b : Y%100=0)
    (hh : 3*H+1≤10^i) (dj : Small i J) (z : Z=X+10^i*Y)
    (h : q+(25*Z^2+H+10^i*J)=(10^i)^2*P) :
    6666*10^i ≤ 25*X^2 := by
  obtain ⟨G,p,eq,mid⟩ := split_top (by positivity) h z hq
  have c := Nat.mul_le_mul_left (10^i) (carry_min l p a b dj mid)
  have f := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) ji
  rw [pow_succ] at f
  rw [mul_comm (10^i) 6667] at c
  omega

private theorem gain {i j X : ℕ} (h : 6666*10^i ≤ 25*X^2)
    (c r : ℕ) (b : c*X ≤ 10^j) (scale : 25*10^r < 6666*c^2) :
    i+r+1 ≤ 2*j := by
  by_contra! bad
  have e := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ))
    (show j*2 ≤ r+i by omega)
  rw [pow_mul,pow_add] at e
  have cmp := Nat.mul_lt_mul_of_pos_right scale (by positivity : 0<10^i)
  nlinarith only [e,cmp,Nat.mul_le_mul_right (c^2) h,Nat.pow_le_pow_left b 2]

private theorem front_cap {i j X d L : ℕ} (h : Small i X) (lt : j < i)
    (l : d+2≤j) (g : front (j-2) X d ≤ L) :
    3*X*10^(d+2) ≤ (3*L+1)*10^j := by
  have b := cap h (j-2-d) (by omega)
  have m := Nat.mod_add_div X (10^(j-2-d))
  unfold front at g
  have u : 3*X ≤ (3*L+1)*10^(j-2-d) := by
    nlinarith only [b,m,Nat.mul_le_mul_left (10^(j-2-d)) g]
  have t := Nat.mul_le_mul_right (10^(d+2)) u
  rwa [mul_assoc (3*L+1),←pow_add,show j-2-d+(d+2)=j by omega] at t


private theorem stretch {w x : ℕ} (d : Small w x) (lt : x < 10^w) (m : ℕ) : Small m x := by
  intro s _hs
  by_cases h : s < w
  · exact d s h
  · have a := lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (by omega : w ≤ s))
    rw [Nat.div_eq_of_lt a]
    decide

-- The complement lemma is reproduced from DecimalZeroBlock (where it is private).
private theorem threes {w a b : ℕ} (h : 3*(a+b)+1 = 10^w)
    (ha : ∀ i < w, a / 10^i % 10 ≤ 3) {i : ℕ} (hi : i < w) :
    b / 10^i % 10 ≤ 3 := by
  induction i generalizing w a b with
  | zero =>
    cases w with
    | zero => omega
    | succ w =>
      rw [pow_succ] at h
      have f := ha 0 (by omega)
      simp only [pow_zero, Nat.div_one] at f ⊢
      omega
  | succ i ih =>
    cases w with
    | zero => omega
    | succ w =>
      rw [pow_succ] at h
      have f := ha 0 (by omega)
      simp only [pow_zero, Nat.div_one] at f
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      apply ih (w := w) (a := a/10) (by omega) _ (by omega)
      intro j hj
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact ha _ (by omega)

private theorem makeU {i j X Y W : ℕ} (dw : Small i W)
    (bx : 30*X ≤ 10^j) (by' : 3*Y+1 ≤ 10^j)
    (t : 50*X+Y+1+3*W=10^i) :
    ∃ U, 3*U=50*X+Y ∧ Small j U ∧ U < 10^j ∧ 50*X < 10^j := by
  let U := (50*X+Y)/3
  have md : 10^i%3=1 :=
    (show 10^i%3=1^i%3 from Nat.ModEq.pow i (by decide : 10 ≡ 1 [MOD 3])).trans
      (by rw [one_pow];decide)
  have r : 3*U=50*X+Y := by unfold U; omega
  have c : 3*(W+U)+1=10^i := by omega
  have du : Small i U := fun _ hi => threes c dw hi
  have u : U < 10^j := by omega
  have dj : Small j U := by
    intro a ha
    by_cases h : a < i
    · exact du a h
    · have y := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (by omega : i≤a)
      rw [Nat.div_eq_of_lt (by omega : U < 10^a)]
      decide
  have f := limit dj u
  exact ⟨U,r,dj,u,by omega⟩

private theorem first_gain {i j X : ℕ} (hj : 2 ≤ j) (hi : j < i)
    (dx : Small i X) (xs : X < 10^(j-1)) :
    30*X ≤ 10^j := by
  have m := limit (show Small (j-1) X from fun a h => dx a (by omega)) xs
  have p : 10^(j-1)*10=10^j := by rw [← pow_succ,show j-1+1=j by omega]
  omega

private theorem no_lead {j X : ℕ} (h : 7 ≤ j)
    (lead : X/10^(j-2)%10=0 ∨ X/10^(j-2)%10=3) (u : 50*X < 10^j) :
    X < 10^(j-2) := by
  have p : 10^(j-2)*100=10^j := by rw [show (100:ℕ)=10^2 by decide,←pow_add,show j-2+2=j by omega]
  have e : X/10^(j-2)<2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  exact (Nat.div_lt_iff_lt_mul (by positivity : 0<10^(j-2))).mp
    (show X/10^(j-2)<1 by omega) |>.trans_eq (one_mul _)

private theorem force {i j k X Y : ℕ} (hi : j < i) (hj : 7 ≤ j)
    (dx : Small i X) (h : 6666*10^i ≤ 25*X^2)
    (sweep : ∀ d, d+4 ≤ j → (d=3 ∨ d=9 ∨ d=13) →
      k=23 ∧ ((d=3 ∧ front (j-2) X d ≤ 3) ∨ (d=9 ∧ front (j-2) X d ≤ 33) ∨
      (d=13 ∧ front (j-2) X d = 33 ∧
        (front j Y d=3033003000313 ∨ front j Y d=3033003000320)))) :
    k=23 ∧ i+30≤2*j ∧ (front j Y 13=3033003000313 ∨ front j Y 13=3033003000320) := by
  have h3 : front (j-2) X 3 ≤ 3 := by
    simpa using (sweep 3 hj (by decide)).2
  have x3 : 30000*X ≤ 10^j := by
    have t := front_cap dx hi (by omega) h3
    change 3*X*100000 ≤ 10*10^j at t
    omega
  have t3 := gain h 30000 11 x3 (by decide)
  have h9 : front (j-2) X 9 ≤ 33 := by
    simpa using (sweep 9 (by omega) (by decide)).2
  have x9 : 3000000000*X ≤ 10^j := by
    have t := front_cap dx hi (by omega) h9
    change 3*X*100000000000 ≤ 100*10^j at t
    omega
  have t9 := gain h 3000000000 21 x9 (by decide)
  obtain ⟨hk,h13,hy⟩ : k=23 ∧ front (j-2) X 13 = 33 ∧
      (front j Y 13=3033003000313 ∨ front j Y 13=3033003000320) := by
    simpa using sweep 13 (by omega) (by decide)
  have x13 : 30000000000000*X ≤ 10^j := by
    have t := front_cap dx hi (by omega) h13.le
    change 3*X*1000000000000000 ≤ 100*10^j at t
    omega
  exact ⟨hk,gain h 30000000000000 29 x13 (by decide),hy⟩

private theorem use_prefix {i j n k z v X Y V W : ℕ} (hj : 2 ≤ j) (hi : j < i)
    (n0 : n=3*i+j) (e : 25*z^2+17*z+3+v=k*10^(2*n-1))
    (hk : k=3 ∨ k=4 ∨ k=23)
    (dz : Small n z) (hz : z < 10^n) (dv : Small (2*n-1) v) (hv : v < 10^(2*n-1))
    (dx : Small i X) (dy : Small j Y) (dV : Small i V) (dW : Small i W)
    (ym : Y < 10^j) (row : Y=z/(10^i)^3)
    (xv : X+3*V+9=10^i) (tw : 50*X+Y+1+3*W=10^i) (xs : X<10^(j-1))
    (mag : 6666*10^i ≤ 25*X^2) :
    k=23 ∧ 7*i+30 ≤ 2*n ∧ 127 ≤ n ∧
    (front n z 13=3033003000313 ∨ front n z 13=3033003000320) := by
  have bx := first_gain hj hi dx xs
  have j7 : 7 ≤ j := by
    have a := gain mag 30 5 bx (by decide)
    omega
  obtain ⟨U,rel,du,um,xu⟩ := makeU dW bx (limit dy ym) tw
  have xp : ∀ r, 2 ≤ r → r < j-2 → X/10^r%10=0 ∨ X/10^r%10=3 :=
    fun r h l => digit_X i X V dx dV xv r h (by omega)
  have xm := no_lead j7 (digit_X i X V dx dV xv (j-2) (by omega) (by omega)) xu
  have big := stretch dv hv (2*n+1)
  have vm : v < 10^(2*n+1) := hv.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (by omega))
  have sweep (d : ℕ) (l : d+4 ≤ j) (choice : d=3 ∨ d=9 ∨ d=13) :=
    certify j n k Y X U v d l (by omega) ym xm um vm dy du big xp
      (fun s sb st => allowed_prefix j i n k X Y U z v s hi n0 rel row dx dy du
        dz big hz hv e sb (by omega)) hk choice
  obtain ⟨a,b,c⟩ := force hi j7 dx mag sweep
  have f : front j Y 13 = front n z 13 := by
    unfold front
    rw [row,Nat.div_div_eq_div_mul,←pow_mul,←pow_add,show i*3+(j-13)=n-13 by omega]
  rw [f] at c
  exact ⟨a,by omega,by omega,c⟩


theorem exceptional_prefix (n z v k : ℕ) (hn : 10 < n) (hz : z < 10^n) (dz : Small n z)
    (hv : v < 10^(2*n-1)) (dv : Small (2*n-1) v)
    (hk : k=3 ∨ k=4 ∨ k=23)
    (e : 25*z^2+17*z+3+v=k*10^(2*n-1))
    (i : ℕ) (hi : 0 < i) (lt : i < n) (block : z%10^(2*i) < 10^i) :
    4*i ≤ n ∨ (k=23 ∧ 7*i+30 ≤ 2*n ∧ 127 ≤ n ∧
      (z/10^(n-13)=3033003000313 ∨ z/10^(n-13)=3033003000320)) := by
  by_cases good : 4*i ≤ n
  · exact Or.inl good
  right
  have base := DecimalZeroBlock.short_zero_block n z v 17 3 k hn hz dz hv dv
    (by decide) (by decide) (by decide) (by decide) (by omega) e i hi lt block
  let j := n-3*i
  have hj : 2 ≤ j := by unfold j; omega
  have hi' : j < i := by unfold j; omega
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
  have dy := limit md ym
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
  obtain ⟨l,sm,yr,xr,xv,tw,xs⟩ := restriction i j Z X Y V W q hj hi' dx dV dW
    (Nat.mod_lt _ pt) (Nat.mod_lt _ pt) (Nat.mod_lt _ pt)
    dy (Nat.mod_add_div Z T).symm g H dH (stretch md ym i) (strip_top r0)
  have mag := magnitude l hi' pos sm xr yr (limit dH (Nat.mod_lt _ pt)) dJ
    (Nat.mod_add_div Z T).symm r0
  exact use_prefix hj hi' span e hk dz hz dv hv dx md dV dW ym y xv tw xs mag

#print axioms exceptional_prefix

end CarryStrip
