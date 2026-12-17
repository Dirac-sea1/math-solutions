import DecimalZeroBlock

/-!
# Carries across two adjacent blocks for OEIS A379603

This file treats the restricted-digit quadratic with coefficient 17.
Starting at a suffix 00...0033...33, track the two adjacent blocks of
digits forced by the exact quadratic. Above the position controlled by
the leading word, the carry cannot change.

Source: https://oeis.org/A379603
Background: https://github.com/lefttosolve2/open-math-agents/pull/303037
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace CarryStrip

def Small (w x : ℕ) := ∀ a < w, x/10^a%10 ≤ 3

theorem cap {w x : ℕ} (hd : Small w x)
    (j : ℕ) (hj : j ≤ w) : 3*(x%10^j)+1 ≤ 10^j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have b := hd j hj
    specialize ih (by omega)
    rw [Nat.mod_pow_succ, pow_succ]
    nlinarith only [ih,Nat.mul_le_mul_left (10^j) b]

theorem limit {w x : ℕ} (hd : Small w x) (h : x < 10^w) : 3*x+1 ≤ 10^w := by
  simpa only [Nat.mod_eq_of_lt h] using cap hd w le_rfl

theorem cut {w x : ℕ} (hd : Small w x) (s j : ℕ) (h : s+j ≤ w) :
    Small j (x/10^s%10^j) := by
  intro k hk
  rw [DecimalZeroBlock.column _ _ k (Nat.ModEq.of_dvd
    (show 10^(k+1) ∣ 10^j from pow_dvd_pow _ hk) (Nat.mod_modEq (x/10^s) (10^j)))]
  rw [Nat.div_div_eq_div_mul,←pow_add]
  exact hd _ (by omega)

/-- Split off a leading digit. This records the gaps between the four
closed intervals occupied by allowed decimal strings. -/
theorem gaps {i x : ℕ} (hi : 0 < i) (dx : Small i x) (hx : x < 10^i) :
    (30*x ≤ 4*10^i ∨ 2*10^i ≤ 10*x) ∧ (30*x ≤ 7*10^i ∨ 3*10^i ≤ 10*x) := by
  let p := 10^(i-1)
  have e : 10^i=p*10 := by unfold p;rw [←pow_succ,show i-1+1=i by omega]
  have a := cap dx (i-1) (by omega)
  change 3*(x%p)+1 ≤ p at a
  have u := Nat.mod_add_div x p
  have sm : x/p < 10 := (Nat.div_lt_iff_lt_mul (by unfold p;positivity)).mpr (by omega)
  have r := dx (i-1) (by omega)
  change x/p%10 ≤ 3 at r
  rw [Nat.mod_eq_of_lt sm] at r
  rcases (show x/p=0 ∨ x/p=1 ∨ x/p=2 ∨ x/p=3 by have z:=Nat.zero_le (x/p);omega)
    with f|f|f|f <;> rw [f] at u <;> omega

theorem first (i X W : ℕ) (hi : 2 ≤ i)
    (dx : Small i X) (dw : Small i W) (div : 10^i ∣ X+3*W+9) :
    X%10^i+3*(W%10^i)+9=10^i := by
  have dv : 10^i ∣ X%10^i+3*(W%10^i)+9 := by
    have a := Nat.mod_modEq X (10^i)
    have b := Nat.mod_modEq W (10^i)
    exact (((a.add (b.mul_left 3)).add_right 9).dvd_iff (dvd_refl _)).mpr div
  have side := cap dx i le_rfl
  have right := cap dw i le_rfl
  have hp : 100 ≤ 10^i := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hi
  obtain ⟨k,hk⟩ := dv
  rcases (show k=0 ∨ k=1 ∨ 2≤k by omega) with e|e|e
  · rw [e,mul_zero] at hk;omega
  · rw [e,mul_one] at hk;exact hk
  · have z := Nat.mul_le_mul_left (10^i) e;omega

/-- Only 0 and 3 can appear after the first two positions of X. -/
theorem digit_X (i X W : ℕ)
    (dx : Small i X) (dw : Small i W) (e : X+3*W+9=10^i)
    (a : ℕ) (j : 2 ≤ a) (k : a < i) :
    X/10^a%10=0 ∨ X/10^a%10=3 := by
  have eq (t : ℕ) (l : 2 ≤ t) (u : t ≤ i) :
      X%10^t+3*(W%10^t)+9=10^t :=
    first t X W l (fun d h => dx d (by omega)) (fun d h => dw d (by omega))
      (by rw [e];exact pow_dvd_pow _ u)
  have lo := eq a j (by omega)
  have tall := eq (a+1) (by omega) k
  rw [Nat.mod_pow_succ,Nat.mod_pow_succ,pow_succ] at tall
  have d : 10^a*(X/10^a%10+3*(W/10^a%10)+1)=10^a*10 := by
    nlinarith only [lo,tall]
  have t := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 10^a) d
  have f := dx a k
  omega

/-- The first carry entering the linear part is 1 or 2. -/
private theorem carry (i X W Y t : ℕ)
    (dx : Small i X) (dw : Small i W)
    (e : 10^i ∣ 50*X+Y+1+3*W)
    (small : 3*Y+1 ≤ 10^(t+1)) (p : t < i) :
    ∃ c : ℕ, (c=1 ∨ c=2) ∧
       50*(X%10^t)+Y+1+3*(W%10^(t+1))=10^(t+1)*c := by
  have base : 10^(t+1) ∣ 50*(X%10^t)+Y+1+3*(W%10^(t+1)) := by
    have a : 50*(X%10^t) ≡ 50*X [MOD 10^(t+1)] := by
      rw [pow_succ']
      have g := Nat.ModEq.mul_left' 10 ((Nat.mod_modEq X (10^t)).mul_left 5)
      simpa only [←mul_assoc,show (10:ℕ)*5=50 by decide] using g
    have b := Nat.mod_modEq W (10^(t+1))
    exact ((((a.add_right Y).add_right 1).add (b.mul_left 3)).dvd_iff (dvd_refl _)).mpr
      (dvd_trans (pow_dvd_pow _ p) e)
  obtain ⟨c,hc⟩ := base
  refine ⟨c,?_,hc⟩
  have m := cap dx t (by omega)
  have w := cap dw (t+1) p
  rw [pow_succ] at small w hc
  rcases (show c=0 ∨ c=1 ∨ c=2 ∨ 3≤c by omega) with z|z|z|z
  · rw [z,mul_zero] at hc;omega
  · exact Or.inl z
  · exact Or.inr z
  · have b := Nat.mul_le_mul_left (10^t*10) z;omega

private theorem append_column (X t : ℕ) :
    X%10^(t+1)=X%10^t+10^t*(X/10^t%10) := Nat.mod_pow_succ

/-- With coefficient 17, the carry cannot switch between 1 and 2. -/
private theorem edge (x y r s c d v z Y : ℕ)
    (xh : x ≤ 3) (yh : y ≤ 3) (rh : r ≤ 3)
    (hc : c=1 ∨ c=2) (hd : d=1 ∨ d=2) (vh : v ≤ 3)
    (first : x+10*y + 3*(r+10*s)+9=100)
    (next : 50*x+Y+1+3*z=100*c)
    (up : 5*y+3*v+c=10*d) :
    d=c ∧ ((c=1 ∧ y=0) ∨ (c=2 ∧ y=3)) := by
  have menu : y=0 ∨ y=3 ∨ (y=2 ∧ x=2) := by omega
  omega

private theorem next_carry (i X V W Y t c d : ℕ)
    (dx : Small i X) (dv : Small i V) (dw : Small i W)
    (e : X+3*V+9=10^i)
    (ht : 1 ≤ t) (ht' : t+1 < i) (hc : c=1 ∨ c=2) (hd : d=1 ∨ d=2)
    (a : 50*(X%10^t)+Y+1+3*(W%10^(t+1))=10^(t+1)*c)
    (b : 50*(X%10^(t+1))+Y+1+3*(W%10^(t+2))=10^(t+2)*d) :
    d=c ∧ ((c=1 ∧ X/10^t%10=0) ∨ (c=2 ∧ X/10^t%10=3)) := by
  have upd : 5*(X/10^t%10)+3*(W/10^(t+1)%10)+c=10*d := by
    rw [append_column X t,append_column W (t+1),pow_succ 10 (t+1)] at b
    rw [pow_succ 10 t] at a b ⊢
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<10^t*10)
    nlinarith only [a,b]
  have w := dw (t+1) ht'
  rcases (show t=1 ∨ 2≤t by omega) with h|h
  · subst t
    have f := first 2 X V (by decide) (fun u hu => dx u (by omega))
      (fun u hu => dv u (by omega)) (by rw [e];exact pow_dvd_pow _ (by omega))
    have x0 := dx 0 (by omega)
    have v0 := dv 0 (by omega)
    have x1 := dx 1 (by omega)
    rw [append_column X 1, append_column V 1] at f
    simp only [pow_zero,Nat.div_one] at x0 v0
    exact edge _ _ _ _ c d _ _ Y x0 x1 v0 hc hd w f a upd
  · have menu := digit_X i X V dx dv e t h (by omega)
    omega

/-- On the overlap, the digits below the leading digit of X are all
zeroes or all threes until the low part of width j-1 begins. -/
theorem run (i j X V W Y : ℕ) (hj : 2 ≤ j) (hi : j ≤ i)
    (dx : Small i X) (dv : Small i V) (dw : Small i W)
    (e : X+3*V+9=10^i) (ey : 3*Y+1 ≤ 10^j)
    (f : 10^i ∣ 50*X+Y+1+3*W) :
    let p := 10^(i-1)
    let u := X%10^(j-1)
    (50*(X%p)+Y+1+3*(W%10^i)=10^i ∧ X%p=u) ∨
    (50*(X%p)+Y+1+3*(W%10^i)=10^i*2 ∧ 30*(X%p)+10^j=10^i+30*u) := by
  intro p u
  have all (t : ℕ) (l : j ≤ t+1) (s : t < i) :
      (50*(X%10^t)+Y+1+3*(W%10^(t+1))=10^(t+1) ∧ X%10^t=u) ∨
      (50*(X%10^t)+Y+1+3*(W%10^(t+1))=10^(t+1)*2 ∧
        30*(X%10^t)+10^j=10^(t+1)+30*u) := by
    induction t with
    | zero => omega
    | succ t ih =>
      obtain ⟨d,hd,b⟩ := carry i X W Y (t+1) dx dw f
        (ey.trans (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) l)) s
      by_cases base : j=t+2
      · have e0 : u=X%10^(t+1) := by unfold u;rw [show j-1=t+1 by omega]
        rcases hd with rfl|rfl
        · exact Or.inl ⟨by simpa only [mul_one] using b,e0.symm⟩
        · exact Or.inr ⟨b,by rw [base,e0,add_comm]⟩
      rcases ih (by omega) (by omega) with ⟨a,r⟩|⟨a,r⟩
      · have c := next_carry i X V W Y t 1 d dx dv dw e (by omega) s
          (Or.inl rfl) hd (by simpa only [mul_one] using a) b
        have td : d=1 := c.1
        have digit : X/10^t%10=0 := by omega
        refine Or.inl ⟨by simpa only [td,mul_one] using b,?_⟩
        rw [append_column X t,digit,mul_zero,add_zero,r]
      · have c := next_carry i X V W Y t 2 d dx dv dw e (by omega) s (Or.inr rfl) hd a b
        have td : d=2 := c.1
        have digit : X/10^t%10=3 := by omega
        refine Or.inr ⟨by simpa only [td] using b,?_⟩
        rw [append_column X t,digit,pow_succ 10 (t+1),pow_succ 10 t]
        rw [pow_succ 10 t] at r
        omega
  have last := all (i-1) (by omega) (by omega)
  rw [show i-1+1=i by omega] at last
  exact last

/-- A short ordinary integer D measures the error in 30 Z.
With carry 1, D is a multiple of 3. With carry 2 the sign reverses
and the leading coefficient belongs to a single class modulo 9. -/
theorem dichotomy (i j Z X Y V W q : ℕ) (hj : 2 ≤ j) (hi : j ≤ i)
    (dx : Small i X) (dv : Small i V) (dw : Small i W)
    (hx : X < 10^i) (hv : V < 10^i) (hw : W < 10^i)
    (ey : 3*Y+1 ≤ 10^j) (ez : Z=X+10^i*Y)
    (e : 9+(50*10^i+1)*Z+3*(V+10^i*W)=3*q*(10^i)^2) :
    q ≤ 6*10^j ∧
      ((∃ L D : ℕ, 30*Z=L*10^i+D ∧ D ≤ 10^j ∧ 3 ∣ D) ∨
       (∃ L D : ℕ, 30*Z+D=L*10^i ∧ 1 ≤ D ∧ D ≤ 10^j ∧
        L%9=7 ∧ L ≤ 11*10^j)) := by
  let T := 10^i
  let A := 10^j
  have pt : 0 < T := by unfold T;positivity
  have pa : 100 ≤ A := Nat.pow_le_pow_right (by decide : (0:ℕ)<10) hj
  have ev : T ∣ X+3*V+9 := by
    have t : T ∣ 9+(50*T+1)*Z+3*(V+T*W) := by
      rw [show 9+(50*T+1)*Z+3*(V+T*W)=3*q*T^2 from e]
      exact dvd_mul_of_dvd_right (dvd_pow_self T (by decide : 2≠0)) _
    have g : 9+(50*T+1)*Z+3*(V+T*W)=X+3*V+9+T*(50*Z+Y+3*W) := by
      change Z=X+T*Y at ez
      linear_combination ez
    rw [g] at t
    simpa only [Nat.add_sub_cancel] using Nat.dvd_sub t (dvd_mul_right T (50*Z+Y+3*W))
  have base := first i X V (by omega) dx dv ev
  rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hv] at base
  change X+3*V+9=T at base
  have loop : 50*X+Y+1+3*W+50*Y*T=3*q*T := by
    apply Nat.eq_of_mul_eq_mul_left pt
    change 9+(50*T+1)*Z+3*(V+T*W)=3*q*T^2 at e
    change Z=X+T*Y at ez
    linear_combination e - (50*T+1)*ez - base
  have f : T ∣ 50*X+Y+1+3*W := by
    have u : T ∣ 50*X+Y+1+3*W+50*Y*T := by rw [loop]; exact dvd_mul_left _ _
    simpa only [Nat.add_sub_cancel] using Nat.dvd_sub u (dvd_mul_left T (50*Y))
  let d := X/10^(i-1)
  let p := 10^(i-1)
  let u := X%10^(j-1)
  have pow : T=p*10 := by unfold T p;rw [← pow_succ,show i-1+1=i by omega]
  have row : X=X%p+p*d := (Nat.mod_add_div X p).symm
  have d3 : d ≤ 3 := by
    have t : d < 10 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
      change X < T at hx;omega)
    have m : d%10 ≤ 3 := dx (i-1) (by omega)
    rwa [Nat.mod_eq_of_lt t] at m
  have ud : 30*u < A := by
    have a := cap dx (j-1) (by omega)
    have b : A=10^(j-1)*10 := by unfold A;rw [←pow_succ,show j-1+1=j by omega]
    unfold u
    omega
  have out := run i j X V W Y hj hi dx dv dw base ey f
  dsimp only at out
  rw [Nat.mod_eq_of_lt hw] at out
  have lead (s : ℕ) (hp : 50*(X%p)+Y+1+3*W=T*s) : 3*q=50*Y+5*d+s := by
    apply Nat.eq_of_mul_eq_mul_right pt
    rw [pow] at loop hp ⊢
    linear_combination loop.symm + 50*row + hp
  have z : 30*Z=(30*Y+3*d)*T+30*(X%p) := by
    change Z=X+T*Y at ez
    rw [pow] at ez ⊢
    linear_combination 30*ez+30*row
  change 3*Y+1 ≤ A at ey
  rcases out with ⟨r,k⟩|⟨r,k⟩
  · have s := lead 1 (by simpa only [mul_one] using r)
    change X%p=u at k
    rw [k] at z
    exact ⟨by change q ≤ 6*A;omega,Or.inl ⟨_,30*u,z,ud.le,by omega⟩⟩
  · have s := lead 2 r
    change 30*(X%p)+A=T+30*u at k
    refine ⟨by change q ≤ 6*A;omega,Or.inr ⟨30*Y+3*d+1,A-30*u,?_,by omega,
      by change A-30*u ≤ A;omega,by omega,by change _ ≤ 11*A;omega⟩⟩
    change 30*Z+(A-30*u)=(30*Y+3*d+1)*T
    rw [add_mul _ 1,one_mul]
    omega

#print axioms dichotomy

end CarryStrip
