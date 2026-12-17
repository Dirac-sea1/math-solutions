import CarryStrip

/-!
# The bottom four digits of the 89 branch of OEIS A379603

If n=3i+j with i>j, the short carries restrict the quotient to
four possibilities. Three low columns already require Y to have at
least three places. The fourth column selects a single quotient.
The finite checks use kernel reduction and the preceding lemmas
prove that they exhaust all allowed digits.
Source: https://oeis.org/A379603
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace CarryStrip

private def words : ℕ → List ℕ
  | 0 => [0]
  | t+1 => (words t).flatMap fun x => [x,x+10^t,x+2*10^t,x+3*10^t]

def pass : ℕ → ℕ → Bool
  | 0, _ => true
  | t+1, x => x%10 ≤ 3 && pass t (x/10)

private theorem hit {n x : ℕ} (d : Small n x) (k : ℕ) (lk : k ≤ n) :
    x%10^k ∈ words k := by
  induction k with
  | zero => simp [Nat.mod_one,words]
  | succ k ih =>
    rw [words,Nat.mod_pow_succ]
    apply List.mem_flatMap.mpr
    refine ⟨_,ih (by omega),?_⟩
    have j := d k lk
    rcases (show x/10^k%10=0 ∨ x/10^k%10=1 ∨ x/10^k%10=2 ∨ x/10^k%10=3 by omega)
      with g|g|g|g <;> rw [g] <;> simp [mul_comm]

theorem accepts {k x : ℕ} (d : Small k x) : pass k x=true := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have l := d 0 (by omega)
    rw [pow_zero,Nat.div_one] at l
    have small : Small k (x/10) := by
      intro i hi
      rw [Nat.div_div_eq_div_mul,←pow_succ']
      exact d (i+1) (by omega)
    simp [pass,l,ih small]

def third (N x : ℕ) := (N-(x*((2*N+1)/3))%N)%N

theorem recover {N x u : ℕ} (p : 0<N) (md : N%3=1)
    (e : x+3*u ≡ 0 [MOD N]) : third N x=u%N := by
  let b := (2*N+1)/3
  have inv : 3*b=2*N+1 := by unfold b;omega
  have g : x*b+u ≡ 0 [MOD N] := by
    have h := e.mul_right b
    rw [show (x+3*u)*b=x*b+u+2*u*N by
      linear_combination u*inv,zero_mul] at h
    rw [Nat.ModEq,Nat.add_mul_mod_self_right] at h;exact h
  let a := x*b%N
  have u0 : a+u%N ≡ 0 [MOD N] :=
    ((Nat.mod_modEq (x*b) N).add (Nat.mod_modEq u N)).trans g
  have a0 : a ≤ N := (Nat.mod_lt _ p).le
  have z : a+(N-a) ≡ 0 [MOD N] := by
    rw [Nat.add_sub_of_le a0]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl N)
  have c := Nat.ModEq.add_left_cancel' a (z.trans u0.symm)
  rw [Nat.ModEq,Nat.mod_mod] at c
  exact c

private def okRight (k x y : ℕ) :=
  pass k (third (10^k) (50*x+y+1))

private def okHigh (k x y r : ℕ) :=
  pass k (third (10^k) (75*x^2+50*y+r))

private def test (k : ℕ) :=
  (words k).all fun x =>
    !pass k (third (10^k) (x+9)) || (words k).all fun y =>
      !okRight k x y || [1,2,16,17].all fun r =>
        !okHigh k x y r || (200 ≤ y && (k=3 || (r=1 && y%100=0 && x%10=2)))

set_option maxHeartbeats 5000000 in
private theorem test3 : test 3=true := by decide +kernel

set_option maxHeartbeats 12000000 in
private theorem test4 : test 4=true := by decide +kernel

private theorem compatible {k i : ℕ} (ki : k ≤ i) {x v a : ℕ} (d : Small i v)
    (e : a+3*v ≡ 0 [MOD 10^i]) (m : x ≡ a [MOD 10^k]) :
    pass k (third (10^k) x)=true := by
  have t : 10^k%3=1 :=
    (show 10^k%3=1^k%3 from Nat.ModEq.pow k (by decide : 10 ≡ 1 [MOD 3])).trans
      (by rw [one_pow];decide)
  have eq := (m.add_right (3*v)).trans (Nat.ModEq.of_dvd (pow_dvd_pow _ ki) e)
  rw [recover (by positivity) t eq]
  apply accepts
  simpa only [pow_zero,Nat.div_one] using cut d 0 k (by omega)

private theorem eliminate {k i X Y V W H R : ℕ} (cert : test k=true) (ki : k ≤ i)
    (dx : Small i X) (dy : Small i Y) (dv : Small i V) (dw : Small i W) (dh : Small i H)
    (ep : X+9+3*V ≡ 0 [MOD 10^i])
    (ew : 50*X+Y+1+3*W ≡ 0 [MOD 10^i])
    (eh : 75*X^2+50*Y+R+3*H ≡ 0 [MOD 10^i]) (s : R=1 ∨ R=2 ∨ R=16 ∨ R=17) :
    200 ≤ Y%10^k ∧ (k=3 ∨ (R=1 ∧ Y%10^k%100=0 ∧ X%10^k%10=2)) := by
  have xm := Nat.mod_modEq X (10^k)
  have ym := Nat.mod_modEq Y (10^k)
  have cs := List.all_eq_true.mp cert _ (hit dx k ki)
  have f := compatible ki dv ep (xm.add_right 9)
  simp only [f,Bool.not_true,Bool.false_or] at cs
  have g := List.all_eq_true.mp cs _ (hit dy k ki)
  have p : okRight k (X%10^k) (Y%10^k)=true :=
    compatible ki dw ew (((xm.mul_left 50).add ym).add_right 1)
  simp only [p,Bool.not_true,Bool.false_or] at g
  have z := List.all_eq_true.mp g R (by simpa using s)
  have a : okHigh k (X%10^k) (Y%10^k) R=true :=
    compatible ki dh eh ((((xm.pow 2).mul_left 75).add (ym.mul_left 50)).add_right R)
  simpa [a,and_assoc] using z

private theorem carry_size (Y q A : ℕ) (ha : 3*Y+1 ≤ A) (hq : 3*q=50*Y+1) :
    q ≤ 6*A := by omega

private theorem factor (d : ℕ) (h : 5*d+1=1) : d=0 := by omega

private theorem reject (d : ℕ) (h : 5*d+2=1) : False := by omega

private theorem constrained {i j X Y Z V W H q : ℕ} (hj : 2 ≤ j) (hi : j < i)
    (ey : 3*Y+1 ≤ 10^j) (ez : Z=X+10^i*Y) (top : 10^i ∣ 25*Z^2+q+H)
    (dx : Small i X) (dy : Small i Y) (dv : Small i V) (dw : Small i W) (dh : Small i H)
    (ep : X+9+3*V ≡ 0 [MOD 10^i])
    (ew : 50*X+Y+1+3*W ≡ 0 [MOD 10^i])
    (R : ℕ) (m : R=1 ∨ R=2 ∨ R=16 ∨ R=17) (eR : 3*q=50*Y+R) :
    4 ≤ i ∧ R=1 ∧ Y%100=0 ∧ X%10=2 := by
  let T := 10^i
  have eh : 75*X^2+50*Y+R+3*H ≡ 0 [MOD T] := by
    have z : Z ≡ X [MOD T] := by
      change Z=X+T*Y at ez
      rw [ez,Nat.ModEq,Nat.add_mul_mod_self_left]
    have t := ((((z.symm.pow 2).mul_left 25).add_right q).add_right H).trans
      (Nat.modEq_zero_iff_dvd.mpr top)
    have w := t.mul_left 3
    rw [show 75*X^2+50*Y+R+3*H=3*(25*X^2+q+H) by
      linear_combination eR.symm]
    simpa only [mul_zero] using w
  have i4 : 4 ≤ i := by
    have a3 := (eliminate test3 (by omega : 3 ≤ i) dx dy dv dw dh ep ew eh m).1
    by_contra! bad
    rw [show j=2 by omega] at ey
    have lt : 200 ≤ Y := a3.trans (Nat.mod_le _ _)
    change 3*Y+1 ≤ 100 at ey
    omega
  have a4 := (eliminate test4 i4 dx dy dv dw dh ep ew eh m).2
  rw [Nat.mod_mod_of_dvd Y (by decide : 100 ∣ (10:ℕ)^4),
    Nat.mod_mod_of_dvd X (by decide : 10 ∣ (10:ℕ)^4)] at a4
  exact ⟨i4,a4.resolve_left (by decide)⟩

theorem restriction (i j Z X Y V W q : ℕ) (hj : 2 ≤ j) (hi : j < i)
    (dx : Small i X) (dv : Small i V) (dw : Small i W)
    (hx : X < 10^i) (hv : V < 10^i) (hw : W < 10^i)
    (ey : 3*Y+1 ≤ 10^j) (ez : Z=X+10^i*Y)
    (e : 9+(50*10^i+1)*Z+3*(V+10^i*W)=3*q*(10^i)^2) :
    (H : ℕ) → Small i H → Small i Y →
    10^i ∣ 25*Z^2+q+H →
    4 ≤ i ∧ q ≤ 6*10^j ∧ Y%100=0 ∧ X%10=2 ∧
    X+3*V+9=10^i ∧ 50*X+Y+1+3*W=10^i ∧ X<10^(j-1) := by
  intro H dh dy top
  let T := 10^i
  have pt : 0 < T := by unfold T;positivity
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
  have out := run i j X V W Y hj hi.le dx dv dw base ey f
  dsimp only at out
  rw [Nat.mod_eq_of_lt hw] at out
  have lead (s : ℕ) (hp : 50*(X%p)+Y+1+3*W=T*s) : 3*q=50*Y+5*d+s := by
    apply Nat.eq_of_mul_eq_mul_right pt
    rw [pow] at loop hp ⊢
    linear_combination loop.symm + 50*row + hp
  have firstdig : d=0 ∨ d=3 := by
    have x := digit_X i X V dx dv base (i-1) (by omega) (by omega)
    change d%10=0 ∨ d%10=3 at x
    rwa [Nat.mod_eq_of_lt (show d<10 by omega)] at x
  have ep : X+9+3*V ≡ 0 [MOD T] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [show X+9+3*V=T by omega])
  have ew := Nat.modEq_zero_iff_dvd.mpr f
  have filter := constrained (q:=q) hj hi ey ez top dx dy dv dw dh ep ew
  rcases out with ⟨r,k⟩|⟨r,k⟩
  · have s := lead 1 (by simpa only [mul_one] using r)
    rw [add_assoc] at s
    have sel : 5*d+1=1 ∨ 5*d+1=2 ∨ 5*d+1=16 ∨ 5*d+1=17 := by
      rcases firstdig with l|l <;> rw [l] <;> decide
    obtain ⟨i4,e1,yr,xr⟩ := filter (5*d+1) sel s
    rw [factor d e1,mul_zero,add_zero] at row
    rw [e1] at s
    change X%p=u at k
    change 50*(X%p)+Y+1+3*W=T at r
    have small : u < 10^(j-1) := Nat.mod_lt _ (by positivity)
    exact ⟨i4,carry_size Y q _ ey s,yr,xr,base,by rwa [←row] at r,
      (row.trans k).trans_lt small⟩
  · have s := lead 2 r
    rw [add_assoc] at s
    have sel : 5*d+2=1 ∨ 5*d+2=2 ∨ 5*d+2=16 ∨ 5*d+2=17 := by
      rcases firstdig with l|l <;> rw [l] <;> decide
    have t := filter (5*d+2) sel s
    exact (reject d t.2.1).elim

#print axioms restriction

end CarryStrip
