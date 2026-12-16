import Mathlib

/-!
# A zero-block exclusion for OEIS A379603

For the three restricted-digit equations from PR 303037, any run of i
zeroes immediately above the last i digits forces n ≥ 3*i+2.
The argument is uniform in the length. It leaves shorter runs and the
words without such a run open.

The initial rigidity argument is reproduced from our submitted file so
this file is independent of the upstream checkout. The low-column idea
in that file also cites note 1496953 by manolosake.
Sources: https://oeis.org/A379603
https://github.com/lefttosolve2/open-math-agents/pull/303037
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace DecimalZeroBlock

theorem column (a b i : ℕ) (h : a ≡ b [MOD 10^(i+1)]) :
    a / 10^i % 10 = b / 10^i % 10 := by
  rw [← Nat.mod_mul_right_div_self a (10^i) 10, ← Nat.mod_mul_right_div_self b (10^i) 10,
      ← pow_succ]
  exact congrArg (· / 10^i) h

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

private theorem tail {w D : ℕ} (hd : ∀ i < w, D / 10^i % 10 ≤ 3)
    (j : ℕ) (hj : j ≤ w) : 3*(D % 10^j)+1 ≤ 10^j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have b := hd j hj
    specialize ih (by omega)
    rw [Nat.mod_pow_succ, pow_succ]
    have c := Nat.mul_le_mul_left (10^j) b
    nlinarith only [ih,c]

/-- If the upper half of a 2i-place suffix vanishes, its lower
half must start with 3, and exactly three carries leave the square. -/
private theorem scale_three (T u c d v : ℕ) (t : 10 ≤ T) (cap : 3*u+1 ≤ T)
    (top : 30*u+10 ≤ 4*T ∨ (6*T ≤ 30*u ∧ 30*u+10 ≤ 7*T) ∨ 3*T ≤ 10*u)
    (low : 3*v+1 ≤ T^2) (h1 : 13 ≤ c) (h2 : c ≤ 17)
    (h3 : 2 ≤ d) (h4 : d ≤ 3)
    (div : T^2 ∣ 25*u^2+c*u+d+v) :
    3*T ≤ 10*u ∧ 25*u^2+c*u+d+v=3*T^2 := by
  let F := 25*u^2+c*u+d+v
  have big : 10*T ≤ T^2 := by nlinarith only [Nat.mul_le_mul_right T t]
  have bound := Nat.mul_le_mul_right u h2
  have lower := Nat.mul_le_mul_right u h1
  have pos : 0 < F := by unfold F; omega
  obtain ⟨k,e⟩ := div
  change F = T^2*k at e
  have step (a : ℕ) (l : a*T^2 < F) : a+1 ≤ k := by
    by_contra! b
    have w := Nat.mul_le_mul_left (T^2) (show k ≤ a by omega)
    rw [mul_comm (T^2) a] at w
    omega
  have inc (a : ℕ) (p : a ≤ k) : a*T^2 ≤ F := by
    rw [e, mul_comm]; exact Nat.mul_le_mul_left _ p
  rcases top with l|⟨x,y⟩|z
  · have b : F < T^2 := by
      unfold F
      nlinarith only [Nat.pow_le_pow_left l 2,big,bound,low,cap,t,h4]
    exact ((inc 1 (step 0 (by simpa using pos))).not_gt (by simpa using b)).elim
  · have a : T^2 < F := by
      unfold F
      nlinarith only [Nat.pow_le_pow_left x 2,lower,h3,Nat.zero_le v,Nat.zero_le u]
    have b : F < 2*T^2 := by
      unfold F
      nlinarith only [Nat.pow_le_pow_left y 2,big,bound,low,cap,t,h4]
    exact ((inc 2 (step 1 (by simpa using a))).not_gt b).elim
  · have a : 2*T^2 < F := by
      unfold F
      nlinarith only [Nat.pow_le_pow_left z 2,lower,h3,Nat.zero_le v,Nat.zero_le u,
        Nat.zero_le (T^2)]
    have b : F < 4*T^2 := by
      unfold F
      nlinarith only [Nat.pow_le_pow_left cap 2,big,bound,low,cap,t,h4]
    have h : k=3 := by
      have lp := step 2 a
      by_contra! bad
      exact (inc 4 (by omega)).not_gt b
    refine ⟨z,?_⟩
    change F=_
    rw [e,h,mul_comm]

private theorem residual_bound (T u c d v D P : ℕ) (t : 10 ≤ T)
    (cap : 3*u+1 ≤ T) (upper : 3*T ≤ 10*u)
    (h1 : 13 ≤ c) (h2 : c ≤ 17) (h4 : d ≤ 3)
    (eq : 25*u^2+c*u+d+v=3*T^2)
    (he : 3*(u+D)+1=T) (p1 : P ≤ D) (p2 : 3*D ≤ 10*P) (pos : 1 ≤ P) :
    2*T^2+120*(P*T) ≤ 9*v ∧ 9*v ≤ 2*T^2+600*(P*T) := by
  have f : 9*v+(25+9*d)+3*c*T=2*T^2+50*T+3*c+9*D*(25*(u+D+u)+c) := by
    rw [← he] at eq ⊢
    nlinarith only [eq]
  have g : 15*T ≤ 25*(u+D+u)+c := by omega
  have h : 25*(u+D+u)+c ≤ 19*T := by omega
  have a := Nat.mul_le_mul p1 g
  have b := Nat.mul_le_mul p2 h
  have l := Nat.mul_le_mul_right T h1
  have m := Nat.mul_le_mul_right T h2
  have cp := Nat.mul_le_mul_right T pos
  constructor <;> nlinarith only [f,a,b,l,m,cp,t,h1,h2,h4]

/-- A full run of i zero digits following i low digits leaves no
choice in those low digits. This statement holds at every scale. -/
theorem rigidity (i u v c d : ℕ) (hi : 0 < i) (hu : u < 10^i)
    (du : ∀ j < i, u/10^j%10 ≤ 3) (hv : v < 10^(2*i))
    (dv : ∀ j < 2*i, v/10^j%10 ≤ 3)
    (h1 : 13 ≤ c) (h2 : c ≤ 17) (h3 : 2 ≤ d) (h4 : d ≤ 3)
    (div : 10^(2*i) ∣ 25*u^2+c*u+d+v) :
    3*u+1=10^i ∧ 25*u^2+c*u+d+v=3*10^(2*i) := by
  let T := 10^i
  have t : 10 ≤ T := Nat.pow_le_pow_right (by decide : (0:ℕ)<10) hi
  have ct := tail du i le_rfl
  rw [Nat.mod_eq_of_lt hu] at ct
  change 3*u+1 ≤ T at ct
  have cv := tail dv (2*i) le_rfl
  rw [Nat.mod_eq_of_lt hv] at cv
  have tw : 10^(2*i)=T^2 := by unfold T; rw [mul_comm 2 i,pow_mul]
  rw [tw] at cv div ⊢
  have top : 30*u+10 ≤ 4*T ∨ (6*T ≤ 30*u ∧ 30*u+10 ≤ 7*T) ∨ 3*T ≤ 10*u := by
    let p := 10^(i-1)
    have h : T=p*10 := by unfold T p; rw [← pow_succ, show i-1+1=i by omega]
    have small : u/p < 10 := (Nat.div_lt_iff_lt_mul (by unfold p; positivity)).mpr
      (by change u < T at hu; omega)
    have start := du (i-1) (by omega)
    change u/p%10 ≤ 3 at start
    rw [Nat.mod_eq_of_lt small] at start
    have q := Nat.mod_add_div u p
    have r := tail du (i-1) (by omega)
    change 3*(u%p)+1 ≤ p at r
    have menu : u/p=0 ∨ u/p=1 ∨ u/p=2 ∨ u/p=3 := by have nn := Nat.zero_le (u/p); omega
    rcases menu with e|e|e|e <;> rw [e] at q <;> omega
  obtain ⟨high,number⟩ := scale_three T u c d v t ct top cv h1 h2 h3 h4 div
  refine ⟨?_,number⟩
  have mod3 : T%3=1 := by
    have h := Nat.ModEq.pow i (by decide : 10 ≡ 1 [MOD 3])
    exact (show 10^i%3=1^i%3 from h).trans (by rw [one_pow]; decide)
  let D := T/3-u
  have e : 3*(u+D)+1=T := by unfold D; omega
  by_cases z : D=0
  · change 3*u+1=T; omega
  have bound : D < 10^(i-1) := by
    have eq : T=10^(i-1)*10 := by unfold T; rw [← pow_succ,show i-1+1=i by omega]
    omega
  let k := Nat.log 10 D
  let P := 10^k
  have hk : k < i-1 := Nat.log_lt_of_lt_pow z bound
  have p1 : P ≤ D := Nat.pow_log_le_self 10 z
  have p2 : 3*D ≤ 10*P := by
    have h := tail (fun j (hj : j < i) => threes e du hj) (k+1) (by omega)
    rw [Nat.mod_eq_of_lt (show D < 10^(k+1) from Nat.lt_pow_succ_log_self (by decide) D),
      pow_succ'] at h
    change 3*D+1 ≤ 10*P at h
    omega
  obtain ⟨l,r⟩ := residual_bound T u c d v D P t ct high h1 h2 h4 number e p1 p2
    (Nat.one_le_pow _ _ (by decide : 0 < (10:ℕ)))
  let Z := 10^(i-k-2)
  let R := 100*(P*T)
  have rp : 0 < R := by unfold R P T; positivity
  have hr : R = 10^(i+k+2) := by
    change 10^2*(10^k*10^i) = (10:ℕ)^(i+k+2)
    rw [← pow_add,← pow_add,show 2+(k+i) = i+k+2 by omega]
  have rz : T^2=R*Z := by
    rw [← tw,hr]
    unfold Z
    rw [← pow_add,show i+k+2+(i-k-2)=2*i by omega]
  have hz : Z%9=1 := by
    have h := Nat.ModEq.pow (i-k-2) (by decide : 10 ≡ 1 [MOD 9])
    exact (show Z%9=1^(i-k-2)%9 from h).trans (by rw [one_pow]; decide)
  obtain ⟨a,ha⟩ : ∃ a, Z = 9*a+1 := ⟨Z/9, by omega⟩
  have eq : T^2=9*(R*a)+R := by rw [rz,ha]; ring
  have defR : R=100*(P*T) := rfl
  have rem := tail dv (i+k+2) (by omega)
  rw [← hr] at rem
  have hiq : v/R=2*a := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_assoc,mul_comm a R]; omega
    · rw [add_mul,one_mul,mul_assoc,mul_comm a R]; omega
  have qr := Nat.mod_add_div v R
  rw [hiq,show R*(2*a)=2*(R*a) by ring] at qr
  omega


/-- The leading digit is in 0..3, and the rest of the word is at most
one third of the next lower power of ten. -/
private theorem breaks (j x : ℕ) (hj : 0 < j) (hx : x < 10^j)
    (dx : ∀ i < j, x / 10^i % 10 ≤ 3) :
    3*x ≤ 10^j ∧ (30*x ≤ 10^j ∨ 10^j ≤ 10*x) ∧
      (30*x ≤ 7*10^j ∨ 3*10^j ≤ 10*x) := by
  have limit := tail dx j le_rfl
  rw [Nat.mod_eq_of_lt hx] at limit
  let p := 10^(j-1)
  have h : 10^j=p*10 := by unfold p; rw [← pow_succ, show j-1+1=j by omega]
  have r := tail dx (j-1) (by omega)
  change 3*(x%p)+1 ≤ p at r
  have q := Nat.mod_add_div x p
  have a : x/p=0 → 30*x ≤ 10^j := by
    intro g
    rw [g,mul_zero] at q
    omega
  have b : x/p≤2 → 30*x ≤ 7*10^j := by
    intro g
    have l := Nat.mul_le_mul_left p g
    omega
  have y : 1 ≤ x/p → 10^j ≤ 10*x := by
    intro g
    have l := Nat.mul_le_mul_left p g
    omega
  have z : 3 ≤ x/p → 3*10^j ≤ 10*x := by
    intro g
    have l := Nat.mul_le_mul_left p g
    omega
  have x0 := Nat.zero_le (x/p)
  omega

private def Bands (z A : ℕ) : Prop :=
    (10300*A ≤ 100000*z ∧ 100000*z ≤ 10340*A) ∨
    (12100*A ≤ 100000*z ∧ 100000*z ≤ 12340*A) ∨
    (30100*A ≤ 100000*z ∧ 100000*z ≤ 30340*A) ∨
    (32040*A ≤ 100000*z ∧ 100000*z ≤ 32190*A) ∨
    (32225*A ≤ 100000*z ∧ 100000*z ≤ 32250*A)

/-- The last quotient has two separated intervals because v cannot
start strictly between 0.03334 and 0.1 times its scale. -/
private theorem leading (n z v c d k : ℕ) (hn : 10 < n)
    (hz : z < 10^n) (dz : ∀ i < n, z / 10^i % 10 ≤ 3)
    (hv : v < 10^(2*n-1)) (dv : ∀ i < 2*n-1, v / 10^i % 10 ≤ 3)
    (hc : c ≤ 17) (hd : d ≤ 3) (hk : k=3 ∨ k=4 ∨ k=23 ∨ k=26)
    (eq : 25*z^2+c*z+d+v=k*10^(2*n-1)) :
    Bands z (10^n) := by
  let A := 10^n
  let P := 10^(2*n-1)
  have ap : A^2=10*P := by
    unfold A P
    rw [← pow_mul,mul_comm n 2,← pow_succ',show 2*n-1+1=2*n by omega]
  have big : 100000000000 ≤ A :=
    Nat.pow_le_pow_right (by decide : (0:ℕ)<10) hn
  have scale : 100000000000*A ≤ A^2 := by
    rw [sq]; exact Nat.mul_le_mul_right A big
  have small : c*z ≤ 17*A := Nat.mul_le_mul hc (le_of_lt hz)
  obtain ⟨vb,vh,_⟩ := breaks _ v (by omega) hv dv
  change 3*v ≤ P at vb
  change 30*v ≤ P ∨ P ≤ 10*v at vh
  change 25*z^2+c*z+d+v=k*P at eq
  have lo (p : ℕ) (h : p^2*A^2 ≤ 100000^2*z^2) : p*A ≤ 100000*z := by
    rw [← mul_pow,← mul_pow] at h
    exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp h
  have hi (p : ℕ) (h : 100000^2*z^2 ≤ p^2*A^2) : 100000*z ≤ p*A := by
    rw [← mul_pow,← mul_pow] at h
    exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp h
  have trim (t : ℕ) (tl : 10*t*A ≤ 1000*z) (tu : 1000*z < (10*t+10)*A) :
      100000*z ≤ (1000*t+340)*A := by
    let D := 10^(n-3)
    have e : A=D*1000 := by unfold A D; rw [show (1000:ℕ)=10^3 by decide,← pow_add,
      show n-3+3=n by omega]
    have dp : 0 < D := by unfold D; positivity
    have l : 10*t ≤ z/D := (Nat.le_div_iff_mul_le dp).mpr (by rw [e] at tl; nlinarith only [tl])
    have u : z/D < 10*t+10 := (Nat.div_lt_iff_lt_mul dp).mpr (by rw [e] at tu; nlinarith only [tu])
    have dd : z/D%10 ≤ 3 := dz (n-3) (by omega)
    have lq : z/D ≤ 10*t+3 := by omega
    have ub := Nat.mul_le_mul_left D lq
    have endd := tail dz (n-3) (by omega)
    change 3*(z%D)+1 ≤ D at endd
    rw [e]
    nlinarith only [ub, Nat.mod_add_div z D, endd]
  change Bands z A
  rcases hk with rfl | rfl | rfl | rfl
  · have l := lo 10300 (by norm_num; omega)
    have u := hi 10990 (by norm_num; omega)
    exact Or.inl ⟨l,trim 10 (by omega) (by omega)⟩
  · have l := lo 12100 (by norm_num; omega)
    have u := hi 12690 (by norm_num; omega)
    exact Or.inr (Or.inl ⟨l,trim 12 (by omega) (by omega)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨lo 30100 (by norm_num; omega),hi 30340 (by norm_num; omega)⟩))
  · right; right; right
    rcases vh with vlow|vhigh
    · exact Or.inr ⟨lo 32225 (by norm_num; omega),hi 32250 (by norm_num; omega)⟩
    · exact Or.inl ⟨lo 32040 (by norm_num; omega),hi 32190 (by norm_num; omega)⟩

/-- The only multiple of three that could lie near the sum in the
two tight ranges is ruled out by a gap in the leading digit of W. -/
private theorem obstruction (B z X q A : ℕ) (bp : 0 < B) (qp : 1 ≤ q)
    (small : X ≤ B) (splitX : 10*X ≤ 7*B ∨ 9*B ≤ 10*X)
    (l : 100000*z+2000*X ≤ 6000*(q*B)+20*B)
    (u : 6000*(q*B) ≤ 100000*z+2000*X+20*B)
    (sizes : 10*A ≤ B ∨ A=B ∨ A=10*B)
    (bands : Bands z A) : False := by
  have skip (t : ℕ) (a : 6000*(t*B)+20*B < 100000*z)
      (b : 100000*z+2020*B < 6000*(t*B)+6000*B) : False := by
    by_cases h : q ≤ t
    · have w := Nat.mul_le_mul_right B h; omega
    · have w := Nat.mul_le_mul_right B (show t+1 ≤ q by omega)
      rw [add_mul,one_mul] at w
      omega
  have gap (t : ℕ) (a : 6000*(t*B) < 100000*z+1780*B)
      (b : 100000*z+1420*B < 6000*(t*B)) : False := by
    rcases lt_trichotomy q t with h|h|h
    · have w := Nat.mul_le_mul_right B (show q+1 ≤ t by omega)
      rw [add_mul,one_mul] at w
      omega
    · subst q; omega
    · have w := Nat.mul_le_mul_right B (show t+1 ≤ q by omega)
      rw [add_mul,one_mul] at w
      omega
  unfold Bands at bands
  rcases sizes with h|h|h
  · have w := Nat.mul_le_mul_right B qp
    omega
  · rcases bands with g|g|g|g|g
    · exact gap 2 (by omega) (by omega)
    · exact skip 2 (by omega) (by omega)
    · exact skip 5 (by omega) (by omega)
    · exact skip 5 (by omega) (by omega)
    · exact skip 5 (by omega) (by omega)
  · rcases bands with g|g|g|g|g
    · exact skip 17 (by omega) (by omega)
    · exact skip 20 (by omega) (by omega)
    · exact skip 50 (by omega) (by omega)
    · exact skip 53 (by omega) (by omega)
    · exact gap 54 (by omega) (by omega)

/-- Once the suffix forces 3u+1=T, the middle block of the
quadratic becomes linear in Z. -/
private theorem middle (z v u U Z W c d : ℕ) (pos : 0 < U)
    (uz : z=u+U*Z) (vw : W=v/U%U)
    (low : 25*u^2+c*u+d+v%U=3*U)
    (root : U*U ∣ 25*z^2+c*z+d+v) :
    ∃ q : ℕ, 1 ≤ q ∧ 3+(50*u+c)*Z+W=q*U := by
  let L := 3+(50*u+c)*Z+W
  let H := 25*Z^2+v/U/U
  have eq : 25*z^2+c*z+d+v = U*(L+U*H) := by
    have V : v = v%U+U*(W+U*(v/U/U)) := by
      rw [vw, Nat.mod_add_div, Nat.mod_add_div]
    unfold L H
    rw [uz]
    nlinarith only [low,V]
  rw [eq] at root
  obtain ⟨a,h⟩ := root
  rw [mul_assoc] at h
  have e := Nat.eq_of_mul_eq_mul_left pos h
  have g : U ∣ L+U*H := ⟨a,e⟩
  have base : U ∣ L := by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub g (dvd_mul_right U H)
  obtain ⟨q,hq⟩ := base
  rw [mul_comm] at hq
  refine ⟨q,?_,hq⟩
  by_contra! h
  rw [show q=0 by omega,zero_mul] at hq
  unfold L at hq
  omega

/-- The correction to 50z+3WT is less than one hundredth of T^3. -/
private theorem close (T u c Z W z q A : ℕ) (big : 10000 ≤ T)
    (c1 : 13 ≤ c) (c2 : c ≤ 17) (ru : 3*u+1=T)
    (uz : z=u+T^2*Z) (lim : 3*z ≤ A) (cap : A ≤ 10*T^3)
    (carry : 3+(50*u+c)*Z+W=q*T^2) :
    100000*z+2000*(3*W*T) ≤ 6000*(q*T^3)+20*T^3 ∧
    6000*(q*T^3) ≤ 100000*z+2000*(3*W*T)+20*T^3 := by
  have a : 3*(q*T^3)+50*u+50*(T*Z)=50*z+9*T+3*c*(T*Z)+3*W*T := by
    linear_combination 3*T*carry.symm + 50*Z*T*ru + 50*uz.symm
  have m : 3000*(T*Z) ≤ T^3 := by
    have r := Nat.mul_le_mul_right (T*Z) big
    nlinarith only [lim,cap,uz,r,Nat.zero_le u]
  have p : 10000*T ≤ T^3 := by
    have y : 10000 ≤ T^2 := by nlinarith only [big]
    rw [pow_succ]
    exact Nat.mul_le_mul_right T y
  have p1 := Nat.mul_le_mul_right (T*Z) c1
  have p2 := Nat.mul_le_mul_right (T*Z) c2
  rw [mul_assoc 3 c] at a
  constructor <;> omega

/-- If a 2i-digit suffix begins with i zeros, at least i+2 places
must precede that suffix. Digits are indexed starting with the units. -/
theorem short_zero_block (n z v c d k : ℕ) (hn : 10 < n)
    (hz : z < 10^n) (dz : ∀ j < n, z / 10^j % 10 ≤ 3)
    (hv : v < 10^(2*n-1)) (dv : ∀ j < 2*n-1, v / 10^j % 10 ≤ 3)
    (c1 : 13 ≤ c) (c2 : c ≤ 17) (d1 : 2 ≤ d) (d2 : d ≤ 3)
    (hk : k=3 ∨ k=4 ∨ k=23 ∨ k=26)
    (eq : 25*z^2+c*z+d+v=k*10^(2*n-1))
    (i : ℕ) (hi : 0 < i) (lt : i < n) (block : z%10^(2*i) < 10^i) :
    3*i+2 ≤ n := by
  by_contra! short
  let T := 10^i
  let U := 10^(2*i)
  let u := z%U
  let Z := z/U
  let W := v/U%U
  have up : 0 < U := by unfold U; positivity
  have hu : U=T^2 := by unfold U T; rw [mul_comm 2 i,pow_mul]
  have hp : T^3=10^(3*i) := by unfold T; rw [← pow_mul,mul_comm i 3]
  have big : 10000 ≤ T := Nat.pow_le_pow_right (by decide : (0:ℕ)<10) (show 4 ≤ i by omega)
  have bands := leading n z v c d k hn hz dz hv dv c2 d2 hk eq
  have above : 10^n ≤ 10*z := by unfold Bands at bands; omega
  have du (j : ℕ) (hj : j < i) : u/10^j%10 ≤ 3 := by
    unfold u
    rw [column _ _ j (Nat.ModEq.of_dvd
      (show 10^(j+1) ∣ U from pow_dvd_pow _ (show j+1 ≤ 2*i by omega)) (Nat.mod_modEq z U))]
    exact dz j (by omega)
  have dw (j : ℕ) (hj : j < 2*i) : v%U/10^j%10 ≤ 3 := by
    rw [column _ _ j (Nat.ModEq.of_dvd
      (show 10^(j+1) ∣ U from pow_dvd_pow _ hj) (Nat.mod_modEq v U))]
    exact dv j (by omega)
  have small : 2*i < n := by
    by_contra! h
    have e : z < 10^(2*i) := hz.trans_le (Nat.pow_le_pow_right (by decide) h)
    rw [Nat.mod_eq_of_lt e] at block
    have f := Nat.pow_le_pow_right (by decide : (0:ℕ)<10) lt
    rw [pow_succ'] at f
    omega
  have root : U*U ∣ 25*z^2+c*z+d+v := by
    rw [eq]
    unfold U
    rw [← pow_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have same : 25*u^2+c*u+d+v%U ≡ 25*z^2+c*z+d+v [MOD U] := by
    have p := Nat.mod_modEq z U
    exact (((((p.pow 2).mul_left 25).add (p.mul_left c)).add_right d).add (Nat.mod_modEq v U))
  have div : U ∣ 25*u^2+c*u+d+v%U :=
    (same.dvd_iff (dvd_refl U)).mpr (dvd_trans (dvd_mul_right _ _) root)
  obtain ⟨ru,low⟩ := rigidity i u (v%U) c d hi block du (Nat.mod_lt v up) dw c1 c2 d1 d2 div
  have uz : z=u+U*Z := (Nat.mod_add_div z U).symm
  obtain ⟨q,qp,carry⟩ := middle z v u U Z W c d up uz rfl low root
  have mw (j : ℕ) (hj : j < 2*i) : W/10^j%10 ≤ 3 := by
    unfold W
    rw [column _ _ j (Nat.ModEq.of_dvd
      (show 10^(j+1) ∣ U from pow_dvd_pow _ hj) (Nat.mod_modEq (v/U) U))]
    unfold U
    rw [Nat.div_div_eq_div_mul,←pow_add]
    exact dv _ (by omega)
  obtain ⟨bound,_,gap⟩ := breaks (2*i) W (by omega) (Nat.mod_lt _ up) mw
  have sizes : 10*10^n ≤ T^3 ∨ 10^n=T^3 ∨ 10^n=10*T^3 := by
    rw [hp,← pow_succ',← pow_succ']
    rcases lt_trichotomy n (3*i) with h|h|h
    · exact Or.inl (Nat.pow_le_pow_right (by decide) h)
    · exact Or.inr (Or.inl (congrArg ((10:ℕ)^·) h))
    · exact Or.inr (Or.inr (congrArg ((10:ℕ)^·) (show n=3*i+1 by omega)))
  have cap : 10^n ≤ 10*T^3 := by omega
  have lim := (breaks n z (by omega) hz dz).1
  rw [hu] at carry uz
  obtain ⟨l,r⟩ := close T u c Z W z q (10^n) big c1 c2 ru uz lim cap carry
  apply obstruction (T^3) z (3*W*T) q (10^n) (by positivity) qp _ _ l r sizes bands
  · change 3*W ≤ U at bound
    rw [hu] at bound
    rw [pow_succ]
    exact Nat.mul_le_mul_right T bound
  · change 30*W ≤ 7*U ∨ 3*U ≤ 10*W at gap
    rw [hu] at gap
    rcases gap with a|a
    · left; nlinarith only [Nat.mul_le_mul_right T a]
    · right; nlinarith only [Nat.mul_le_mul_right T a]

#print axioms short_zero_block

end DecimalZeroBlock
