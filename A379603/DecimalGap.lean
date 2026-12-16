import Mathlib

/-!
# A uniform isolation interval for OEIS A379603

For n ≥ 5 put M = 10^(2n+1), S = 10^(n+2) and y = M-x.
If x² uses only decimal digits 6 through 9 and 1 ≤ y ≤ S/2,
either 6y+16=S or x is more than 11S/2000 above the proposed value.
There is no bound on n in this statement.

This proves a gap around the proposed maximum. It leaves the possibility
of a larger solution outside that gap. See DecimalWindows.lean for the
filters used by the finite computation. Source: https://oeis.org/A379603
-/

namespace DecimalGap

def Bright (x : ℕ) : Prop := ∀ i : ℕ, 10^i ≤ x^2 → 6 ≤ x^2 / 10^i % 10

private lemma nines {w a b : ℕ} (h : a+b+1 = 10^w) {i : ℕ} (hi : i < w) :
    a / 10^i % 10 + b / 10^i % 10 = 9 := by
  induction i generalizing w a b with
  | zero =>
    cases w with
    | zero => omega
    | succ w => rw [pow_succ] at h; simp only [pow_zero, Nat.div_one]; omega
  | succ i ih =>
    cases w with
    | zero => omega
    | succ w =>
      rw [pow_succ] at h
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact ih (w := w) (by omega) (by omega)

private lemma threes {w a b : ℕ} (h : 3*(a+b)+1 = 10^w)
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

private lemma tail {w D : ℕ} (hd : ∀ i < w, D / 10^i % 10 ≤ 3)
    (j : ℕ) (hj : j ≤ w) : 3*(D % 10^j)+1 ≤ 10^j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have b := hd j hj
    specialize ih (by omega)
    rw [Nat.mod_pow_succ, pow_succ]
    have c := Nat.mul_le_mul_left (10^j) b
    nlinarith only [ih,c]

private lemma powerResidue (w : ℕ) (hw : 4 ≤ w) : 10^w % 6000 = 4000 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hw
  clear hw
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ, Nat.mul_mod, ih]

private lemma low_digits (w y D : ℕ) (hw : 7 ≤ w)
    (e : 6*y+3*D = 10^w+83)
    (hd : ∀ i < w, D / 10^i % 10 ≤ 3) (small : D < 100)
    (br : ∀ i < 3, 6 ≤ y^2 / 10^i % 10) : D = 33 := by
  have tab : ∀ a b : Fin 4, let d := 10*a.val+b.val
      let u := (4083-3*d)/6
      6*u+3*d = 4083 → 6 ≤ u^2 % 10 → 6 ≤ u^2 / 10 % 10 →
      6 ≤ u^2 / 100 % 10 → d = 33 := by decide +kernel
  have m := powerResidue w (by omega)
  have a := hd 1 (by omega)
  have b := hd 0 (by omega)
  have z := br 0 (by decide)
  have t := br 1 (by decide)
  have h := br 2 (by decide)
  norm_num at a b z t h
  have v := tab ⟨D / 10, by omega⟩ ⟨D % 10, by omega⟩
  dsimp only at v
  rw [show 10*(D/10)+D%10 = D by omega, show (4083-3*D)/6 = y%1000 by omega] at v
  have p := Nat.pow_mod y 2 1000
  exact v (by omega) (by omega) (by omega) (by omega)

private lemma two_bands {S M d y : ℕ} (hm : M = 10^d)
    (hd : 3 ≤ d) (hsq : S^2 = 1000*M)
    (br : ∀ i < d, 6 ≤ y^2 / 10^i % 10) :
    ¬ (322332*S ≤ 2000000*y ∧ 2000000*y ≤ 322337*S) ∧
    ¬ (322990*S ≤ 2000000*y ∧ 2000000*y ≤ 323340*S) := by
  constructor
  · rintro ⟨lo,hi⟩
    let L := 10^(d-3)
    have h : M = L*1000 := by
      rw [hm, show d = (d-3)+3 by omega, pow_add]
      change 10^(d-3)*1000 = _
      rfl
    have e : 0 < L := by unfold L; positivity
    have x := br (d-3) (by omega)
    have f : 25974 ≤ y^2/L := by
      apply (Nat.le_div_iff_mul_le e).mpr
      nlinarith only [hsq,h,e,Nat.pow_le_pow_left lo 2]
    have g : y^2/L < 25976 := by
      apply (Nat.div_lt_iff_lt_mul e).mpr
      nlinarith only [hsq,h,e,Nat.pow_le_pow_left hi 2]
    change 6 ≤ y^2/L % 10 at x
    omega
  · rintro ⟨lo,hi⟩
    let L := 10^(d-1)
    have h : M = L*10 := by
      rw [hm, show d = (d-1)+1 by omega, pow_succ]
    have e : 0 < L := by unfold L; positivity
    have x := br (d-1) (by omega)
    have f : 260 ≤ y^2/L := by
      apply (Nat.le_div_iff_mul_le e).mpr
      nlinarith only [hsq,h,e,Nat.pow_le_pow_left lo 2]
    have g : y^2/L < 262 := by
      apply (Nat.div_lt_iff_lt_mul e).mpr
      nlinarith only [hsq,h,e,Nat.pow_le_pow_left hi 2]
    change 6 ≤ y^2/L % 10 at x
    omega

/-- At the first nonzero digit of the deficit, two consecutive
digits of the lower square cannot both be in 6 through 9. -/
private lemma lost_pair {S M y T s u R : ℕ}
    (hS : S^2 = 1000*M) (hl : T*S = 100*R) (hm : M = 10*R*(9*u+1))
    (hR : 0 < R) (he : s+6*y=S) (h1 : 217*T ≤ 100*s) (h2 : s ≤ 10*T)
    (h3 : 196*S ≤ 100*(S+6*y)) (b0 : 6 ≤ y^2/R%10)
    (b1 : 6 ≤ y^2/(R*10)%10) : False := by
  have L : 42532*R ≤ 100*(s*(S+6*y)) := by
    nlinarith only [hl,Nat.mul_le_mul h1 h3]
  have U : s*(S+6*y) ≤ 2000*R := by
    nlinarith only [hl,Nat.mul_le_mul h2 (show S+6*y ≤ 2*S by omega)]
  have split : 36*y^2+s*(S+6*y) = 1000*M := by
    rw [← hS]
    nlinarith only [congrArg (fun a : ℕ => a*(S+6*y)) he]
  have l : 2500*u+222 ≤ y^2/R := by
    apply (Nat.le_div_iff_mul_le hR).mpr
    nlinarith only [hm,split,U,hR]
  have h : y^2/R < 2500*u+266 := by
    apply (Nat.div_lt_iff_lt_mul hR).mpr
    nlinarith only [hm,split,L,hR]
  rw [← Nat.div_div_eq_div_mul] at b1
  omega

private lemma middle {w d S M y q D : ℕ}
    (hw : 7 ≤ w) (hd : w ≤ d) (hs : S = 10^w) (hm : M = 10^d)
    (hsq : S^2 = 1000*M) (hbr : ∀ i < d, 6 ≤ y^2 / 10^i % 10)
    (ha : ∀ i < w, D / 10^i % 10 ≤ 3) (hq : q ≤ 27)
    (e : 6*y+3*D = S+3*q+2) (hy : 322332*S ≤ 2000000*y)
    (lo : 100 ≤ D) (hi : D < 10^(w-2)) : False := by
  let k := Nat.log 10 D
  let j := w-k-2
  let T := 10^k
  let R := 10^(d-j-1)
  have hk : 2 ≤ k := Nat.le_log_of_pow_le (by decide) lo
  have hk' : k < w-2 := Nat.log_lt_of_lt_pow (by omega) hi
  have hj : 0 < j := by unfold j; omega
  have hj' : j < d := by unfold j; omega
  have ht : 100 ≤ T := Nat.pow_le_pow_right (by decide : (0:ℕ)<10) hk
  have ta : T ≤ D := Nat.pow_log_le_self _ (by omega)
  have tb : 3*D + 1 ≤ 10*T := by
    have b := tail ha (k+1) (by omega)
    rw [Nat.mod_eq_of_lt (show D < 10^(k+1) from
      Nat.lt_pow_succ_log_self (by decide) D), pow_succ'] at b
    exact b
  have hmod : 10^j % 9 = 1 := by
    have t := Nat.ModEq.pow j (by decide : 10 ≡ 1 [MOD 9])
    exact (show 10^j % 9 = 1^j % 9 from t).trans (by rw [one_pow]; decide)
  let u := 10^j / 9
  have hu : 10^j = 9*u+1 := by unfold u; omega
  have hm' : M = 10*R*10^j := by
    unfold R
    rw [← pow_succ', ← pow_add, show d-j-1+1+j=d by omega, hm]
  have ts : T*S = 100*R := by
    have sp : S = 100*T*10^j := by
      change S = 10^2*10^k*10^j
      rw [← pow_add, ← pow_add, show 2+k+j=w by unfold j; omega, hs]
    apply Nat.mul_right_cancel (show 0 < 100*10^j by positivity)
    calc
      _ = S*(100*T*10^j) := by ring
      _ = _ := by rw [← sp, ← pow_two, hsq, hm']; ring
  rw [hu] at hm'
  have b := hbr (d-j-1+1) (by omega)
  rw [pow_succ] at b
  exact lost_pair (s := S-6*y) hsq ts hm' (by unfold R; positivity)
    (by omega) (by omega) (by omega) (by omega) (hbr _ (by omega)) b

private lemma isolate {w d S M y q D : ℕ}
    (hw : 7 ≤ w) (hd : w ≤ d) (hs : S = 10^w) (hm : M = 10^d)
    (hsq : S^2 = 1000*M) (hbr : ∀ i < d, 6 ≤ y^2 / 10^i % 10)
    (ha : ∀ i < w, D / 10^i % 10 ≤ 3)
    (hql : q*M ≤ y^2) (hqu : y^2 < (q+1)*M) (hq0 : q ≤ 250)
    (e : 6*y+3*D = S+3*q+2) (hc : 967*S ≤ 6000*y+16000) :
    6*y+16 = S := by
  have hS : 10000000 ≤ S := by rw [hs]; exact Nat.pow_le_pow_right (by decide : (0:ℕ)<10) hw
  have hM : 0 < M := by rw [hm]; positivity
  have hy : 322332*S ≤ 2000000*y := by omega
  have hq : q ≤ 27 := by
    by_contra! hh
    have g : 2000000*y ≤ 333360*S := by omega
    have v := Nat.mul_le_mul_right M (show 28 ≤ q by omega)
    nlinarith only [hsq,hM,hql,v,Nat.pow_le_pow_left g 2]
  by_cases small : D < 100
  · have b : 27 ≤ q := by
      by_contra! hh
      have g : 333300*S ≤ 2000000*y := by omega
      have v := Nat.mul_le_mul_right M (show q+1 ≤ 27 by omega)
      nlinarith only [hsq,hM,hqu,v,Nat.pow_le_pow_left g 2]
    have he : 6*y+3*D = 10^w+83 := by omega
    have f := low_digits w y D hw he ha small (fun i hi => hbr _ (by omega))
    omega
  by_cases mid : D < 10^(w-2)
  · exact (middle hw hd hs hm hsq hbr ha hq e hy (by omega) mid).elim
  let T := 10^(w-3)
  have he : 10^(w-2) = 10*T := by
    unfold T
    rw [← pow_succ', show w-3+1 = w-2 by omega]
  have hf : S = 1000*T := by
    change S = 10^3*10^(w-3)
    rw [← pow_add, show 3+(w-3) = w by omega, hs]
  have bs := two_bands hm (by omega) hsq hbr
  by_cases big : 11*T ≤ D
  · exact (bs.1 ⟨hy,by omega⟩).elim
  have td := tail ha (w-3) (by omega)
  have idx : D / T = 10 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have dec := Nat.mod_add_div D T
  rw [idx] at dec
  change 3*(D%T)+1 ≤ T at td
  exact (bs.2 ⟨by omega,by omega⟩).elim

private lemma lowPlace (P v d i : ℕ) (hi : i < d) :
    (v+P*10^d) / 10^i % 10 = v / 10^i % 10 := by
  have t : P*10^d = (P*10^(d-i-1)*10)*10^i := by
    rw [mul_assoc, mul_assoc, ← pow_succ', ← pow_add, show d-i-1+(i+1) = d by omega]
  rw [t, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]

/-- A gap on both sides of the proposed odd-length term, valid without
any finite cutoff. In terms of the proposed root x₀ = M-(S-16)/6,
the second conclusion says x - x₀ > 11 S / 2000. -/
theorem isolation (n x : ℕ) (hn : 5 ≤ n) (hb : Bright x)
    (lt : x < 10^(2*n+1)) (near : 2*(10^(2*n+1)-x) ≤ 10^(n+2)) :
    let y := 10^(2*n+1)-x
    let S := 10^(n+2)
    6*y+16 = S ∨ 6000*y+16000 < 967*S := by
  let d := 2*n+1
  let w := n+2
  let M := 10^d
  let S := 10^w
  let y := M-x
  change x < M at lt
  change 2*y ≤ S at near
  change 6*y+16 = S ∨ 6000*y+16000 < 967*S
  by_cases weaker : 6000*y+16000 < 967*S
  · exact Or.inr weaker
  left
  have hw : 7 ≤ w := by unfold w; omega
  have hd : w+1 ≤ d := by unfold d w; omega
  have hS : 10*S ≤ M := by
    unfold S M
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hd
  have hsq : S^2 = 1000*M := by
    change (10^w)^2 = 10^3*10^d
    rw [← pow_mul, ← pow_add, show w*2 = 3+d by unfold w d; omega]
  have hy : y+x=M := by unfold y; omega
  have hM : 0 < M := by omega
  have top : 10^(d+d-1) ≤ x^2 := by
    have he : 10^(d+d-1)*10=M^2 := by
      unfold M
      rw [← pow_succ, show d+d-1+1=d+d by omega, pow_add, sq]
    nlinarith only [he,Nat.pow_le_pow_left (show M ≤ 2*x by omega) 2, Nat.zero_le (x^2)]
  have digits (i : ℕ) (hi : i < d+d) : 6 ≤ x^2 / 10^i % 10 :=
    hb i ((Nat.pow_le_pow_right (by decide) (show i ≤ d+d-1 by omega)).trans top)
  let q := y^2/M
  have hql : q*M ≤ y^2 := Nat.div_mul_le_self _ _
  have hqu : y^2 < (q+1)*M := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hM
  have hq : q ≤ 250 := by
    by_contra! h
    have v := Nat.mul_le_mul_right M (show 251 ≤ q by omega)
    nlinarith only [v,hql,hM,hsq,Nat.pow_le_pow_left near 2]
  have hq' : q < y := by
    by_contra! h
    have v := Nat.mul_le_mul_right M h
    have k := Nat.mul_lt_mul_of_pos_left (show y < M by omega) (show 0 < y by omega)
    nlinarith only [v,k,hql]
  let A := 2*y-q-1
  let P := M-2*y
  have ha : 2*y = A+q+1 := by unfold A; omega
  have he : M = P+2*y := by unfold P; omega
  have xx : x^2 = y^2+P*M := by
    nlinarith only [congrArg (fun a : ℕ => a^2) hy, congrArg (fun a : ℕ => a*M) he,
      congrArg (fun a : ℕ => a*y) hy]
  have high : x^2/M=P+q := by
    rw [xx,Nat.add_mul_div_right _ _ hM,add_comm]
  have lower (i : ℕ) (hi : i < d) : 6 ≤ y^2/10^i%10 := by
    have t := digits i (by omega)
    rw [xx, show M=10^d from rfl, lowPlace _ _ _ _ hi] at t
    exact t
  have upper (i : ℕ) (hi : i < w) : A/10^i%10 ≤ 3 := by
    have t := digits (d+i) (by omega)
    rw [pow_add, ← Nat.div_div_eq_div_mul, high] at t
    have b : (P+q)+A+1=M := by omega
    have key := nines (w := d) b (i := i) (by omega)
    omega
  have heq : S % 3 = 1 := by
    have t := Nat.ModEq.pow w (by decide : 10 ≡ 1 [MOD 3])
    exact (show 10^w%3 = 1^w%3 from t).trans (by rw [one_pow]; decide)
  have cap : 3*A+1 ≤ S := by
    have t := tail upper w le_rfl
    have small : A < S := calc
      A < A+q+1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
      _ = 2*y := ha.symm
      _ ≤ S := near
    rw [Nat.mod_eq_of_lt small] at t
    exact t
  let D := S/3-A
  have defD : 3*(A+D)+1=S := by unfold D; omega
  have restr (i : ℕ) (hi : i < w) : D/10^i%10 ≤ 3 := threes defD upper hi
  exact isolate hw (by omega) rfl rfl hsq lower restr hql hqu hq (by omega) (by omega)

#print axioms isolation

/- The earlier solution of the attainment part is credited to Sai-yr.
We give an independent certificate so the gap can be read directly
as an interval of uniqueness. -/
private def run (x a : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => 10 * run x a j + a

private lemma scale (x a j : ℕ) :
    9 * run x a j + a = (9*x+a)*10^j := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    rw [run, pow_succ]
    nlinarith only [ih]

private def Clear (v : ℕ) := ∀ i : ℕ, 10^i ≤ v → 6 ≤ v/10^i%10

private lemma ink {x a : ℕ} (h : Clear x) (l : 6 ≤ a) (r : a < 10) :
    Clear (10*x+a) := by
  intro i hi
  cases i with
  | zero => simp only [pow_zero,Nat.div_one]; omega
  | succ i =>
    rw [pow_succ'] at hi
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show (10*x+a)/10=x by omega]
    exact h i (by omega)

private lemma many {x a : ℕ} (h : Clear x) (l : 6 ≤ a) (r : a < 10) (j : ℕ) :
    Clear (run x a j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ink ih l r

private def squareWord (k : ℕ) :=
  let U := run 0 9 (k+1)
  let V := run U 6 (k+2)
  let W := run (100*V+99) 7 k
  let T := run (10*W+6) 8 (k+2)
  100*T+96

private lemma word_clear (k : ℕ) : Clear (squareWord k) := by
  have empty : Clear 0 := by
    intro i hi
    have t : 0 < (10:ℕ)^i := by positivity
    omega
  have a := many (a := 9) empty (by decide) (by decide) (k+1)
  have b := many (a := 6) a (by decide) (by decide) (k+2)
  have c := many (a := 9) b (by decide) (by decide) 2
  rw [show run (run (run 0 9 (k+1)) 6 (k+2)) 9 2 =
    100*run (run 0 9 (k+1)) 6 (k+2)+99 by simp only [run]; ring] at c
  have d := many (a := 7) c (by decide) (by decide) k
  have e := ink (a := 6) d (by decide) (by decide)
  have f := many (a := 8) e (by decide) (by decide) (k+2)
  have g := ink (a := 6) (ink (a := 9) f (by decide) (by decide)) (by decide) (by decide)
  rw [show ∀ z : ℕ, 10*(10*z+9)+6 = 100*z+96 from fun z => by ring] at g
  exact g

private lemma square_eq (x k : ℕ) (e : 3*x+5000*10^k=300000*(10^k)^2+8) :
    x^2 = squareWord k := by
  let U := run 0 9 (k+1)
  let V := run U 6 (k+2)
  let W := run (100*V+99) 7 k
  let T := run (10*W+6) 8 (k+2)
  have u : 9*U+9 = (9*0+9)*10^(k+1) := scale _ _ _
  have v : 9*V+6 = (9*U+6)*10^(k+2) := scale _ _ _
  have w : 9*W+7 = (9*(100*V+99)+7)*10^k := scale _ _ _
  have t : 9*T+8 = (9*(10*W+6)+8)*10^(k+2) := scale _ _ _
  rw [pow_add] at u v t
  change x^2 = 100*T+96
  zify at e u v w t ⊢
  apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
  linear_combination (3*(x:ℤ) - 5000*10^k + 300000*(10^k)^2+8)*e -
    100*t - 100000*(10:ℤ)^k*w - 10000000*((10:ℤ)^k)^2*v - 1000000000*((10:ℤ)^k)^3*u

def proposed (n : ℕ) := 10^(2*n+1) - (50*10^n-8)/3

theorem shape (n : ℕ) (hn : 5 ≤ n) :
    10^(2*n) ≤ proposed n ∧ proposed n < 10^(2*n+1) ∧
    6*(10^(2*n+1)-proposed n)+16 = 10^(n+2) ∧
    3*proposed n+50*10^n = 3*10^(2*n+1)+8 := by
  have t : 10^n % 3 = 1 := by
    have h := Nat.ModEq.pow n (by decide : 10 ≡ 1 [MOD 3])
    exact (show 10^n%3 = 1^n%3 from h).trans (by rw [one_pow]; decide)
  have l : 100000 ≤ 10^n := Nat.pow_le_pow_right (by decide : (0:ℕ)<10) hn
  have h := Nat.pow_le_pow_right (by decide : (0:ℕ)<10) (show n+2 ≤ 2*n by omega)
  unfold proposed
  rw [pow_add] at h
  rw [pow_succ, pow_add 10 n 2]
  norm_num at h ⊢
  omega

theorem qualified (n : ℕ) (hn : 5 ≤ n) : Bright (proposed n) := by
  have eq := (shape n hn).2.2.2
  have t : 10^n = 100*10^(n-2) := by
    change 10^n = 10^2*10^(n-2)
    rw [← pow_add, show 2+(n-2) = n by omega]
  have r : 10^(2*n+1) = 100000*(10^(n-2))^2 := by
    change 10^(2*n+1) = 10^5*(10^(n-2))^2
    rw [← pow_mul, ← pow_add, show 5+(n-2)*2 = 2*n+1 by omega]
  rw [t,r] at eq
  change Clear ((proposed n)^2)
  rw [square_eq _ (n-2) (by omega)]
  exact word_clear _

theorem gap (n x : ℕ) (hn : 5 ≤ n) (hb : Bright x)
    (lt : x < 10^(2*n+1)) (near : 2*(10^(2*n+1)-x) ≤ 10^(n+2)) :
    x = proposed n ∨ 2000*proposed n + 11*10^(n+2) < 2000*x := by
  obtain ⟨_,a,b,_⟩ := shape n hn
  have h := isolation n x hn hb lt near
  dsimp only at h
  omega

#print axioms shape
#print axioms qualified
#print axioms gap

end DecimalGap
