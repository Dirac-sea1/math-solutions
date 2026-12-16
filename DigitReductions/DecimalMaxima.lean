import DecimalGap
import DecimalWindows
import DecimalTree

/-!
# Maximality of the odd-length terms of OEIS A379603, 11 to 49 digits

All arithmetic, the full exclusion and the assembly below use Lean.
The companion DecimalTree.lean evaluates the branches with decide +kernel.
No external program or tabulated maximum enters the theorem.
Source: https://oeis.org/A379603

Earlier work includes Sai-yr on attainment, IvanWest33 on finite digit
lifting and manolosake on the low-column constraints. The three polynomials
used here are the ones in our reduction in upstream PR 303037.
-/

namespace SmallSquares

open DecimalGap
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

private lemma lowPlace (P v d i : ℕ) (hi : i < d) :
    (v+P*10^d) / 10^i % 10 = v / 10^i % 10 := by
  have t : P*10^d = (P*10^(d-i-1)*10)*10^i := by
    rw [mul_assoc, mul_assoc, ← pow_succ', ← pow_add, show d-i-1+(i+1) = d by omega]
  rw [t, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]

private theorem seeds (a q y : ℕ) (menu : q ∈ ({2,3,22,25} : Finset ℕ))
    (e : a+q+1 = 2*y) (h : ∀ i < 3, a / 10^i % 10 ≤ 3)
    (g : ∀ i < 3, 6 ≤ y^2 / 10^i % 10) :
    y = 50*(a/100)+13 ∨
    (y = 50*(a/100)+17 ∧ q ≠ 25) ∨
    (y = 50*(a/100)+14 ∧ q = 25) := by
  have tab : ∀ u v w j : Fin 4,
      let t := 100*u.val+10*v.val+w.val
      let Q := [2,3,22,25].getD j.val 0
      let r := (t+Q+1)/2
      t+Q+1 = 2*r → 6 ≤ r^2%10 → 6 ≤ r^2/10%10 → 6 ≤ r^2/100%10 →
        r = 50*u.val+13 ∨ (r = 50*u.val+17 ∧ Q ≠ 25) ∨
        (r = 50*u.val+14 ∧ Q = 25) := by decide +kernel
  have choice : ∃ j : Fin 4, [2,3,22,25].getD j.val 0 = q := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at menu
    rcases menu with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  have mq : q ≤ 25 := by simp only [Finset.mem_insert,Finset.mem_singleton] at menu; omega
  obtain ⟨j,hj⟩ := choice
  have u := h 2 (by decide)
  have v := h 1 (by decide)
  have w := h 0 (by decide)
  have l := g 0 (by decide)
  have m := g 1 (by decide)
  have f := g 2 (by decide)
  norm_num at u v w l m f
  have z := tab ⟨a/100%10,by omega⟩ ⟨a/10%10,by omega⟩ ⟨a%10,by omega⟩ j
  dsimp only at z
  rw [hj, show 100*(a/100%10)+10*(a/10%10)+a%10=a%1000 by omega] at z
  let r := (a%1000+q+1)/2
  have hy : y = 500*(a/1000)+r := by unfold r; omega
  have hs : y^2%1000 = r^2%1000 := by
    rw [hy, show (500*(a/1000)+r)^2 = r^2+1000*(250*(a/1000)^2+(a/1000)*r) by ring,
        Nat.add_mul_mod_self_left]
  have res := z (by omega) (by change 6 ≤ r^2%10; omega)
    (by change 6 ≤ r^2/10%10; omega) (by change 6 ≤ r^2/100%10; omega)
  unfold r at hy
  omega

private theorem menu (n A q y : ℕ) (hn : 5 ≤ n)
    (hy : 2*y=A+q+1) (hq : q ≤ 25)
    (small : A < 10^(n+2)) (da : ∀ i < n+2, A/10^i%10 ≤ 3)
    (qu : y^2/10^(2*n+1)=q) (low : ∀ i < 2*n+1, 6 ≤ y^2/10^i%10) :
    q ∈ ({2,3,22,25} : Finset ℕ) := by
  let H := 10^n
  let X := A/H
  let c := A%H+q+1
  have e : 2*y=X*H+c := by
    unfold c X
    have p := Nat.mod_add_div A H
    rw [mul_comm H] at p
    omega
  have hH : 100000 ≤ H := Nat.pow_le_pow_right (by decide : (0:ℕ)<10) hn
  have hX : X < 100 := (Nat.div_lt_iff_lt_mul (by omega : 0<H)).mpr (by
    rw [pow_add,show (10:ℕ)^2=100 by decide,mul_comm] at small
    exact small)
  have x0 := da n (by omega)
  have x1 := da (n+1) (by omega)
  rw [pow_succ,← Nat.div_div_eq_div_mul] at x1
  change X%10 ≤ 3 at x0
  change X/10%10 ≤ 3 at x1
  rw [Nat.mod_eq_of_lt (by omega : X/10<10)] at x1
  have hcap := tail da n (by omega)
  change 3*(A%H)+1 ≤ H at hcap
  have bound : 25*c ≤ 9*H := by unfold c; omega
  let P := 10^(2*n-1)
  have hp : 0<P := by unfold P; positivity
  have hm : 10^(2*n+1) = P*100 := by
    change 10^(2*n+1) = 10^(2*n-1)*10^2
    rw [← pow_add,show 2*n-1+2=2*n+1 by omega]
  have ht : H^2=P*10 := by
    unfold H P
    rw [← pow_mul,← pow_succ,show 2*n-1+1=2*n by omega,mul_comm n 2]
  have a := low (2*n-1) (by omega)
  have b := low (2*n-1+1) (by omega)
  rw [pow_succ 10 (2*n-1),← Nat.div_div_eq_div_mul] at b
  rw [hm,← Nat.div_div_eq_div_mul] at qu
  change 6 ≤ y^2/P%10 at a
  change 6 ≤ y^2/P/10%10 at b
  have vl : (100*q+66)*P ≤ y^2 := (Nat.le_div_iff_mul_le hp).mp (by omega)
  have vh : y^2 < (100*q+100)*P := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have hlow : (100*100*q+66*100)*H^2 ≤ 250*(X*H+c)^2 := by
    rw [← e,ht]; nlinarith only [vl]
  have hhi : 250*(X*H+c)^2 < (100*100*q+100*100)*H^2 := by
    rw [← e,ht]; nlinarith only [vh]
  have hx : 3*X ≤ 100 := by omega
  zify at hlow hhi
  have t := DecimalWindows.leading_A 100 H X c q (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega) hlow hhi
  have r := DecimalWindows.quotient_table ⟨X/10,by omega⟩ ⟨X%10,by omega⟩ ⟨q,by omega⟩
  dsimp only at r t
  rw [show 10*((X/10:ℕ):ℤ)+((X%10:ℕ):ℤ)=(X:ℤ) by omega] at r
  have res := r t.1 t.2.1 t.2.2
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

private theorem interior (n y A q : ℕ) (hn : 5 ≤ n) (hcap : n ≤ 24)
    (ha : 2*y=A+q+1) (hA : A < 10^(n+2)) (da : ∀ i < n+2, A/10^i%10 ≤ 3)
    (qm : q ∈ ({2,3,22,25} : Finset ℕ)) (hqu : y^2/10^(2*n+1) = q)
    (bright : ∀ i < 2*n+1, 6 ≤ y^2/10^i%10) : False := by
  let z := A/100
  have seed := seeds A q y qm ha.symm (fun i hi => da i (by omega)) (fun i hi => bright i (by omega))
  obtain ⟨c,hc,ey⟩ : ∃ c : ℕ, (c=13 ∨ c=14 ∨ c=17) ∧ y=50*z+c := by
    rcases seed with e|⟨e,_⟩|⟨e,_⟩
    · exact ⟨13,by decide,e⟩
    · exact ⟨17,by decide,e⟩
    · exact ⟨14,by decide,e⟩
  have uz : z < 10^n := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 100)).mpr
    rw [pow_add] at hA
    exact hA
  have dz (i : ℕ) (hi : i < n) : z/10^i%10 ≤ 3 := by
    unfold z
    rw [Nat.div_div_eq_div_mul,show 100*10^i = (10:ℕ)^(2+i) by rw [pow_add]; rfl]
    exact da _ (by omega)
  have sq : 25*z*z+c*z+c^2/100=y^2/100 := by
    rw [ey,show (50*z+c)^2=c^2+(25*z*z+c*z)*100 by ring,Nat.add_mul_div_right _ _
      (by decide : 0 < 100),add_comm]
  apply excluded n z c hn hcap hc uz dz
  · intro i hi
    rw [sq,Nat.div_div_eq_div_mul,show 100*10^i = (10:ℕ)^(2+i) by rw [pow_add]; rfl]
    exact bright _ (by omega)
  · rw [sq,Nat.div_div_eq_div_mul,show 100*10^(2*n-1)=(10:ℕ)^(2*n+1) by
      change 10^2*10^(2*n-1)=(10:ℕ)^(2*n+1)
      rw [← pow_add,show 2+(2*n-1)=2*n+1 by omega],hqu]
    exact qm

/-- Any larger eligible x would enter one of the three search trees. -/
theorem no_larger (n x : ℕ) (hn : 5 ≤ n) (hcap : n ≤ 24)
    (lt : x < 10^(2*n+1)) (hb : Bright x) : x ≤ proposed n := by
  by_contra! imp
  obtain ⟨_,up,dist,_⟩ := shape n hn
  have near : 2*(10^(2*n+1)-x) ≤ 10^(n+2) := by omega
  have gap := isolation n x hn hb lt near
  dsimp only at gap
  let d := 2*n+1
  let w := n+2
  let M := 10^d
  let S := 10^w
  let y := M-x
  change x < M at lt
  change 2*y ≤ S at near
  change 6*(M-proposed n)+16=S at dist
  change 6*y+16=S ∨ 6000*y+16000 < 967*S at gap
  have close : 6000*y+16000 < 967*S := by unfold y at gap ⊢; omega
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
  have hq : q ≤ 25 := by
    by_contra! h
    have v := Nat.mul_le_mul_right M (show 26 ≤ q by omega)
    have strong : 6000*y ≤ 967*S := by omega
    nlinarith only [v,hql,hM,hsq,Nat.pow_le_pow_left strong 2]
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
  have small : A < S := calc
    A < A+q+1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
    _ = 2*y := ha.symm
    _ ≤ S := near
  have qm := menu n A q y hn ha hq small upper rfl lower
  exact interior n y A q hn hcap ha small upper qm rfl lower

theorem expression (n : ℕ) (hn : 5 ≤ n) :
    proposed n = 10*(100^n-(5*10^n+1)/3)+6 := by
  have e := (shape n hn).2.2.2
  have h := (shape n hn).1
  have low : 100000 ≤ 10^n := Nat.pow_le_pow_right (by decide : (0:ℕ)<10) hn
  have pow : 100^n = (10:ℕ)^(2*n) := by rw [pow_mul]; rfl
  rw [pow]
  rw [pow_succ 10 (2*n)] at e
  have t := Nat.pow_le_pow_right (by decide : (0:ℕ)<10) (show n+2 ≤ 2*n by omega)
  rw [pow_add] at t
  norm_num at t
  omega

/-- The claimed root has the stated length, its square has only digits 6..9,
and no other eligible integer of the same length is larger. -/
theorem odd_maximum (n : ℕ) (hn : 5 ≤ n) (cap : n ≤ 24) :
    let m := 10*(100^n-(5*10^n+1)/3)+6
    10^(2*n) ≤ m ∧ m < 10^(2*n+1) ∧
    (∀ i : ℕ, 10^i ≤ m^2 → 6 ≤ m^2 / 10^i % 10) ∧
    ∀ x : ℕ, 10^(2*n) ≤ x → x < 10^(2*n+1) →
      (∀ i : ℕ, 10^i ≤ x^2 → 6 ≤ x^2 / 10^i % 10) → x ≤ m := by
  rw [← expression n hn]
  obtain ⟨l,r,_⟩ := shape n hn
  exact ⟨l,r,qualified n hn,fun x _ hx good => no_larger n x hn cap hx good⟩

#print axioms no_larger
#print axioms odd_maximum

end SmallSquares
