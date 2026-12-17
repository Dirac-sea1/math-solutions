import Mathlib

/-!
# Two one-unit digit changes for even bases in A382055

At the units place and the first place in the high half we allow a
change of one. All the digits, even before the changes, belong to the
required alphabet. In bases divisible by four the digit sum is already
correct. The adjusted integer need not be pronic.

Sources and prior art
* https://oeis.org/A382055
* The exact 8r+6 case is due to mrcoven94. The last case below verifies
  that construction using the common block identity in this file.
  https://github.com/lefttosolve2/open-math-agents/blob/7d6d864f0d4390ef8983b6fa636c366dadcc1ab6/proofs/oeis-a382055.R1.H3.R1.H1.lean
* The +q experiment for bases 8r+10 appears in note 1353531.
  https://lefttosolve.com/api/desk/board?problem=oeis-a382055.R1.H3.R1.H2
The block evaluation generalizes the earlier EvenBenchmark.lean.
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace PronicEdits

/-- The two interlaced progressions descend from a+8(r-1) and rise from c. -/
private def block : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | r+1, a, c => (a+8*r)::c::block r a (c+8)

private theorem width (r a c : ℕ) : (block r a c).length = 2*r := by
  induction r generalizing c with
  | zero => simp [block]
  | succ r ih => simp [block,ih]; omega

private theorem count (r a c d : ℕ) :
    (block r a c).count d = (List.range' a r 8).count d + (List.range' c r 8).count d := by
  induction r generalizing c with
  | zero => simp [block]
  | succ r ih =>
    rw [List.range'_concat (s := a), List.range'_succ (s := c)]
    simp only [block,List.count_append,List.count_cons,List.count_nil,ih]
    omega

private theorem grow (r a c d : ℕ) :
    (block (r+1) a c).count d = (block r a c).count d +
      [8*r+a,8*r+c].count d := by
  rw [add_comm (8*r) a,add_comm (8*r) c,count,count,List.range'_concat,List.range'_concat (s:=c)]
  simp only [List.count_append,List.count_cons,List.count_nil]
  omega

private theorem expand (s r d : ℕ) :
    (List.range' 1 (8*(r+1)+s)).count d = (List.range' 1 (8*r+s)).count d +
    [8*r+(s+1),8*r+(s+2),8*r+(s+3),8*r+(s+4),
     8*r+(s+5),8*r+(s+6),8*r+(s+7),8*r+(s+8)].count d := by
  rw [show 8*(r+1)+s=8*r+s+8 by omega, ← List.range'_append (s := 1) (m := 8*r+s) (n := 8) (step := 1),
    List.count_append]
  have a : List.range' (1+1*(8*r+s)) 8 =
      [8*r+(s+1),8*r+(s+2),8*r+(s+3),8*r+(s+4),
       8*r+(s+5),8*r+(s+6),8*r+(s+7),8*r+(s+8)] := by
    simp only [List.range'_succ,List.range'_zero]
    congr 1 <;> repeat' first | omega | congr 1
  rw [a]

private def E (b z t a c : ℤ) :=
  ((a+b*c)*(b+1)-8*(b^2+b+1))*(z-1)+t*(b+1)*(b*z-1)

private theorem block_val (b r a c : ℕ) :
    ((b:ℤ)-1)*(b+1)^2*(Nat.ofDigits b (block r a c) : ℕ) =
      E b ((b:ℤ)^(2*r)) (8*r) a c := by
  induction r generalizing c with
  | zero => simp [block,E]
  | succ r ih =>
    have step := ih (c+8)
    rw [block,Nat.ofDigits_cons,Nat.ofDigits_cons]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_succ,
      show 2*(r+1)=2*r+2 by omega,pow_add,E] at step ⊢
    linear_combination (b:ℤ)^2*step

/-- Only the units digit and digit h can change. The two strings u,v
are unmodified. Both original exceptional digits are valid. -/
def Repair (b h m g G a A : ℕ) : Prop :=
  ∃ u v : List ℕ, u.length+1=h ∧ v.length+1=h ∧
    Nat.digits b (m*(m+1)) = (g::u) ++ (G::v) ∧
    ((a::u) ++ (A::v)).Perm (List.range' 1 (b-2)) ∧
    (1 ≤ g ∧ g ≤ b-2) ∧ (1 ≤ G ∧ G ≤ b-2) ∧
    (g ≤ a+1 ∧ a ≤ g+1) ∧ (G ≤ A+1 ∧ A ≤ G+1)

private theorem finish {b h m g G a A : ℕ} (u v : List ℕ)
    (p : ((a::u) ++ (A::v)).Perm (List.range' 1 (b-2)))
    (l : u.length+1=h) (r : v.length+1=h)
    (hg : 1 ≤ g ∧ g ≤ b-2) (hG : 1 ≤ G ∧ G ≤ b-2)
    (j : g ≤ a+1 ∧ a ≤ g+1) (k : G ≤ A+1 ∧ A ≤ G+1)
    (eq : Nat.ofDigits b ((g::u) ++ (G::v))=m*(m+1)) :
    Repair b h m g G a A := by
  have good (x : ℕ) (hx : x ∈ (g::u) ++ (G::v)) : 0<x ∧ x<b := by
    simp only [List.mem_append,List.mem_cons] at hx
    rcases hx with (rfl|hu)|(rfl|hv)
    · omega
    · have w := List.mem_range'_1.mp (p.mem_iff.mp (by simp [hu] : x ∈ (a::u) ++ (A::v)))
      omega
    · omega
    · have w := List.mem_range'_1.mp (p.mem_iff.mp (by simp [hv] : x ∈ (a::u) ++ (A::v)))
      omega
  refine ⟨u,v,l,r,?_,p,hg,hG,j,k⟩
  rw [← eq]
  exact Nat.digits_ofDigits b (by omega) _ (fun x h' => (good x h').2)
    (fun h' => (good _ (List.getLast_mem h')).1.ne')
/-- The multiple-of-four formula. Here the half length is odd. -/
def fourRoot (b h : ℕ) := (b-1)*b^h/(b+1)

private theorem four_value (b h : ℕ) (hb : 4 ≤ b) (odd : Odd h) :
    ((b:ℤ)+1)*fourRoot b h=((b:ℤ)-1)*b^h-2 := by
  have div : b+1 ∣ b^h+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow b 1
  have mul := dvd_mul_of_dvd_left div (b-1)
  have aa : (b^h+1)*(b-1)=(b-1)*b^h+(b-1) := by ring
  rw [aa] at mul
  have mod : ((b-1)*b^h)%(b+1)=2 := by
    have hc : (b-1)*b^h+(b-1) ≡ 2+(b-1) [MOD b+1] := by
      rw [show 2+(b-1)=b+1 by omega]
      exact (Nat.modEq_zero_iff_dvd.mpr mul).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
    have cc := Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n:=b+1) (b-1)) hc
    exact (show ((b-1)*b^h)%(b+1)=2%(b+1) from cc).trans (Nat.mod_eq_of_lt (by omega))
  have h1:= Nat.mod_add_div ((b-1)*b^h) (b+1)
  rw [mod] at h1
  change 2+(b+1)*fourRoot b h=(b-1)*b^h at h1
  zify [show 1 ≤ b by omega] at h1
  linear_combination h1

def risingRoot (b q : ℕ) := (b-1)*(q^2-1)/(b+1)+q
def fallingRoot (b q : ℕ) := (b-1)*(q^2-1)/(b+1)-q

private theorem root_values (b j : ℕ) (hb : 4 ≤ b) (hj : 0<j) :
    let q := b^j
    ((b:ℤ)+1)*risingRoot b q=((b:ℤ)-1)*((q:ℤ)^2-1)+(b+1)*(q:ℤ) ∧
    ((b:ℤ)+1)*fallingRoot b q=((b:ℤ)-1)*((q:ℤ)^2-1)-(b+1)*(q:ℤ) := by
  intro q
  have hq : b ≤ q := Nat.le_self_pow (by omega : j ≠ 0) b
  have u : b+1 ∣ b^2-1 := by
    have eq : b^2-1=(b+1)*(b-1) := by
      have t := Nat.sub_add_cancel (show 1 ≤ b by omega)
      have a : 1 ≤ b^2 := by nlinarith
      nlinarith only [Nat.sub_add_cancel a,congrArg (fun x => b*x) t,t]
    exact ⟨_,eq⟩
  have w := Nat.sub_dvd_pow_sub_pow (b^2) 1 j
  rw [one_pow,←pow_mul,mul_comm 2 j,pow_mul] at w
  have d : b+1 ∣ (b-1)*(q^2-1) := dvd_mul_of_dvd_right (dvd_trans u w) _
  let x := (b-1)*(q^2-1)/(b+1)
  have xv : (b+1)*x=(b-1)*(q^2-1) := Nat.mul_div_cancel' d
  have q2 : 1 ≤ q^2 := by nlinarith
  have qx : q ≤ x := by
    have l : 2*q ≤ q^2-1 := by
      have y : 2*q+1 ≤ q^2 := by nlinarith
      omega
    have u1 : (b+1)*q ≤ (b-1)*(q^2-1) := by
      have t : b+1 ≤ (b-1)*2 := by omega
      exact (Nat.mul_le_mul_right q t).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left (b-1) l)
    exact (Nat.le_div_iff_mul_le (by omega : 0<b+1)).mpr (by rwa [mul_comm])
  zify [show 1 ≤ b by omega,q2] at xv
  change ((b:ℤ)+1)*((x+q : ℕ) : ℤ)=_ ∧ ((b:ℤ)+1)*((x-q : ℕ) : ℤ)=_
  rw [Nat.cast_add,Nat.cast_sub qx]
  constructor <;> linear_combination xv

private def lo8 (r : ℕ) := block r 10 9 ++ ((2) :: ((1) :: (block r 11 8)))
private def hi8 (r : ℕ) := block r 6 13 ++ ((8*r+6) :: ((4) :: (block r 7 12)))

set_option maxHeartbeats 1500000 in
private theorem perm8 (r : ℕ) :
    (((3)::lo8 r) ++ ((5)::hi8 r)).Perm (List.range' 1 (8*r+6)) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [List.perm_iff_count] at ih ⊢
    intro d
    rw [expand,← ih d]
    simp only [lo8,hi8,List.count_cons,List.count_append,List.count_nil,grow,
      mul_add,mul_one,add_assoc,Nat.reduceAdd,zero_add]
    abel

private theorem combine8 (s b z m x0 x1 x2 x3 : ℤ) (hs : s=b-8)
    (hm : (b+1)*m=(b-1)*(b^3*z^2)-2)
    (h0 : (b-1)*(b+1)^2*x0 = E b z s 10 9)
    (h1 : (b-1)*(b+1)^2*x1 = E b z s 11 8)
    (h2 : (b-1)*(b+1)^2*x2 = E b z s 6 13)
    (h3 : (b-1)*(b+1)^2*x3 = E b z s 7 12) :
    (b-1)*(b+1)^2*(2 + b*(x0 + z*(2 + b*(1 + b*(x1 + z*(6 + b*(x2 + z*(s+6 + b*(4 + b*(x3)))))))))) =
      (b-1)*(b+1)^2*(m*(m+1)) := by
  have t : (b-1)*(b+1)^2*(m*(m+1))=(b-1)*((b+1)*m)*((b+1)*m+(b+1)) := by ring
  rw [t,hm]
  subst s
  unfold E at *
  linear_combination b^1*h0 + b^3*z^1*h1 + b^4*z^2*h2 + b^6*z^3*h3

theorem family8 (r : ℕ) :
    let b := 8*r+8
    Repair b (4*r+3) (fourRoot b (4*r+3)) 2 (6) (3) (5) := by
  intro b
  let m := fourRoot b (4*r+3)
  let z := b^(2*r)
  have hb : 4 ≤ b := by unfold b; omega
  have hm : ((b:ℤ)+1)*m=((b:ℤ)-1)*((b:ℤ)^3*(z:ℤ)^2)-2 := by
    have o : Odd (4*r+3) := ⟨2*r+1,by omega⟩
    have p := four_value b _ hb o
    have xp : (b:ℤ)^(4*r+3)=(b:ℤ)^3*(z:ℤ)^2 := by
      unfold z
      rw [Nat.cast_pow,← pow_mul,← pow_add, show 4*r+3 = 3+2*r*2 by omega]
    rw [xp] at p
    exact p
  have hs : 8*(r:ℤ)=(b:ℤ)-8 := by unfold b;push_cast;ring
  have zeta (a c : ℕ) :
      ((b:ℤ)-1)*((b:ℤ)+1)^2*(Nat.ofDigits b (block r a c) : ℕ) =
        E b z (8*r) a c := by
    unfold z; rw [Nat.cast_pow]; exact block_val b r a c
  have eq := combine8 (8*r) b z m _ _ _ _ hs hm
    (zeta 10 9) (zeta 11 8) (zeta 6 13) (zeta 7 12)
  have nz : ((b:ℤ)-1)*((b:ℤ)+1)^2 ≠ 0 := by
    have : (1:ℤ)<b := by omega
    positivity
  have use := mul_left_cancel₀ nz eq
  apply finish (lo8 r) (hi8 r)
  · rw [show b-2=8*r+6 by unfold b;omega]
    exact perm8 r
  · simp [lo8,width]; omega
  · simp [hi8,width]; omega
  · omega
  · unfold b;omega
  · omega
  · omega
  simp only [lo8,hi8,List.cons_append,List.append_assoc,Nat.ofDigits_append,
    Nat.ofDigits_cons,width]
  zify
  unfold z m at use
  simpa only [Nat.cast_pow,Nat.coe_ofDigits] using use

#print axioms family8


private def lo10 (r : ℕ) := block r 12 9 ++ ((4) :: ((2) :: (block r 11 10 ++ ((3) :: ([])))))
private def hi10 (r : ℕ) := (5) :: (block r 8 13 ++ ((8*r+8) :: ((6) :: (block r 7 14))))

set_option maxHeartbeats 1500000 in
private theorem perm10 (r : ℕ) :
    (((1)::lo10 r) ++ ((8*r+7)::hi10 r)).Perm (List.range' 1 (8*r+8)) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [List.perm_iff_count] at ih ⊢
    intro d
    rw [expand,← ih d]
    simp only [lo10,hi10,List.count_cons,List.count_append,List.count_nil,grow,
      mul_add,mul_one,add_assoc,Nat.reduceAdd,zero_add]
    abel

private theorem combine10 (s b z m x0 x1 x2 x3 : ℤ) (hs : s=b-10)
    (hm : (b+1)*m=(b-1)*((b^2*z)^2-1)+(b+1)*(b^2*z))
    (h0 : (b-1)*(b+1)^2*x0 = E b z s 12 9)
    (h1 : (b-1)*(b+1)^2*x1 = E b z s 11 10)
    (h2 : (b-1)*(b+1)^2*x2 = E b z s 8 13)
    (h3 : (b-1)*(b+1)^2*x3 = E b z s 7 14) :
    (b-1)*(b+1)^2*(2 + b*(x0 + z*(4 + b*(2 + b*(x1 + z*(3 + b*(s+8 + b*(5 + b*(x2 + z*(s+8 + b*(6 + b*(x3)))))))))))) =
      (b-1)*(b+1)^2*(m*(m+1)) := by
  have t : (b-1)*(b+1)^2*(m*(m+1))=(b-1)*((b+1)*m)*((b+1)*m+(b+1)) := by ring
  rw [t,hm]
  subst s
  unfold E at *
  linear_combination b^1*h0 + b^3*z^1*h1 + b^6*z^2*h2 + b^8*z^3*h3

theorem family10 (r : ℕ) :
    let b := 8*r+10
    Repair b (4*r+4) (risingRoot b (b^(2*r+2))) 2 (8*r+8) (1) (8*r+7) := by
  intro b
  let m := risingRoot b (b^(2*r+2))
  let z := b^(2*r)
  have hb : 4 ≤ b := by unfold b; omega
  have hm : ((b:ℤ)+1)*m=((b:ℤ)-1)*(((b:ℤ)^2*(z:ℤ))^2-1)+((b:ℤ)+1)*((b:ℤ)^2*(z:ℤ)) := by
    have p := (root_values b (2*r+2) hb (by omega)).1
    have xp : b^(2*r+2)=b^2*z := by unfold z;rw [pow_add,mul_comm]
    unfold m
    simp only [xp,Nat.cast_mul,Nat.cast_pow] at p ⊢
    exact p
  have hs : 8*(r:ℤ)=(b:ℤ)-10 := by unfold b;push_cast;ring
  have zeta (a c : ℕ) :
      ((b:ℤ)-1)*((b:ℤ)+1)^2*(Nat.ofDigits b (block r a c) : ℕ) =
        E b z (8*r) a c := by
    unfold z; rw [Nat.cast_pow]; exact block_val b r a c
  have eq := combine10 (8*r) b z m _ _ _ _ hs hm
    (zeta 12 9) (zeta 11 10) (zeta 8 13) (zeta 7 14)
  have nz : ((b:ℤ)-1)*((b:ℤ)+1)^2 ≠ 0 := by
    have : (1:ℤ)<b := by omega
    positivity
  have use := mul_left_cancel₀ nz eq
  apply finish (lo10 r) (hi10 r)
  · rw [show b-2=8*r+8 by unfold b;omega]
    exact perm10 r
  · simp [lo10,width]; omega
  · simp [hi10,width]; omega
  · omega
  · unfold b;omega
  · omega
  · omega
  simp only [lo10,hi10,List.cons_append,List.append_assoc,Nat.ofDigits_append,
    Nat.ofDigits_cons,List.nil_append,width]
  zify
  unfold z m at use
  simpa only [Nat.cast_pow,Nat.coe_ofDigits] using use

#print axioms family10


private def lo12 (r : ℕ) := (8*r+6) :: ((9) :: (block r 6 17 ++ ((8*r+10) :: ((4) :: (block r 11 12)))))
private def hi12 (r : ℕ) := block r 10 13 ++ ((2) :: ((1) :: ((8*r+7) :: ((8) :: (block r 7 16)))))

set_option maxHeartbeats 1500000 in
private theorem perm12 (r : ℕ) :
    (((3)::lo12 r) ++ ((5)::hi12 r)).Perm (List.range' 1 (8*r+10)) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [List.perm_iff_count] at ih ⊢
    intro d
    rw [expand,← ih d]
    simp only [lo12,hi12,List.count_cons,List.count_append,List.count_nil,grow,
      mul_add,mul_one,add_assoc,Nat.reduceAdd,zero_add]
    abel

private theorem combine12 (s b z m x0 x1 x2 x3 : ℤ) (hs : s=b-12)
    (hm : (b+1)*m=(b-1)*(b^5*z^2)-2)
    (h0 : (b-1)*(b+1)^2*x0 = E b z s 6 17)
    (h1 : (b-1)*(b+1)^2*x1 = E b z s 11 12)
    (h2 : (b-1)*(b+1)^2*x2 = E b z s 10 13)
    (h3 : (b-1)*(b+1)^2*x3 = E b z s 7 16) :
    (b-1)*(b+1)^2*(2 + b*(s+6 + b*(9 + b*(x0 + z*(s+10 + b*(4 + b*(x1 + z*(6 + b*(x2 + z*(2 + b*(1 + b*(s+7 + b*(8 + b*(x3)))))))))))))) =
      (b-1)*(b+1)^2*(m*(m+1)) := by
  have t : (b-1)*(b+1)^2*(m*(m+1))=(b-1)*((b+1)*m)*((b+1)*m+(b+1)) := by ring
  rw [t,hm]
  subst s
  unfold E at *
  linear_combination b^3*h0 + b^5*z^1*h1 + b^6*z^2*h2 + b^10*z^3*h3

theorem family12 (r : ℕ) :
    let b := 8*r+12
    Repair b (4*r+5) (fourRoot b (4*r+5)) 2 (6) (3) (5) := by
  intro b
  let m := fourRoot b (4*r+5)
  let z := b^(2*r)
  have hb : 4 ≤ b := by unfold b; omega
  have hm : ((b:ℤ)+1)*m=((b:ℤ)-1)*((b:ℤ)^5*(z:ℤ)^2)-2 := by
    have o : Odd (4*r+5) := ⟨2*r+2,by omega⟩
    have p := four_value b _ hb o
    have xp : (b:ℤ)^(4*r+5)=(b:ℤ)^5*(z:ℤ)^2 := by
      unfold z
      rw [Nat.cast_pow,← pow_mul,← pow_add, show 4*r+5 = 5+2*r*2 by omega]
    rw [xp] at p
    exact p
  have hs : 8*(r:ℤ)=(b:ℤ)-12 := by unfold b;push_cast;ring
  have zeta (a c : ℕ) :
      ((b:ℤ)-1)*((b:ℤ)+1)^2*(Nat.ofDigits b (block r a c) : ℕ) =
        E b z (8*r) a c := by
    unfold z; rw [Nat.cast_pow]; exact block_val b r a c
  have eq := combine12 (8*r) b z m _ _ _ _ hs hm
    (zeta 6 17) (zeta 11 12) (zeta 10 13) (zeta 7 16)
  have nz : ((b:ℤ)-1)*((b:ℤ)+1)^2 ≠ 0 := by
    have : (1:ℤ)<b := by omega
    positivity
  have use := mul_left_cancel₀ nz eq
  apply finish (lo12 r) (hi12 r)
  · rw [show b-2=8*r+10 by unfold b;omega]
    exact perm12 r
  · simp [lo12,width]; omega
  · simp [hi12,width]; omega
  · omega
  · unfold b;omega
  · omega
  · omega
  simp only [lo12,hi12,List.cons_append,List.append_assoc,Nat.ofDigits_append,
    Nat.ofDigits_cons,width]
  zify
  unfold z m at use
  simpa only [Nat.cast_pow,Nat.coe_ofDigits] using use

#print axioms family12


private def lo14 (r : ℕ) := (8*r+8) :: ((9) :: (block r 8 17 ++ ((8*r+11) :: ((6) :: (block r 11 14 ++ ((3) :: ([])))))))
private def hi14 (r : ℕ) := (5) :: (block r 12 13 ++ ((4) :: ((1) :: ((8*r+7) :: ((10) :: (block r 7 18))))))

set_option maxHeartbeats 1500000 in
private theorem perm14 (r : ℕ) :
    (((2)::lo14 r) ++ ((8*r+12)::hi14 r)).Perm (List.range' 1 (8*r+12)) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [List.perm_iff_count] at ih ⊢
    intro d
    rw [expand,← ih d]
    simp only [lo14,hi14,List.count_cons,List.count_append,List.count_nil,grow,
      mul_add,mul_one,add_assoc,Nat.reduceAdd,zero_add]
    abel

private theorem combine14 (s b z m x0 x1 x2 x3 : ℤ) (hs : s=b-14)
    (hm : (b+1)*m=(b-1)*((b^3*z)^2-1)-(b+1)*(b^3*z))
    (h0 : (b-1)*(b+1)^2*x0 = E b z s 8 17)
    (h1 : (b-1)*(b+1)^2*x1 = E b z s 11 14)
    (h2 : (b-1)*(b+1)^2*x2 = E b z s 12 13)
    (h3 : (b-1)*(b+1)^2*x3 = E b z s 7 18) :
    (b-1)*(b+1)^2*(2 + b*(s+8 + b*(9 + b*(x0 + z*(s+11 + b*(6 + b*(x1 + z*(3 + b*(s+12 + b*(5 + b*(x2 + z*(4 + b*(1 + b*(s+7 + b*(10 + b*(x3)))))))))))))))) =
      (b-1)*(b+1)^2*(m*(m+1)) := by
  have t : (b-1)*(b+1)^2*(m*(m+1))=(b-1)*((b+1)*m)*((b+1)*m+(b+1)) := by ring
  rw [t,hm]
  subst s
  unfold E at *
  linear_combination b^3*h0 + b^5*z^1*h1 + b^8*z^2*h2 + b^12*z^3*h3

theorem family14 (r : ℕ) :
    let b := 8*r+14
    Repair b (4*r+6) (fallingRoot b (b^(2*r+3))) 2 (8*r+12) (2) (8*r+12) := by
  intro b
  let m := fallingRoot b (b^(2*r+3))
  let z := b^(2*r)
  have hb : 4 ≤ b := by unfold b; omega
  have hm : ((b:ℤ)+1)*m=((b:ℤ)-1)*(((b:ℤ)^3*(z:ℤ))^2-1)-((b:ℤ)+1)*((b:ℤ)^3*(z:ℤ)) := by
    have p := (root_values b (2*r+3) hb (by omega)).2
    have xp : b^(2*r+3)=b^3*z := by unfold z;rw [pow_add,mul_comm]
    unfold m
    simp only [xp,Nat.cast_mul,Nat.cast_pow] at p ⊢
    exact p
  have hs : 8*(r:ℤ)=(b:ℤ)-14 := by unfold b;push_cast;ring
  have zeta (a c : ℕ) :
      ((b:ℤ)-1)*((b:ℤ)+1)^2*(Nat.ofDigits b (block r a c) : ℕ) =
        E b z (8*r) a c := by
    unfold z; rw [Nat.cast_pow]; exact block_val b r a c
  have eq := combine14 (8*r) b z m _ _ _ _ hs hm
    (zeta 8 17) (zeta 11 14) (zeta 12 13) (zeta 7 18)
  have nz : ((b:ℤ)-1)*((b:ℤ)+1)^2 ≠ 0 := by
    have : (1:ℤ)<b := by omega
    positivity
  have use := mul_left_cancel₀ nz eq
  apply finish (lo14 r) (hi14 r)
  · rw [show b-2=8*r+12 by unfold b;omega]
    exact perm14 r
  · simp [lo14,width]; omega
  · simp [hi14,width]; omega
  · omega
  · unfold b;omega
  · omega
  · omega
  simp only [lo14,hi14,List.cons_append,List.append_assoc,Nat.ofDigits_append,
    Nat.ofDigits_cons,List.nil_append,width]
  zify
  unfold z m at use
  simpa only [Nat.cast_pow,Nat.coe_ofDigits] using use

#print axioms family14
/-- A single trial root per base. The small bases use exactly the
same formulas. -/
def root (b : ℕ) :=
  let h := b/2-1
  let q := b^(h/2)
  if b%4=0 then fourRoot b h
  else if b%8=2 then risingRoot b q
  else fallingRoot b q

/-- The digit at the start of each half is specified before and after
the changes. The two cases 4 and 6 are exact, as are all bases 8r+6. -/
theorem even_edits (b : ℕ) (hb : 4 ≤ b) (ev : b%2=0) :
    let h := b/2-1
    let m := root b
    if b=4 then Repair b h m 2 1 2 1
    else if b%4=0 then Repair b h m 2 6 3 5
    else if b%8=2 then Repair b h m 2 (b-2) 1 (b-3)
    else Repair b h m 2 (b-2) 2 (b-2) := by
  dsimp only
  split_ifs with s p q
  · subst b
    exact ⟨[],[],by decide⟩
  · rcases (show (∃ r, b=8*r+8) ∨ (∃ r, b=8*r+12) from by
       by_cases z : b%8=0
       · exact Or.inl ⟨b/8-1,by omega⟩
       · exact Or.inr ⟨b/8-1,by omega⟩) with ⟨r,hr⟩|⟨r,hr⟩
    · unfold root
      simp only [if_pos p,show b/2-1=4*r+3 by omega]
      rw [hr]; exact family8 r
    · unfold root
      simp only [if_pos p,show b/2-1=4*r+5 by omega]
      rw [hr]; exact family12 r
  · obtain ⟨r,hr⟩ : ∃ r, b=8*r+10 := ⟨b/8-1,by omega⟩
    unfold root
    simp only [if_neg p,if_pos q,show (4*r+4)/2=2*r+2 by omega,
      show b/2-1=4*r+4 by omega,show b-2=8*r+8 by omega,show b-3=8*r+7 by omega]
    rw [hr]; exact family10 r
  · by_cases small : b=6
    · subst b; exact ⟨[3],[1],by decide⟩
    obtain ⟨r,hr⟩ : ∃ r, b=8*r+14 := ⟨b/8-1,by omega⟩
    unfold root
    simp only [if_neg p,if_neg q,show (4*r+6)/2=2*r+3 by omega,
      show b/2-1=4*r+6 by omega,show b-2=8*r+12 by omega]
    rw [hr]; exact family14 r

#print axioms even_edits

end PronicEdits
