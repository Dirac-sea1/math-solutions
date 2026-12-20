import OMAStatements.S_oeis_a065075

/-!
# A065075: a sufficient criterion using exits of the preceding block

The target definition is from @bear20252026. The running-total interpretation
and decimal-block method are due to @vick33 (oeis-a065075.R1). The orbit
and digit lemmas below follow that reduction. The exit composition, choice
of carry length, and interval implication are the subject of this file.
-/

namespace A065075Exit
open OMA.S_oeis_a065075

def orbit : ℕ → ℕ
  | 0 => 1
  | i+1 => orbit i + digitSum (orbit i)

theorem term (i : ℕ) : a065075 (i+2) = digitSum (orbit i) := by
  have fold : ((List.range i).foldl (fun acc _ => a065075Step acc) (1,2)) =
      (digitSum (orbit i), orbit (i+1)) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [List.range_succ, List.foldl_append, ih]
      rfl
  unfold a065075
  simp only [Nat.add_sub_cancel, fold]

private theorem unit_large (i : ℕ) : orbit i % 3 ≠ 0 ∧ i+1 ≤ orbit i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h : orbit i % 3 = digitSum (orbit i) % 3 := Nat.modEq_three_digits_sum _
    rw [orbit]
    omega

private theorem split (x : ℕ) : digitSum x = x%10 + digitSum (x/10) := by
  by_cases hx : x=0
  · simp [hx]
  · unfold digitSum
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx),List.sum_cons]

private theorem single {j : ℕ} (hj : j<10) : digitSum j=j := by
  rw [split, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  simp [digitSum]

theorem concat (a t k : ℕ) (ht : t<10^k) :
    digitSum (a*10^k+t) = digitSum a + digitSum t := by
  induction k generalizing t with
  | zero =>
    have : t=0 := by simpa using ht
    simp [this,digitSum]
  | succ k ih =>
    rw [pow_succ] at ht ⊢
    have hq : t/10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr ht
    have e : a*(10^k*10)+t = t + 10*(a*10^k) := by ring
    rw [split (a*(10^k*10)+t), e, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide : 0<10)]
    rw [Nat.add_comm (t/10), ih _ hq]
    conv_rhs => rw [split t]
    omega

private theorem bound {x k : ℕ} (hx : x < 10^k) : digitSum x ≤ 9*k := by
  induction k generalizing x with
  | zero =>
    have : x=0 := by simpa using hx
    simp [this,digitSum]
  | succ k ih =>
    rw [pow_succ] at hx
    have := ih ((Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr hx)
    rw [split]
    omega

private theorem append_digit (p j : ℕ) (hj : j<10) :
    digitSum (p*10+j) = digitSum p+j := by
  simpa only [pow_one, single hj] using concat p j 1 (by simpa using hj)

/-- Offset relative to the right endpoint of the block. Inputs beyond
the block are allowed: the corresponding trajectory skips the block. -/
def exitAt (d k t : ℕ) : ℕ :=
  match k with
  | 0 => if t=0 then d-1 else t-1
  | k+1 => (List.range 10).foldl (fun z j => exitAt (d+j) k z) t

/-- An exit reached by the local recursion is an actual orbit point.
The extra bound B is uniform across all children. -/
theorem exit_reached {p k t i B : ℕ} (hp : 0 < digitSum p)
    (he : orbit i = p*10^k+t) (ht : t<B) (hb : digitSum p + 9*k ≤ B) :
    exitAt (digitSum p) k t < B ∧
    ∃ n, orbit n = (p+1)*10^k + exitAt (digitSum p) k t := by
  induction k generalizing p t i with
  | zero =>
    simp only [pow_zero, mul_one] at he ⊢
    rw [exitAt]
    by_cases h : t=0
    · rw [if_pos h]
      refine ⟨by omega, i+1, ?_⟩
      rw [orbit, show orbit i=p by omega]
      omega
    · rw [if_neg h]
      exact ⟨by omega,i,by omega⟩
  | succ k ih =>
    let f := fun (z j : ℕ) => exitAt (digitSum p+j) k z
    have walk (a : ℕ) (ha : a ≤ 10) :
        (List.range a).foldl f t < B ∧
        ∃ n, orbit n = (p*10+a)*10^k + (List.range a).foldl f t := by
      induction a with
      | zero =>
        refine ⟨ht,i,?_⟩
        simp only [List.range_zero, List.foldl_nil, Nat.add_zero]
        rw [he, pow_succ]
        ring
      | succ a prev =>
        obtain ⟨hz,n,hn⟩ := prev (by omega)
        have eq := append_digit p a (by omega)
        have step := ih (p:=p*10+a) (by omega) hn hz (by omega)
        rw [eq] at step
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ← Nat.add_assoc]
        exact step
    have result := walk 10 (by decide)
    rw [exitAt, show (p+1)*10^(k+1)=(p*10+10)*10^k by ring]
    exact result


private theorem record_prefix (b : ℕ) :
    ∃ p, digitSum p = b ∧ ∀ q ≤ p, digitSum q ≤ b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases h : b < 9
    · exact ⟨b, single (by omega), fun q hq => (Nat.digit_sum_le 10 q).trans hq⟩
    obtain ⟨p,hp,hq⟩ := ih (b-9) (by omega)
    refine ⟨p*10+9, ?_, ?_⟩
    · rw [append_digit p 9 (by decide)]
      omega
    · intro q hle
      have := hq (q/10) (by omega)
      rw [split q]
      omega

/-- A prefix with a prescribed carry length and a small uniform bound
on digit sums before it. -/
theorem choose_prefix (d r : ℕ) (hr : 9*r<d) :
    ∃ p, 0 < p ∧ digitSum p = d ∧ digitSum (p-1) = d-1 ∧
      digitSum (p+1) = d+1-9*r ∧ ∀ q ≤ p, digitSum q ≤ d+8 := by
  induction r generalizing d with
  | zero =>
    obtain ⟨a,ha,hq⟩ := record_prefix (d-1)
    refine ⟨a*10+1,by omega,?_,?_,?_,?_⟩
    · rw [append_digit a 1 (by decide)]
      omega
    · rw [show a*10+1-1=a*10+0 by omega, append_digit a 0 (by decide)]
      omega
    · rw [show a*10+1+1=a*10+2 by omega, append_digit a 2 (by decide)]
      omega
    · intro q h
      have := hq (q/10) (by omega)
      rw [split q]
      omega
  | succ r ih =>
    obtain ⟨a,_,ha,_,hn,hq⟩ := ih (d-9) (by omega)
    refine ⟨a*10+9,by omega,?_,?_,?_,?_⟩
    · rw [append_digit a 9 (by decide)]
      omega
    · rw [show a*10+9-1=a*10+8 by omega, append_digit a 8 (by decide)]
      omega
    · rw [show a*10+9+1=(a+1)*10+0 by omega, append_digit (a+1) 0 (by decide)]
      omega
    · intro q h
      have := hq (q/10) (by omega)
      rw [split q]
      omega

theorem entrance {d k p : ℕ} (hp : 0 < p) (hd : digitSum p=d)
    (hprev : digitSum (p-1)=d-1) (hbound : ∀ q ≤ p, digitSum q ≤ d+8)
    (hpos : 0<d) (hroom : d+9*k<10^k) :
    ∃ i t, orbit i = p*10^k + t ∧ t<d+9*k ∧ (d+t)%3 ≠ 0 := by
  classical
  have hk : k ≠ 0 := by
    intro e
    rw [e,pow_zero] at hroom
    omega
  have hw : 10 ≤ 10^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0<10) (show 1≤k by omega)
  let M := 10^k
  have hm : 10 ≤ M := hw
  have first : ∃ i, p*M ≤ orbit i :=
    ⟨p*M,by have := (unit_large (p*M)).2; omega⟩
  let j := Nat.find first
  have hj : p*M ≤ orbit j := Nat.find_spec first
  have hj0 : j ≠ 0 := by
    intro h
    rw [h,orbit] at hj
    have := Nat.le_mul_of_pos_left M hp
    omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hb : orbit i < p*M :=
    Nat.lt_of_not_ge (Nat.find_min first (show i<j by omega))
  let q := orbit i / M
  let v := orbit i % M
  have hv : v<M := Nat.mod_lt _ (by omega)
  have hq : q<p := (Nat.div_lt_iff_lt_mul (show 0<M by omega)).mpr hb
  have hrep : orbit i = q*M+v := by
    dsimp [q,v]
    rw [Nat.mul_comm,Nat.div_add_mod]
  have hs : digitSum (orbit i) = digitSum q + digitSum v := by
    rw [hrep]
    exact concat q v k hv
  have hvb : digitSum v ≤ 9*k := bound hv
  have hsuc : orbit j = orbit i + digitSum (orbit i) := by rw [hi,orbit]
  let t := orbit j - p*M
  have ht : t<d+9*k := by
    dsimp [t]
    by_cases heq : q=p-1
    · rw [heq,hprev] at hs
      omega
    · have hg := Nat.mul_le_mul_right M (show q+2≤p by omega)
      rw [Nat.add_mul] at hg
      have := hbound q (by omega)
      omega
  have eq : orbit j = p*M+t := by dsimp [t]; omega
  refine ⟨j,t,eq,ht,?_⟩
  have hu := (unit_large j).1
  have hmod : orbit j % 3 = digitSum (orbit j) % 3 := Nat.modEq_three_digits_sum _
  have hdigit : digitSum (orbit j) = d+digitSum t := by
    rw [eq, concat p t k (by omega), hd]
  have htm : t%3 = digitSum t%3 := Nat.modEq_three_digits_sum _
  omega

/-- One certified common exit digit sum yields an interval in a residue
class modulo nine. This is an implication, with no assumption on main. -/
theorem sweep {d k b : ℕ} (hroom : d+9*k<10^k)
    (hcert : ∀ t, t<d+9*k → (d+t)%3≠0 → digitSum (exitAt d k t)=b)
    (r : ℕ) (hr : 9*r<d) :
    ∃ n : ℕ, 1 ≤ n ∧ a065075 n = d+1-9*r+b := by
  obtain ⟨p,hp,hd,hprev,hsucc,hbound⟩ := choose_prefix d r hr
  obtain ⟨i,t,hi,ht,hu⟩ := entrance hp hd hprev hbound (by omega) hroom
  have cross := exit_reached (by omega : 0<digitSum p) hi ht (by omega)
  rw [hd] at cross
  obtain ⟨hex,n,hn⟩ := cross
  refine ⟨n+2,by omega,?_⟩
  rw [term, hn, concat _ _ k (hex.trans hroom), hsucc, hcert t ht hu]

#print axioms term
#print axioms concat
#print axioms exit_reached
#print axioms choose_prefix
#print axioms entrance
#print axioms sweep

end A065075Exit

