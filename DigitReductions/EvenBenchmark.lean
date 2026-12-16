import Mathlib

/-!
# A near-permutation in every even base, OEIS A382055

For h ≥ 1 put b = 2h+2, m = b^(h+1)/(b+1) rounded down.
The digits of m(m+1) are all distinct and omit precisely h and h+1
from the full base alphabet. The two surplus digits are 0 and b-1.
Moreover b-1 divides m and m < b^h. Combined with the one-gap
criterion, improving the number of required digits by one in this
range would suffice.

The multiples-of-four example was observed by @PianothShaveck
(Left to Solve note 2261340). The block representation is inspired
by @mrcoven94's argument for a different root in bases 8r+6.
Sources:
https://oeis.org/A382055
https://github.com/lefttosolve2/open-math-agents/blob/7d6d864f0d4390ef8983b6fa636c366dadcc1ab6/proofs/oeis-a382055.R1.H3.R1.H1.lean
-/

namespace EvenBenchmark

/-- Start with the largest term in the first progression and the
smallest in the second. All positions are read from the units end. -/
def zig : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k+1, a, c => (a+2*k) :: c :: zig k a (c+2)

theorem width (k a c : ℕ) : (zig k a c).length = 2*k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => simp only [zig,List.length_cons,ih]; omega

private theorem occurrences (k a c d : ℕ) :
    (zig k a c).count d = (List.range' a k 2).count d + (List.range' c k 2).count d := by
  induction k generalizing c with
  | zero => simp [zig]
  | succ k ih =>
    rw [List.range'_concat (s := a), List.range'_succ (s := c)]
    simp only [zig,List.count_append,List.count_cons,List.count_nil,ih]
    omega

private theorem count_two (a k d : ℕ) :
    (List.range' a k 2).count d =
    if a ≤ d ∧ d < a+2*k ∧ d%2=a%2 then 1 else 0 := by
  rw [List.count_range' (by decide : (0:ℕ) < 2)]
  have e : (∃ i < k, d=a+2*i) ↔ a ≤ d ∧ d < a+2*k ∧ d%2=a%2 := by
    constructor
    · rintro ⟨i,h,rfl⟩; omega
    · intro h; exact ⟨(d-a)/2,by omega,by omega⟩
  simp only [e]

/-- Odd h = 2k+1 corresponds to j=0, even h = 2k+2 to j=1. -/
def word (k j : ℕ) : List ℕ :=
  0 :: (zig (k+j) (2*k+5) 1 ++ (2*k+3+j) :: zig k 2 (2*k+4+2*j))

set_option maxHeartbeats 2400000 in
theorem alphabet (k j : ℕ) (hj : j ≤ 1) :
    ((2*k+1+j) :: (2*k+2+j) :: word k j).Perm (List.range' 0 (4*k+4+2*j)) := by
  rw [List.perm_iff_count]
  intro d
  have c : (List.range' 0 (4*k+4+2*j)).count d =
      if d < 4*k+4+2*j then 1 else 0 := by
    rw [List.count_range' (by decide : (0:ℕ) < 1)]
    simp
  rw [c]
  simp only [word,List.count_cons,List.count_append,occurrences,count_two,beq_iff_eq]
  interval_cases j <;> split_ifs <;> omega

/-- Closed form for an interleaved pair of progressions. -/
def eval (b z k a c : ℤ) : ℤ :=
  ((a+b*c)*(b+1)-2*(b^2+b+1))*(z-1) + 2*k*(b+1)*(b*z-1)

theorem zig_eval (k b a c : ℕ) :
    ((b:ℤ)-1)*((b:ℤ)+1)^2 * (Nat.ofDigits b (zig k a c) : ℕ) =
      eval b ((b:ℤ)^(2*k)) k a c := by
  induction k generalizing c with
  | zero => simp [eval,zig]
  | succ k ih =>
    have h := ih (c+2)
    simp only [zig,Nat.ofDigits_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ,
      show 2*(k+1)=2*k+2 by omega,pow_add] at h ⊢
    unfold eval at h ⊢
    linear_combination (b:ℤ)^2*h

theorem value (k j b : ℕ) :
    Nat.ofDigits b (word k j) = b*(Nat.ofDigits b (zig (k+j) (2*k+5) 1) +
      b^(2*(k+j))*(2*k+3+j+b*Nat.ofDigits b (zig k 2 (2*k+4+2*j)))) := by
  simp only [word,Nat.ofDigits_cons,Nat.ofDigits_append,width,zero_add]

private theorem anchor (n b : ℕ) (hb : 1 < b) :
    (b+1)*((b^(2*n+2)-1)/(b+1))+1=b^(2*n+2) ∧
    b-1 ∣ (b^(2*n+2)-1)/(b+1) := by
  have hk : (b-1)*(b+1) ∣ b^(2*n+2)-1 := by
    have aux := Nat.sub_dvd_pow_sub_pow (b^2) 1 (n+1)
    rw [one_pow, ← pow_mul, show 2*(n+1)=2*n+2 by omega] at aux
    have eq : (b-1)*(b+1)=b^2-1 := by
      have e := Nat.sub_add_cancel (show 1 ≤ b by omega)
      have e' := Nat.sub_add_cancel (show 1 ≤ b^2 by nlinarith)
      nlinarith
    rwa [eq]
  obtain ⟨c,hc⟩ := hk
  have ht : (b^(2*n+2)-1)/(b+1)=(b-1)*c := by
    rw [hc,show (b-1)*(b+1)*c=(b-1)*c*(b+1) by ring, Nat.mul_div_cancel _ (by omega)]
  have f := Nat.sub_add_cancel (show 1 ≤ b^(2*n+2) from Nat.one_le_pow _ _ (by omega))
  refine ⟨?_,c,ht⟩
  rw [ht]
  nlinarith only [f,hc]

private theorem product_id (k j b m x y z : ℤ)
    (hj : j = 0 ∨ j = 1) (hb : b=4*k+4+2*j)
    (hm : (b+1)*m=b^j.toNat*(b^2*z-1))
    (hx : (b-1)*(b+1)^2*x = eval b (z*(b^j.toNat)^2) (k+j) (2*k+5) 1)
    (hy : (b-1)*(b+1)^2*y = eval b z k 2 (2*k+4+2*j)) :
    (b-1)*(b+1)^2*(b*(x+(z*(b^j.toNat)^2)*(2*k+3+j+b*y))) =
    (b-1)*(b+1)^2*(m*(m+1)) := by
  have eq : (b-1)*(b+1)^2*(m*(m+1)) = (b-1)*((b+1)*m)*((b+1)*m+b+1) := by ring
  rw [eq,hm]
  unfold eval at *
  rcases hj with rfl|rfl
  · subst b
    norm_num at hx hy ⊢
    linear_combination (4*k+4)*hx+(4*k+4)^2*z*hy
  · subst b
    norm_num at hx hy ⊢
    linear_combination (4*k+6)*hx+(4*k+6)^4*z*hy

theorem formula (k j : ℕ) (hj : j ≤ 1) :
    let b := 4*k+4+2*j
    let root := b^j*((b^(2*k+2)-1)/(b+1))
    Nat.ofDigits b (word k j) = root*(root+1) := by
  intro b m
  let z := b^(2*k)
  have h : 1 < b := by unfold b; omega
  have dm : (b+1)*m+b^j=b^j*(b^2*z) := by
    have e := (anchor k b h).1
    rw [pow_add,mul_comm (b^(2*k))] at e
    change (b+1)*((b^2*z-1)/(b+1))+1=b^2*z at e
    unfold m
    rw [pow_add,mul_comm (b^(2*k))]
    change (b+1)*(b^j*((b^2*z-1)/(b+1)))+b^j=b^j*(b^2*z)
    linear_combination b^j*e
  have em : ((b:ℤ)+1)*m=(b:ℤ)^j*((b:ℤ)^2*z-1) := by
    zify at dm
    linear_combination dm
  have x := zig_eval (k+j) b (2*k+5) 1
  have y := zig_eval k b 2 (2*k+4+2*j)
  have ez : ((b:ℤ)^(2*k)) = z := by unfold z; push_cast; rfl
  have et : (b:ℤ)^(2*(k+j)) = (z:ℤ)*((b:ℤ)^j)^2 := by
    rw [mul_add,pow_add,ez,← pow_mul,mul_comm 2 j]
  rw [et] at x
  rw [ez] at y
  have gb : (b:ℤ)=4*k+4+2*j := by unfold b; push_cast; ring
  have gj : (j:ℤ)=0 ∨ (j:ℤ)=1 := by omega
  have result := product_id (k:ℤ) j b m
    (Nat.ofDigits b (zig (k+j) (2*k+5) 1) : ℕ) (Nat.ofDigits b (zig k 2 (2*k+4+2*j)) : ℕ)
    z gj gb (by simpa only [Int.toNat_natCast] using em)
    (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Int.toNat_natCast] using x)
    (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using y)
  have nz : ((b:ℤ)-1)*((b:ℤ)+1)^2 ≠ 0 := by
    have : (1:ℤ)<b := by omega
    positivity
  have exactv := mul_left_cancel₀ nz result
  rw [value]
  zify
  rw [et]
  simpa only [Int.toNat_natCast,Nat.coe_ofDigits] using exactv

private theorem noLastZero (ds : List ℕ) (n : ds.Nodup)
    (first : ∃ t, ds=0::t ∧ t ≠ []) :
    ∀ h : ds ≠ [], ds.getLast h ≠ 0 := by
  obtain ⟨t,rfl,ht⟩ := first
  have z := (List.nodup_cons.mp n).1
  intro h bad
  have a := List.getLast_mem ht
  rw [List.getLast_cons ht] at bad
  exact z (bad ▸ a)

theorem construction (k j : ℕ) (hj : j ≤ 1) :
    let h := 2*k+1+j
    let b := 2*h+2
    let m := b^(h+1)/(b+1)
    m < b^h ∧ b-1 ∣ m ∧
      (h :: (h+1) :: Nat.digits b (m*(m+1))).Perm (List.range' 0 b) := by
  intro h b m
  have hb : b=4*k+4+2*j := by unfold b h; omega
  have pos : 1<b := by omega
  let w := (b^(2*k+2)-1)/(b+1)
  have he : (b+1)*w+1=b^(2*k+2) := (anchor k b pos).1
  have hm : m=b^j*w := by
    unfold m
    have exp : h+1=2*k+2+j := by unfold h; omega
    have rem : b^j<b+1 := by
      interval_cases j <;> simp
      omega
    rw [exp,pow_add,← he]
    apply Nat.div_eq_of_lt_le
    · nlinarith only [Nat.zero_le (b^j)]
    · nlinarith only [rem]
  have less : m<b^h := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b+1)).mpr
    rw [pow_succ]
    nlinarith only [show 0 < b^h by positivity]
  have d : b-1 ∣ m := by
    rw [hm]
    exact dvd_mul_of_dvd_right (anchor k b pos).2 _
  refine ⟨less,d,?_⟩
  have p : (h :: (h+1) :: word k j).Perm (List.range' 0 b) := by
    rw [hb,show h=2*k+1+j from rfl,show 2*k+1+j+1=2*k+2+j by omega]
    exact alphabet k j hj
  have nod := p.nodup_iff.mpr (List.nodup_range' 1)
  have distinct := (List.nodup_cons.mp (List.nodup_cons.mp nod).2).2
  have lim (x : ℕ) (hx : x ∈ word k j) : x < b := by
    have u := p.mem_iff.mp (List.mem_cons_of_mem h (List.mem_cons_of_mem (h+1) hx))
    exact (by simpa using (List.mem_range'_1.mp u).2)
  have last := noLastZero (word k j) distinct ⟨_,rfl,by simp⟩
  have eval : Nat.ofDigits b (word k j) = m*(m+1) := by
    rw [hm]
    unfold w
    rw [hb]
    exact formula k j hj
  rw [← eval,Nat.digits_ofDigits b pos (word k j) lim last]
  exact p

/-- A pronic number of full length with exactly the two central digits
absent from 0,...,b-1, in every even base b ≥ 4. -/
theorem benchmark (h : ℕ) (hh : 1 ≤ h) :
    let b := 2*h+2
    let m := b^(h+1)/(b+1)
    m < b^h ∧ b-1 ∣ m ∧
      (h :: (h+1) :: Nat.digits b (m*(m+1))).Perm (List.range' 0 b) := by
  obtain ⟨k,j,hj,rfl⟩ : ∃ k j : ℕ, j ≤ 1 ∧ h=2*k+1+j :=
    ⟨(h-1)/2,(h-1)%2,by omega,by omega⟩
  exact construction k j hj

theorem missing (h : ℕ) (hh : 1 ≤ h) :
    let b := 2*h+2
    let m := b^(h+1)/(b+1)
    ((List.range' 1 (b-2)).diff (Nat.digits b (m*(m+1)))).Perm [h,h+1] := by
  intro b m
  have p := (benchmark h hh).2.2
  rw [List.perm_iff_count] at p ⊢
  intro d
  specialize p d
  change (h :: (h+1) :: Nat.digits b (m*(m+1))).count d = (List.range' 0 b).count d at p
  have full : (List.range' 0 b).count d = if d < b then 1 else 0 := by
    rw [List.count_range' (by decide : (0:ℕ) < 1)]
    simp
  have core : (List.range' 1 (b-2)).count d =
      if 0 < d ∧ d < b-1 then 1 else 0 := by
    rw [List.count_range' (by decide : (0:ℕ) < 1)]
    have iff : (∃ i < b-2, d = 1+1*i) ↔ 0 < d ∧ d < b-1 := by
      constructor
      · rintro ⟨i,hi,rfl⟩; omega
      · intro c; exact ⟨d-1,by omega,by omega⟩
    simp only [iff]
  rw [full] at p
  rw [List.count_diff,core]
  simp only [List.count_cons,List.count_nil,beq_iff_eq] at p ⊢
  have base : b=2*h+2 := rfl
  split_ifs at p ⊢ <;> omega

#print axioms alphabet
#print axioms formula
#print axioms benchmark
#print axioms missing

end EvenBenchmark
