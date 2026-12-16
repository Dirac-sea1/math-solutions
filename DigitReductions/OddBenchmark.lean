import Mathlib

/-!
# A near-permutation for every base congruent to 1 modulo 4

Given b=4r+1, h=2r, let R be the h-digit repunit in base b.
The product (R+r-1)(R+r) agrees with an explicit permutation of
1,...,b-2 outside its last two places. Together with EvenBenchmark
this gives a uniform bound of two missing prescribed digits in
every base b ≥ 4 with b ≢ 3 (mod 4).

Source: https://oeis.org/A382055
Analysis and formalization by OpenAI Codex (GPT-6).
-/
namespace OddBenchmark

private theorem up (b s n : ℕ) :
    ((b:ℤ)-1)^2 * (Nat.ofDigits b (List.range' s n) : ℕ) =
      (s*((b:ℤ)-1)-b)*((b:ℤ)^n-1) + n*(b:ℤ)^n*(b-1) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have e := ih (s+1)
    rw [List.range'_succ,Nat.ofDigits_cons]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_succ,pow_succ] at e ⊢
    linear_combination (b:ℤ)*e

private theorem down (b n : ℕ) :
    ((b:ℤ)-1)^2 * (Nat.ofDigits b (List.range' 1 n).reverse : ℕ) =
      (b:ℤ)*((b:ℤ)^n-1) - n*((b:ℤ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat,List.reverse_append,List.reverse_singleton,List.singleton_append,
      Nat.ofDigits_cons]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_succ,pow_succ]
    linear_combination (b:ℤ)*ih

private theorem rep (b h : ℕ) (hb : 1<b) :
    (b-1)*((b^h-1)/(b-1))+1=b^h := by
  have d : b-1 ∣ b^h-1 := by simpa using Nat.sub_dvd_pow_sub_pow b 1 h
  rw [Nat.mul_div_cancel' d]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))

private theorem merge (b h a u v X Y : ℤ)
    (xpow : b*Y=X) (r : (b-1)*a+1=X)
    (rise : (b-1)^2*u = (h*(b-1)-b)*(X-1) + h*X*(b-1))
    (fall : (b-1)^2*v = b*(Y-1)-(h-1)*(b-1)) :
    (b-1)^2*(u+X*v)=(b-1)^2*(a^2+(h-1)*a) := by
  have e : (b-1)^2*(a^2+(h-1)*a) = ((b-1)*a)^2 + (h-1)*(b-1)*((b-1)*a) := by ring
  rw [e,show (b-1)*a=X-1 by omega]
  linear_combination rise+X*fall+X*xpow

def ordered (h : ℕ) := List.range' h h ++ (List.range' 1 (h-1)).reverse

theorem repunit_product (b h : ℕ) (hb : 1 < b) (hh : 1 ≤ h) :
    let a := (b^h-1)/(b-1)
    Nat.ofDigits b (ordered h) = a^2+(h-1)*a := by
  intro a
  have r := rep b h hb
  change (b-1)*a+1=b^h at r
  zify [show 1 ≤ b by omega] at r
  have v := down b (h-1)
  rw [Nat.cast_sub hh, Nat.cast_one] at v
  have e : (b:ℤ)*(b:ℤ)^(h-1)=(b:ℤ)^h := by
    rw [← pow_succ',show h-1+1=h by omega]
  have core := merge b h a _ _ _ _ e r (up b h h) v
  have nz : ((b:ℤ)-1)^2 ≠ 0 := by
    have : (1:ℤ)<b := by omega
    positivity
  have eq := mul_left_cancel₀ nz core
  rw [ordered,Nat.ofDigits_append,List.length_range']
  zify [hh]
  simpa only [Nat.coe_ofDigits] using eq

def rest (k : ℕ) :=
  List.range' (2*k+4) (2*k) ++ (List.range' 1 (2*k+1)).reverse

theorem tail_perm (k : ℕ) :
    ((2*k+2) :: (2*k+3) :: rest k).Perm (List.range' 1 (4*k+3)) := by
  have z : (2*k+2)::(2*k+3)::rest k =
      List.range' (2*k+2) (2*k+2) ++ (List.range' 1 (2*k+1)).reverse := by
    unfold rest
    rw [show 2*k+2=2*k+1+1 by omega]
    simp only [List.range'_succ, List.cons_append]
  rw [z, show 4*k+3 = (2*k+1)+(2*k+2) by omega, ← List.range'_append (s:=1) (m:=2*k+1) (n:=2*k+2) (step:=1),
    show 1+1*(2*k+1)=2*k+2 by omega]
  rw [List.perm_iff_count]
  intro i
  simp only [List.count_append,List.count_reverse]
  omega

/-- A correction to the lowest two places leaves all other digits alone. -/
theorem construction (k : ℕ) :
    let r := k+1
    let b := 4*r+1
    let h := 2*r
    let m := (b^h-1)/(b-1)+k
    let D := h+(h+1)*b+k*(k+1)
    Nat.digits b (m*(m+1)) = D%b :: D/b :: rest k := by
  intro r b h m D
  let a := (b^h-1)/(b-1)
  have bh : b=4*k+5 := by unfold b r; omega
  have hv : h=2*k+2 := by unfold h r; omega
  have pos : 1<b := by omega
  have bound : D<b*b := by unfold D; rw [bh,hv]; nlinarith
  have hn : ordered h=h::(h+1)::rest k := by
    unfold ordered rest
    rw [hv,show 2*k+2-1=2*k+1 by omega]
    simp only [List.range'_succ,List.cons_append]
  have base := repunit_product b h pos (by omega)
  change Nat.ofDigits b (ordered h)=a^2+(h-1)*a at base
  rw [hn,Nat.ofDigits_cons,Nat.ofDigits_cons,show h-1=2*k+1 by omega] at base
  have eq : Nat.ofDigits b (D%b :: D/b :: rest k) = m*(m+1) := by
    have digits := Nat.mod_add_div D b
    rw [Nat.ofDigits_cons,Nat.ofDigits_cons]
    change _ = (a+k)*(a+k+1)
    have ed : D=h+(h+1)*b+k*(k+1) := rfl
    nlinarith only [base,digits,ed]
  have perm := tail_perm k
  have rge (x : ℕ) (hx : x ∈ rest k) : 1 ≤ x ∧ x < b := by
    have c := List.mem_range'_1.mp (perm.mem_iff.mp (List.mem_cons_of_mem (2*k+2) (List.mem_cons_of_mem (2*k+3) hx)))
    omega
  have ne : rest k ≠ [] := by simp [rest]
  rw [← eq]
  apply Nat.digits_ofDigits b pos
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact Nat.mod_lt _ (by omega)
    · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr bound
    · exact (rge _ hx).2
  · intro hu
    rw [List.getLast_cons (by simp : D/b :: rest k ≠ []),List.getLast_cons ne]
    exact Nat.ne_of_gt (rge _ (List.getLast_mem ne)).1

/-- All required digits outside the central pair occur. -/
theorem benchmark (r : ℕ) (hr : 1 ≤ r) :
    let b := 4*r+1
    let h := 2*r
    let m := (b^h-1)/(b-1)+(r-1)
    ∃ u v ds, Nat.digits b (m*(m+1)) = u::v::ds ∧
      (h::(h+1)::ds).Perm (List.range' 1 (b-2)) := by
  obtain ⟨k,rfl⟩ : ∃ k, r=k+1 := ⟨r-1,by omega⟩
  intro b h m
  refine ⟨_,_,rest k,construction k,?_⟩
  rw [show b-2=4*k+3 by unfold b; omega,show h=2*k+2 by unfold h; omega,
    show 2*k+2+1=2*k+3 by omega]
  exact tail_perm k

theorem bound (r : ℕ) (hr : 1 ≤ r) :
    let b := 4*r+1
    let h := 2*r
    let m := (b^h-1)/(b-1)+(r-1)
    (Nat.digits b (m*(m+1))).length = b-2 ∧
      ((List.range' 1 (b-2)).diff (Nat.digits b (m*(m+1)))).length ≤ 2 := by
  intro b h m
  obtain ⟨u,v,ds,e,p⟩ := benchmark r hr
  change Nat.digits b (m*(m+1))=u::v::ds at e
  change (h::(h+1)::ds).Perm (List.range' 1 (b-2)) at p
  rw [e]
  constructor
  · simpa only [List.length_cons,List.length_range'] using p.length_eq
  · have le : (ds:Multiset ℕ) ≤ ↑(u::v::ds) := by
      simpa only [Multiset.coe_add,List.cons_append,List.nil_append] using
        Multiset.le_add_left (ds:Multiset ℕ) ([u,v] : List ℕ)
    have w : (↑(List.range' 1 (b-2)) : Multiset ℕ) - ↑(u::v::ds) ≤
        ↑([h,h+1] : List ℕ) := by
      rw [Multiset.sub_le_iff_le_add,← Multiset.coe_eq_coe.mpr p]
      have eq : (↑(h::(h+1)::ds) : Multiset ℕ) = ↑([h,h+1] : List ℕ) + (ds:Multiset ℕ) :=
        (Multiset.coe_add [h,h+1] ds).symm
      rw [eq]
      exact add_le_add le_rfl le
    rw [← Multiset.coe_card, ← Multiset.coe_sub]
    exact Multiset.card_le_card w

#print axioms repunit_product
#print axioms benchmark
#print axioms bound

end OddBenchmark
