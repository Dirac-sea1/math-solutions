import UnitEdits
import OddBenchmark

/-!
# Valid digits throughout, for every admissible base of A382055

The old two-missing construction allowed forbidden digits. Here every
digit lies in 1,...,b-2. In the inexact cases two distinct digits
occur twice each. Two position changes suffice to restore the permutation.
The theorem does not assert that the repaired word is itself pronic.

Source: https://oeis.org/A382055
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace PronicEdits

/-- A mismatch replaces two distinct prescribed digits by two other,
distinct prescribed digits. All remaining positions are unchanged. -/
def Change (b m j x y a c : ℕ) : Prop :=
  ∃ u v : List ℕ, u.length+1=j ∧
    Nat.digits b (m*(m+1)) = (x::u) ++ (y::v) ∧
    ((a::u) ++ (c::v)).Perm (List.range' 1 (b-2)) ∧
    1 ≤ x ∧ x ≤ b-2 ∧ 1 ≤ y ∧ y ≤ b-2 ∧
    x ≠ y ∧ a ≠ c ∧ x ≠ a ∧ x ≠ c ∧ y ≠ a ∧ y ≠ c

private theorem odd_end (r : ℕ) (large : 4 ≤ r) :
    let b := 4*r+1
    let D := 2*r+(2*r+1)*b+(r-1)*r
    let q := r/4
    let x := (r%4+1)*r-q
    let y := 2*r+1+q
    D%b=x ∧ D/b=y ∧ 1 ≤ x ∧ x ≤ b-2 ∧ 1 ≤ y ∧ y ≤ b-2 ∧
    x ≠ y ∧ 2*r ≠ 2*r+1 ∧ x ≠ 2*r ∧ x ≠ 2*r+1 ∧ y ≠ 2*r ∧ y ≠ 2*r+1 := by
  intro b D q x y
  have h : 1 ≤ x ∧ x ≤ b-2 ∧ 1 ≤ y ∧ y ≤ b-2 ∧
      x ≠ y ∧ 2*r ≠ 2*r+1 ∧ x ≠ 2*r ∧ x ≠ 2*r+1 ∧ y ≠ 2*r ∧ y ≠ 2*r+1 := by
    unfold b x y q
    have t : r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3 := by omega
    rcases t with t|t|t|t <;> rw [t] <;> omega
  have split : D=x+b*y := by
    have quot : r%4+4*q=r := Nat.mod_add_div r 4
    have aux : x+q=(r%4+1)*r := by
      unfold x
      exact Nat.sub_add_cancel (by nlinarith only [show q ≤ r by unfold q;omega,Nat.zero_le (r%4)])
    have rr := Nat.sub_add_cancel (show 1≤r by omega)
    unfold D y b
    nlinarith only [aux,congrArg (· * r) quot,congrArg (· * r) rr]
  have lt : x < b := by unfold b at *; omega
  have pos : 0 < b := by omega
  rw [split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,
    Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,zero_add]
  exact ⟨rfl,rfl,h⟩

def oddTrial (r : ℕ) := ((4*r+1)^(2*r)-1)/(4*r)+(r-1)

theorem two_low_places (r : ℕ) (large : 4 ≤ r) :
    Change (4*r+1) (oddTrial r) 1 ((r%4+1)*r-r/4) (2*r+1+r/4) (2*r) (2*r+1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r=k+1 := ⟨r-1,by omega⟩
  obtain ⟨modu,quot,bds⟩ := odd_end (k+1) large
  refine ⟨[],OddBenchmark.rest k,rfl,?_,?_,bds⟩
  · have e := OddBenchmark.construction k
    dsimp only at e
    rw [Nat.add_sub_cancel] at modu quot
    rw [modu,quot] at e
    unfold oddTrial
    simpa only [Nat.add_sub_cancel,List.cons_append,List.nil_append] using e
  · rw [show 2*(k+1)=2*k+2 by omega,show 2*k+2+1=2*k+3 by omega,
      show 4*(k+1)+1-2=4*k+3 by omega]
    exact OddBenchmark.tail_perm k

#print axioms two_low_places

/-- The error profile determines the multiplicity of every digit. -/
theorem profile {b m j x y a c : ℕ} (h : Change b m j x y a c) (d : ℕ) :
    (Nat.digits b (m*(m+1))).count d =
      if d=x ∨ d=y then 2 else if d=a ∨ d=c then 0
      else if 1 ≤ d ∧ d ≤ b-2 then 1 else 0 := by
  obtain ⟨u,v,_,e,p,xl,xu,yl,yu,xy,ac,xa,xc,ya,yc⟩ := h
  have t := (List.perm_iff_count.mp p) d
  have r : (List.range' 1 (b-2)).count d = if 1 ≤ d ∧ d ≤ b-2 then 1 else 0 := by
    rw [List.count_range' (by decide : (0:ℕ)<1)]
    have iff : (∃ i < b-2, d=1+1*i) ↔ 1 ≤ d ∧ d ≤ b-2 := by
      constructor
      · rintro ⟨i,hi,he⟩; omega
      · intro hd; exact ⟨d-1,by omega,by omega⟩
    simp only [iff]
  rw [r] at t
  rw [e]
  simp only [List.count_append,List.count_cons,beq_iff_eq] at t ⊢
  split_ifs at t ⊢ <;> omega

/-- For any admissible base, construct a root. The three small odd
cases are explicit OEIS values. -/
def choose (b : ℕ) :=
  if b%2=0 then root b
  else if b=5 then 6
  else if b=9 then 924
  else if b=13 then 431493
  else oddTrial (b/4)

def Shape (b m : ℕ) : Prop :=
  (Nat.digits b (m*(m+1))).Perm (List.range' 1 (b-2)) ∨
  ∃ j x y a c, (j=1 ∨ j=b/2-1) ∧ Change b m j x y a c

theorem precise (b : ℕ) (hb : 4 ≤ b) (ha : b%4 ≠ 3) : Shape b (choose b) := by
  unfold choose
  by_cases e : b%2=0
  · rw [if_pos e]
    have t := even_edits b hb e
    dsimp only at t
    split_ifs at t with h4 h0 h2
    · obtain ⟨u,v,_,_,f,p,_⟩ := t
      left; rw [f]; exact p
    · obtain ⟨u,v,l,_,f,p,_⟩ := t
      right
      exact ⟨b/2-1,2,6,3,5,Or.inr rfl,u,v,l,f,p,by omega⟩
    · obtain ⟨u,v,l,_,f,p,_⟩ := t
      right
      exact ⟨b/2-1,2,b-2,1,b-3,Or.inr rfl,u,v,l,f,p,by omega⟩
    · obtain ⟨u,v,_,_,f,p,_⟩ := t
      left
      rw [f]
      exact p
  · rw [if_neg e]
    split_ifs with h5 h9 h13
    · subst b;left;decide
    · subst b;left;decide
    · subst b;left;decide
    let r := b/4
    have large : 4 ≤ r := by unfold r;omega
    have t := two_low_places r large
    rw [show 4*r+1=b by unfold r; omega] at t
    right
    exact ⟨1,_,_,_,_,Or.inl rfl,t⟩

#print axioms profile
#print axioms precise

/-- The actual product has the correct length, no forbidden digits, no
digit more than twice, and at most two missing required digits. -/
theorem valid_alphabet (b : ℕ) (hb : 4 ≤ b) (ha : b%4 ≠ 3) :
    let m := choose b
    let ds := Nat.digits b (m*(m+1))
    0 < m ∧ ds.length = b-2 ∧
      (∀ d ∈ ds, 0 < d ∧ d < b-1) ∧
      (∀ d, ds.count d ≤ 2) ∧ ((List.range' 1 (b-2)).diff ds).length ≤ 2 := by
  intro m ds
  suffices z : ds.length = b-2 ∧ (∀ d ∈ ds, 0 < d ∧ d < b-1) ∧
      (∀ d, ds.count d ≤ 2) ∧ ((List.range' 1 (b-2)).diff ds).length ≤ 2 by
    refine ⟨?_,z⟩
    by_contra! bad
    have a := z.1
    unfold ds at a
    rw [show m=0 by omega,zero_mul,Nat.digits_zero,List.length_nil] at a
    omega
  have ev : Shape b m := precise b hb ha
  have range (d : ℕ) (h : d ∈ List.range' 1 (b-2)) : 0 < d ∧ d < b-1 := by
    have p := List.mem_range'_1.mp h; omega
  rcases ev with p | ⟨j,x,y,a,c,_,w⟩
  · change ds.Perm _ at p
    have len := p.length_eq
    rw [List.length_range'] at len
    refine ⟨len,fun d hd => range d (p.mem_iff.mp hd),?_,?_⟩
    · intro d
      have nd := p.nodup_iff.mpr (List.nodup_range' 1)
      exact le_trans (List.nodup_iff_count_le_one.mp nd d) (by decide)
    · have h : (↑(List.range' 1 (b-2)) : Multiset ℕ) = ↑ds := Multiset.coe_eq_coe.mpr p.symm
      have l : (↑(List.range' 1 (b-2)) : Multiset ℕ) - ↑ds ≤ 0 := by rw [h,tsub_self]
      simpa only [Multiset.coe_card,Multiset.coe_sub,Multiset.card_zero] using
        le_trans (Multiset.card_le_card l) (show Multiset.card (0 : Multiset ℕ) ≤ 2 by decide)
  · have bound (d : ℕ) : ds.count d ≤ 2 := by
      unfold ds
      rw [profile w]
      split_ifs <;> decide
    obtain ⟨u,v,_,e,p,xl,xu,yl,yu,_⟩ := w
    change ds = _ at e
    have len := p.length_eq
    refine ⟨?_,?_,bound,?_⟩
    · rw [e]
      simpa only [List.length_cons,List.length_append,List.length_range'] using len
    · intro d hd
      rw [e] at hd
      simp only [List.mem_append,List.mem_cons] at hd
      rcases hd with (rfl|hu)|(rfl|hv)
      · omega
      · exact range d (p.mem_iff.mp (by simp [hu]))
      · omega
      · exact range d (p.mem_iff.mp (by simp [hv]))
    · have z : (↑(u++v) : Multiset ℕ) ≤ ↑ds := by
        rw [e]
        rw [←Multiset.coe_add,←Multiset.coe_add]
        exact add_le_add (Multiset.le_cons_self _ _) (Multiset.le_cons_self _ _)
      have hh : (↑(List.range' 1 (b-2)) : Multiset ℕ)=↑[a,c]+↑(u++v) := by
        rw [←Multiset.coe_eq_coe.mpr p, Multiset.coe_add, Multiset.coe_eq_coe, List.perm_iff_count]
        intro d
        simp only [List.count_append,List.count_cons,List.count_nil]
        omega
      have l : (↑(List.range' 1 (b-2)) : Multiset ℕ) - ↑ds ≤ ↑[a,c] := by
        rw [tsub_le_iff_right,hh]
        exact add_le_add le_rfl z
      have t := Multiset.card_le_card l
      simpa only [Multiset.coe_card,Multiset.coe_sub,List.length_cons,List.length_nil] using t

#print axioms valid_alphabet

end PronicEdits
