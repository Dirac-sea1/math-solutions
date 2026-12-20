import SourceRun
import Bounds

/-!
# No run of five in any base

Connect the interval sieve with the digit predicate of OEIS A401617.
The survivor bound holds for every natural r, including r=0.
Source problem https://oeis.org/A401617
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace DigitAvoidance
open Finset OMA.S_oeis_a401617

private theorem block_formula {b n a : ℕ} (hb : 2 ≤ b)
    (h : (List.replicate 5 a).IsInfix (Nat.digits b n)) :
    a < b ∧ ∃ s m : ℕ, 0 < n/b^s ∧
      n/b^s = m*b^5 + a*(1+b+b^2+b^3+b^4) := by
  obtain ⟨u,v,eq⟩ := h
  have lt : a < b := by
    apply Nat.digits_lt_base hb (m:=n)
    rw [←eq]
    simp
  have len : u.length < (Nat.digits b n).length := by
    rw [←eq];simp
  have low := (Nat.lt_digits_length_iff hb n).mp len
  refine ⟨lt,u.length,Nat.ofDigits b v,Nat.div_pos low (by positivity),?_⟩
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ hb,←eq]
  simp only [List.append_assoc,List.drop_left,Nat.ofDigits_append,List.length_replicate]
  rw [show List.replicate 5 a=[a,a,a,a,a] by rfl]
  simp only [Nat.ofDigits_cons,Nat.ofDigits_nil]
  ring

/-- Moving up through a longer binary run ends at either 011111 or
100000. The initial zero of the former can be implicit. -/
private theorem binary_top (n u : ℕ) (pos : 0 < u) (r : u%32=0 ∨ u%32=31)
    (s : ℕ) (eq : n/2^s=u) : ∃ d, Binary d n := by
  induction u using Nat.strong_induction_on generalizing s with
  | h u ih =>
    by_cases e : u%64=31 ∨ u%64=32
    · refine ⟨s+1,s,u/64,rfl,?_,?_⟩
      · exact (Nat.le_div_iff_mul_le (by positivity)).mp (by omega)
      · exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
    · exact ih (u/2) (by omega) (by omega) (by omega) (s+1) (by
        rw [pow_succ,←Nat.div_div_eq_div_mul,eq])

private theorem other_top {b n a s m : ℕ} (hb : 3 ≤ b) (ha : a < b)
    (pos : 0 < n/b^s) (eq : n/b^s=m*b^5+a*(1+b+b^2+b^3+b^4)) :
    ∃ d, Other b d n := by
  let d := Nat.log 2 (b^s)
  have st : AtScale b d (b^s) := ⟨⟨s,rfl⟩,Nat.pow_log_le_self _ (by positivity),
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩
  have l : 0 < a+b*m := by
    by_contra! h
    have ap := Nat.le_mul_of_pos_left m (by omega : 0 < b)
    rw [show a=0 by omega,show m=0 by omega] at eq
    simp only [zero_mul,add_zero] at eq
    omega
  have f : n/b^s=offset b (a+b*m) := by
    rw [eq,offset,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
    ring
  refine ⟨d,a+b*m,l,?_,?_⟩
  · rw [size_eq (by omega) st,←f]
    exact Nat.mul_div_le n _
  · rw [size_eq (by omega) st,←f]
    exact Nat.lt_mul_div_succ _ (by positivity)

theorem run_implies_deleted (n : ℕ) (r : HasRun n 5) : ∃ d, Bad d n := by
  obtain ⟨b,a,hb,p⟩ := r
  obtain ⟨ha,s,m,pos,eq⟩ := block_formula hb p
  by_cases h : b=2
  · subst b
    norm_num at eq
    have low : n/2^s%32=0 ∨ n/2^s%32=31 := by
      rw [eq]
      rcases (show a=0 ∨ a=1 by omega) with z|z <;> rw [z] <;> omega
    obtain ⟨d,e⟩ := binary_top n (n/2^s) pos low s rfl
    exact ⟨d,Or.inl e⟩
  · obtain ⟨d,e⟩ := other_top (by omega : 3 ≤ b) ha pos eq
    exact ⟨d,Or.inr ⟨b,by omega,e⟩⟩

theorem no_five {M n : ℕ} (h : n ∈ survivors M 0) : ¬ HasRun n 5 := by
  intro run
  obtain ⟨d,hd⟩ := run_implies_deleted _ run
  exact (lives.mp h).2 d (Nat.zero_le _) hd

noncomputable def goodBelow (X : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter (fun n => ¬ HasRun n 5)

/-- For each nonnegative r there are at least (32/3)^r integers in
[0,16^r) without five consecutive equal digits in any base. -/
theorem avoid_five (r : ℕ) : (32/3:ℚ)^r ≤ ((goodBelow (16^r)).card : ℚ) := by
  classical
  have sub : survivors (4*r) 0 ⊆ goodBelow (16^r) := by
    intro x hx
    have t := (lives.mp hx).1
    rw [pow_mul] at t
    exact mem_filter.mpr ⟨mem_range.mpr t,no_five hx⟩
  exact (abundance r).trans (by exact_mod_cast card_le_card sub)

#print axioms run_implies_deleted
#print axioms avoid_five

end DigitAvoidance
