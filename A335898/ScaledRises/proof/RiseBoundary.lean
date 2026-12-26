import OMAReductions.R_oeis_a335898_R1_H1_R1

/-!
Local characterizations of the two scaled-boundary tests in
connoranderson's R1.H1.R1 for the Booker–Alkan recurrence (OEIS A335898).
The sequence and its recurrence are the upstream definitions and theorem
of eltociear and jh005479-sudo. No asymptotic offset lemma is used.
-/

namespace RiseBoundary
open OMA.S_oeis_a335898 BookerAlkan
open OMA.R_oeis_a335898_R1_H1_R1

def Witness (r d : ℕ) : Prop :=
  ∃ q : ℕ, a q = r ∧ a (q+1) = r+1 ∧
    a (d*(q+1)-1) = d ∧ a (d*(q+1)) = d

def TripleEnd (d : ℕ) : Prop :=
  ∃ j : ℕ, a j = d ∧ a (j+1) = d ∧ a (j+2) = d ∧ a (j+3) = d+1

def BalancedEnd (r : ℕ) : Prop :=
  ∃ j : ℕ, a j = 2*r ∧ a (j+1) = 2*r ∧ a (j+2) = 2*r+1 ∧ a (j/(2*r)) = r

private theorem add_at (j : ℕ) (hj : 0 < j) :
    a (j+2) = a (j/a j) + a ((j+1)/a (j+1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact (recurrence k).trans (Nat.add_comm _ _)

private theorem wall {j d : ℕ} (hd : 2 ≤ d) (ne : j/d ≠ (j+1)/d) :
    j+1 = d*(j/d+1) := by
  have eu := Nat.div_add_mod j d
  have rem := Nat.mod_lt j (by omega : 0 < d)
  rw [Nat.mul_add, Nat.mul_one]
  by_contra bad
  apply ne
  apply le_antisymm
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
    rw [Nat.mul_comm]
    omega
  · apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
    rw [Nat.mul_comm, Nat.mul_succ]
    omega

private theorem after_wall {j d : ℕ} (hd : 2 ≤ d) (ne : j/d ≠ (j+1)/d) :
    (j+2)/d = (j+1)/d := by
  have eq := wall hd ne
  have q : (j+1)/d = j/d+1 := by
    conv => lhs; rw [eq]
    exact Nat.mul_div_cancel_left _ (by omega)
  rw [q]
  apply le_antisymm
  · apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
    rw [Nat.mul_comm, Nat.mul_succ]
    omega
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
    rw [Nat.mul_comm]
    omega

private theorem recognize {j d r : ℕ} (hd : 2 ≤ d)
    (h0 : a j = d) (h1 : a (j+1) = d)
    (u : a (j/d) = r) (v : a ((j+1)/d) = r+1) : Witness r d := by
  have ne : j/d ≠ (j+1)/d := by intro e; rw [e] at u; omega
  have eq := wall hd ne
  have hq : (j+1)/d = j/d+1 := by
    conv => lhs; rw [eq]
    exact Nat.mul_div_cancel_left _ (by omega)
  refine ⟨j/d,u,hq ▸ v,?_,?_⟩
  · rw [← eq, Nat.add_sub_cancel]
    exact h0
  · rw [← eq]
    exact h1

private theorem boundary_rise {q d r : ℕ} (hd : 2 ≤ d)
    (hq : a q = r) (hq' : a (q+1) = r+1)
    (hl : a (d*(q+1)-1) = d) (hu : a (d*(q+1)) = d) :
    ∃ j, a j = d ∧ a (j+1) = d ∧ a (j+2) = 2*r+1 ∧
      a (j/d) = r ∧ (d = 2*r+1 → a (j+3) = 2*r+2) := by
  have hi : 1 ≤ d*(q+1) := Nat.mul_pos (by omega) (by omega)
  have x : d*(q+1)-1+1 = d*(q+1) := by omega
  have e := cross hd hq hq' hl hu
  have t : (d*(q+1)-1)/d = q := by
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
      change d*(q+1)-1 < (q+1)*d
      rw [Nat.mul_comm (q+1)]
      omega
    · apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
      rw [Nat.mul_succ, Nat.mul_comm q]
      omega
  refine ⟨d*(q+1)-1,hl,?_,?_,by rw [t,hq],?_⟩
  · rw [x]
    exact hu
  · rw [show d*(q+1)-1+2=d*(q+1)+1 by omega]
    exact e.1
  · rw [show d*(q+1)-1+3=d*(q+1)+2 by omega]
    exact e.2

theorem odd_iff {r : ℕ} (hr : 1 ≤ r) :
    Witness r (2*r+1) ↔ TripleEnd (2*r+1) := by
  constructor
  · rintro ⟨q,u,v,w,z⟩
    obtain ⟨j,i0,i1,i2,_,i3⟩ := boundary_rise (by omega) u v w z
    exact ⟨j,i0,i1,i2,i3 rfl⟩
  · rintro ⟨j,i0,i1,i2,i3⟩
    have le := (basic j).1
    have e := add_at j (by omega)
    have f := add_at (j+1) (by omega)
    rw [i0,i1,i2] at e
    change a (j+3) = a ((j+1)/a (j+1)) + a ((j+2)/a (j+2)) at f
    rw [i1,i2,i3] at f
    have ne : j/(2*r+1) ≠ (j+1)/(2*r+1) := by
      intro H
      rw [H] at e
      omega
    rw [after_wall (by omega) ne] at f
    exact recognize (by omega) i0 i1 (by omega) (by omega)

theorem even_iff {r : ℕ} (hr : 1 ≤ r) :
    Witness r (2*r) ↔ BalancedEnd r := by
  constructor
  · rintro ⟨q,u,v,w,z⟩
    obtain ⟨j,i0,i1,i2,t,_⟩ := boundary_rise (by omega) u v w z
    exact ⟨j,i0,i1,i2,t⟩
  · rintro ⟨j,i0,i1,i2,t⟩
    have le := (basic j).1
    have e := add_at j (by omega)
    rw [i0,i1,i2,t] at e
    exact recognize (by omega) i0 i1 t (by omega)

theorem even_triple_suffices {r : ℕ} (hr : 1 ≤ r) (h : TripleEnd (2*r)) :
    Witness r (2*r) := by
  obtain ⟨j,i0,i1,i2,i3⟩ := h
  have le := (basic j).1
  have e := add_at j (by omega)
  have f := add_at (j+1) (by omega)
  rw [i0,i1,i2] at e
  change a (j+3) = a ((j+1)/a (j+1)) + a ((j+2)/a (j+2)) at f
  rw [i1,i2,i3] at f
  have eq : j/(2*r) = (j+1)/(2*r) := by
    by_contra ne
    rw [after_wall (by omega) ne] at f
    omega
  rw [eq] at e
  exact (even_iff hr).mpr ⟨j+1,i1,i2,i3,by omega⟩

/-- The two registered implications together amount to two unconditional
occurrence requirements. The balanced pattern includes the powers of two. -/
theorem both_iff :
    H1 ∧ H2 ↔ ∀ r : ℕ, 11 ≤ r → BalancedEnd r ∧ TripleEnd (2*r+1) := by
  constructor
  · rintro ⟨even,odd⟩ r hr
    let k := Nat.log 2 r
    have l : 2^k ≤ r := Nat.pow_log_le_self 2 (by omega)
    have u : r < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hk : 2 ≤ k := by
      by_contra! h
      have : 2^(k+1) ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨i,_,hi,hi'⟩ := all_rises even odd r (by omega)
    constructor
    · apply (even_iff (by omega : 1 ≤ r)).mp
      rcases l.eq_or_lt with eq|gt
      · apply even_triple_suffices (by omega)
        obtain ⟨_,L,R,_,_,hR,_,_,_,flat,jump,tl,_⟩ := bands (k+1) (by omega)
        have pw : 2^(k+1) = 2*r := by rw [pow_succ,eq,Nat.mul_comm]
        rw [pw] at flat jump
        have bl : 2 ≤ L := by
          have hh : 2^1 ≤ 2^((k+1)*(k+1+1)/2) := by
            apply Nat.pow_le_pow_right (by decide)
            have : 2 ≤ (k+1)*(k+1+1) := by nlinarith
            omega
          omega
        refine ⟨R-2, flat _ (by omega) (by omega), flat _ (by omega) (by omega),
          flat _ (by omega) (by omega),?_⟩
        rw [show R-2+3 = R+1 by omega]
        exact jump
      · obtain ⟨lb,ub⟩ := transition (n:=i) hk (by omega) (by omega)
        exact even k r hk hr gt u ⟨i,lb,ub,hi,hi'⟩
    · apply (odd_iff (by omega : 1 ≤ r)).mp
      have lb : 3 * 2^(k*(k+1)/2) ≤ i := by
        by_contra! h
        have := (envelope k hk).1 (i+1) (by omega)
        omega
      have ub : i < 2 * 2^((k+1)*(k+2)/2) := by
        by_contra! h
        have := (envelope (k+1) (by omega)).2 i h
        omega
      exact odd k r hk hr l u ⟨i,lb,ub,hi,hi'⟩
  · intro h
    constructor
    · intro k r _ hr _ _ _
      exact (even_iff (by omega : 1 ≤ r)).mpr (h r hr).1
    · intro k r _ hr _ _ _
      exact (odd_iff (by omega : 1 ≤ r)).mpr (h r hr).2

theorem triples_suffice (h : ∀ d : ℕ, 22 ≤ d → TripleEnd d) : H1 ∧ H2 := by
  apply both_iff.mpr
  intro r hr
  exact ⟨(even_iff (by omega : 1 ≤ r)).mp
    (even_triple_suffices (by omega) (h (2*r) (by omega))),h _ (by omega)⟩

end RiseBoundary
