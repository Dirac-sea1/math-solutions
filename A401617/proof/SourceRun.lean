import Mathlib.Data.Nat.Digits.Lemmas

/-!
# The source predicate and the established carry lemma

Adapted for a standalone proof from lefttosolve2/open-math-agents,
upstream revision 8e95e68065af13984efe5b982fbcdfa1e2d7bf2f (Apache-2.0).
- Definition by gblacher2, statements/oeis-a401617.lean, PR 17724.
- Carry argument by faddat, proofs/oeis-a401617.R1.H2.lean, PR 244737.

Changes: use a dedicated module without the original open declaration.
The predicate and mathematical content of the carry proof are unchanged.
Original problem by Charles L. Hohn, https://oeis.org/A401617
-/

namespace OMA.S_oeis_a401617

def HasRun (n k : ℕ) : Prop :=
  ∃ b d : ℕ, 2 ≤ b ∧ (List.replicate k d).IsInfix (Nat.digits b n)

end OMA.S_oeis_a401617

namespace OMA.P_oeis_a401617_R1_H2

lemma div_mod_of_carry (b x q : ℕ) (hb : 2 ≤ b) (hq : x + 1 = b * q) :
    1 ≤ q ∧ x / b = q - 1 ∧ x % b = b - 1 := by
  have hq1 : 1 ≤ q := by
    rcases q with _ | q
    · simp at hq
    · omega
  have e : b * q = b * (q - 1) + b := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  refine ⟨hq1, (Nat.div_mod_unique (by omega)).mpr ⟨?_, by omega⟩⟩
  generalize b * (q - 1) = P at e
  omega

lemma zeros (b : ℕ) (hb : 2 ≤ b) : ∀ j x : ℕ, (List.replicate j 0) <+: Nat.digits b (x + 1) →
    (List.replicate j (b - 1)) <+: Nat.digits b x := by
  intro j
  induction j with
  | zero => intro x _; exact List.nil_prefix
  | succ j ih =>
    intro x h
    rw [Nat.digits_def' (by omega) (by omega), List.replicate_succ, List.cons_prefix_cons] at h
    obtain ⟨h0, h1⟩ := h
    have hdvd : b ∣ x + 1 := Nat.dvd_of_mod_eq_zero h0.symm
    obtain ⟨q, hq⟩ := hdvd
    obtain ⟨hq1, hdiv, hmod⟩ := div_mod_of_carry b x q hb hq
    have hx0 : 0 < x := by
      have : b ≤ b * q := Nat.le_mul_of_pos_right b hq1
      omega
    have hq' : (x + 1) / b = q - 1 + 1 := by
      rw [hq, Nat.mul_div_cancel_left _ (by omega)]
      omega
    rw [hq'] at h1
    rw [Nat.digits_def' (by omega) hx0, hdiv, hmod, List.replicate_succ, List.cons_prefix_cons]
    exact ⟨rfl, ih (q - 1) h1⟩

lemma key (b : ℕ) (hb : 2 ≤ b) (k : ℕ) (hk : 1 ≤ k) : ∀ n d : ℕ,
    (List.replicate (k + 1) d) <:+: Nat.digits b (n + 1) →
    ∃ d', (List.replicate k d') <:+: Nat.digits b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d h
  rw [Nat.digits_def' (by omega) (by omega), List.infix_cons_iff] at h
  by_cases hr : (n + 1) % b = 0
  · obtain ⟨q, hq⟩ : b ∣ n + 1 := Nat.dvd_of_mod_eq_zero hr
    obtain ⟨hq1, hdiv, hmod⟩ := div_mod_of_carry b n q hb hq
    have hn0 : 0 < n := by
      have : b ≤ b * q := Nat.le_mul_of_pos_right b hq1
      omega
    have hq' : (n + 1) / b = q - 1 + 1 := by
      rw [hq, Nat.mul_div_cancel_left _ (by omega)]
      omega
    rw [hq', hr] at h
    rw [Nat.digits_def' (by omega) hn0, hdiv, hmod]
    rcases h with h | h
    · rw [List.replicate_succ, List.cons_prefix_cons] at h
      obtain ⟨hd0, h2⟩ := h
      subst hd0
      exact ⟨b - 1, ((zeros b hb k (q - 1) h2).isInfix).trans (List.infix_cons (List.infix_refl _))⟩
    · have hlt : q - 1 < n := by
        have : b * (q - 1) + b = n + 1 := by
          rw [hq, ← Nat.mul_succ]
          congr 1
          omega
        have : q - 1 ≤ b * (q - 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      obtain ⟨d', hd'⟩ := ih (q - 1) hlt d h
      exact ⟨d', List.infix_cons hd'⟩
  · have hlt : (n + 1) % b < b := Nat.mod_lt _ (by omega)
    have hdm : n / b = (n + 1) / b ∧ n % b = (n + 1) % b - 1 := by
      apply (Nat.div_mod_unique (by omega)).mpr
      have := Nat.div_add_mod (n + 1) b
      generalize b * ((n + 1) / b) = P at this
      constructor <;> omega
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rcases h with h | h
      · have := h.length_le
        have h1 : Nat.digits b ((0 + 1) / b) = [] := by
          rw [Nat.div_eq_of_lt (by omega)]
          simp
        rw [h1] at this
        simp at this
        omega
      · have := h.length_le
        rw [Nat.div_eq_of_lt (by omega)] at this
        simp at this
    · rw [Nat.digits_def' (by omega) hn, hdm.1]
      rcases h with h | h
      · rw [List.replicate_succ, List.cons_prefix_cons] at h
        exact ⟨d, List.infix_cons h.2.isInfix⟩
      · refine ⟨d, List.infix_cons (List.IsInfix.trans ?_ h)⟩
        rw [List.replicate_succ']
        exact (List.prefix_append _ _).isInfix

end OMA.P_oeis_a401617_R1_H2

open OMA.S_oeis_a401617

theorem DigitAvoidance.carry :
    ∀ n k : ℕ, 2 ≤ k → HasRun (n + 1) (k + 1) → HasRun n k := by
  intro n k hk ⟨b, d, hb, hd⟩
  obtain ⟨d', hd'⟩ := OMA.P_oeis_a401617_R1_H2.key b hb k (by omega) n d hd
  exact ⟨b, d', hb, hd'⟩

#print axioms DigitAvoidance.carry
