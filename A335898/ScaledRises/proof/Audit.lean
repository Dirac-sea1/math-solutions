import RiseBoundary
open OMA.S_oeis_a335898
open OMA.R_oeis_a335898_R1_H1_R1
example : H1 ∧ H2 ↔ ∀ r : ℕ, 11 ≤ r →
    (∃ j : ℕ, a j = 2*r ∧ a (j+1) = 2*r ∧ a (j+2) = 2*r+1 ∧ a (j/(2*r)) = r) ∧
    (∃ j : ℕ, a j = 2*r+1 ∧ a (j+1) = 2*r+1 ∧ a (j+2) = 2*r+1 ∧ a (j+3) = 2*r+1+1) :=
  RiseBoundary.both_iff
#print axioms RiseBoundary.odd_iff
#print axioms RiseBoundary.even_iff
#print axioms RiseBoundary.even_triple_suffices
#print axioms RiseBoundary.both_iff
#print axioms RiseBoundary.triples_suffice
