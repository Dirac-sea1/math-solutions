import Necessity

/-! Compare the exact registered conjunction and the explicit legal-cut condition. -/
namespace StatementCheck
open OMA.S_oeis_a332603
open TernaryInsertions.Registered (Positive equivalence)

def LegalPositiveCut : Prop :=
  ∀ n w, run n = some w →
    ∃ i, 0 < i ∧ i ≤ w.length ∧ ∃ b ∈ ([1,2,3] : List ℕ),
      SqFree (w.take i ++ [b] ++ w.drop i)

theorem input_eq : LegalPositiveCut ↔ Positive := Iff.rfl

theorem exact_iff : LegalPositiveCut ↔ exactTarget := input_eq.trans equivalence

end StatementCheck

#print axioms TernaryInsertions.free_drop
#print axioms TernaryInsertions.free_take
#print axioms TernaryInsertions.front_pass
#print axioms TernaryInsertions.covered
#print axioms TernaryInsertions.clean_pass
#print axioms TernaryInsertions.all_moves
#print axioms TernaryInsertions.move_bound
#print axioms TernaryInsertions.put_drop
#print axioms TernaryInsertions.put_take
#print axioms TernaryInsertions.put_late
#print axioms TernaryInsertions.tail_bound
#print axioms TernaryInsertions.rank_step
#print axioms TernaryInsertions.exhaust
#print axioms TernaryInsertions.advance_cut
#print axioms TernaryInsertions.cuts_escape
#print axioms TernaryInsertions.converges
#print axioms TernaryInsertions.pair_check
#print axioms TernaryInsertions.two_letters
#print axioms TernaryInsertions.graph
#print axioms TernaryInsertions.seed_step
#print axioms TernaryInsertions.from_twenty
#print axioms TernaryInsertions.Registered.chosen
#print axioms TernaryInsertions.Registered.trajectory
#print axioms TernaryInsertions.Registered.twentieth
#print axioms TernaryInsertions.Registered.joint
#print axioms TernaryInsertions.Excursion.finite
#print axioms TernaryInsertions.Excursion.option_iff
#print axioms TernaryInsertions.Excursion.unblocked
#print axioms TernaryInsertions.Excursion.permitted
#print axioms TernaryInsertions.Excursion.forbidden
#print axioms TernaryInsertions.Excursion.no_stop
#print axioms TernaryInsertions.Excursion.normalized
#print axioms TernaryInsertions.Excursion.free_of_map
#print axioms TernaryInsertions.Excursion.free_map
#print axioms TernaryInsertions.Excursion.put_map
#print axioms TernaryInsertions.Excursion.move_map
#print axioms TernaryInsertions.Excursion.properties
#print axioms TernaryInsertions.Excursion.finite_excursion
#print axioms TernaryInsertions.Registered.best
#print axioms TernaryInsertions.Registered.best_cut
#print axioms TernaryInsertions.Registered.through_left
#print axioms TernaryInsertions.Registered.through_right
#print axioms TernaryInsertions.Registered.restrict
#print axioms TernaryInsertions.Registered.infinite_prefix
#print axioms TernaryInsertions.Registered.fixed_head
#print axioms TernaryInsertions.Registered.facts_of_run
#print axioms TernaryInsertions.Registered.early
#print axioms TernaryInsertions.Registered.backward
#print axioms TernaryInsertions.Registered.necessary
#print axioms TernaryInsertions.Registered.equivalence
#print axioms StatementCheck.input_eq
#print axioms StatementCheck.exact_iff
