import Necessity
import MarkerAudit
import DeepGoal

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

namespace MarkerAudit

open TernaryInsertions.Anchor (P)
open TernaryInsertions.Anchor.Deep (Guard D)
open OMA.S_oeis_a332603 (run exactTarget)

def RestrictedPositions : Prop :=
  ∀ n w, 271 ≤ n → run n = some w → w.take 179 = P.take 179 →
    ∀ i, i = 179 ∨ (w.take 207 = P ∧ 207 ≤ i ∧ 2*(i-178) ≤ w.length+1) →
      (w.drop i).take 29 ≠ D

theorem restricted_eq : RestrictedPositions ↔ Guard := Iff.rfl

theorem upstream_implies_restriction :
    OMA.R_oeis_a332604_R1.H1 → RestrictedPositions :=
  fun h => TernaryInsertions.Anchor.Deep.F_implies_guard (same_input.mp h)

theorem restricted_joint : RestrictedPositions → exactTarget :=
  TernaryInsertions.Anchor.Deep.joint_from_D

end MarkerAudit

#print axioms MarkerAudit.restricted_eq
#print axioms MarkerAudit.upstream_implies_restriction
#print axioms MarkerAudit.restricted_joint
#print axioms TernaryInsertions.Anchor.inside
#print axioms TernaryInsertions.Anchor.skip
#print axioms TernaryInsertions.Anchor.advance
#print axioms TernaryInsertions.Anchor.start
#print axioms TernaryInsertions.Anchor.through16
#print axioms TernaryInsertions.Anchor.through32
#print axioms TernaryInsertions.Anchor.through48
#print axioms TernaryInsertions.Anchor.through64
#print axioms TernaryInsertions.Anchor.through80
#print axioms TernaryInsertions.Anchor.through96
#print axioms TernaryInsertions.Anchor.through112
#print axioms TernaryInsertions.Anchor.through128
#print axioms TernaryInsertions.Anchor.through144
#print axioms TernaryInsertions.Anchor.through160
#print axioms TernaryInsertions.Anchor.through176
#print axioms TernaryInsertions.Anchor.through192
#print axioms TernaryInsertions.Anchor.remove_right
#print axioms TernaryInsertions.Anchor.same_slice
#print axioms TernaryInsertions.Anchor.late
#print axioms TernaryInsertions.Anchor.through223
#print axioms TernaryInsertions.Anchor.through239
#print axioms TernaryInsertions.Anchor.through255
#print axioms TernaryInsertions.Anchor.Deep.noSquare
#print axioms TernaryInsertions.Anchor.Deep.push
#print axioms TernaryInsertions.Anchor.Deep.localRank
#print axioms TernaryInsertions.Anchor.Deep.second
#print axioms TernaryInsertions.Anchor.Deep.without_conflict
#print axioms TernaryInsertions.Anchor.Deep.head179
#print axioms TernaryInsertions.Anchor.Deep.late
