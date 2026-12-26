import Anchor179
import OMAReductions.R_oeis_a332604_R1

/-!
# Exact comparison with the other registered run

Only the data definitions and first hypothesis of A332604.R1 are
imported from that problem. The conclusion below is conditional.
The hypothesis itself is left open.
-/

namespace MarkerAudit

open TernaryInsertions.Anchor (Avoid joint_from_F)

theorem same_run (n : ℕ) :
    OMA.S_oeis_a332604.run n = OMA.S_oeis_a332603.run n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [OMA.S_oeis_a332604.run, OMA.S_oeis_a332603.run, ih]
    rfl

theorem same_input : OMA.R_oeis_a332604_R1.H1 ↔ Avoid := by
  unfold OMA.R_oeis_a332604_R1.H1 Avoid
  simp only [same_run, TernaryInsertions.Anchor.F]

theorem one_factor : OMA.R_oeis_a332604_R1.H1 → OMA.S_oeis_a332603.exactTarget :=
  fun h => joint_from_F (same_input.mp h)

end MarkerAudit

#print axioms MarkerAudit.same_run
#print axioms MarkerAudit.same_input
#print axioms MarkerAudit.one_factor
