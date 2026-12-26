import OMAReductions.R_oeis_a399907_R3_H2_R1
import FiniteSeed

/-!
Apply the merged R3 proof to positivity and the conditional avoidance proof.
The finite premise is discharged by the kernel computation in FiniteSeed.
Only the uniform excess bound remains an assumption of this theorem.
-/

namespace MovingWindow
open OMA.S_oeis_a399907

theorem conditionalRoot (bound : OMA.R_oeis_a399907_R3_H2_R1.H2) :
    (∀ n : ℕ, 2 ≤ n → ∃! m : ℕ, 0 < m ∧ ∀ k : ℕ, row n k ≠ m) ∧
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = (A399908 n : ℤ) - 1) :=
  OMA.R_oeis_a399907_R3.main OMA.R_oeis_a399907_R3_H2_R1.positive
    (OMA.R_oeis_a399907_R3_H2_R1.main OMA.solution bound)

end MovingWindow
