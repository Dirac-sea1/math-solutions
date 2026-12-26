import Seed208

/-!
# Local certificate at cut 179

The truncation test and the use of short square witnesses follow
Cameron-Lyons, A332604.R1, adapted under the upstream Apache 2.0
license. The prefix, the near-square exceptions and the witnesses
are specific to the present argument.
-/

namespace TernaryInsertions.Anchor

open OMA.S_oeis_a332603 (run)

def F : List ℕ := [3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2]
def Avoid : Prop := ∀ n w, run n = some w → ∀ i : ℕ, (w.drop i).take 21 ≠ F
def P : List ℕ := [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,3,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2]
def Q := put P 179 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem short_test :
    ∀ i < 180, ∀ p < 200, p = 0 ∨ i+2*p ≤ 179 ∨ 200 ≤ i+p ∨
      (p = 144 ∧ 36 ≤ i ∧ i ≤ 55) ∨
      let q := min p (208-(i+p))
      (Q.drop i).take q ≠ (Q.drop (i+p)).take q := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem trap_test :
    ∀ i < 28, ∀ b < 3,
      let v := put P (179+i) (b+1)
      let t := ([(178,1),(179,1),(0,0),(180,1),(179,1),(180,2),(180,1),(178,2),(181,1),(182,1),(180,6),(181,1),(182,1),(183,1),(180,2),(184,2),(183,1),(184,1),(185,1),(184,3),(184,1),(185,1),(181,3),(186,1),(184,2),(187,1),(186,1),(188,1),(187,1),(187,3),(188,1),(189,1),(185,3),(187,2),(189,1),(190,1),(191,1),(191,2),(190,1),(191,1),(192,1),(182,6),(193,1),(192,1),(193,2),(193,1),(191,2),(194,1),(195,1),(194,4),(194,1),(195,1),(196,1),(193,2),(190,4),(196,1),(197,1),(198,2),(198,1),(197,1),(199,1),(198,1),(196,2),(199,1),(200,1),(57,72),(198,2),(200,1),(201,1),(202,1),(202,2),(201,1),(202,1),(203,1),(202,3),(204,1),(203,1),(199,3),(204,1),(202,2),(205,1),(186,11),(206,1),(205,1)] : List (ℕ × ℕ))[3*i+b]?.getD (0,0)
      (v.drop 179).take 21 = F ∨
      (0 < t.2 ∧ t.1 + 2*t.2 ≤ 208 ∧
        (v.drop t.1).take t.2 = (v.drop (t.1+t.2)).take t.2) := by
  decide +kernel

#print axioms short_test
#print axioms trap_test

end TernaryInsertions.Anchor
