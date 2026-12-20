import UniformGaps

/- Independent check of the exact strict inequalities and both residues. -/
open OMA.S_oeis_a065075

example : ∀ k m r : ℕ, 100 ≤ k → 10^(k-1) ≤ m → m < 10^k → r % 3 ≠ 0 →
    ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧
        a065075 i % 9 = r % 9 ∧ a065075 j % 9 = r % 9 ∧
        a065075 i < m ∧ m < a065075 j ∧
        m < a065075 i + 400 * Nat.clog 10 (2*k+1) ∧
        a065075 j < m + 400 * Nat.clog 10 (2*k+1) :=
  A065075Gap.uniform_gaps

#print axioms A065075Gap.uniform_gaps
#print axioms A065075Gap.cut_unique
#print axioms A065075Rank.shared_trajectories
