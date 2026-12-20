import Mathlib

/-!
# Overlap of two floor phases

This lemma treats the two neighboring divisors without imposing a relation
between the two residues of the starting point.
-/

namespace BookerAlkanOffsets

private def fits (d w r s l : ℕ) : Prop :=
  (l ≤ r+s ∧ r+s+2*w ≤ d) ∨ (d+l ≤ r+s ∧ r+s+2*w ≤ d+d)

private lemma three_starts (w r t : ℕ) (hw : 2 ≤ w) (hr : r < 8*w)
    (ht : t < 8*w+1) :
    ∃ s, s ≤ 6*w ∧ fits (8*w) w r s 0 ∧ fits (8*w+1) w t s 2 := by
  have bad (s : ℕ) (hs : s ≤ 6*w)
      (hn : ¬∃ s, s ≤ 6*w ∧ fits (8*w) w r s 0 ∧ fits (8*w+1) w t s 2) :
      ¬ (fits (8*w) w r s 0 ∧ fits (8*w+1) w t s 2) :=
    fun h => hn ⟨s,hs,h⟩
  by_contra hn
  have a := bad 0 (by omega) hn
  have b := bad (3*w) (by omega) hn
  have c := bad (6*w) le_rfl hn
  unfold fits at a b c
  omega

private lemma position {d w b s l : ℕ} (h : fits d w (b%d) s l) :
    ∃ q, q*d+l ≤ b+s ∧ b+s+2*w ≤ (q+1)*d := by
  have := Nat.div_add_mod b d
  rw [Nat.mul_comm d] at this
  rcases h with h|h
  · exact ⟨b/d,by nlinarith only [this,h.1],by nlinarith only [this,h.2]⟩
  · exact ⟨b/d+1,by nlinarith only [this,h.1],by nlinarith only [this,h.2]⟩

theorem two_phases (w b c : ℕ) (hw : 2 ≤ w) :
    ∃ u, b ≤ u ∧ u+2*w ≤ b+3*(8*w) ∧
      ∀ t, u ≤ t → t < u+2*w →
        (t/(8*w))%3 ≠ c%3 ∧ (t/(8*w+1))%3 ≠ c%3 := by
  obtain ⟨s,hs,h1,h2⟩ := three_starts w _ _ hw (Nat.mod_lt b (by omega))
      (Nat.mod_lt b (by omega))
  obtain ⟨q,hq,hq'⟩ := position h1
  obtain ⟨r,hr,hr'⟩ := position h2
  obtain ⟨i,hi,iq,ir⟩ : ∃ i : ℕ, i ≤ 2 ∧ (q+i)%3 ≠ c%3 ∧ (r+i)%3 ≠ c%3 := by
    by_contra! hn
    have := hn 0 (by omega)
    have := hn 1 (by omega)
    have := hn 2 (by omega)
    omega
  have ib := Nat.mul_le_mul_right (8*w) hi
  refine ⟨b+s+i*(8*w),by omega,by omega,?_⟩
  intro t lo up
  have left : t/(8*w) = q+i := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul]; omega
    · rw [show q+i+1=q+1+i by omega, Nat.add_mul (q+1)]; omega
  have right : t/(8*w+1) = r+i := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul, Nat.mul_add i, Nat.mul_one]; omega
    · rw [show r+i+1=r+1+i by omega, Nat.add_mul (r+1), Nat.mul_add i, Nat.mul_one]
      omega
  rw [left,right]
  exact ⟨iq,ir⟩

end BookerAlkanOffsets
