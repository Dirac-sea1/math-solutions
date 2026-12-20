import PhaseCounts

/- Independent type checks against the registered sequence and primitive maps.
   Unfold the trial, occurrence, labeling and class cardinality predicates. -/
namespace Receipt
open OMA.S_oeis_a065075 A065075Exit A065075Rank

private def appears (m : ℕ) : Prop := ∃ n : ℕ, 1 ≤ n ∧ a065075 n = m
private def atWidth (d v u : ℕ) : Prop :=
  ∃ P i : ℕ, digitSum P = d ∧ orbit i = P * 10^v + u
private def testAt (d w e m : ℕ) : Prop :=
  ∃ i : ℕ, blockPoint (d+1) e i < 10^w ∧
    d + 1 + digitSum (blockPoint (d+1) e i) = m
private def evidence (C d w e : ℕ) : Prop :=
  ∃ u < C, atWidth d w u ∧ exitAt d w u = e
private def countAt (C d b : ℕ) : ℕ :=
  (((Finset.range C).filter fun u => (d+u)%3 ≠ 0).image (exitAt d b)).card

example (d b w v t u m : ℕ) (hd : 0 < d) (hb : b ≤ w) (h : w < v)
    (ok : testAt d w (exitAt d w t) m) (yes : atWidth d v u)
    (same : exitAt d b t = exitAt d b u) : appears m :=
  A065075Budget.pair_hit hd hb h ok yes same

example (a l C w e : ℕ) (ha : 0 < a) (h : a+9*(w+l) ≤ C)
    (u : evidence C a (w+l) e) : evidence C (a+9*l) w e :=
  A065075Budget.reindex a l ha h u

example (d b v C m : ℕ) (hd : 0 < d) (hc : C ≤ 10^b) (hb : b ≤ v)
    (hv : d+9*v < C) (hm : ¬ appears m) (T : Finset (ℕ × ℕ))
    (ht : ∀ p ∈ T, p.1 < v ∧ b ≤ p.1 ∧ ∃ t < C, atWidth d p.1 t ∧
      exitAt d b t = p.2 ∧ testAt d p.1 (exitAt d p.1 t) m) :
    T.card < countAt C d b :=
  A065075Budget.ticket_bound hd hc hb hv hm T ht

example (d b v C m : ℕ) (hd : 0 < d) (hc : C ≤ 10^b) (hb : b ≤ v)
    (hv : d+9*v < C) (hm : ¬ appears m) (T : Finset (ℕ × ℕ))
    (ht : ∀ p ∈ T, b ≤ p.1 ∧ p.1 < v ∧ evidence C d p.1 p.2 ∧
      testAt d p.1 p.2 m) : T.card < countAt C d b :=
  A065075Budget.observation_bound hd hc hb hv hm T ht

example (d b v C m : ℕ) (hd : 0 < d) (hc : C ≤ 10^b) (hb : b ≤ v)
    (hv : d+9*v < C) (T : Finset (ℕ × ℕ))
    (ht : ∀ p ∈ T, b ≤ p.1 ∧ p.1 < v ∧ testAt d p.1 p.2 m ∧
      ∃ a l : ℕ, 0 < a ∧ a+9*l = d ∧ evidence C a (p.1+l) p.2)
    (hs : countAt C d b ≤ T.card) :
    ∃ n : ℕ, 1 ≤ n ∧ a065075 n = m :=
  A065075Budget.observed_hit hd hc hb hv T ht hs

#print axioms A065075Budget.pair_hit
#print axioms A065075Budget.reindex
#print axioms A065075Budget.ticket_bound
#print axioms A065075Budget.observation_bound
#print axioms A065075Budget.observed_hit
end Receipt
