import ProjectedPair

/- Independent, expanded type check for the projected entrance theorem. -/
namespace ProjectionReceipt
open OMA.S_oeis_a065075 A065075Exit

private def available (m b r e : ℕ) : Prop :=
  (2*(r+e))%9=m%9 ∧
  ∀ D : ℕ, m-9*b ≤ D → D ≤ m → D%9=r%9 →
    ∃ w ≥ b, ∃ P i : ℕ, digitSum P = D ∧ orbit i=P*10^w+e

example (m h q r E x : ℕ) (a : available m (h+q) r (E*10^q+x))
    (large : 9*(h+q) < m) (he : E < 10^h) (hx : x < 10^q) :
    available m q (r+digitSum E) x :=
  A065075Project.shorten (h:=h) (q:=q) a large he hx

example (u h : ℕ) (hh : h ≤ 9) (odd : h%2=1) :
    (∃ t : ℕ, t+digitSum t=u) ∨ (∃ t : ℕ, t+digitSum t=u+h) :=
  A065075Project.odd_gap hh odd

example (m h q r E x h' q' r' E' x' K : ℕ)
    (a : available m (h+q) r (E*10^q+x))
    (b : available m (h'+q') r' (E'*10^q'+x'))
    (size : 9*(h+q) < m) (size' : 9*(h'+q') < m)
    (hi : E < 10^h) (hi' : E' < 10^h')
    (lo : m+(x+digitSum x) < 10^q) (lo' : m+(x'+digitSum x') < 10^q')
    (diff : x'+digitSum x' = x+digitSum x+K)
    (allowed : (K ≤ 9 ∧ K%2=1) ∨
      (17 ≤ m ∧ ∃ l : ℕ, 0 < l ∧ (l ≤ 5 ∨ l=12) ∧ K=9*l)) :
    ∃ n : ℕ, 1 ≤ n ∧ a065075 n=m :=
  A065075Project.projected_pair (h:=h) (q:=q) (h':=h') (q':=q')
    a b size size' hi hi' lo lo' diff allowed

#print axioms A065075Project.shorten
#print axioms A065075Project.odd_gap
#print axioms A065075Project.projected_pair
end ProjectionReceipt
