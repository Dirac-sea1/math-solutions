import PairCriterion

/- Check the sufficient test against primitive data on the original orbit. -/
namespace PairReceipt
open OMA.S_oeis_a065075 A065075Exit

def available (m b r e : ℕ) : Prop :=
  (2*(r+e))%9=m%9 ∧ m+(e+digitSum e)<10^b ∧
  ∀ D : ℕ, m-9*b ≤ D → D ≤ m → D%9=r%9 →
    ∃ P i : ℕ, digitSum P = D ∧ orbit i=P*10^b+e

example (y K : ℕ) (hy : 17 ≤ y) (hk : 0 < K) (hK : K ≤ 5 ∨ K = 12) :
    (∃ t : ℕ, t+digitSum t=y) ∨ (∃ t : ℕ, t+digitSum t=y+9*K) :=
  A065075Pair.generator_pair hy hk hK

example (m b r e : ℕ) (h : 9*b < m) (a : available m b r e)
    (u : ∃ t : ℕ, t+digitSum t=m+(e+digitSum e)) :
    ∃ n : ℕ, 1 ≤ n ∧ a065075 n=m :=
  A065075Pair.from_generator h a u

example (m b r x y K : ℕ) (hl : 17 ≤ m) (hm : 9*b < m)
    (a : available m b r x) (b' : available m b r y)
    (e : y+digitSum y = x+digitSum x+9*K) (h : 0<K) (g : K≤5 ∨ K=12) :
    ∃ n : ℕ, 1 ≤ n ∧ a065075 n=m :=
  A065075Pair.two_entrances hl hm a b' e h g

#print axioms A065075Pair.generator_pair
#print axioms A065075Pair.from_generator
#print axioms A065075Pair.two_entrances
end PairReceipt
