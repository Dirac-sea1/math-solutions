import EvenBenchmark
import OddBenchmark

/-!
# Two missing digits in all admissible bases of A382055

The displayed roots are explicit. Their products have the intended
length and contain all but at most two of the requested digits.
The theorem makes no assertion of minimality.
Source: https://oeis.org/A382055
-/

namespace PronicCoverage

def trial (b : ℕ) :=
  if b%2=0 then b^(b/2)/(b+1)
  else (b^(b/2)-1)/(b-1)+(b/4-1)

theorem two_missing (b : ℕ) (hb : 4 ≤ b) (allowed : b%4 ≠ 3) :
    let m := trial b
    0 < m ∧ (Nat.digits b (m*(m+1))).length = b-2 ∧
      ((List.range' 1 (b-2)).diff (Nat.digits b (m*(m+1)))).length ≤ 2 := by
  intro m
  suffices h : (Nat.digits b (m*(m+1))).length = b-2 ∧
      ((List.range' 1 (b-2)).diff (Nat.digits b (m*(m+1)))).length ≤ 2 by
    refine ⟨?_,h⟩
    by_contra! p
    have hz := h.1
    rw [show m=0 by omega,zero_mul,Nat.digits_zero,List.length_nil] at hz
    omega
  by_cases even : b%2=0
  · let h := b/2-1
    have hh : 1 ≤ h := by unfold h; omega
    have eq : b=2*h+2 := by unfold h; omega
    have e : m = b^(h+1)/(b+1) := by
      unfold m trial
      rw [if_pos even,show h+1=b/2 by unfold h; omega]
    have p := (EvenBenchmark.benchmark h hh).2.2
    have q := EvenBenchmark.missing h hh
    dsimp only at q
    rw [← eq,← e] at p q
    have x := p.length_eq
    have y := q.length_eq
    simp only [List.length_cons,List.length_nil,List.length_range'] at x y
    exact ⟨by omega,by omega⟩
  · let r := b/4
    have hr : 1 ≤ r := by unfold r; omega
    have eq : b=4*r+1 := by unfold r; omega
    have e : m=(b^(2*r)-1)/(b-1)+(r-1) := by
      unfold m trial
      rw [if_neg even,show 2*r=b/2 by omega]
    have a := OddBenchmark.bound r hr
    dsimp only at a
    rw [← eq,← e] at a
    exact a

#print axioms two_missing
end PronicCoverage
