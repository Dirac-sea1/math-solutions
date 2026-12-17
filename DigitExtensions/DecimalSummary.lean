import Decimal96
import DecimalPrefix
import DecimalSeven

/-!
# Summary of the zero-block results for A379603

The hypotheses below are the three equations of PR 303037. The
inequalities concern blocks ending immediately above the last i digits.
No maximality assertion follows for arbitrary digit strings.

Sources: https://oeis.org/A379603
https://github.com/lefttosolve2/open-math-agents/pull/303037
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace DecimalSummary
open CarryStrip

def Row (c d k : ℕ) : Prop :=
  (c=13 ∧ d=2 ∧ (k=3 ∨ k=4 ∨ k=23 ∨ k=26)) ∨
  (c=17 ∧ d=3 ∧ (k=3 ∨ k=4 ∨ k=23)) ∨
  (c=14 ∧ d=2 ∧ k=26)

private theorem no69 {z v n k : ℕ} (eq : 25*z^2+13*z+2+v=k*10^(2*n-1))
    (hn : 10 < n) (dv : Small (2*n-1) v) (z3 : z%10=3) : False := by
  have g0 := dv 0 (by omega)
  simp only [pow_zero,Nat.div_one] at g0
  have m : 10 ∣ (10:ℕ)^(2*n-1) := dvd_pow_self _ (by omega)
  have bad : 10 ∣ 25*z^2+13*z+2+v := by rw [eq];exact dvd_mul_of_dvd_right m _
  have hsq := Nat.pow_mod z 2 10
  rw [z3] at hsq
  norm_num at hsq
  omega

/-- All at once. In the second alternative n is the length of the
auxiliary word z. The original root length is 2*n+1. -/
theorem zero_block {n z v c d k i : ℕ} (hn : 10 < n) (hz : z < 10^n) (dz : Small n z)
    (hv : v < 10^(2*n-1)) (dv : Small (2*n-1) v) (row : Row c d k)
    (eq : 25*z^2+c*z+d+v=k*10^(2*n-1))
    (hi : 0 < i) (lt : i < n) (block : z%10^(2*i) < 10^i) :
    3*(z%10^(2*i))+1=10^i ∧
      ((c=14 ∧ 4*i+4 ≤ n) ∨
       (c=17 ∧ (4*i ≤ n ∨ (k=23 ∧ 7*i+30 ≤ 2*n ∧ 127 ≤ n ∧
        (z/10^(n-13)=3033003000313 ∨ z/10^(n-13)=3033003000320))))) := by
  have bounds : (13 ≤ c ∧ c ≤ 17) ∧ (2 ≤ d ∧ d ≤ 3) := by
    unfold Row at row;omega
  have forced := (start bounds.1 bounds.2 hi lt dz dv eq block).1
  change 3*(z%(10^i)^2)+1=10^i at forced
  rw [←pow_mul,mul_comm i 2] at forced
  refine ⟨forced,?_⟩
  rcases row with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,menu⟩ | ⟨rfl,rfl,rfl⟩
  · exfalso
    have p : 10 ∣ (10:ℕ)^i := dvd_pow_self _ (by omega)
    have e : 10 ∣ (10:ℕ)^(2*i) := dvd_pow_self _ (by omega)
    have m : z%10^(2*i)%10=3 := by omega
    rw [Nat.mod_mod_of_dvd z e] at m
    exact no69 eq hn dv m
  · exact Or.inr ⟨rfl,exceptional_prefix n z v k hn hz dz hv dv menu eq i hi lt block⟩
  · exact Or.inl ⟨rfl,SquareDecode.four_plus_four n z v hn hz dz hv dv eq i hi lt block⟩

/-- For odd root lengths through 253, none of the three equations
can have such a block wider than a quarter of n. -/
theorem through253 {n z v c d k i : ℕ} (hn : 10 < n) (range : 2*n+1 ≤ 253)
    (hz : z < 10^n) (dz : Small n z) (hv : v < 10^(2*n-1)) (dv : Small (2*n-1) v)
    (row : Row c d k) (eq : 25*z^2+c*z+d+v=k*10^(2*n-1))
    (hi : 0 < i) (lt : i < n) (block : z%10^(2*i) < 10^i) :
    4*i ≤ n := by
  have p := (zero_block hn hz dz hv dv row eq hi lt block).2
  omega

#print axioms zero_block
#print axioms through253
end DecimalSummary
