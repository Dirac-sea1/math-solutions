import Mathlib

/-!
# An exact finite search for the three decimal branches of OEIS A379603

The digits of z are in 0..3. G(z) = 25*z^2+c*z+floor(c^2/100).
The low 2n-1 digits of G must be in 6..9 and its quotient must be
2, 3, 22 or 25. Every branch is evaluated by the Lean kernel.
The companion DecimalMaxima.lean proves the original maximality result.
Source: https://oeis.org/A379603
-/

namespace SmallSquares

/-- Read the upper block from its units end. -/
def finalWord (c : ℕ) : ℕ → ℕ → Bool
  | 0, q => (q == 2 || q == 3 || q == 22 || q == 25)
  | j+1, u => (6 ≤ u%10 && finalWord c j (u/10))

/-- With j positions of z fixed, inspect column j of G.
A failure cannot be repaired at greater widths. -/
def search (c : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, j, p, z =>
      let u := (25*z*z+c*z+c^2/100)/p
      (j < 5 || !(finalWord c (j-1) u))
  | f+1, j, p, z =>
      let u := (25*z*z+c*z+c^2/100)/p
      let child := fun y => ((25*y*y+c*y+c^2/100)/p%10 < 6 ||
        search c f (j+1) (p*10) y)
      (j < 5 || !(finalWord c (j-1) u)) &&
        child z && child (z+p) && child (z+2*p) && child (z+3*p)

private theorem high_good (c j w : ℕ)
    (digits : ∀ i < j, 6 ≤ w/10^i%10)
    (q : w/10^j ∈ ({2,3,22,25} : Finset ℕ)) :
    finalWord c j w = true := by
  induction j generalizing w with
  | zero =>
    simp only [pow_zero,Nat.div_one,Finset.mem_insert,Finset.mem_singleton] at q
    simp only [finalWord,Bool.or_eq_true,beq_iff_eq]
    tauto
  | succ j ih =>
    have a := digits 0 (by omega)
    rw [pow_zero,Nat.div_one] at a
    have pass : finalWord c j (w/10) = true := by
      apply ih
      · intro i hi
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact digits _ (by omega)
      · rw [Nat.div_div_eq_div_mul,←pow_succ']
        exact q
    simp [finalWord,a,pass]

private theorem low_column (c z j : ℕ) :
    let p := 10^(j+1)
    let u := z%p
    (25*u*u+c*u+c^2/100)/10^j%10 =
    (25*z*z+c*z+c^2/100)/10^j%10 := by
  intro p u
  have b := Nat.mod_modEq z p
  have e := ((((b.mul_left 25).mul b).add (b.mul_left c)).add_right (c^2/100))
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self _ (10^j) 10,←pow_succ]
  exact congrArg (· /10^j) e

/-- A putative improving root follows a unique path through the tree. -/
private theorem searched (n z c : ℕ) (hn : 5 ≤ n)
    (hz : z < 10^n) (dz : ∀ i < n, z/10^i%10 ≤ 3)
    (bright : ∀ i < 2*n-1, 6 ≤ (25*z*z+c*z+c^2/100)/10^i%10)
    (q : (25*z*z+c*z+c^2/100)/10^(2*n-1) ∈ ({2,3,22,25} : Finset ℕ)) :
    ∀ f j : ℕ, j ≤ n → n ≤ j+f → search c f j (10^j) (z%10^j) = false := by
  let t := 25*z*z+c*z+c^2/100
  have endtest : finalWord c (n-1) (t/10^n) = true := by
    apply high_good
    · intro i hi
      rw [Nat.div_div_eq_div_mul,←pow_add]
      exact bright _ (by omega)
    · rw [Nat.div_div_eq_div_mul,←pow_add, show n+(n-1)=2*n-1 by omega]
      exact q
  intro f
  induction f with
  | zero =>
    intro j l u
    have eq : j=n := by omega
    subst j
    rw [Nat.mod_eq_of_lt hz]
    unfold t at endtest
    simp [search, endtest, not_lt.mpr hn]
  | succ f ih =>
    intro j l u
    by_cases eq : j=n
    · subst j
      rw [Nat.mod_eq_of_lt hz]
      unfold t at endtest
      simp [search,endtest,not_lt.mpr hn]
    have step := ih (j+1) (by omega) (by omega)
    have d := dz j (by omega)
    have col := bright j (by omega)
    rw [←low_column] at col
    rw [Nat.mod_pow_succ] at col step
    rw [pow_succ] at step
    have menu : z/10^j%10=0 ∨ z/10^j%10=1 ∨ z/10^j%10=2 ∨ z/10^j%10=3 := by omega
    rcases menu with e|e|e|e
    · rw [e,Nat.mul_zero,add_zero] at step col
      simp [search,step,not_lt.mpr col]
    · rw [e,Nat.mul_one] at step col
      simp [search,step,not_lt.mpr col]
    · rw [e,mul_comm (10^j) 2] at step col
      simp [search,step,not_lt.mpr col]
    · rw [e,mul_comm (10^j) 3] at step col
      simp [search,step,not_lt.mpr col]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
theorem pass13 : search 13 24 0 1 0 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
theorem pass14 : search 14 24 0 1 0 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
theorem pass17 : search 17 24 0 1 0 = true := by decide +kernel

theorem excluded (n z c : ℕ) (hn : 5 ≤ n) (cap : n ≤ 24)
    (cs : c=13 ∨ c=14 ∨ c=17) (hz : z < 10^n) (dz : ∀ i < n, z/10^i%10 ≤ 3)
    (bright : ∀ i < 2*n-1, 6 ≤ (25*z*z+c*z+c^2/100)/10^i%10)
    (q : (25*z*z+c*z+c^2/100)/10^(2*n-1) ∈ ({2,3,22,25} : Finset ℕ)) : False := by
  have fail := searched n z c hn hz dz bright q 24 0 (by omega) (by omega)
  rw [pow_zero,Nat.mod_one] at fail
  rcases cs with rfl|rfl|rfl
  · rw [pass13] at fail; contradiction
  · rw [pass14] at fail; contradiction
  · rw [pass17] at fail; contradiction

#print axioms pass13
#print axioms pass14
#print axioms pass17
#print axioms excluded

end SmallSquares
