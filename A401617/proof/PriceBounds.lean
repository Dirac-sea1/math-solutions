import RunLayers
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr

/-!
# Exact layer budgets for all bases at least three

The geometric tail is grouped in blocks [8·2^u,16·2^u). All
sums below are finite and every estimate is over the rationals.

Source problem https://oeis.org/A401617
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace DigitAvoidance
open Finset

def jumps (b : ℕ) := if b ≤ 4 then 2 else if b < 8 then 3 else Nat.log 2 b + 1

def boundaryFactor (b : ℕ) : ℚ := if b=4 then 2 else 4

def price (b : ℕ) : ℚ :=
  (3/2:ℚ)^(jumps b) *
    (1/(b:ℚ)^4+boundaryFactor b*(31/100)/2^(4*jumps b+1))

theorem factor_pos (b : ℕ) : 0 < boundaryFactor b := by
  unfold boundaryFactor; split <;> norm_num

theorem price_nonneg (b : ℕ) : 0 ≤ price b := by
  have h := factor_pos b
  unfold price
  positivity

/-- A telescoping upper bound for the fourth-power tail. -/
private theorem reciprocal_bound (a : ℕ) (ha : 2 ≤ a) :
    ∑ b ∈ Ico a (2*a), 1/(b:ℚ)^4 ≤ 1/(3*((a:ℚ)-1)^3) := by
  let f := fun b : ℕ => -(1/(3*((b:ℚ)-1)^3))
  calc
    _ ≤ ∑ b ∈ Ico a (2*a), (f (b+1) - f b) := by
      apply sum_le_sum
      intro b hb
      have bb : (2:ℚ) ≤ b := by exact_mod_cast ha.trans (mem_Ico.mp hb).1
      have z : 0 < (b:ℚ)-1 := by linarith
      unfold f
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp
      nlinarith only [bb,sq_nonneg ((b:ℚ)-1)]
    _ = f (2*a) - f a := sum_Ico_sub _ (by omega)
    _ ≤ _ := by
      have t : (2:ℚ) ≤ ↑(2*a) := by exact_mod_cast (show 2 ≤ 2*a by omega)
      have m : 0 < (↑(2*a):ℚ)-1 := by linarith
      have n : f (2*a) ≤ 0 := neg_nonpos.mpr (by positivity)
      unfold f at *
      linarith only [n]

private def firstGroup : ℚ := (3/2)^4*(1/(3*7^3)+32*(31/100)/2^17)

private theorem group_scale (u : ℕ) :
    (3/2:ℚ)^(u+4)*(1/(3*(7*2^u)^3)+(8*2^u)*(4*(31/100)/2^(4*(u+4)+1))) =
      firstGroup*(3/16)^u := by
  have t : (3/16:ℚ)^u=(3/2:ℚ)^u/(2^u)^3 := by
    rw [←pow_mul,mul_comm u 3,pow_mul,←div_pow]
    norm_num
  rw [t,pow_add,show 4*(u+4)+1=u*4+17 by omega,pow_add,pow_mul]
  unfold firstGroup
  field_simp
  ring

private theorem group_bound (u : ℕ) :
    ∑ b ∈ Ico (8*2^u) (2*(8*2^u)), price b ≤ firstGroup*(3/16)^u := by
  let a := 8*2^u
  have p : 1 ≤ (2:ℕ)^u := Nat.one_le_pow _ _ (by decide)
  have lo : 8 ≤ a := by unfold a;omega
  have top (b : ℕ) (l : b ∈ Ico a (2*a)) :
      price b = (3/2:ℚ)^(u+4) * (1/(b:ℚ)^4+4*(31/100)/2^(4*(u+4)+1)) := by
    obtain ⟨x,y⟩ := mem_Ico.mp l
    have l1 : a=2^(u+3) := by unfold a;ring
    have lg : Nat.log 2 b=u+3 := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · rwa [←l1]
      · rwa [pow_succ',←l1]
    simp only [price,jumps,boundaryFactor,if_neg (show ¬ b ≤ 4 by omega),
      if_neg (show ¬ b < 8 by omega),if_neg (show b ≠ 4 by omega),lg]
  change ∑ b ∈ Ico a (2*a), price b ≤ _
  rw [sum_congr rfl top,←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
    Nat.card_Ico,show 2*a-a=a by omega,←group_scale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have t : (a:ℚ)=8*2^u := by unfold a;push_cast;rfl
  have w : (1:ℚ) ≤ 2^u := one_le_pow₀ (by norm_num)
  have l : 7*(2:ℚ)^u ≤ (a:ℚ)-1 := by linarith only [t,w]
  have h := reciprocal_bound a (by omega)
  have b : 1/(3*((a:ℚ)-1)^3) ≤ 1/(3*(7*2^u)^3) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 3) (by norm_num)
  exact add_le_add (h.trans b) (by rw [t])


private theorem series_bound (u : ℕ) :
    ∑ b ∈ Ico 8 (8*2^u), price b ≤ firstGroup*(16/13)*(1-(3/16)^u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have low : 8 ≤ 8*2^u := Nat.le_mul_of_pos_right _ (by positivity)
    rw [show 8*2^(u+1)=2*(8*2^u) by ring,
      ←sum_Ico_consecutive _ low (by omega : 8*2^u ≤ 2*(8*2^u))]
    refine (add_le_add ih (group_bound u)).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem price_three : price 3 ≤ 34/1000 := by
  norm_num [price,jumps,boundaryFactor]

theorem price_sum (n : ℕ) : ∑ b ∈ Ico 4 n, price b ≤ 29/1000 := by
  have le : 8 ≤ 8*2^n := Nat.le_mul_of_pos_right _ (by positivity)
  have big : n ≤ 8*2^n := (Nat.lt_two_pow_self (n:=n)).le.trans (Nat.le_mul_of_pos_left _ (by decide))
  have sub : Ico 4 n ⊆ Ico 4 (8*2^n) := fun b hb =>
    mem_Ico.mpr ⟨(mem_Ico.mp hb).1, (mem_Ico.mp hb).2.trans_le big⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => price_nonneg b)).trans ?_
  rw [← sum_Ico_consecutive _ (by decide : 4 ≤ 8) le]
  have tail : ∑ b ∈ Ico 8 (8*2^n), price b ≤ firstGroup*(16/13) := by
    refine (series_bound n).trans ?_
    apply mul_le_of_le_one_right
    · unfold firstGroup;positivity
    · exact sub_le_self _ (by positivity)
  refine (add_le_add_right tail _).trans ?_
  rw [sum_Ico_succ_top (show 4 ≤ 7 by decide),sum_Ico_succ_top (show 4 ≤ 6 by decide),
    sum_Ico_succ_top (show 4 ≤ 5 by decide),sum_Ico_succ_top (show 4 ≤ 4 by decide)]
  norm_num [price,jumps,boundaryFactor,firstGroup]

#print axioms price_sum

end DigitAvoidance
