import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two accounting lemmas for the four-run argument

The finite return tables, geometric hypotheses and interval capacities
are separate mathematical inputs. This module only verifies the real
inequalities in Sections 1 and 4.3 of FOUR.md.
-/

namespace FourRun
open Finset

noncomputable def loss (l w a x : ℝ) := min w (max 0 ((x - a*w)/l))

theorem positive_node {l w a x : ℝ} (hl : 0 < l) (ha : loss l w a x < w) :
    x ≤ l * loss l w a x + a*w := by
  unfold loss at ha ⊢
  have h : max 0 ((x - a*w)/l) < w := (min_lt_iff.mp ha).resolve_left (lt_irrefl _)
  rw [min_eq_right h.le]
  have t := (div_le_iff₀ hl).mp (le_max_right 0 ((x - a*w)/l))
  linarith only [t]

theorem mass_step {ι κ : Type} (B : Finset ι) (I : Finset κ)
    (a : ι → ℝ) (W : κ → ℝ) (D : κ → ι → ℝ) (d : ι → ℝ)
    {w e l : ℝ} (hl : 0 < l) (hw : 0 ≤ w) (he : e*w ≤ ∑ i ∈ I, W i)
    (ha : ∑ b ∈ B, a b ≤ e-l)
    (hd : ∀ b ∈ B, d b = loss l w (a b) (∑ i ∈ I, D i b)) :
    l * max 0 (w - ∑ b ∈ B, d b) ≤
      ∑ i ∈ I, max 0 (W i - ∑ b ∈ B, D i b) := by
  by_cases h : 0 < w - ∑ b ∈ B, d b
  · rw [max_eq_right h.le]
    have hn (b : ι) (hb : b ∈ B) : 0 ≤ d b := by
      rw [hd b hb]
      exact le_min hw (le_max_left _ _)
    have hb (b : ι) (hm : b ∈ B) : ∑ i ∈ I, D i b ≤ l*d b + a b*w := by
      have lt : d b < w := (single_le_sum hn hm).trans_lt (sub_pos.mp h)
      rw [hd b hm] at lt ⊢
      exact positive_node hl lt
    have total := sum_le_sum hb
    rw [sum_comm, sum_add_distrib, ← mul_sum, ← sum_mul] at total
    apply le_trans _ (sum_le_sum (s := I)
      (fun i _ => le_max_right 0 (W i - ∑ b ∈ B, D i b)))
    rw [sum_sub_distrib]
    linarith only [total, he, mul_le_mul_of_nonneg_right ha hw]
  · rw [max_eq_left (le_of_not_gt h), mul_zero]
    exact sum_nonneg fun _ _ => le_max_left _ _

theorem discount (S W : ℕ → ℝ) (h : ℕ) {l a : ℝ} (hl : 0 < l)
    (step : ∀ j < h, l * S j + a * W j ≤ S (j+1)) :
    S 0 + a/l * (∑ j ∈ range h, W j / l^j) ≤ S h / l^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have prev := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    have last : S h / l^h + a/l * (W h / l^h) ≤ S (h+1) / l^(h+1) := by
      calc
        _ = (l * S h + a * W h) / l^(h+1) := by rw [pow_succ]; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (step h h.lt_succ_self) (by positivity)
    rw [sum_range_succ, mul_add, ← add_assoc]
    exact (add_le_add_left prev _).trans last

/-- Here Y = y^d, P = (b^3+b^2+b)^d. The charge includes l. -/
theorem no_positive_root (S W : ℕ → ℝ) (h : ℕ)
    {l C q k Y P z : ℝ} (hl : 0 < l) (hc : 0 ≤ C) (hq : 0 ≤ q)
    (hy : 0 < Y) (hp : 0 < P)
    (step : ∀ j < h, l * S j + l*C*q/P * W j ≤ S (j+1))
    (upper : S h / l^h ≤ C*(k+l-1)/(Y*P))
    (lower : z ≤ ∑ j ∈ range h, W j / l^j)
    (cost : k+l-1 ≤ q*z*Y) : S 0 ≤ 0 := by
  have t := discount S W h hl step
  have u : S h / l^h ≤ l*C*q/P/l * (∑ j ∈ range h, W j / l^j) := by
    calc
      _ ≤ C*(k+l-1)/(Y*P) := upper
      _ ≤ C*(q*z*Y)/(Y*P) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cost hc) (by positivity)
      _ = l*C*q/P/l * z := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)
  linarith only [t,u]

theorem total_budget :
    (1166 + 257 + 463 : ℝ) / 10000 ≤ 183928/100000 - 33/20 := by norm_num

#print axioms positive_node
#print axioms mass_step
#print axioms discount
#print axioms no_positive_root
#print axioms total_budget
end FourRun

