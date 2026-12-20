import PriceBounds
import LayerCosts

/-!
# Frequencies of nonbinary scales

Adjacent dyadic layers cannot both see the same base b ≥ 4. No
four successive layers all see base three. These two sparsity laws
bound the cumulative loss over four steps.

Source problem https://oeis.org/A401617
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace DigitAvoidance
open Finset

private theorem separation (b d : ℕ) (hb : 2 ≤ b) (e : Present b d) (g : Present b (d+1)) :
    b*size b d ≤ size b (d+1) := by
  obtain ⟨⟨s,hs⟩,_,v⟩ := size_spec e
  obtain ⟨⟨t,ht⟩,u,_⟩ := size_spec g
  have l : s < t := by
    by_contra! r
    have h := Nat.pow_le_pow_right (by omega : 0 < b) r
    omega
  rw [hs,ht,←pow_succ']
  exact Nat.pow_le_pow_right (by omega : 0 < b) l

theorem isolated {b d : ℕ} (hb : 4 ≤ b) (e : Present b d) :
    ¬ Present b (d+1) := by
  intro f
  have p := separation b d (by omega) e f
  have h := (size_spec f).2.2
  have t := Nat.mul_le_mul hb (size_spec e).2.1
  rw [show (2:ℕ)^(d+1+1)=4*2^d by ring] at h
  omega

theorem ternary_gap (d : ℕ) : ¬ Present 3 d ∨ ¬ Present 3 (d+1) ∨
    ¬ Present 3 (d+2) ∨ ¬ Present 3 (d+3) := by
  by_contra! h
  obtain ⟨a,b,c,e⟩ := h
  have m := separation _ _ (by decide : 2 ≤ 3) a b
  have n := separation _ _ (by decide : 2 ≤ 3) b c
  have l := separation _ _ (by decide : 2 ≤ 3) c e
  change 3*size 3 (d+1) ≤ size 3 (d+2) at n
  change 3*size 3 (d+2) ≤ size 3 (d+3) at l
  have w := (size_spec a).2.1
  have t := (size_spec e).2.2
  rw [show (2:ℕ)^(d+3+1)=16*2^d by ring] at t
  omega

theorem four_scale {d : ℕ} (e : Present 4 d) : size 4 d=2^d := by
  obtain ⟨⟨s,h⟩,l,u⟩ := size_spec e
  have p : size 4 d = 2^(2*s) := by rw [h,pow_mul];rfl
  rw [p] at l u ⊢
  have a := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp l
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp u
  rw [show 2*s=d by omega]

noncomputable def charge (b d : ℕ) : ℚ := by
  classical
  exact if Present b d then price b else 0

noncomputable def otherBudget (M d : ℕ) : ℚ := ∑ b ∈ Ico 4 (2^M+4), charge b d

noncomputable def keep (M d : ℕ) : ℚ :=
  1-55/1000-charge 3 d-otherBudget M d

theorem charge_le (b d : ℕ) : charge b d ≤ price b := by
  unfold charge;split
  · exact le_rfl
  · exact price_nonneg _

theorem both_budgets (M d : ℕ) :
    ∑ b ∈ bases M, charge b d = charge 3 d+otherBudget M d := by
  have l : 4 ≤ (2:ℕ)^M+4 := Nat.le_add_left _ _
  have t := sum_Ico_consecutive (fun b => charge b d) (by decide : 3 ≤ 4) l
  unfold bases otherBudget
  rw [←t]
  simp

theorem charge_nonneg (b d : ℕ) : 0 ≤ charge b d := by
  unfold charge;split
  · exact price_nonneg _
  · exact le_rfl

theorem rest_nonneg (M d : ℕ) : 0 ≤ otherBudget M d :=
  sum_nonneg (fun b _ => charge_nonneg b d)

theorem rest_pair (M d : ℕ) : otherBudget M d + otherBudget M (d+1) ≤ 29/1000 := by
  classical
  unfold otherBudget
  rw [←sum_add_distrib]
  refine le_trans ?_ (price_sum (2^M+4))
  apply sum_le_sum
  intro b hb
  by_cases e : Present b d
  · have no := isolated (mem_Ico.mp hb).1 e
    simp [charge,e,no]
  · rw [show charge b d=0 by unfold charge;rw [if_neg e],zero_add]
    exact charge_le _ _

theorem rest_le (M d : ℕ) : otherBudget M d ≤ 29/1000 := by
  exact (le_add_of_nonneg_right (rest_nonneg M (d+1))).trans (rest_pair M d)

theorem keep_lower (M d : ℕ) : 882/1000 ≤ keep M d := by
  unfold keep
  linarith only [(charge_le 3 d).trans price_three,rest_le M d]

private theorem pair_product (a b u v : ℚ)
    (au : 0 ≤ u) (av : 0 ≤ v) (s : u+v ≤ 29/1000)
    (a0 : 911/1000 ≤ a) (b0 : 911/1000 ≤ b) :
    a*(882/1000) ≤ (a-u)*(b-v) := by
  have l : 0 ≤ a-u := by linarith
  have w := mul_le_mul_of_nonneg_left b0 l
  have h := mul_le_mul_of_nonneg_left s (by linarith : 0 ≤ a)
  nlinarith only [w,h,mul_nonneg au av,mul_le_mul_of_nonneg_right a0 au]

private theorem two_steps (M d : ℕ) :
    911/1000*(882/1000) ≤ keep M d * keep M (d+1) := by
  have a : 911/1000 ≤ 1-55/1000-charge 3 d := by
    linarith only [(charge_le 3 d).trans price_three]
  have b : 911/1000 ≤ 1-55/1000-charge 3 (d+1) := by
    linarith only [(charge_le 3 (d+1)).trans price_three]
  exact (mul_le_mul_of_nonneg_right a (by norm_num : (0:ℚ) ≤ 882/1000)).trans
    (pair_product _ _ _ _ (rest_nonneg M d) (rest_nonneg M (d+1))
      (rest_pair M d) a b)

private theorem strong_two (M d : ℕ) (g : ¬ Present 3 d ∨ ¬ Present 3 (d+1)) :
    945/1000*(882/1000) ≤ keep M d * keep M (d+1) := by
  have zero (s : ℕ) (no : ¬ Present 3 s) : 1-55/1000-charge 3 s=945/1000 := by
    unfold charge;rw [if_neg no];norm_num
  have le (s : ℕ) : 911/1000 ≤ 1-55/1000-charge 3 s := by
    linarith only [(charge_le 3 s).trans price_three]
  unfold keep
  rcases g with h|h
  · rw [zero d h]
    exact pair_product _ _ _ _ (rest_nonneg M d) (rest_nonneg M (d+1)) (rest_pair M d)
      (by norm_num) (le _)
  · rw [zero (d+1) h,mul_comm _ (945/1000-otherBudget M (d+1))]
    exact pair_product _ _ _ _ (rest_nonneg M (d+1)) (rest_nonneg M d)
      (by rw [add_comm];exact rest_pair _ _) (by norm_num) (le _)

theorem four_steps (M d : ℕ) :
    2/3 ≤ (keep M d*keep M (d+1))*(keep M (d+2)*keep M (d+3)) := by
  have e : (¬ Present 3 d ∨ ¬ Present 3 (d+1)) ∨ (¬ Present 3 (d+2) ∨ ¬ Present 3 (d+3)) :=
    or_assoc.mpr (ternary_gap d)
  rcases e with g|g
  · refine le_trans ?_ (mul_le_mul (strong_two M d g) (two_steps M (d+2)) (by norm_num)
      (le_trans (by norm_num) (strong_two M d g)))
    norm_num
  · refine le_trans ?_ (mul_le_mul (two_steps M d) (strong_two M (d+2) g) (by norm_num)
      (le_trans (by norm_num) (two_steps M d)))
    norm_num

#print axioms four_steps

end DigitAvoidance
