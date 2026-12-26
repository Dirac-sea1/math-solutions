import TwoPathTransfer

/-!
# A372030. Two integer premises and the finite descendant estimate

The first premise controls complementary ranks, not the second condition
of PR 371063. The second uses ordinary natural truncated subtraction.
-/

namespace A372030
open Finset OMA.S_oeis_a372030
noncomputable section

def IntegerRanks : Prop :=
  ∀ n : ℕ, 6272 * (∑ i ∈ Icc 1 n, (position i - i)) ≤ n * (n+6272)

def raw (i : ℕ) := 200000*a (2*i) - 321339*i

def IntegerBase : Prop :=
  ∀ n : ℕ, n ≤ 4000000 →
    let s := ∑ i ∈ Icc 1 n, raw i
    100000*s ≤ 321339*(59*n*n+60000*n) ∧
      (300000 ≤ n → 100000*s + 321339*10000000*n ≤ 321339*(59*n*n))

theorem all_rank_budgets (h : IntegerRanks) (n : ℕ) : RankBudget n := by
  have he (i : ℕ) : rankCost i = ((position i - i : ℕ) : ℚ) := by
    unfold rankCost
    by_cases hp : i ≤ position i
    · rw [Nat.cast_sub hp, max_eq_right]
      exact sub_nonneg.mpr (by exact_mod_cast hp)
    rw [Nat.sub_eq_zero_of_le (by omega : position i ≤ i), Nat.cast_zero, max_eq_left]
    exact sub_nonpos.mpr (by exact_mod_cast (by omega : position i ≤ i))
  have hh : (6272:ℚ)*(∑ i ∈ Icc 1 n, ((position i - i : ℕ) : ℚ)) ≤ (n:ℚ)*(n+6272) := by
    exact_mod_cast h n
  unfold RankBudget rankSum
  simp_rw [he]
  linarith only [hh]

lemma raw_eq (i : ℕ) : (raw i:ℚ) = 321339 * evenCost i := by
  unfold raw evenCost normal
  by_cases hi : 321339*i ≤ 200000*a (2*i)
  · have h : (321339:ℚ)*i ≤ 200000*a (2*i) := by exact_mod_cast hi
    rw [Nat.cast_sub hi, max_eq_right (by linarith)]
    push_cast
    ring
  · have hh : 200000*a (2*i) ≤ 321339*i := by omega
    have h : (200000:ℚ)*a (2*i) ≤ 321339*i := by exact_mod_cast hh
    rw [Nat.sub_eq_zero_of_le hh, max_eq_left (by linarith)]
    simp

theorem finite_from_integer (h : IntegerBase) : FiniteProgress := by
  intro n hn
  obtain ⟨h1,h2⟩ := h n hn
  have hr : (∑ i ∈ Icc 1 n, (raw i:ℚ)) = 321339 * posSum n := by
    unfold posSum
    simp_rw [raw_eq]
    rw [mul_sum]
  have ha : (100000:ℚ)*(∑ i ∈ Icc 1 n, (raw i:ℚ)) ≤
      321339*(59*(n:ℚ)*n+60000*n) := by exact_mod_cast h1
  constructor
  · linarith only [ha,hr]
  intro hbig
  have hb : (100000:ℚ)*(∑ i ∈ Icc 1 n, (raw i:ℚ)) + 321339*10000000*n ≤
      321339*(59*(n:ℚ)*n) := by exact_mod_cast h2 hbig
  linarith only [hb,hr]

theorem transfer (h1 : IntegerRanks) (h2 : IntegerBase) (h3 : TwoPathInput) :
    OMA.R_oeis_a372030_R2_H2_R1.H3 :=
  target_of_descent (all_rank_budgets h1) (finite_from_integer h2) h3

end
end A372030
