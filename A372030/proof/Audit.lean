import IntegerInputs
open OMA.S_oeis_a372030 Finset
example : a 0 = 1 := rfl

example : OMA.R_oeis_a372030_R2_H2_R1.H3 ↔
  ∀ n : ℕ, 16 * (∑ i ∈ Icc 1 n,
    max (0 : ℤ) (61 * (a (2*i) : ℤ) - 98 * (i : ℤ))) ≤ (n : ℤ) * (n + 976) := Iff.rfl

#print axioms OMA.R_oeis_a372030_R2.a_pos
#print axioms OMA.R_oeis_a372030_R2.a_injOn
#print axioms OMA.R_oeis_a372030_R2.a_recurrence
#print axioms OMA.R_oeis_a372030_R2.greedy_alternative
#print axioms OMA.R_oeis_a372030_R2.main
#print axioms OMA.R_oeis_a372030_R2_H2_R1.main

example : ∀ i : ℕ, 1 ≤ i → a (2*i) < 3*i := A372030.even_lt_three_mul
example {i : ℕ} (hi : 1 ≤ i) : 2*a i ≤ 5*i := A372030.term_upper hi
example {i : ℕ} (hi : 1 ≤ i) : 10*a (2*i)+2*a i ≤ 30*i+3 :=
  A372030.even_parent_bound hi

example : A372030.IntegerRanks → A372030.IntegerBase → A372030.TwoPathInput →
    ∀ n : ℕ, 16 * (∑ i ∈ Icc 1 n,
      max (0 : ℤ) (61 * (a (2*i) : ℤ) - 98 * (i : ℤ))) ≤ (n : ℤ) * (n + 976) :=
  A372030.transfer

#print axioms A372030.not_old
#print axioms A372030.skipped_rows
#print axioms A372030.skip_bound
#print axioms A372030.prior_cover
#print axioms A372030.even_lt_three_mul
#print axioms A372030.charged_even
#print axioms A372030.term_upper
#print axioms A372030.even_parent_bound
#print axioms A372030.even_kept
#print axioms A372030.kept_infinite
#print axioms A372030.position_pos
#print axioms A372030.slot_position
#print axioms A372030.position_inj
#print axioms A372030.slot_spacing
#print axioms A372030.position_le
#print axioms A372030.psi_nonneg
#print axioms A372030.rankCost_nonneg
#print axioms A372030.psi_spacing
#print axioms A372030.cost_parts
#print axioms A372030.rank_of_skips
#print axioms A372030.clip_nonneg
#print axioms A372030.clip_extend
#print axioms A372030.high_slot_bounded
#print axioms A372030.profile_of_clip
#print axioms A372030.cut_bounds
#print axioms A372030.reserve_nonneg
#print axioms A372030.quota_pos
#print axioms A372030.weight_lower
#print axioms A372030.profile_mono
#print axioms A372030.profile_step
#print axioms A372030.spacing_area
#print axioms A372030.spacing_area_real
#print axioms A372030.tail_quadratic
#print axioms A372030.tail_linear
#print axioms A372030.large_rank
#print axioms A372030.selected_large_rank
#print axioms A372030.small_profile
#print axioms A372030.aggregate
#print axioms A372030.budget_quota
#print axioms A372030.progress_of_profile
#print axioms A372030.progress_of_clip
#print axioms A372030.triangle
#print axioms A372030.convert_point
#print axioms A372030.exact_target_of_progress
#print axioms A372030.target_of_clipped_bounds
#print axioms A372030.scale_den
#print axioms A372030.scale_pos
#print axioms A372030.scale_step
#print axioms A372030.scale_upper
#print axioms A372030.loads_le
#print axioms A372030.doubleLoads_le
#print axioms A372030.loads_next
#print axioms A372030.sums_mono
#print axioms A372030.retain_nonneg
#print axioms A372030.retained
#print axioms A372030.moment_bounds
#print axioms A372030.moment_nonneg
#print axioms A372030.loads_cmul
#print axioms A372030.loads_add
#print axioms A372030.doubleLoads_add
#print axioms A372030.doubleLoads_cmul
#print axioms A372030.doubleLoads_square
#print axioms A372030.doubleLoads_first
#print axioms A372030.rank_ramp
#print axioms A372030.single_majorant
#print axioms A372030.shorter_bound
#print axioms A372030.double_majorant
#print axioms A372030.clip_of_descent
#print axioms A372030.target_of_descent
#print axioms A372030.all_rank_budgets
#print axioms A372030.raw_eq
#print axioms A372030.finite_from_integer
#print axioms A372030.transfer
