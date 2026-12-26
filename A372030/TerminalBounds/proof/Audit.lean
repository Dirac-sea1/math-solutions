import LateRanks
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

example : A372030.TwoPathInput := A372030.analytic_input
example : A372030.IntegerRanks → A372030.IntegerBase →
    ∀ n : ℕ, 16 * (∑ i ∈ Icc 1 n,
      max (0 : ℤ) (61 * (a (2*i) : ℤ) - 98 * (i : ℤ))) ≤ (n : ℤ) * (n + 976) :=
  A372030.two_input_transfer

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
#print axioms A372030.ideal_even
#print axioms A372030.ideal_odd
#print axioms A372030.ideal_lower
#print axioms A372030.normal_recur
#print axioms A372030.cost_nonneg
#print axioms A372030.cost_zero
#print axioms A372030.cost_mono_b
#print axioms A372030.split_cap
#print axioms A372030.cost_split
#print axioms A372030.cost_even
#print axioms A372030.width_next
#print axioms A372030.width_pos
#print axioms A372030.scale_eq
#print axioms A372030.branch_root
#print axioms A372030.branch_even
#print axioms A372030.branch_odd
#print axioms A372030.odd_split
#print axioms A372030.split_indices
#print axioms A372030.even_nonneg
#print axioms A372030.even_mono
#print axioms A372030.descend_once
#print axioms A372030.telescope
#print axioms A372030.path_bound
#print axioms A372030.up_even_total
#print axioms A372030.paths_at
#print axioms A372030.paths_of_comparisons
#print axioms A372030.hits_as_sum
#print axioms A372030.count_as_sum
#print axioms A372030.count_difference
#print axioms A372030.crossings_nonneg
#print axioms A372030.cell_step
#print axioms A372030.cells
#print axioms A372030.area_zero
#print axioms A372030.integrate_levels
#print axioms A372030.normal_mono
#print axioms A372030.free_mono
#print axioms A372030.no_opposite
#print axioms A372030.hits_estimates
#print axioms A372030.position_size
#print axioms A372030.rank_crossings
#print axioms A372030.even_crossings
#print axioms A372030.odd_positive
#print axioms A372030.down_cost
#print axioms A372030.odd_area_down
#print axioms A372030.even_area_down
#print axioms A372030.odd_area_up
#print axioms A372030.rank_area
#print axioms A372030.clip_area
#print axioms A372030.comparisons_of_levels
#print axioms A372030.normal_le
#print axioms A372030.odd_inj
#print axioms A372030.odd_horizon
#print axioms A372030.slot_kept
#print axioms A372030.slot_inj
#print axioms A372030.physical_level
#print axioms A372030.slope_next
#print axioms A372030.slope_ge
#print axioms A372030.slope_nonneg
#print axioms A372030.shift_nonneg
#print axioms A372030.slope_width
#print axioms A372030.model_even
#print axioms A372030.model_odd
#print axioms A372030.model_root
#print axioms A372030.model_lower
#print axioms A372030.model_expand
#print axioms A372030.model_step
#print axioms A372030.count_progression
#print axioms A372030.progression_error
#print axioms A372030.model_iteration
#print axioms A372030.model_tail
#print axioms A372030.rate_margin
#print axioms A372030.ideal_error
#print axioms A372030.ideal_level
#print axioms A372030.all_comparisons
#print axioms A372030.analytic_input
#print axioms A372030.two_input_transfer

#print axioms A372030.short_nonneg
#print axioms A372030.short_upper
#print axioms A372030.short_tail
#print axioms A372030.small_rank_loss
#print axioms A372030.late_single_bound
#print axioms A372030.late_clip
#print axioms A372030.late_transfer
#print axioms A372030.skipped_transfer
