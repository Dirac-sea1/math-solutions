import OMAReductions.R_oeis_a399907_R3_H2_R1
import FiniteSeed
import Result

open OMA.S_oeis_a399907 Finset
open OMA.R_oeis_a399907_R3_H2_R1

example : OMA.R_oeis_a399907_R3.H2 ↔
    ∀ n : ℕ, 4 ≤ n → ∀ i, row n i ≠ row n 0 - 1 := Iff.rfl

example : H1 → H2 → ∀ n : ℕ, 4 ≤ n → ∀ i, row n i ≠ row n 0 - 1 :=
  OMA.R_oeis_a399907_R3_H2_R1.main

example : ∀ n k : ℕ, 0 < row n k := positive

example : H2 → ∀ n : ℕ, 4 ≤ n → ∀ i, row n i ≠ row n 0 - 1 :=
  OMA.R_oeis_a399907_R3_H2_R1.main OMA.solution

#print axioms OMA.R_oeis_a399907_R3.canonical
#print axioms OMA.R_oeis_a399907_R3_H2_R1.triangle_step
#print axioms OMA.R_oeis_a399907_R3_H2_R1.triangle_strict
#print axioms OMA.R_oeis_a399907_R3_H2_R1.sum_step
#print axioms OMA.R_oeis_a399907_R3_H2_R1.sum_increasing
#print axioms OMA.R_oeis_a399907_R3_H2_R1.injective_row
#print axioms OMA.R_oeis_a399907_R3_H2_R1.first_increasing
#print axioms OMA.R_oeis_a399907_R3_H2_R1.gap_skip
#print axioms OMA.R_oeis_a399907_R3_H2_R1.gap_local
#print axioms OMA.R_oeis_a399907_R3_H2_R1.gap_cases
#print axioms OMA.R_oeis_a399907_R3_H2_R1.spaced
#print axioms OMA.R_oeis_a399907_R3_H2_R1.sparse
#print axioms OMA.R_oeis_a399907_R3_H2_R1.zero_row
#print axioms OMA.R_oeis_a399907_R3_H2_R1.zero_sum
#print axioms OMA.R_oeis_a399907_R3_H2_R1.sum_interval
#print axioms OMA.R_oeis_a399907_R3_H2_R1.one_hole
#print axioms OMA.R_oeis_a399907_R3_H2_R1.tail_lock
#print axioms OMA.R_oeis_a399907_R3_H2_R1.range_from_prefix
#print axioms OMA.R_oeis_a399907_R3_H2_R1.positive
#print axioms OMA.R_oeis_a399907_R3_H2_R1.actual
#print axioms OMA.R_oeis_a399907_R3_H2_R1.hits
#print axioms OMA.R_oeis_a399907_R3_H2_R1.skipBound
#print axioms OMA.R_oeis_a399907_R3_H2_R1.free_step
#print axioms OMA.R_oeis_a399907_R3_H2_R1.frontier
#print axioms OMA.R_oeis_a399907_R3_H2_R1.start_gap
#print axioms OMA.R_oeis_a399907_R3_H2_R1.start_floor
#print axioms OMA.R_oeis_a399907_R3_H2_R1.take_move
#print axioms OMA.R_oeis_a399907_R3_H2_R1.seen_step
#print axioms OMA.R_oeis_a399907_R3_H2_R1.plain
#print axioms OMA.R_oeis_a399907_R3_H2_R1.single
#print axioms OMA.R_oeis_a399907_R3_H2_R1.pair
#print axioms OMA.R_oeis_a399907_R3_H2_R1.double_hit
#print axioms OMA.R_oeis_a399907_R3_H2_R1.advance
#print axioms OMA.R_oeis_a399907_R3_H2_R1.gate
#print axioms OMA.R_oeis_a399907_R3_H2_R1.minimal_sum
#print axioms OMA.R_oeis_a399907_R3_H2_R1.lower_prefix
#print axioms OMA.R_oeis_a399907_R3_H2_R1.after_first
#print axioms OMA.R_oeis_a399907_R3_H2_R1.trial
#print axioms OMA.R_oeis_a399907_R3_H2_R1.recover
#print axioms OMA.R_oeis_a399907_R3_H2_R1.select_windows
#print axioms OMA.R_oeis_a399907_R3_H2_R1.window_budget
#print axioms OMA.R_oeis_a399907_R3_H2_R1.window_room
#print axioms OMA.R_oeis_a399907_R3_H2_R1.main
#print axioms BarrySeed.legal
#print axioms BarrySeed.sum_next
#print axioms BarrySeed.sum_mono
#print axioms BarrySeed.trace_join
#print axioms BarrySeed.trace_sum
#print axioms BarrySeed.seen_next
#print axioms BarrySeed.seen_many
#print axioms BarrySeed.shift_cover
#print axioms BarrySeed.single_move
#print axioms BarrySeed.scan_sound
#print axioms BarrySeed.inspect_sound
#print axioms BarrySeed.sum_zero
#print axioms BarrySeed.mark_append
#print axioms BarrySeed.marks_flatten
#print axioms BarrySeed.footprint_sound
#print axioms BarrySeed.add_row
#print axioms BarrySeed.profile_sound
#print axioms BarrySeed.head_sound
#print axioms BarrySeed.seed_sound
#print axioms BarrySeed.batch_sound
#print axioms BarrySeed.finite_seed
#print axioms BarrySeed.checked
#print axioms BarrySeed.certified
#print axioms OMA.solution
#print axioms OMA.R_oeis_a399907_R3.main
#print axioms MovingWindow.conditionalRoot
