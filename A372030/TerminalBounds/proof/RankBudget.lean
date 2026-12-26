import RankTail

/-!
# A372030. Summing the tail and returning to integer H3

The common unused portion of the rank profile is charged only once.
The actual positive error is compared with the line of slope 321339/200000.
-/

namespace A372030
open Finset OMA.S_oeis_a372030
noncomputable section

def Progress (n : ℕ) : Prop :=
  posSum n ≤ 59/100000 * (n:ℚ)^2 + 3/5*n ∧
  (300000 ≤ n → posSum n ≤ 59/100000 * (n:ℚ)^2 - 100*n)

lemma small_profile (n : ℕ) :
    (∑ i ∈ Icc 1 n, if position i ≤ cut n then psi (position i) else 0) ≤
      profile (cut n) := by
  let T := (Icc 1 n).filter fun i => position i ≤ cut n
  have sub : T.image position ⊆ Icc 1 (cut n) := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact mem_Icc.mpr ⟨position_pos i, (mem_filter.mp hi).2⟩
  have hinj : Set.InjOn position ↑T := by
    intro i hi j hj he
    exact position_inj (mem_Icc.mp (mem_filter.mp hi).1).1
      (mem_Icc.mp (mem_filter.mp hj).1).1 he
  have h := sum_le_sum_of_subset_of_nonneg sub (f := psi) (fun r _ _ => psi_nonneg r)
  rw [sum_image hinj] at h
  rw [← sum_filter]
  exact h

lemma aggregate (n : ℕ) (hn : 4000000 < n) (hp : ProfileEstimate n) :
    posSum n ≤ (1 + weight n)*rankSum n + profile (cut n) := by
  have h (i : ℕ) (hi : i ∈ Icc 1 n) :
      evenCost i ≤ (1 + weight n)*rankCost i +
        (if position i ≤ cut n then psi (position i) else 0) := by
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    have step := cost_parts i hi1
    by_cases hc : position i ≤ cut n
    · rw [if_pos hc]
      have hnw : 0 ≤ weight n := by linarith only [weight_lower hn hp]
      linarith only [step, mul_nonneg hnw (rankCost_nonneg i)]
    rw [if_neg hc]
    linarith only [step, selected_large_rank n i hn hp hi1 hi2 (lt_of_not_ge hc)]
  have all := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum] at all
  exact all.trans (add_le_add le_rfl (small_profile n))

lemma budget_quota (n : ℕ) (hn : 4000000 < n) (h : RankBudget n) :
    rankSum n ≤ quota n := by
  have h0 : (4000000:ℚ) ≤ n := by exact_mod_cast hn.le
  have sq := mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α:=ℚ) n)
  unfold RankBudget at h
  unfold quota
  linarith only [sq,h,Nat.cast_nonneg (α:=ℚ) n]

theorem progress_of_profile (n : ℕ) (hn : 4000000 < n)
    (h : RankBudget n) (hp : ProfileEstimate n) : Progress n := by
  have hr := reserve_nonneg n hp
  have hq := quota_pos hn
  have htail := mul_le_mul_of_nonneg_left (budget_quota n hn h) (div_nonneg hr hq.le)
  rw [div_mul_cancel₀ _ hq.ne'] at htail
  have hagg := aggregate n hn hp
  unfold weight at hagg
  have hmid : posSum n ≤ 111/100 * rankSum n + reserve n + profile (cut n) := by
    linarith only [hagg, htail]
  unfold RankBudget at h
  unfold reserve at hmid
  have hstrong : posSum n ≤ 59/100000 * (n:ℚ)^2 - 100*n := by
    linarith only [hmid,h,sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n]
  exact ⟨by linarith only [hstrong,Nat.cast_nonneg (α:=ℚ) n], fun _ => hstrong⟩

theorem progress_of_clip (n : ℕ) (hn : 4000000 < n)
    (h : RankBudget n) (hc : ClipEstimate n) : Progress n :=
  progress_of_profile n hn h (profile_of_clip n hn hc)

lemma triangle (n : ℕ) :
    2*(∑ i ∈ Icc 1 n, (i:ℚ)) = (n:ℚ)*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    push_cast
    linarith

lemma convert_point (i : ℕ) :
    ((max (0:ℤ) (61*a (2*i)-98*i) : ℤ) : ℚ) ≤ 981/10 * evenCost i + 21/2500 * i := by
  have h0 := le_max_left (0:ℚ) (normal (a (2*i)) - i)
  have h1 := le_max_right (0:ℚ) (normal (a (2*i)) - i)
  unfold evenCost
  unfold normal at *
  push_cast
  apply max_le <;> linarith only [h0,h1,Nat.cast_nonneg (α:=ℚ) i]

theorem exact_target_of_progress (h : ∀ n, Progress n) :
    OMA.R_oeis_a372030_R2_H2_R1.H3 := by
  intro n
  have hh := sum_le_sum (s:=Icc 1 n) (fun i _ => convert_point i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  have hp := (h n).1
  unfold posSum at hp
  have goal :
      16*(∑ i ∈ Icc 1 n, ((max (0:ℤ) (61*a (2*i)-98*i) : ℤ) : ℚ)) ≤
      (n:ℚ)*(n+976) := by
    linarith only [hh,hp,triangle n,sq_nonneg (n:ℚ),Nat.cast_nonneg (α:=ℚ) n]
  exact_mod_cast goal

def FiniteProgress : Prop := ∀ n : ℕ, n ≤ 4000000 → Progress n

def ConditionalClip : Prop :=
  ∀ n : ℕ, 4000000 < n → (∀ k : ℕ, k < n → Progress k) → ClipEstimate n

theorem target_of_clipped_bounds (hs : SkippedBound)
    (hf : FiniteProgress) (hc : ConditionalClip) :
    OMA.R_oeis_a372030_R2_H2_R1.H3 := by
  apply exact_target_of_progress
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 4000000
    · exact hf n small
    exact progress_of_clip n (by omega) (rank_of_skips hs n (by omega))
      (hc n (by omega) ih)

end
end A372030
