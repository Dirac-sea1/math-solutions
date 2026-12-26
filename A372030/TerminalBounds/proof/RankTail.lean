import RankProfile

/-!
# A372030. A single budget for ranks above the induction length

All constants are rational. The profile up to the cutoff pays for small
ranks. The unused part finances all selected larger ranks simultaneously.
-/

namespace A372030
open Finset OMA.S_oeis_a372030
noncomputable section

def cut (n : ℕ) := 409*n/400

def reserve (n : ℕ) : ℚ :=
  39/100000 * (409/400 * (n : ℚ))^2 - 120*n - profile (cut n)

def quota (n : ℕ) : ℚ := 81/500000 * (n : ℚ)^2

def weight (n : ℕ) : ℚ := 11/100 + reserve n / quota n

lemma cut_bounds (n : ℕ) :
    n ≤ cut n ∧ 100*cut n ≤ 215*n ∧ 400*cut n ≤ 409*n := by
  unfold cut
  omega

lemma reserve_nonneg (n : ℕ) (hp : ProfileEstimate n) : 0 ≤ reserve n := by
  obtain ⟨lo,hi,hc⟩ := cut_bounds n
  have h : (400 : ℚ)*cut n ≤ 409*n := by exact_mod_cast hc
  have hs := pow_le_pow_left₀ (by positivity) h 2
  unfold reserve
  linarith only [hp _ lo hi, hs]

lemma quota_pos {n : ℕ} (hn : 4000000 < n) : 0 < quota n := by
  have : 0 < n := by omega
  unfold quota
  positivity

lemma weight_lower {n : ℕ} (hn : 4000000 < n) (hp : ProfileEstimate n) :
    11/100 ≤ weight n := by
  unfold weight
  exact le_add_of_nonneg_right (div_nonneg (reserve_nonneg n hp) (quota_pos hn).le)

lemma profile_mono {i j : ℕ} (h : i ≤ j) : profile i ≤ profile j :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun r _ _ => psi_nonneg r)

lemma profile_step (t : ℕ) : profile (t+1) = profile t + psi (t+1) := by
  unfold profile
  rw [sum_Icc_succ_top (by omega : 1 ≤ t+1)]

lemma spacing_area (m r k : ℕ) (hr : m < r) :
    profile m + ((k : ℚ)+1) * (psi r - 19/100*k) ≤ profile (r+k) := by
  induction k with
  | zero =>
    have h := profile_step (r-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
    simp only [Nat.cast_zero, zero_add, one_mul, mul_zero, sub_zero, add_zero]
    linarith [profile_mono (by omega : m ≤ r-1)]
  | succ k ih =>
    have s := psi_spacing (by omega : 1 ≤ r) (k+1)
    rw [← Nat.add_assoc] at s ⊢
    rw [profile_step (r+k)]
    push_cast at s ⊢
    linarith

lemma spacing_area_real (m r k : ℕ) (hr : m < r) (L : ℚ)
    (lo : (k : ℚ) ≤ L) (hi : L ≤ k+1) :
    profile m + L * (psi r - 19/100 * L) ≤ profile (r+k) := by
  by_cases h : 0 ≤ psi r - 19/100 * L
  · have h1 := mul_le_mul_of_nonneg_right hi h
    have h2 := mul_le_mul_of_nonneg_left
      (show psi r - 19/100 * L ≤ psi r - 19/100 * k by linarith) (by positivity : (0:ℚ) ≤ k+1)
    linarith only [h1,h2,spacing_area m r k hr]
  · have hk : 0 ≤ L := (by positivity : (0:ℚ) ≤ k).trans lo
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hk (lt_of_not_ge h).le)).trans
      (profile_mono (by omega))

lemma tail_quadratic (n d : ℚ) :
    39/100000 * ((n + d + 8/25*d)^2 - (409/400*n)^2) +
      19/100 * (8/25*d)^2 ≤ 11/100 * (8/25)*d^2 := by
  linarith only [sq_nonneg (n - 70400/2427*d), sq_nonneg d]

lemma tail_linear (n : ℕ) (hn : 4000000 < n) (hp : ProfileEstimate n)
    (d : ℚ) (hd : 9/400*(n:ℚ) < d) :
    11/100 * (8/25) * d^2 + reserve n ≤ (8/25*d)*(weight n*d) := by
  have q := quota_pos hn
  have hw : weight n - 11/100 = reserve n / quota n := by
    unfold weight
    ring
  have eq : (weight n - 11/100) * quota n = reserve n := by
    rw [hw, div_mul_cancel₀ _ q.ne']
  have hl : quota n ≤ 8/25*d^2 := by
    unfold quota
    linarith only [pow_le_pow_left₀ (by positivity) hd.le 2]
  have h0 := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (weight_lower hn hp))
  linarith only [h0, eq]

lemma large_rank (n r : ℕ) (hn : 4000000 < n) (hp : ProfileEstimate n)
    (hr : cut n < r) (hu : 100*r < 187*n) :
    psi r ≤ weight n * ((r:ℚ)-n) := by
  let d : ℚ := (r:ℚ) - n
  let L : ℚ := 8/25*d
  let k : ℕ := 8*(r-n)/25
  have hr' : 409*n < 400*r := by unfold cut at hr; omega
  have hn' : (0:ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd : 9/400*(n:ℚ) < d := by
    have h : (409:ℚ)*n < 400*r := by exact_mod_cast hr'
    unfold d
    linarith
  have h0 : 0 < L := by unfold L; linarith
  have h1 : 25*k ≤ 8*r - 8*n := by unfold k; omega
  have h2 : 8*r ≤ 25*(k+1)+8*n := by unfold k; omega
  have ha : (25:ℚ)*k + 8*n ≤ 8*r := by
    exact_mod_cast (by omega : 25*k + 8*n ≤ 8*r)
  have hb : (8:ℚ)*r ≤ 25*(k+1)+8*n := by exact_mod_cast h2
  have harea := spacing_area_real (cut n) r k hr L
    (by unfold L d; linarith) (by unfold L d; linarith)
  have upper := hp (r+k) (by omega) (by omega)
  have hsq : ((r+k:ℕ):ℚ)^2 ≤ ((n:ℚ)+d+L)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    unfold L d
    linarith
  have h := tail_quadratic n d
  have w := tail_linear n hn hp d hd
  unfold reserve at w
  change psi r ≤ weight n * d
  apply le_of_mul_le_mul_left _ h0
  unfold L at harea hsq ⊢
  linarith only [harea, upper, hsq, h, w]

lemma selected_large_rank (n i : ℕ) (hn : 4000000 < n) (hp : ProfileEstimate n)
    (hi : 1 ≤ i) (hin : i ≤ n) (hr : cut n < position i) :
    psi (position i) ≤ weight n * rankCost i := by
  have hw : 0 ≤ weight n := by linarith only [weight_lower hn hp]
  by_cases hz : psi (position i) ≤ 0
  · exact hz.trans (mul_nonneg hw (rankCost_nonneg i))
  have hs : (position i : ℚ) < normal (a (2*i)) := by
    unfold psi at hz
    rw [slot_position hi] at hz
    by_contra! h
    exact hz (max_le le_rfl (sub_nonpos.mpr h))
  have hu : 100*position i < 187*n := by
    have he : (a (2*i) : ℚ) < 3*i := by exact_mod_cast even_lt_three_mul i hi
    have ht : (i : ℚ) ≤ n := by exact_mod_cast hin
    unfold normal at hs
    have h : (100:ℚ)*position i < 187*n := by linarith
    exact_mod_cast h
  apply (large_rank n _ hn hp hr hu).trans
  apply mul_le_mul_of_nonneg_left _ hw
  apply le_trans _ (le_max_right ..)
  have ht : (i:ℚ) ≤ n := by exact_mod_cast hin
  linarith

end
end A372030
