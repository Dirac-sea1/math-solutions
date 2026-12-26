import EndpointBound

/-!
# Positive ranks after deleting the odd labels of A372030

Ranks use the infinite odd set and do not require surjectivity.
The finite-rank argument of a458312 (R2.H2 note 3075307) motivates
the comparison with skipped starts.
-/

namespace A372030
open Finset OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2
noncomputable section
open scoped Classical

def kept (v : ℕ) : Prop := 1 ≤ v ∧ ∀ k : ℕ, a (2*k+1) ≠ v

lemma even_kept {i : ℕ} (hi : 1 ≤ i) : kept (a (2*i)) := by
  refine ⟨a_pos (by omega), ?_⟩
  intro k h
  have := a_injOn (show 1 ≤ 2*k+1 by omega) (show 1 ≤ 2*i by omega) h
  omega

lemma kept_infinite : (Set.ofPred kept).Infinite := by
  let f := fun k : ℕ => a (2*(k+1))
  have inj : Function.Injective f := by
    intro i j h
    have := a_injOn (show 1 ≤ 2*(i+1) by omega) (show 1 ≤ 2*(j+1) by omega) h
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  exact even_kept (by omega : 1 ≤ i+1)

def position (i : ℕ) : ℕ := Nat.count kept (a (2*i)) + 1
def slot (r : ℕ) : ℕ := Nat.nth kept (r-1)

lemma position_pos (i : ℕ) : 1 ≤ position i := by
  unfold position
  omega

lemma slot_position {i : ℕ} (hi : 1 ≤ i) : slot (position i) = a (2*i) := by
  rw [slot, position, Nat.add_sub_cancel]
  exact Nat.nth_count (even_kept hi)

lemma position_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : position i = position j) : i = j := by
  have h' := congrArg slot h
  rw [slot_position hi, slot_position hj] at h'
  have := a_injOn (show 1 ≤ 2*i by omega) (show 1 ≤ 2*j by omega) h'
  omega

lemma slot_spacing {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    slot r + k ≤ slot (r+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : slot (r+k) < slot (r+(k+1)) := by
      apply Nat.nth_strictMono kept_infinite
      omega
    omega

theorem position_le {i : ℕ} (hi : 1 ≤ i) : position i ≤ i + (skipped i).card := by
  let A := (range (a (2*i))).filter kept
  let B := (Ico 1 i).image (fun k => a (2*k))
  have cover : A ⊆ B ∪ skipped i := by
    intro x hx
    obtain ⟨h1,hk⟩ := mem_filter.mp hx
    have h2 := mem_range.mp h1
    by_cases ho : x ∈ terms (i-1)
    · obtain ⟨k,hk1,hk2,e⟩ := mem_terms_iff.mp ho
      rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with h|h
      · exact mem_union_left _ (mem_image.mpr ⟨k/2,mem_Ico.mpr ⟨by omega, by omega⟩,
          show a (2*(k/2)) = x from (congrArg a h).symm.trans e⟩)
      · exact False.elim (hk.2 (k/2) ((congrArg a h).symm.trans e))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hk.1,h2⟩,ho⟩)
  have h := (card_le_card cover).trans (card_union_le _ _)
  have hc : B.card ≤ (Ico 1 i).card := card_image_le
  rw [Nat.card_Ico] at hc
  unfold position
  rw [Nat.count_eq_card_filter_range]
  change A.card + 1 ≤ _
  omega

def normal (x : ℕ) : ℚ := (x : ℚ)*200000/321339
def evenCost (i : ℕ) : ℚ := max 0 (normal (a (2*i)) - i)
def posSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, evenCost i
def rankCost (i : ℕ) : ℚ := max 0 ((position i : ℚ) - i)
def rankSum (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, rankCost i
def psi (r : ℕ) : ℚ := max 0 (normal (slot r) - r)
def profile (m : ℕ) : ℚ := ∑ r ∈ Icc 1 m, psi r

lemma psi_nonneg (r : ℕ) : 0 ≤ psi r := le_max_left 0 _
lemma rankCost_nonneg (i : ℕ) : 0 ≤ rankCost i := le_max_left 0 _

lemma psi_spacing {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    psi r - 19/50 * (k : ℚ) ≤ psi (r+k) := by
  have step : (slot r : ℚ) + k ≤ slot (r+k) := by exact_mod_cast slot_spacing hr k
  have hk : (0 : ℚ) ≤ k := by positivity
  have right := le_max_right (0 : ℚ) (normal (slot (r+k)) - (r+k : ℕ))
  have left := psi_nonneg (r+k)
  unfold psi at *
  unfold normal at *
  push_cast at *
  rw [← max_sub_sub_right]
  apply max_le <;> linarith

lemma cost_parts (i : ℕ) (hi : 1 ≤ i) :
    evenCost i ≤ rankCost i + psi (position i) := by
  unfold evenCost rankCost psi
  rw [slot_position hi]
  apply max_le
  · exact add_nonneg (le_max_left ..) (le_max_left ..)
  have h1 := le_max_right (0 : ℚ) ((position i : ℚ) - i)
  have h2 := le_max_right (0 : ℚ) (normal (a (2*i)) - position i)
  linarith

def SkippedBound : Prop :=
  ∀ n : ℕ, 1150 < n →
    64 * 98 * (∑ i ∈ Icc 1 n, (skipped i).card) ≤ n * (n+976)

def RankBudget (n : ℕ) : Prop := rankSum n ≤ (n : ℚ)^2/6272 + n

theorem rank_of_skips (h : SkippedBound) (n : ℕ) (hn : 1150 < n) : RankBudget n := by
  have hc : rankSum n ≤ ∑ i ∈ Icc 1 n, ((skipped i).card : ℚ) := by
    apply sum_le_sum
    intro i hi
    have hp : (position i : ℚ) ≤ i + ((skipped i).card : ℚ) := by
      exact_mod_cast position_le (mem_Icc.mp hi).1
    exact max_le (by positivity) (by linarith)
  have hs : (64 : ℚ)*98*(∑ i ∈ Icc 1 n, ((skipped i).card : ℚ)) ≤
      (n : ℚ)*(n+976) := by exact_mod_cast h n hn
  unfold RankBudget
  have : (0 : ℚ) ≤ n := by positivity
  linarith

end
end A372030
