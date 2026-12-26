import OMAReductions.R_oeis_a372030_R2_H2_R1

/-!
# A372030. Each old pair can block at most one skipped start

The rejected shifted candidate in the permanent-omission observation of
sn31122 (root discussion 989328) applies here with any current parent.
Definitions and the greedy alternative are from the registered R2 route.
-/

namespace A372030
open Finset OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2
noncomputable section

def skipped (i : ℕ) : Finset ℕ :=
  (Ico 1 (a (2*i))).filter fun x => x ∉ terms (i-1)

def rowChoice (i t : ℕ) : ℕ :=
  if a (2*t) - a i ∈ skipped i then a (2*t) - a i
  else a (2*t+1) - a i

def possibleRows (i : ℕ) : Finset ℕ :=
  (Ico 1 i).filter fun t => a i < a (2*t+1)

lemma not_old {i x k : ℕ} (hx : x ∈ skipped i) (hk : 1 ≤ k) (hki : k < 2*i) :
    a k ≠ x := by
  intro he
  exact (mem_filter.mp hx).2 (mem_terms_iff.mpr ⟨k, hk, by omega, he⟩)

lemma skipped_rows (i : ℕ) (hi : 1 ≤ i) :
    skipped i ⊆ (possibleRows i).image (rowChoice i) := by
  intro x hx
  have hxx := mem_Ico.mp (mem_filter.mp hx).1
  obtain ⟨k,hk,hki,hk'⟩ := greedy_alternative hi hxx.1 hxx.2
  have he := hk'.resolve_left (not_old hx hk hki)
  have hd := a_pos hi
  have hk2 : 2 ≤ k := by
    by_contra! h
    rw [show k = 1 by omega, a_one] at he
    omega
  let t := k / 2
  have ht : 1 ≤ t := by unfold t; omega
  have hti : t < i := by unfold t; omega
  have hrec := a_recurrence ht
  have hdt := a_pos ht
  rcases (show k = 2*t ∨ k = 2*t+1 by unfold t; omega) with h|h
  · rw [h] at he
    have sub : a (2*t) - a i = x := by omega
    refine mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_Ico.mpr ⟨ht,hti⟩, by omega⟩, ?_⟩
    rw [rowChoice, sub, if_pos hx]
  · rw [h] at he
    have absent : a (2*t) - a i ∉ skipped i := by
      intro hb
      have hb' := mem_Ico.mp (mem_filter.mp hb).1
      obtain ⟨u,hu,hut,alt⟩ := greedy_alternative ht hb'.1
        (show a (2*t) - a i < a (2*t) by omega)
      have e := alt.resolve_left (not_old hb hu (by omega))
      exact not_old hx hu (by omega) (by omega)
    refine mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_Ico.mpr ⟨ht,hti⟩, by omega⟩, ?_⟩
    rw [rowChoice, if_neg absent]
    omega

theorem skip_bound (i : ℕ) (hi : 1 ≤ i) :
    (skipped i).card ≤ (possibleRows i).card :=
  (card_le_card (skipped_rows i hi)).trans card_image_le

theorem prior_cover (i : ℕ) (hi : 1 ≤ i) :
    a (2*i) ≤ 2*i + (skipped i).card := by
  have inc : Ico 1 (a (2*i)) ⊆ ((Ico 1 (2*i)).image a) ∪ skipped i := by
    intro x hx
    by_cases h : x ∈ terms (i-1)
    · obtain ⟨k,hk,hu,he⟩ := mem_terms_iff.mp h
      exact mem_union_left _ (mem_image.mpr ⟨k,mem_Ico.mpr ⟨hk, by omega⟩,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  have h := (card_le_card inc).trans (card_union_le _ _)
  have b : ((Ico 1 (2*i)).image a).card ≤ (Ico 1 (2*i)).card := card_image_le
  simp only [Nat.card_Ico] at h b
  omega

theorem even_lt_three_mul (i : ℕ) (hi : 1 ≤ i) : a (2*i) < 3*i := by
  have h := prior_cover i hi
  have t := skip_bound i hi
  have k : (possibleRows i).card ≤ (Ico 1 i).card := card_filter_le _ _
  rw [Nat.card_Ico] at k
  omega

lemma charged_even {i : ℕ} (hi : 1 ≤ i)
    (hist : ∀ k : ℕ, 1 ≤ k → k < 2*i → 2*a k ≤ 5*k) :
    10*a (2*i) + 2*a i ≤ 30*i+3 := by
  let q := (2*a i+6)/10
  have hqi : q ≤ i := by
    have := hist i hi (by omega)
    unfold q
    omega
  have sub : possibleRows i ⊆ Ico q i := by
    intro t ht
    obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
    have := mem_Ico.mp ht1
    have b := hist (2*t+1) (by omega) (by omega)
    apply mem_Ico.mpr
    unfold q
    omega
  have h := prior_cover i hi
  have hs := (skip_bound i hi).trans (card_le_card sub)
  rw [Nat.card_Ico] at hs
  unfold q at *
  omega

theorem term_upper {k : ℕ} (hk : 1 ≤ k) : 2*a k ≤ 5*k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · rw [h1, a_one]
      decide
    let i := k/2
    have hi : 1 ≤ i := by unfold i; omega
    have hist : ∀ j : ℕ, 1 ≤ j → j < 2*i → 2*a j ≤ 5*j := by
      intro j hj hj'
      exact ih j (by unfold i at hj'; omega) hj
    have he := charged_even hi hist
    have hd := hist i hi (by omega)
    rcases (show k = 2*i ∨ k = 2*i+1 by unfold i; omega) with h|h
    · rw [h]
      omega
    · rw [h, a_recurrence hi]
      omega

theorem even_parent_bound {i : ℕ} (hi : 1 ≤ i) :
    10*a (2*i) + 2*a i ≤ 30*i+3 :=
  charged_even hi (fun _ hj _ => term_upper hj)

end
end A372030
