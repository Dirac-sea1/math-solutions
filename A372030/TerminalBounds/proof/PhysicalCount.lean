import RankComparisons

/-! # The true odd labels and the retained ranks partition a finite level. -/

namespace A372030
open Finset OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2
open scoped Classical
noncomputable section

def baseline : ℚ := 321339 / 200000

lemma normal_le {i : ℕ} {x : ℚ} : normal i ≤ x ↔ (i:ℚ) ≤ baseline*x := by
  unfold normal baseline
  constructor <;> intro h <;> linarith

lemma odd_inj : Function.Injective (fun i => a (2*i+1)) := by
  intro i j he
  have := a_injOn (show 1 ≤ 2*i+1 by omega) (show 1 ≤ 2*j+1 by omega) he
  omega

lemma odd_horizon (v : ℕ) : ∃ M : ℕ, ∀ j : ℕ, a (2*j+1) ≤ v → j ≤ M := by
  induction v with
  | zero =>
    refine ⟨0,fun j hj => ?_⟩
    have := a_pos (by omega : 1 ≤ 2*j+1)
    omega
  | succ v ih =>
    obtain ⟨M, hm⟩ := ih
    by_cases h : ∃ i, a (2*i+1) = v+1
    · obtain ⟨i,hi⟩ := h
      refine ⟨max i M, fun j hj => ?_⟩
      rcases hj.eq_or_lt with eq|lt
      · have hji : j = i := odd_inj (eq.trans hi.symm)
        omega
      exact (hm j (by omega)).trans (le_max_right ..)
    exact ⟨M,fun j hj => hm j (by
      have hn : a (2*j+1) ≠ v+1 := fun e => h ⟨j,e⟩
      omega)⟩

lemma slot_kept (i : ℕ) : kept (slot i) :=
  Nat.nth_mem_of_infinite kept_infinite _

lemma slot_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (he : slot i = slot j) : i = j := by
  have : i-1 = j-1 := Nat.nth_injective kept_infinite he
  omega

lemma physical_level (t N : ℕ) (hN : 2*t+2 ≤ N)
    (ho : ∀ j : ℕ, a (2*j+1) ≤ 2*t → j ≤ N)
    (x : ℚ) (hx : 0 ≤ x) (hxt : x < t) :
    countAt (Icc 1 N) freeVal x + countAt (Icc 1 N) oddVal x +
      (if normal 1 ≤ x then (1:ℚ) else 0) = ⌊baseline*x⌋₊ := by
  let S := (Icc 1 N).filter fun i => freeVal i ≤ x
  let T := (insert 0 (Icc 1 N)).filter fun j => oddVal j ≤ x
  let od := fun j => a (2*j+1)
  let q := ⌊baseline*x⌋₊
  have bx : 0 ≤ baseline*x := by unfold baseline; positivity
  have qle : q ≤ 2*t := by
    have hm : (q:ℚ) ≤ 2*t := by
      have h : (q:ℚ) ≤ baseline*x := Nat.floor_le bx
      unfold baseline at *
      linarith
    exact_mod_cast hm
  have ok (v : ℕ) : normal v ≤ x ↔ v ≤ q := by
    rw [normal_le]
    exact (Nat.le_floor_iff bx).symm
  have hs (i : ℕ) (hi : i ∈ S) : 1 ≤ i := (mem_Icc.mp (mem_filter.mp hi).1).1
  have ti (j : ℕ) (hj : j ≤ N) (hv : normal (od j) ≤ x) : j ∈ T := by
    apply mem_filter.mpr
    exact ⟨mem_insert.mpr (by
      by_cases eq : j = 0
      · exact Or.inl eq
      exact Or.inr (mem_Icc.mpr ⟨by omega,hj⟩)),hv⟩
  have cover : S.image slot ∪ T.image od = Icc 1 q := by
    ext v
    constructor
    · intro h
      rcases mem_union.mp h with h|h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact mem_Icc.mpr ⟨(slot_kept i).1,(ok _).mp (mem_filter.mp hi).2⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_Icc.mpr ⟨a_pos (by omega : 1 ≤ 2*j+1),(ok _).mp (mem_filter.mp hj).2⟩
    intro h
    obtain ⟨hp,hq⟩ := mem_Icc.mp h
    have hv := (ok _).mpr hq
    by_cases hk : kept v
    · let i := Nat.count kept v + 1
      have hi : slot i = v := by
        unfold slot i
        rw [Nat.add_sub_cancel]
        exact Nat.nth_count hk
      have hc : Nat.count kept v ≤ v := Nat.count_le _
      have hi' : i ∈ S := by
        apply mem_filter.mpr
        refine ⟨mem_Icc.mpr ⟨by unfold i; omega, by unfold i; omega⟩, ?_⟩
        unfold freeVal
        rwa [hi]
      exact mem_union_left _ (mem_image.mpr ⟨i,hi',hi⟩)
    have he : ∃ j : ℕ, a (2*j+1) = v := by
      by_contra he
      exact hk ⟨hp, fun j hj => he ⟨j,hj⟩⟩
    obtain ⟨j,rfl⟩ := he
    exact mem_union_right _ (mem_image.mpr ⟨j,ti j (ho j (hq.trans qle)) hv,rfl⟩)
  have dis : Disjoint (S.image slot) (T.image od) := by
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,hj⟩ := mem_image.mp hv'
    exact (slot_kept i).2 j hj
  have card := congrArg Finset.card cover
  rw [card_union_of_disjoint dis, card_image_of_injOn (show Set.InjOn slot ↑S from
    fun i hi j hj he => slot_inj (hs i hi) (hs j hj) he), card_image_of_injective _ odd_inj,
    Nat.card_Icc] at card
  have cards : S.card + T.card = q := by omega
  have equal : countAt (Icc 1 N) freeVal x + countAt (insert 0 (Icc 1 N)) oddVal x =
      (q:ℚ) := by
    change (S.card:ℚ) + T.card = _
    exact_mod_cast cards
  rw [count_as_sum, count_as_sum, sum_insert (by simp)] at equal
  have first : oddVal 0 = normal 1 := by simp [oddVal,a_one]
  rw [first] at equal
  rw [count_as_sum,count_as_sum]
  change _ = (q:ℚ)
  linarith only [equal]

end
end A372030
