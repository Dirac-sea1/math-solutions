import RankLayers

/-! # A372030. Finite rank crossing arguments without assuming surjectivity. -/

namespace A372030
open Finset OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2
noncomputable section
open scoped Classical

def line (i : ℕ) : ℚ := i
def freeVal (i : ℕ) := normal (slot i)
def evenVal (i : ℕ) := normal (a (2*i))
def oddVal (i : ℕ) := normal (a (2*i+1))
def oddReference (i : ℕ) := ideal (2*i+1)
def rankVal (i : ℕ) : ℚ := position i

def LevelControl (t N : ℕ) : Prop :=
  ∀ x : ℚ, 0 ≤ x → x < t →
   |(countAt (Icc 1 N) line x + countAt (Icc 1 N) oddReference x) -
     (countAt (Icc 1 N) freeVal x + countAt (Icc 1 N) oddVal x)| ≤ levelError x

lemma normal_mono {i j : ℕ} (h : i ≤ j) : normal i ≤ normal j := by
  unfold normal
  gcongr

lemma free_mono {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : freeVal i ≤ freeVal j := by
  have ht := slot_spacing hi (j-i)
  rw [show i+(j-i)=j by omega] at ht
  exact normal_mono (by omega : slot i ≤ slot j)

lemma no_opposite {N : ℕ} (x : ℚ) :
    crossings (Icc 1 N) line freeVal x = 0 ∨ crossings (Icc 1 N) freeVal line x = 0 := by
  by_contra! h
  have hp (a b : ℕ → ℚ) (h : crossings (Icc 1 N) a b x ≠ 0) :
      ∃ i : ℕ, 1 ≤ i ∧ a i ≤ x ∧ x < b i := by
    have hn : ((Icc 1 N).filter fun i => a i ≤ x ∧ x < b i).Nonempty := by
      apply card_pos.mp
      by_contra! hv
      have hz := Nat.eq_zero_of_le_zero hv
      exact h (by unfold crossings; rw [hz]; norm_num)
    obtain ⟨i, hi⟩ := hn
    exact ⟨i,(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  obtain ⟨i,hi,hl,hf⟩ := hp _ _ h.1
  obtain ⟨j,_,hf',hl'⟩ := hp _ _ h.2
  have ij : i < j := by
    unfold line at hl hl'
    exact_mod_cast (lt_of_le_of_lt hl hl')
  exact (not_le.mpr hf) ((free_mono hi ij.le).trans hf')

lemma hits_estimates {t N : ℕ} (h : LevelControl t N) {x : ℚ} (hx : 0 ≤ x) (hxt : x < t) :
    crossings (Icc 1 N) line freeVal x ≤ crossings (Icc 1 N) oddVal oddReference x + levelError x ∧
    crossings (Icc 1 N) freeVal line x ≤ crossings (Icc 1 N) oddReference oddVal x + levelError x := by
  obtain ⟨lo,hi⟩ := abs_le.mp (h x hx hxt)
  have he : 0 ≤ levelError x := by unfold levelError; positivity
  have hm := count_difference (Icc 1 N) line freeVal x
  have ho := count_difference (Icc 1 N) oddReference oddVal x
  have h1 := crossings_nonneg (Icc 1 N) oddVal oddReference x
  have h2 := crossings_nonneg (Icc 1 N) oddReference oddVal x
  rcases no_opposite (N:=N) x with hp|hp <;> constructor <;>
    linarith only [lo,hi,he,hm,ho,h1,h2,hp]

lemma position_size (i : ℕ) : position i ≤ a (2*i)+1 := by
  unfold position
  exact Nat.add_le_add_right (Nat.count_le _) _

lemma rank_crossings {x : ℚ} {N : ℕ} (hx : x ≤ N) :
    crossings (Icc 1 N) rankVal line x ≤ crossings (Icc 1 N) line rankVal x := by
  let A := (Icc 1 N).filter fun i => rankVal i ≤ x
  let B := (Icc 1 N).filter fun i => line i ≤ x
  have sub : A.image position ⊆ B := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have h : (position i:ℚ) ≤ x := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨position_pos _, by exact_mod_cast h.trans hx⟩, h⟩
  have inj : Set.InjOn position ↑A := by
    intro i hi j hj he
    exact position_inj (mem_Icc.mp (mem_filter.mp hi).1).1 (mem_Icc.mp (mem_filter.mp hj).1).1 he
  have he := card_le_card sub
  rw [card_image_of_injOn inj] at he
  have hc : countAt (Icc 1 N) rankVal x ≤ countAt (Icc 1 N) line x := by
    change (A.card:ℚ) ≤ B.card
    exact_mod_cast he
  linarith only [hc,count_difference (Icc 1 N) rankVal line x]

lemma even_crossings {t N : ℕ} (hn : 2*t+2 ≤ N) {x : ℚ} (hxt : x < t) :
    crossings (Icc 1 N) evenVal line x ≤
      crossings (Icc 1 N) line rankVal x + crossings (Icc 1 N) freeVal line x := by
  let A := (Icc 1 N).filter fun i => evenVal i ≤ x ∧ x < line i
  let B := A.filter fun i => x < rankVal i
  let C := (Icc 1 N).filter fun i => rankVal i ≤ x ∧ x < line i
  let F := (Icc 1 N).filter fun i => freeVal i ≤ x ∧ x < line i
  have sub : A ⊆ C ∪ B := by
    intro i hi
    obtain ⟨hs,_,hi'⟩ := mem_filter.mp hi
    rcases le_or_gt (rankVal i) x with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,h,hi'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have hb (i : ℕ) (hi : i ∈ B) : 1 ≤ i :=
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
  have im : B.image position ⊆ F := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have hi1 := hb i hi
    obtain ⟨ha,hx⟩ := mem_filter.mp hi
    have he := (mem_filter.mp ha).2.1
    have ht : (a (2*i):ℚ) < 2*t := by
      unfold evenVal normal at he
      linarith [Nat.cast_nonneg (α:=ℚ) t]
    have he2 : a (2*i) < 2*t := by exact_mod_cast ht
    have hp := position_size i
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨position_pos _,by omega⟩,?_,hx⟩
    unfold freeVal
    rw [slot_position hi1]
    exact he
  have inj : Set.InjOn position ↑B :=
    fun i hi j hj he => position_inj (hb i hi) (hb j hj) he
  have hs := card_le_card im
  rw [card_image_of_injOn inj] at hs
  have ht := (card_le_card sub).trans (card_union_le _ _)
  have hfin : A.card ≤ C.card+F.card := by omega
  have hq : (A.card:ℚ) ≤ (C.card:ℚ)+F.card := by exact_mod_cast hfin
  have hn' : (t:ℚ) ≤ N := by exact_mod_cast (by omega : t ≤ N)
  exact hq.trans (add_le_add (rank_crossings (hxt.le.trans hn')) le_rfl)

lemma odd_positive {i : ℕ} (hi : 1 ≤ i) : 0 < oddReference i := by
  unfold oddReference
  have h := ideal_lower (by omega : 1 ≤ 2*i+1)
  push_cast at h
  linarith [Nat.cast_nonneg (α:=ℚ) i]

lemma down_cost (X u v : ℚ) (hu : 0 < u) :
    cost false X 0 u v = max 0 (min X u - v) := by
  simp only [cost, Bool.false_eq_true, if_false, add_zero, mul_div_cancel_right₀ _ hu.ne']
  rw [min_comm]

lemma odd_area_down (N : ℕ) (X : ℚ) :
    area (Icc 1 N) oddVal oddReference X = oddTotal false N X := by
  apply sum_congr rfl
  intro i hi
  exact (down_cost X _ _ (odd_positive (mem_Icc.mp hi).1)).symm

lemma even_area_down (N : ℕ) (X : ℚ) :
    area (Icc 1 N) evenVal line X = evenTotal false N X := by
  apply sum_congr rfl
  intro i hi
  have h : (0:ℚ) < i := by exact_mod_cast (show 0 < i from (mem_Icc.mp hi).1)
  exact (down_cost X _ _ h).symm

lemma odd_area_up (N : ℕ) (X : ℚ) :
    area (Icc 1 N) oddReference oddVal X ≤ oddTotal true N X := by
  apply sum_le_sum
  intro i _
  unfold oddLoss cost oddReference oddVal
  simp only [if_true,add_zero]
  split
  · exact max_le_max le_rfl (sub_le_sub (min_le_right ..) le_rfl)
  · rename_i h
    exact max_le le_rfl (sub_nonpos.mpr ((min_le_left ..).trans (le_of_not_gt h)))

lemma rank_area (N : ℕ) (X : ℚ) :
    area (Icc 1 N) line rankVal X ≤ rankSum ⌊X⌋₊ := by
  let T := (Icc 1 N).filter fun i : ℕ => (i:ℚ) ≤ X
  have sub : T ⊆ Icc 1 ⌊X⌋₊ := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1, Nat.le_floor hb⟩
  have hm : (∑ i ∈ T, rankCost i) ≤ rankSum ⌊X⌋₊ :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => rankCost_nonneg _)
  unfold T at hm
  rw [sum_filter] at hm
  apply le_trans _ hm
  apply sum_le_sum
  intro i _
  unfold line rankVal rankCost
  split
  · exact max_le_max le_rfl (sub_le_sub (min_le_right ..) le_rfl)
  · rename_i h
    exact max_le le_rfl (sub_nonpos.mpr ((min_le_left ..).trans (lt_of_not_ge h).le))

lemma clip_area {t N : ℕ} (h : t ≤ N) :
    clippedSum t ≤ area (Icc 1 N) line freeVal t :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun _ _ _ => clip_nonneg ..)

theorem comparisons_of_levels {t N : ℕ} (hn : 2*t+2 ≤ N) (h : LevelControl t N) :
    ComparisonsAt t N := by
  constructor
  · let S : Finset ℕ := ∅
    have hs (x : ℚ) : crossings S line line x = 0 := by simp [S,crossings]
    have hu : area S line line t = 0 := by simp [S,area]
    have hbound := integrate_levels (S:=Icc 1 N) (T:=Icc 1 N) (U:=S)
      (a:=line) (b:=freeVal) (c:=oddVal) (d:=oddReference) (e:=line) (f:=line)
      (Nat.cast_nonneg (α:=ℚ) t)
      (fun i _ => Nat.cast_nonneg i)
      (fun i _ => by unfold oddVal normal; positivity) (fun i _ => Nat.cast_nonneg i)
      (fun x hx hxt => by rw [hs,add_zero]; exact (hits_estimates h hx hxt).1)
    rw [hu,add_zero,odd_area_down,add_comm] at hbound
    exact (clip_area (by omega : t ≤ N)).trans hbound
  intro X hX hXt
  have hbound := integrate_levels (S:=Icc 1 N) (T:=Icc 1 N) (U:=Icc 1 N)
    (a:=evenVal) (b:=line) (c:=line) (d:=rankVal) (e:=oddReference) (f:=oddVal)
    hX (fun _ _ => by unfold evenVal normal; positivity) (fun i _ => Nat.cast_nonneg i)
    (fun _ hi => (odd_positive (mem_Icc.mp hi).1).le)
    (fun x hx hx' => by
      have hxt := hx'.trans_le hXt
      have left := even_crossings hn hxt
      have right := (hits_estimates h hx hxt).2
      linarith only [left,right])
  rw [even_area_down] at hbound
  linarith only [hbound,rank_area N X,odd_area_up N X]

end
end A372030
