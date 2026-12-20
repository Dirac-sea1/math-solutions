import RunLayers
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Discrete loss and boundary estimates in the digit sieve

The binary intervals reverse their orientation on alternating tiles.
Switches inside those tiles can come only from larger nonbinary cuts.

Source problem https://oeis.org/A401617
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace DigitAvoidance
open Finset

def bases (M : ℕ) := Ico 3 (2^M+4)

noncomputable def binaryHits (M d : ℕ) : Finset ℕ := by
  classical
  exact (survivors M (d+1)).filter (Binary d)

noncomputable def covered (M b d : ℕ) :=
  (active M b d).biUnion (fun i => Ico (startAt b d i) (startAt b d i+size b d))

noncomputable def ends (M b d : ℕ) :=
  (active M b d).image (startAt b d) ∪
    (active M b d).image (fun i => startAt b d i+size b d)

theorem in_bases {M d b x : ℕ} (hb : 3 ≤ b) (o : Other b d x)
    (m : x ∈ survivors M (d+1)) : b ∈ bases M := by
  have e := (other_base hb o).1
  have f := (lives.mp m).1
  exact mem_Ico.mpr ⟨hb,by omega⟩

theorem loss_count (M d : ℕ) :
    (survivors M (d+1) \ survivors M d).card ≤ (binaryHits M d).card +
      ∑ b ∈ bases M, (active M b d).card*size b d := by
  classical
  have sub : survivors M (d+1) \ survivors M d ⊆
      binaryHits M d ∪ (bases M).biUnion (fun b => covered M b d) := by
    intro x hx
    obtain ⟨l,u⟩ := mem_sdiff.mp hx
    rcases killed l u with a | ⟨b,hb,o⟩
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨l,a⟩))
    · obtain ⟨i,a,q,g⟩ := active_cover hb l o
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨b,in_bases hb o l,mem_biUnion.mpr ⟨i,a,mem_Ico.mpr ⟨q,g⟩⟩⟩))
  have bound (b : ℕ) : (covered M b d).card ≤ (active M b d).card*size b d := by
    unfold covered
    refine card_biUnion_le.trans ?_
    simp [Nat.card_Ico]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum (fun b _ => bound b))) _))

private theorem b_equiv (s x : ℕ) : Binary (s+1) x ↔
    ∃ m, x/2^s = 64*m+31 ∨ x/2^s = 64*m+32 := by
  have p : 0 < (2:ℕ)^s := by positivity
  constructor
  · rintro ⟨r,m,j,l,u⟩
    obtain rfl := Nat.succ.inj j
    rw [←Nat.le_div_iff_mul_le p] at l
    rw [←Nat.div_lt_iff_lt_mul p] at u
    exact ⟨m,by omega⟩
  · rintro ⟨m,g⟩
    exact ⟨s,m,rfl,(Nat.le_div_iff_mul_le p).mp (by omega),(Nat.div_lt_iff_lt_mul p).mp (by omega)⟩

private theorem b_same (d y : ℕ) (pos : 0 < y) (f : ¬ 2^(d-1) ∣ y) :
    Binary d y ↔ Binary d (y-1) := by
  cases d with
  | zero => simp at f
  | succ s =>
    change ¬ 2^s ∣ y at f
    rw [b_equiv,b_equiv]
    have e : y/2^s = (y-1)/2^s := by
      have a := Nat.succ_div (a:=y-1) (b:=2^s)
      rw [Nat.sub_add_cancel pos,if_neg f,add_zero] at a
      exact a
    rw [e]

private theorem cover_edge {M d y : ℕ} (hy : y ∈ edges (survivors M d) (2^(d-1))) :
    y ∈ edges (survivors M (d+1)) (2^d) ∪ (bases M).biUnion (fun b => ends M b d) := by
  obtain ⟨f,p,q⟩ := edge_iff.mp hy
  have g : ¬ 2^d ∣ y := fun h => f (dvd_trans (pow_dvd_pow 2 (Nat.sub_le d 1)) h)
  have sub := survival_mono M (Nat.le_succ d)
  have same := b_same d y p f
  apply mem_union.mpr
  rcases q with ⟨live,dead⟩ | ⟨dead,live⟩
  · by_cases r : y-1 ∈ survivors M (d+1)
    · right
      rcases killed r dead with z | ⟨b,hb,o⟩
      · exact (eliminated (Or.inl (same.mpr z)) M live).elim
      obtain ⟨i,a,l,u⟩ := active_cover hb r o
      have yy : y=startAt b d i + size b d := by
        by_contra h
        exact other_interval hb a (by omega) (by omega) live
      exact mem_biUnion.mpr ⟨b,in_bases hb o r,mem_union.mpr
        (Or.inr (mem_image.mpr ⟨i,a,yy.symm⟩))⟩
    · exact Or.inl (edge_iff.mpr ⟨g,p,Or.inl ⟨sub live,r⟩⟩)
  · by_cases r : y ∈ survivors M (d+1)
    · right
      rcases killed r dead with z | ⟨b,hb,o⟩
      · exact (eliminated (Or.inl (same.mp z)) M live).elim
      obtain ⟨i,a,l,u⟩ := active_cover hb r o
      have yy : y=startAt b d i := by
        by_contra h
        exact other_interval hb a (by omega) (by omega) live
      exact mem_biUnion.mpr ⟨b,in_bases hb o r,mem_union.mpr
        (Or.inl (mem_image.mpr ⟨i,a,yy.symm⟩))⟩
    · exact Or.inl (edge_iff.mpr ⟨g,p,Or.inr ⟨r,sub live⟩⟩)

theorem edges_step (M d : ℕ) :
    (edges (survivors M d) (2^(d-1))).card ≤
      (edges (survivors M (d+1)) (2^d)).card + 2*∑ b ∈ bases M, (active M b d).card := by
  have a (b : ℕ) : (ends M b d).card ≤ 2*(active M b d).card := by
    unfold ends
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  rw [Finset.mul_sum]
  have sub : edges (survivors M d) (2^(d-1)) ⊆
      edges (survivors M (d+1)) (2^d) ∪ (bases M).biUnion (fun b => ends M b d) :=
    fun _ hy => cover_edge hy
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum (fun b _ => a b))) _))

#print axioms loss_count
#print axioms edges_step

private theorem b_inj {s x y : ℕ} (a : Binary (s+1) x) (b : Binary (s+1) y)
    (tile : x/2^(s+1+4)=y/2^(s+1+4)) (tail : x%2^s=y%2^s) : x=y := by
  have p : x/2^s=y/2^s := by
    obtain ⟨m,g⟩ := (b_equiv _ _).mp a
    obtain ⟨n,h⟩ := (b_equiv _ _).mp b
    rw [show s+1+4=s+5 by omega,pow_add,← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul] at tile
    change x/2^s/32 = y/2^s/32 at tile
    omega
  exact calc
    x = x%2^s+2^s*(x/2^s) := (Nat.mod_add_div _ _).symm
    _ = y := by rw [p,tail,Nat.mod_add_div]

theorem binary_empty {M d : ℕ} (hi : M < d+4) : binaryHits M d=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨h,a⟩ := mem_filter.mp hx
  obtain ⟨s,m,rfl,l,_⟩ := a
  have small := (lives.mp h).1.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : M ≤ s+4))
  rw [pow_add,mul_comm] at small
  have bound := Nat.mul_le_mul_right (2^s) (by omega : (2:ℕ)^4 ≤ 64*m+31)
  omega

/-- Every aligned tile of width 16·2^d contains at most 2^(d-1)
points of the binary sieve. -/
theorem binary_bound (M d : ℕ) :
    32*(binaryHits M d).card ≤ (survivors M (d+5)).card+
      2^(d+4)*(edges (survivors M (d+5)) (2^(d+4))).card := by
  classical
  cases d with
  | zero =>
    have z : binaryHits M 0=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,s,_,h,_⟩ := mem_filter.mp hx
      omega
    rw [z,card_empty,mul_zero]
    omega
  | succ s =>
    let A := survivors M (s+1+5)
    let q := 2^(s+1+4)
    have count : (binaryHits M (s+1)).card ≤ (tiles A q).card*2^s := by
      rw [←card_range (2^s),←card_product]
      apply card_le_card_of_injOn (fun x : ℕ => (x/q,x%2^s))
      · intro x hx
        have u : x ∈ A := survival_mono M (by omega : s+1+1 ≤ s+1+5) (mem_filter.mp hx).1
        exact mem_product.mpr ⟨mem_image.mpr ⟨x,u,rfl⟩,mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
      · intro x hx y hy eq
        have a := (mem_filter.mp (show x ∈ binaryHits M (s+1) from hx)).2
        have b := (mem_filter.mp (show y ∈ binaryHits M (s+1) from hy)).2
        exact b_inj a b (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    have p : q = 32*2^s := by unfold q;ring
    have t := tile_count A q (by unfold q;positivity)
    change 32*(binaryHits M (s+1)).card ≤ A.card+q*(edges A q).card
    refine le_trans ?_ t
    nth_rw 1 [p]
    nlinarith only [count]

#print axioms binary_bound

end DigitAvoidance
