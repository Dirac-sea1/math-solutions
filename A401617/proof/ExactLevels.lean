import FiveFree
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Exact maximum run lengths in all bases, from four onwards

An interval of 2^(k+1) integers aligned at a multiple of its length
has a point of maximum run k whenever it has a five-run-free integer.
We obtain quantitative estimates at the same cutoff 16^r.

The carry principle comes from the established R1.H2 proof.
Original problem by Charles L. Hohn, https://oeis.org/A401617
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace DigitAvoidance
open Finset OMA.S_oeis_a401617

noncomputable def exactBelow (k X : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter (fun n => HasRun n k ∧ ¬ HasRun n (k+1))

theorem no_longer {n k : ℕ} (hk : 4 ≤ k) (no : ¬ HasRun n 5) : ¬ HasRun n (k+1) := by
  rintro ⟨b,d,h,hit⟩
  apply no
  refine ⟨b,d,h,?_⟩
  rw [show k+1=5+(k-4) by omega,List.replicate_add] at hit
  exact List.infix_append_left.trans hit

private theorem multiple_hit (k j : ℕ) :
    HasRun ((j+1)*2^(k+1)) (k+1) := by
  refine ⟨2,0,le_rfl,?_⟩
  rw [mul_comm,Nat.digits_base_pow_mul (by decide : 1 < 2) (by omega : 0 < j+1)]
  exact ⟨[],_,rfl⟩

/-- A first upward crossing occurs within the same aligned interval. -/
theorem exact_in_tile {n k : ℕ} (hk : 4 ≤ k) (no : ¬ HasRun n 5) :
    ∃ y, n ≤ y ∧ y/2^(k+1)=n/2^(k+1) ∧ HasRun y k ∧ ¬ HasRun y (k+1) := by
  let W := 2^(k+1)
  let right := (n/W+1)*W
  have pos : 0 < W := by unfold W;positivity
  have gt : n < right := by unfold right;rw [mul_comm];exact Nat.lt_mul_div_succ _ pos
  by_contra h
  have none (j : ℕ) (l : n+j ≤ right) : ¬ HasRun (n+j) (k+1) := by
    induction j with
    | zero => exact no_longer hk no
    | succ j ih =>
      intro hr
      have low := carry (n+j) k (by omega) hr
      have same : (n+j)/W=n/W := Nat.div_eq_of_lt_le
        ((Nat.div_mul_le_self _ _).trans (by omega)) (by unfold right at l;omega)
      exact h ⟨n+j,by omega,same,low,ih (by omega)⟩
  have f := none (right-n) (by omega)
  rw [Nat.add_sub_of_le gt.le] at f
  exact f (multiple_hit k (n/W))

private theorem count_tiles (S : Finset ℕ) (w : ℕ) (hw : 0 < w) :
    S.card ≤ (tiles S w).card*w := by
  suffices h : S.card ≤ ((tiles S w) ×ˢ (range w)).card by
    simpa only [card_product,card_range] using h
  apply card_le_card_of_injOn (fun x => (x/w,x%w))
  · intro x hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,mem_range.mpr (Nat.mod_lt _ hw)⟩
  · intro x _ y _ he
    obtain ⟨a,b⟩ := Prod.mk.inj he
    exact calc
      x = x%w+w*(x/w) := (Nat.mod_add_div _ _).symm
      _ = y := by rw [a,b,Nat.mod_add_div]

theorem exact_count (k r : ℕ) (hk : 4 ≤ k) (size : k+1 ≤ 4*r) :
    (32/3:ℚ)^r ≤ 2^(k+1) * ((exactBelow k (16^r)).card : ℚ) := by
  classical
  let W := 2^(k+1)
  have p : 0 < W := by unfold W;positivity
  have tr : W ∣ 16^r := by
    have h : W ∣ 2^(4*r) := pow_dvd_pow 2 size
    rwa [pow_mul] at h
  have sub : tiles (goodBelow (16^r)) W ⊆ tiles (exactBelow k (16^r)) W := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    obtain ⟨l,no⟩ := mem_filter.mp hn
    obtain ⟨y,_,eq,u,v⟩ := exact_in_tile hk no
    change y/W = n/W at eq
    have small : y < 16^r := by
      obtain ⟨m,hm⟩ := tr
      rw [hm,mul_comm]
      rw [mem_range,hm,mul_comm] at l
      exact (Nat.div_lt_iff_lt_mul p).mp (eq.trans_lt ((Nat.div_lt_iff_lt_mul p).mpr l))
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr small,u,v⟩,eq⟩
  have b : (goodBelow (16^r)).card ≤ W*(exactBelow k (16^r)).card := by
    rw [mul_comm]
    exact (count_tiles _ W p).trans (Nat.mul_le_mul_right _
      ((card_le_card sub).trans (show (tiles _ _).card ≤ _ from card_image_le)))
  exact (avoid_five r).trans (by unfold W at b;exact_mod_cast b)

private theorem grows (t : ℕ) : (t:ℚ)+1 ≤ (32/3:ℚ)^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,Nat.cast_nonneg (α:=ℚ) t]

theorem unbounded_five_free (N : ℕ) : ∃ n > N, ¬ HasRun n 5 := by
  classical
  let t := N+1
  by_contra no
  have sub : goodBelow (16^t) ⊆ range t := by
    intro n hn
    have h := (mem_filter.mp hn).2
    exact mem_range.mpr (by unfold t;by_contra! l;exact no ⟨n,by omega,h⟩)
  have h := card_le_card sub
  rw [card_range] at h
  have m : (t:ℚ)+1 ≤ t := (grows t).trans ((avoid_five t).trans (by exact_mod_cast h))
  linarith

/-- Partial solution of OEIS A401617. Only k=2 and k=3 remain here. -/
theorem from_four (k : ℕ) (hk : 4 ≤ k) :
    {n : ℕ | HasRun n k ∧ ¬ HasRun n (k+1)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨x,lt,no⟩ := unbounded_five_free N
  obtain ⟨y,h,_,u,v⟩ := exact_in_tile hk no
  exact ⟨y,⟨u,v⟩,lt.trans_le h⟩

#print axioms exact_count
#print axioms unbounded_five_free
#print axioms from_four

end DigitAvoidance
