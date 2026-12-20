import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counting occupied intervals and new gaps

A common covering lemma for all bases and a separate count of gaps
between surviving runs. Source problem https://oeis.org/A401617
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace DigitAvoidance
open Finset

/-- Left ends of the noninitial components of a finite set of integers. -/
def gaps (S : Finset ℕ) := (S \ S.image Nat.succ).erase 0

/-- Places where membership changes, excluding multiples of the alignment. -/
def edges (S : Finset ℕ) (h : ℕ) :=
  (gaps S ∪ (S.image Nat.succ \ S)).filter fun y => ¬ h ∣ y

theorem gap_iff {S : Finset ℕ} {y : ℕ} :
    y ∈ gaps S ↔ 0 < y ∧ y ∈ S ∧ y-1 ∉ S := by
  cases y with
  | zero => simp [gaps]
  | succ y => simp [gaps]

theorem edge_iff {S : Finset ℕ} {h y : ℕ} :
    y ∈ edges S h ↔ ¬ h ∣ y ∧ 0 < y ∧
      ((y ∈ S ∧ y-1 ∉ S) ∨ (y ∉ S ∧ y-1 ∈ S)) := by
  cases y with
  | zero => simp [edges]
  | succ y => simp [edges,gap_iff,and_comm]

theorem edge_count (S : Finset ℕ) (h : ℕ) (zero : 0 ∈ S) :
    (edges S h).card ≤ 2*(gaps S).card+1 := by
  have l : 0 ∈ S \ S.image Nat.succ := by simp [zero]
  have t := card_erase_add_one l
  change (gaps S).card + 1 = _ at t
  have a := card_sdiff_add_card_inter S (S.image Nat.succ)
  have b := card_sdiff_add_card_inter (S.image Nat.succ) S
  rw [inter_comm,card_image_of_injective _ Nat.succ_injective] at b
  unfold edges
  refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
  omega

def tiles (S : Finset ℕ) (h : ℕ) := S.image fun x => x/h

private theorem whole {S : Finset ℕ} {h i : ℕ} (hp : 0 < h)
    (e : i ∈ tiles S h \ tiles (edges S h) h) :
    ∀ u < h, u+h*i ∈ S := by
  have ue (u : ℕ) (hu : u < h) : (u+h*i)/h = i := by
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hu,zero_add]
  obtain ⟨a,b⟩ := mem_sdiff.mp e
  obtain ⟨v,hv,rfl⟩ := mem_image.mp a
  have same (u : ℕ) (hu : u < h) : u+h*(v/h) ∈ S ↔ h*(v/h) ∈ S := by
    induction u with
    | zero => simp
    | succ u ih =>
      have y : u+1+h*(v/h) ∉ edges S h := fun hit => b (mem_image.mpr ⟨_,hit,ue _ hu⟩)
      have z : ¬ h ∣ u+1+h*(v/h) := by
        intro hd
        have f := Nat.dvd_sub hd (dvd_mul_right h (v/h))
        rw [Nat.add_sub_cancel] at f
        exact (not_le.mpr hu) (Nat.le_of_dvd (by omega) f)
      have t : ¬ ((u+1+h*(v/h) ∈ S ∧ u+h*(v/h) ∉ S) ∨
          (u+1+h*(v/h) ∉ S ∧ u+h*(v/h) ∈ S)) := by
        intro no
        apply y
        apply edge_iff.mpr
        refine ⟨z,by omega,?_⟩
        rw [show u+1+h*(v/h)-1=u+h*(v/h) by omega]
        exact no
      exact Iff.trans ⟨fun yes => Classical.byContradiction fun no => t (Or.inl ⟨yes,no⟩),
        fun yes => Classical.byContradiction fun no => t (Or.inr ⟨no,yes⟩)⟩ (ih (by omega))
  intro u hu
  apply (same u hu).mpr
  apply (same (v%h) (Nat.mod_lt _ hp)).mp
  rwa [Nat.mod_add_div]

/-- Every tile meeting S is entirely in S or contains an internal edge. -/
theorem tile_count (S : Finset ℕ) (h : ℕ) (hp : 0 < h) :
    h*(tiles S h).card ≤ S.card+h*(edges S h).card := by
  let A := tiles S h \ tiles (edges S h) h
  have n : A.card*h ≤ S.card := by
    rw [←card_range h,←card_product]
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.2+h*z.1)
    · intro z hz
      obtain ⟨t,u⟩ := mem_product.mp hz
      exact whole hp t z.2 (mem_range.mp u)
    · intro z hz w hw eq
      have a := mem_range.mp (mem_product.mp hz).2
      have b := mem_range.mp (mem_product.mp hw).2
      have v := congrArg (· / h) eq
      dsimp only at v eq
      rw [Nat.add_mul_div_left _ _ hp,Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt a,Nat.div_eq_of_lt b,zero_add,zero_add] at v
      rw [v] at eq
      exact Prod.ext v (Nat.add_right_cancel eq)
  have k : (tiles S h).card ≤ A.card+(edges S h).card :=
    card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_left (show (tiles (edges S h) h).card ≤ (edges S h).card from card_image_le) _)
  have t := Nat.mul_le_mul_left h k
  rw [mul_add,mul_comm h A.card] at t
  omega

theorem tile_count_nonzero (S : Finset ℕ) (h : ℕ) (hp : 0 < h) (hz : 0 ∈ S) :
    h*((tiles S h).erase 0).card ≤ S.card+2*h*(gaps S).card := by
  have b : 0 ∈ tiles S h := mem_image.mpr ⟨0,hz,Nat.zero_div h⟩
  have t := tile_count S h hp
  rw [←card_erase_add_one b,mul_add,mul_one] at t
  have w := Nat.mul_le_mul_left h (edge_count S h hz)
  nlinarith only [t,w]

#print axioms tile_count_nonzero

private theorem chargeOld {P S : Finset ℕ} {x : ℕ} (h : S ⊆ P)
    (xs : x ∈ S) (u : ℕ) (ux : u < x) (out : u ∉ P)
    (vacant : ∀ z ∈ S, u < z → x ≤ z) :
    ∃ y ∈ gaps P, y ≤ x ∧ ∀ z ∈ S, y ≤ z → x ≤ z := by
  let T := P.filter (fun a => u < a)
  have ex : T.Nonempty := ⟨x,mem_filter.mpr ⟨h xs,ux⟩⟩
  let y := T.min' ex
  obtain ⟨yp,uy⟩ := mem_filter.mp (show y ∈ T from T.min'_mem ex)
  have m (z : ℕ) (p : z ∈ P) (q : u < z) : y ≤ z := T.min'_le z (mem_filter.mpr ⟨p,q⟩)
  refine ⟨y,gap_iff.mpr ⟨by omega,yp,?_⟩,m x (h xs) ux,?_⟩
  · intro t
    by_cases a : y-1 = u
    · rw [a] at t;exact out t
    · have e := m (y-1) t (by omega)
      omega
  · exact fun z hz yz => vacant _ hz (by omega)

/-- At one stage every new deletion belongs to a whole deleted interval
of length at least t. A surviving integer immediately to the right
of a new gap either inherits an old gap or pays t new deletions. -/
theorem gap_growth (P S : Finset ℕ) (t : ℕ) (sub : S ⊆ P)
    (cut : ∀ x ∈ S, 0 < x → x-1 ∈ P → x-1 ∉ S →
      t ≤ x ∧ ∀ z, x-t ≤ z → z < x → z ∉ S) :
    t*(gaps S).card ≤ t*(gaps P).card+(P \ S).card := by
  classical
  let paid (x : ℕ) := t ≤ x ∧ ∀ z, x-t ≤ z → z < x → z ∈ P \ S
  let A := (gaps S).filter paid
  let B := (gaps S).filter (fun x => ¬paid x)
  have bound : A.card*t ≤ (P \ S).card := by
    rw [←card_range t,←card_product]
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.1-t+z.2)
    · intro z hz
      obtain ⟨za,u⟩ := mem_product.mp hz
      have p := mem_range.mp u
      have q : paid z.1 := (mem_filter.mp za).2
      exact q.2 (z.1-t+z.2) (by omega) (by have h:=q.1;omega)
    · intro x hx y hy e
      obtain ⟨a,b⟩ := mem_product.mp hx
      obtain ⟨c,d⟩ := mem_product.mp hy
      obtain ⟨p,q⟩ := mem_filter.mp a
      obtain ⟨f,g⟩ := mem_filter.mp c
      have l := (gap_iff.mp p).2.1
      have m := (gap_iff.mp f).2.1
      have i := mem_range.mp b
      have j := mem_range.mp d
      have ti := q.1
      have tj := g.1
      dsimp only at e
      rcases lt_trichotomy x.1 y.1 with u|u|u
      · exact ((mem_sdiff.mp (g.2 _ (by omega) u)).2 l).elim
      · exact Prod.ext u (by omega)
      · exact ((mem_sdiff.mp (q.2 _ (by omega) u)).2 m).elim
  have original (x : ℕ) (xB : x ∈ B) :
      ∃ y ∈ gaps P, y ≤ x ∧ ∀ z ∈ S, y ≤ z → x ≤ z := by
    obtain ⟨xg,h⟩ := mem_filter.mp xB
    obtain ⟨l,xs,z⟩ := gap_iff.mp xg
    by_cases e : x-1 ∈ P
    · obtain ⟨tx,vac⟩ := cut x xs l e z
      have missing : ∃ u, x-t ≤ u ∧ u < x ∧ u ∉ P := by
        by_contra! a
        exact h ⟨tx,fun z lo hi => mem_sdiff.mpr ⟨a z lo hi,vac z lo hi⟩⟩
      obtain ⟨u,lo,hi,out⟩ := missing
      exact chargeOld sub xs u hi out (by
        intro z hz lz
        by_contra! zz
        exact vac z (by omega) zz hz)
    · exact ⟨x,gap_iff.mpr ⟨l,sub xs,e⟩,le_rfl,fun _ _ u => u⟩
  have ob : B.card ≤ (gaps P).card := by
    let F : ℕ → ℕ := fun x => if e : x ∈ B then Classical.choose (original x e) else 0
    have hit (x : ℕ) (h : x ∈ B) :
        F x ∈ gaps P ∧ F x ≤ x ∧ ∀ z ∈ S, F x ≤ z → x ≤ z := by
      unfold F;rw [dif_pos h];exact Classical.choose_spec (original x h)
    refine card_le_card_of_injOn F (fun x hx => (hit x hx).1) ?_
    intro x hx y hy he
    have a := hit x hx
    have b := hit y hy
    have p := (gap_iff.mp (mem_filter.mp (show x ∈ B from hx)).1).2.1
    have q := (gap_iff.mp (mem_filter.mp (show y ∈ B from hy)).1).2.1
    rw [he] at a
    exact le_antisymm (a.2.2 y q b.2.1) (b.2.2 x p a.2.1)
  have total : A.card + B.card = (gaps S).card := card_filter_add_card_filter_not paid
  rw [←total,mul_add,mul_comm t A.card]
  have bo := Nat.mul_le_mul_left t ob
  omega

#print axioms gap_growth

end DigitAvoidance
