import IntervalCount
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order

/-!
# An interval sieve for runs of five identical digits in every base

Bad base-b windows with b ≥ 3 have exactly one interval per tile of
width b^4 times the suffix scale, except for the initial tile.
Binary runs are paired at one higher scale and have aligned endpoints.

Source problem https://oeis.org/A401617
See also the different six-run argument in Left to Solve note 2422682.
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace DigitAvoidance
open Finset

/-- Scale t is a power of the base in a half-open dyadic layer. -/
def AtScale (b d t : ℕ) : Prop :=
  (∃ s : ℕ, t=b^s) ∧ 2^d ≤ t ∧ t < 2^(d+1)

def Present (b d : ℕ) : Prop := ∃ t, AtScale b d t

noncomputable def size (b d : ℕ) : ℕ := by
  classical
  exact if e : Present b d then Classical.choose e else 0

theorem size_spec {b d : ℕ} (e : Present b d) : AtScale b d (size b d) := by
  unfold size
  rw [dif_pos e]
  exact Classical.choose_spec e

theorem only_scale {b d t u : ℕ} (hb : 2 ≤ b) (e : AtScale b d t)
    (f : AtScale b d u) : t=u := by
  obtain ⟨⟨s,rfl⟩,h1,h2⟩ := e
  obtain ⟨⟨r,rfl⟩,h3,h4⟩ := f
  have p : 0 < b := by omega
  rw [pow_succ] at h2 h4
  rcases lt_trichotomy s r with a|a|a
  · have t := Nat.pow_le_pow_right p a
    rw [pow_succ] at t
    nlinarith only [t,h1,h4,Nat.mul_le_mul_left (b^s) hb]
  · rw [a]
  · have t := Nat.pow_le_pow_right p a
    rw [pow_succ] at t
    nlinarith only [t,h2,h3,Nat.mul_le_mul_left (b^r) hb]

theorem size_eq {b d t : ℕ} (hb : 2 ≤ b) (ht : AtScale b d t) : size b d=t :=
  only_scale hb (size_spec ⟨t,ht⟩) ht

theorem size_pos {b d : ℕ} (e : Present b d) : 0 < size b d :=
  lt_of_lt_of_le (by positivity) (size_spec e).2.1

def offset (b i : ℕ) := b^4*i + i%b*(1+b+b^2+b^3)

theorem offset_bounds (b i : ℕ) (hb : 3 ≤ b) :
    b^4*i ≤ offset b i ∧ offset b i+1 ≤ b^4*(i+1) := by
  have e : i%b+1 ≤ b := Nat.mod_lt _ (by omega)
  have g := Nat.mul_le_mul_right (1+b+b^2+b^3) e
  unfold offset
  exact ⟨Nat.le_add_right _ _,by nlinarith only [g]⟩

def Other (b d x : ℕ) : Prop :=
  ∃ i, 0 < i ∧ size b d*offset b i ≤ x ∧ x < size b d*(offset b i+1)

def Binary (d x : ℕ) : Prop :=
  ∃ s m : ℕ, d=s+1 ∧ (64*m+31)*2^s ≤ x ∧ x < (64*m+33)*2^s

def Bad (d x : ℕ) : Prop := Binary d x ∨ ∃ b, 3 ≤ b ∧ Other b d x

noncomputable def survivors (M d : ℕ) : Finset ℕ := by
  classical
  exact (range (2^M)).filter (fun x => ∀ j, d ≤ j → ¬ Bad j x)

theorem lives {M d x : ℕ} :
    x ∈ survivors M d ↔ x < 2^M ∧ ∀ j, d ≤ j → ¬ Bad j x := by
  classical
  simp only [survivors,mem_filter,mem_range]

theorem other_present {b d x : ℕ} (e : Other b d x) : Present b d := by
  obtain ⟨i,_,_,r⟩ := e
  by_contra h
  unfold size at r
  rw [dif_neg h,zero_mul] at r
  omega

theorem other_base {b d x : ℕ} (hb : 3 ≤ b) (e : Other b d x) :
    b ≤ x ∧ 2^d ≤ x := by
  have h := (size_spec (other_present e)).2.1
  have a : 0 < size b d := size_pos (other_present e)
  obtain ⟨i,hi,l,_⟩ := e
  have r : b ≤ offset b i := calc
    b ≤ b^4 := Nat.le_self_pow (by decide) _
    _ ≤ b^4*i := Nat.le_mul_of_pos_right _ hi
    _ ≤ offset b i := (offset_bounds _ _ hb).1
  have u := Nat.le_mul_of_pos_left (offset b i) a
  have v := Nat.le_mul_of_pos_right (size b d) (show 0 < offset b i by omega)
  omega

theorem bad_large {d x : ℕ} (e : Bad d x) : 2^d ≤ x := by
  rcases e with ⟨s,m,rfl,u,_⟩|⟨b,h,o⟩
  · rw [pow_succ']
    exact (Nat.mul_le_mul_right _ (show 2 ≤ 64*m+31 by omega)).trans u
  · exact (other_base h o).2

theorem zero_survives (M d : ℕ) : 0 ∈ survivors M d := by
  exact lives.mpr ⟨by positivity,fun j _ h =>
    (not_le_of_gt (show 0 < 2^j by positivity)) (bad_large h)⟩

theorem survival_end (M d : ℕ) (l : M ≤ d) : survivors M d = range (2^M) := by
  ext x
  rw [lives,mem_range]
  exact ⟨And.left,fun h => ⟨h,fun j hj bad =>
    (not_le_of_gt h) ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (l.trans hj)).trans
      (bad_large bad))⟩⟩

theorem survival_mono (M : ℕ) {d f : ℕ} (l : d ≤ f) : survivors M d ⊆ survivors M f := by
  intro x hx
  obtain ⟨z,g⟩ := lives.mp hx
  exact lives.mpr ⟨z,fun j hj => g j (l.trans hj)⟩

theorem killed {M d x : ℕ} (h : x ∈ survivors M (d+1))
    (e : x ∉ survivors M d) : Bad d x := by
  obtain ⟨xx,g⟩ := lives.mp h
  by_contra b
  apply e
  refine lives.mpr ⟨xx,fun j hj => ?_⟩
  rcases Nat.eq_or_lt_of_le hj with rfl|l
  · exact b
  · exact g j l

theorem eliminated {d x : ℕ} (bad : Bad d x) (M : ℕ) : x ∉ survivors M d :=
  fun h => (lives.mp h).2 d le_rfl bad

private theorem cut_one {M d x : ℕ} (hx : x ∈ survivors M d)
    (pos : 0 < x) (a : x-1 ∈ survivors M (d+1))
    (b : x-1 ∉ survivors M d) :
    2^d ≤ x ∧ ∀ z, x-2^d ≤ z → z < x → z ∉ survivors M d := by
  rcases killed a b with ⟨s,m,rfl,u,v⟩ | ⟨k,h,e⟩
  · have top : (64*m+33)*2^s ≤ x := by
      by_contra! h
      exact eliminated (Or.inl ⟨s,m,rfl,by omega,h⟩) M hx
    have c : (64*m+33)*2^s=(64*m+31)*2^s+2^(s+1) := by ring
    refine ⟨by omega,fun z l f => eliminated (d:=s+1)
      (Or.inl ⟨s,m,rfl,by omega,by omega⟩) M⟩
  · have lt := (size_spec (other_present e)).2.1
    obtain ⟨i,r,u,v⟩ := e
    have top : size k d*(offset k i+1) ≤ x := by
      by_contra! small
      exact eliminated (Or.inr ⟨k,h,i,r,by omega,small⟩) M hx
    rw [mul_add,mul_one] at v top
    refine ⟨by omega,fun z l f => eliminated (d:=d)
      (Or.inr ⟨k,h,i,r,by omega,by rw [mul_add,mul_one];omega⟩) M⟩

theorem gaps_step (M d : ℕ) :
    2^d*(gaps (survivors M d)).card ≤ 2^d*(gaps (survivors M (d+1))).card+
      (survivors M (d+1) \ survivors M d).card :=
  gap_growth _ _ _ (survival_mono M (Nat.le_succ d)) fun _ => cut_one

noncomputable def tileWidth (b d : ℕ) := b^4 * size b d
noncomputable def startAt (b d i : ℕ) := size b d * offset b i

/-- Only tiles already intersecting the surviving set need to be counted. -/
noncomputable def active (M b d : ℕ) : Finset ℕ :=
  if size b d = 0 then ∅ else
    (tiles (survivors M (d+1)) (tileWidth b d)).erase 0

theorem active_zero (M : ℕ) {b d : ℕ} (no : ¬ Present b d) :
    active M b d=∅ := by
  unfold active size
  rw [dif_neg no,if_pos rfl]

theorem active_cover {M b d x : ℕ} (hb : 3 ≤ b)
    (x0 : x ∈ survivors M (d+1)) (e : Other b d x) :
    ∃ i ∈ active M b d, startAt b d i ≤ x ∧ x < startAt b d i + size b d := by
  have pos := size_pos (other_present e)
  obtain ⟨i,l,u,v⟩ := e
  obtain ⟨o,p⟩ := offset_bounds b i hb
  have q : x/tileWidth b d = i := by
    apply Nat.div_eq_of_lt_le
    · unfold tileWidth
      rw [show i*(b^4*size b d)=size b d*(b^4*i) by ring]
      exact (Nat.mul_le_mul_left _ o).trans u
    · unfold tileWidth
      rw [show (i+1)*(b^4*size b d)=size b d*(b^4*(i+1)) by ring]
      exact v.trans_le (Nat.mul_le_mul_left _ p)
  refine ⟨i,?_,u,?_⟩
  · unfold active
    rw [if_neg (Nat.ne_of_gt pos)]
    exact mem_erase.mpr ⟨l.ne',mem_image.mpr ⟨x,x0,q⟩⟩
  · unfold startAt
    rwa [mul_add,mul_one] at v

theorem other_interval {M b d i z : ℕ} (hb : 3 ≤ b) (h : i ∈ active M b d)
    (l : startAt b d i ≤ z) (u : z < startAt b d i+size b d) :
    z ∉ survivors M d := by
  unfold active at h
  split at h
  · simp at h
  · refine eliminated (d:=d) (Or.inr ⟨b,hb,i,Nat.pos_of_ne_zero (mem_erase.mp h).1,l,?_⟩) M
    rw [mul_add,mul_one];exact u

theorem active_bound {M b d a : ℕ} (e : Present b d) (hb : 3 ≤ b) (lt : d < a) :
    tileWidth b d * (active M b d).card ≤
      (survivors M a).card + 2*tileWidth b d*(gaps (survivors M a)).card := by
  have tp : 0 < tileWidth b d := by unfold tileWidth;have p:=size_pos e;positivity
  have sub : active M b d ⊆ (tiles (survivors M a) (tileWidth b d)).erase 0 := by
    unfold active
    rw [if_neg (size_pos e).ne']
    exact erase_subset_erase 0 (image_mono _ (survival_mono M lt))
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans
    (tile_count_nonzero _ _ tp (zero_survives _ _))

#print axioms gaps_step
#print axioms active_bound

end DigitAvoidance
