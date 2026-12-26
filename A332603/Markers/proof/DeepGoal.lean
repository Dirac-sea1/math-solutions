import DeepState
import Anchor179

/-!
# The guarded 29-letter condition for the original joint target

Only an aligned occurrence at 179 or a possible twin in the first
half up to a fixed additive shift is relevant. This extends the
marker argument of Anchor179. Earlier credits and source links are
preserved in that module and its dependencies.
-/

namespace TernaryInsertions.Anchor.Deep

open OMA.S_oeis_a332603 (a run step cands)
open Registered (Positive HasCut best backward)

/-- An occurrence at position 179 matters only with the recorded
preceding letters. A more distant copy matters only on the protected
prefix and when the full square can fit. -/
def Guard : Prop :=
  ∀ n w, 271 ≤ n → run n = some w → w.take 179 = P.take 179 →
    ∀ i, i = 179 ∨ (w.take 207 = P ∧ 207 ≤ i ∧ 2*(i-178) ≤ w.length+1) →
      (w.drop i).take 29 ≠ D

lemma head179 {w : Word} (h : Ready w) : w.take 179 = P.take 179 := by
  rw [← h.head,List.take_take,min_eq_left (by decide)]

theorem short_false {w y : Word} (st : Ready w)
    (pre : w.take 179 = y.take 179) (suf : y.drop 180 = w.drop 179)
    (data : y.take 208 = Q)
    {i p : ℕ} (starts : i ≤ 179) (ends : 179 < i+2*p)
    (pos : 0 < p) (small : i+p < 208)
    (sq : (y.drop i).take p = (y.drop (i+p)).take p) : False := by
  have check := partial_test i (by omega) p (by omega)
  rcases check with c|c|c|ne|out
  · omega
  · omega
  · omega
  · dsimp only at ne
    rw [← data, inside y 208 i (min p (208-(i+p))) (by omega),
        inside y 208 (i+p) (min p (208-(i+p))) (by omega)] at ne
    apply ne
    have eq := congrArg (List.take (min p (208-(i+p)))) sq
    rw [List.take_take, List.take_take, min_eq_left (by omega)] at eq
    exact eq
  · have z : Q.take (i+p) ++ (Q.drop i).take p = y.take (i+2*p) := by
      rw [← data,List.take_take,min_eq_left (by omega),inside y 208 i p (by omega),sq,
        ← List.take_add,show i+p+p=i+2*p by omega]
    have old : forced i p = w.take (i+2*p-1) := by
      dsimp only [forced]
      rw [z,List.take_take,min_eq_left (by omega),List.drop_take,
          ← pre,suf,← List.take_add,show 179+(i+2*p-180)=i+2*p-1 by omega]
    rw [old] at out
    exact possible st _ out

set_option maxRecDepth 10000 in
theorem safe {n : ℕ} {w y : Word} (h : Guard) (hn : 271 ≤ n)
    (hr : run n = some w) (st : Ready w)
    (len : y.length = w.length+1)
    (pre : w.take 179 = y.take 179) (suf : y.drop 180 = w.drop 179)
    (data : y.take 208 = Q) : SqFree y := by
  intro i hi p ple pos bound sq
  have minimum := st.len
  have hw := st.free
  by_cases before : i+2*p ≤ 179
  · apply hw i (by omega) p (by omega) pos (by omega)
    rw [same_slice pre i p (by omega), same_slice pre (i+p) p (by omega), sq]
  by_cases after : 179 < i
  · apply hw (i-1) (by omega) p (by omega) pos (by omega)
    rw [remove_right (j:=179) suf after,
      remove_right (j:=179) suf (show 179 < i+p by omega),
      show i+p-1 = i-1+p by omega] at sq
    exact sq
  by_cases short : i+p < 208
  · exact short_false st pre suf data (by omega) (by omega) pos short sq
  · have eq := congrArg (fun z => (z.drop (179-i)).take 29) sq
    rw [List.drop_take, List.take_take, min_eq_left (by omega),
      List.drop_take, List.take_take, min_eq_left (by omega),
      List.drop_drop, List.drop_drop, show i+(179-i) = 179 by omega,
      show i+p+(179-i) = 179+p by omega,
      remove_right (j:=179) suf (show 179 < 179+p by omega)] at eq
    apply h n w hn hr (head179 st) (179+p-1) (Or.inr ⟨st.head,by omega,by omega⟩)
    rw [← eq, ← inside y 208 179 29 (by omega), data]
    decide +kernel

set_option maxRecDepth 10000 in
theorem continuation {n : ℕ} {w : Word} (h : Guard) (hn : 271 ≤ n)
    (hr : run n = some w) (st : Ready w) :
    HasCut w ∧ ∃ v, run (n+1) = some v ∧ Ready v := by
  have le := st.len
  have hp := st.head
  have ha : (w.take 179 ++ [3]).length = 180 := by
    simp [List.length_take,min_eq_left (show 179 ≤ w.length by omega)]
  have feasible : SqFree (put w 179 3) := by
    apply safe h hn hr st
    · rw [put,List.length_append,ha,List.length_drop]; omega
    · exact (put_late w 3 le_rfl (by omega)).symm
    · unfold put
      rw [← ha, List.drop_left]
    · rw [put_take (d := 207) w 3 (by omega) (by omega),hp]
      rfl
  refine ⟨⟨179,by decide,by omega,3,by decide,feasible⟩,?_⟩
  have mem : put w 179 3 ∈ cands w := by
    refine List.mem_flatMap.mpr ⟨w.length-179,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_map.mpr ⟨3,by simp,?_⟩
    rw [show w.length-(w.length-179)=179 by omega]
    rfl
  cases e : step w with
  | none =>
    unfold step at e
    exact False.elim (List.find?_eq_none.mp e _ mem (decide_eq_true feasible))
  | some v =>
    obtain ⟨j,hj,⟨b,hb,ev⟩,ok,prio⟩ := best e
    have reached : run (n+1) = some v := by rw [run,hr,Option.bind_some,e]
    refine ⟨v,reached,?_⟩
    have lo : 179 ≤ j := by
      by_contra! low
      exact prio 179 low (by omega) 3 (by decide) feasible
    by_cases big : 207 ≤ j
    · rw [ev] at ok ⊢
      exact onward st big hj hb ok
    have view : v.take 208 = put P j b := by
      rw [ev,put_take (d := 207) w b (by omega) hj,hp]
    have bc : 1 ≤ b ∧ b ≤ 3 := by simp [alphabet] at hb; omega
    have t := lock_test (j-179) (by omega) (b-1) (by omega)
    dsimp only at t
    rw [show 179+(j-179) = j by omega, show b-1+1 = b by omega, ← view] at t
    exfalso
    rcases t with found|⟨pos,lim,sq⟩
    · have same : v.take 179 = P.take 179 := by
        rw [ev,put_late w b lo hj,head179 st]
      apply h (n+1) v (by omega) reached same 179 (Or.inl rfl)
      rw [← inside v 208 179 29 (by omega),found]
    · have small := free_take ok 208
      have lv : 208 ≤ v.length := by
        rw [ev,put,List.length_append,List.length_append,List.length_take,
            min_eq_left hj,List.length_drop,List.length_cons,List.length_nil]
        omega
      have length : (v.take 208).length = 208 := by rw [List.length_take,min_eq_left lv]
      exact small _ (by omega) _ (by omega) pos (by omega) sq

set_option maxRecDepth 10000 in
theorem late (h : Guard) (n : ℕ) :
    ∃ w, run (271+n) = some w ∧ Ready w := by
  induction n with
  | zero => exact ⟨U,through271.1,initial⟩
  | succ n ih =>
    obtain ⟨w,hr,st⟩ := ih
    exact (continuation h (by omega) hr st).2

theorem positive (h : Guard) : Positive := by
  have alive (n : ℕ) : ∃ w, run n = some w := by
    by_contra! bad
    have dead : run n = none := by
      cases e : run n with
      | none => rfl
      | some w => exact False.elim (bad w e)
    have stays (d : ℕ) : run (n+d) = none := by
      induction d with
      | zero => exact dead
      | succ d ih => rw [Nat.add_succ,run,ih]; rfl
    obtain ⟨w,hr,_⟩ := late h n
    have eq := stays 271
    rw [Nat.add_comm,hr] at eq
    contradiction
  choose w hw using alive
  have path (n : ℕ) : step (w n) = some (w (n+1)) := by
    have p := hw (n+1)
    rw [run,hw,Option.bind_some] at p
    exact p
  have tail : ∀ n ≥ 271, HasCut (w n) := by
    intro n hn
    obtain ⟨v,hr,st⟩ := late h (n-271)
    rw [Nat.add_sub_of_le hn] at hr
    have eq := Option.some.inj (hr.symm.trans (hw n))
    subst v
    exact (continuation h hn (hw n) st).1
  have extend (j : ℕ) (hj : ∀ n ≥ j, HasCut (w n)) : ∀ n, HasCut (w n) := by
    induction j with
    | zero => exact fun n => hj n (by omega)
    | succ j ih =>
      apply ih
      intro n hn
      rcases hn.eq_or_lt with eq|lt
      · subst n
        exact backward hw path j hj
      · exact hj n lt
  intro n v hv
  have eq := Option.some.inj (hv.symm.trans (hw n))
  subst v
  exact extend 271 tail n
theorem joint_from_D (h : Guard) :
    (∀ n : ℕ, 1 ≤ n → a n ≠ none) ∧
      ∃ x : ℕ → ℕ, ∀ i : ℕ, ∀ᶠ n in Filter.atTop,
        (a n).bind (fun l => l[i]?) = some (x i) :=
  Registered.joint (positive h)

theorem F_implies_guard (h : Anchor.Avoid) : Guard := by
  intro n w _ hr _ i _ e
  apply h n w hr i
  have t := congrArg (List.take 21) e
  rw [List.take_take, min_eq_left (by decide)] at t
  exact t

#print axioms short_false
#print axioms safe
#print axioms continuation
#print axioms positive
#print axioms joint_from_D
#print axioms F_implies_guard

end TernaryInsertions.Anchor.Deep
