import AnchorTest
import Necessity

/-!
# Avoidance of the single 21-letter factor implies both assertions

The finite advance and marker arguments are adapted from Cameron-Lyons,
A332604.R1 under the upstream Apache 2.0 license. Here the anchor is
at 179 in the 207-letter prefix of the length-208 word. The period-144
exceptions force a shorter square already in the old word.
-/

namespace TernaryInsertions.Anchor

open OMA.S_oeis_a332603 (a run step cands)
open Registered (Positive HasCut best backward)

lemma remove_right {w y : List ℕ} {j i : ℕ}
    (hs : y.drop (j+1) = w.drop j) (hi : j < i) :
    y.drop i = w.drop (i-1) := by
  have e := congrArg (List.drop (i-(j+1))) hs
  rw [List.drop_drop, List.drop_drop,
    show j+1+(i-(j+1)) = i by omega,
    show j+(i-(j+1)) = i-1 by omega] at e
  exact e

lemma same_slice {w y : List ℕ} {j : ℕ}
    (h : w.take j = y.take j) (i p : ℕ) (s : i+p ≤ j) :
    (w.drop i).take p = (y.drop i).take p := by
  rw [← inside w j i p s, h, inside y j i p s]

set_option maxRecDepth 10000 in
lemma exceptions {w y : List ℕ} (hw : SqFree w) (hp : w.take 207 = P)
    (pre : w.take 179 = y.take 179) (suf : y.drop 180 = w.drop 179)
    (len : y.length = w.length+1) (i : ℕ) (hi : 36 ≤ i) (up : i ≤ 55)
    (bound : i+2*144 ≤ y.length)
    (sq : (y.drop i).take 144 = (y.drop (i+144)).take 144) : False := by
  have first : (w.drop 0).take 55 = (w.drop 143).take 55 := by
    rw [← inside w 207 0 55 (by omega), ← inside w 207 143 55 (by omega), hp]
    decide +kernel
  have next : (w.drop 55).take 88 = (w.drop 198).take 88 := by
    have e := congrArg (fun z => (z.drop (55-i)).take 88) sq
    rw [List.drop_take,List.take_take,min_eq_left (by omega),List.drop_take,
      List.take_take,min_eq_left (by omega),List.drop_drop,List.drop_drop,
      show i+(55-i) = 55 by omega,show i+144+(55-i) = 199 by omega,
      remove_right (j := 179) suf (show 179 < 199 by omega)] at e
    rw [same_slice pre 55 88 (by omega)]
    exact e
  apply hw 0 (by omega) 143 (by omega) (by decide) (by omega)
  change (w.drop 0).take (55+88) = (w.drop 143).take (55+88)
  rw [List.take_add,List.take_add,first,List.drop_drop,List.drop_drop]
  exact congrArg ((w.drop 143).take 55 ++ ·) next

set_option maxRecDepth 10000 in
theorem safe {n : ℕ} {w y : List ℕ} (h : Avoid) (hr : run n = some w)
    (hw : SqFree w) (hp : w.take 207 = P)
    (len : y.length = w.length + 1)
    (pre : w.take 179 = y.take 179) (suf : y.drop 180 = w.drop 179)
    (data : y.take 208 = Q) : SqFree y := by
  intro i hi p ple pos bound sq
  have minimum : 207 ≤ w.length := by
    have l := congrArg List.length hp
    change (w.take 207).length = 207 at l
    rw [List.length_take] at l
    omega
  by_cases before : i+2*p ≤ 179
  · apply hw i (by omega) p (by omega) pos (by omega)
    rw [same_slice pre i p (by omega), same_slice pre (i+p) p (by omega), sq]
  by_cases after : 179 < i
  · apply hw (i-1) (by omega) p (by omega) pos (by omega)
    rw [remove_right (j:=179) suf after,
      remove_right (j:=179) suf (show 179 < i+p by omega),
      show i+p-1 = i-1+p by omega] at sq
    exact sq
  by_cases short : i+p < 200
  · have check := short_test i (by omega) p (by omega)
    rcases check with c|c|c|⟨rfl,low,up⟩|check
    · omega
    · omega
    · omega
    · exact exceptions hw hp pre suf len i low up bound sq
    dsimp only at check
    rw [← data, inside y 208 i (min p (208-(i+p))) (by omega),
        inside y 208 (i+p) (min p (208-(i+p))) (by omega)] at check
    apply check
    have eq := congrArg (List.take (min p (208-(i+p)))) sq
    rw [List.take_take, List.take_take, min_eq_left (by omega)] at eq
    exact eq
  · have eq := congrArg (fun z => (z.drop (179-i)).take 21) sq
    rw [List.drop_take, List.take_take, min_eq_left (by omega),
      List.drop_take, List.take_take, min_eq_left (by omega),
      List.drop_drop, List.drop_drop, show i+(179-i) = 179 by omega,
      show i+p+(179-i) = 179+p by omega,
      remove_right (j:=179) suf (show 179 < 179+p by omega)] at eq
    apply h n w hr (179+p-1)
    rw [← eq, ← inside y 208 179 21 (by omega), data]
    decide +kernel

set_option maxRecDepth 10000 in
theorem continuation {n : ℕ} {w : List ℕ} (h : Avoid) (hr : run n = some w)
    (hw : SqFree w) (hp : w.take 207 = P) :
    HasCut w ∧ ∃ v, run (n+1) = some v ∧ SqFree v ∧ v.take 207 = P := by
  have le : 207 ≤ w.length := by
    have f := congrArg List.length hp
    change (w.take 207).length = 207 at f
    rw [List.length_take] at f
    omega
  have ha : (w.take 179 ++ [3]).length = 180 := by
    simp [List.length_take,min_eq_left (show 179 ≤ w.length by omega)]
  have feasible : SqFree (put w 179 3) := by
    apply safe h hr hw hp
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
    refine ⟨v,reached,ok,?_⟩
    have lo : 179 ≤ j := by
      by_contra! low
      exact prio 179 low (by omega) 3 (by decide) feasible
    by_cases big : 207 ≤ j
    · rw [ev,put_late w b big hj,hp]
    have view : v.take 208 = put P j b := by
      rw [ev,put_take (d := 207) w b (by omega) hj,hp]
    have bc : 1 ≤ b ∧ b ≤ 3 := by simp [alphabet] at hb; omega
    have t := trap_test (j-179) (by omega) (b-1) (by omega)
    dsimp only at t
    rw [show 179+(j-179) = j by omega, show b-1+1 = b by omega, ← view] at t
    exfalso
    rcases t with found|⟨pos,lim,sq⟩
    · apply h (n+1) v reached 179
      rw [← inside v 208 179 21 (by omega),found]
    · have small := free_take ok 208
      have lv : 208 ≤ v.length := by
        rw [ev,put,List.length_append,List.length_append,List.length_take,
            min_eq_left hj,List.length_drop,List.length_cons,List.length_nil]
        omega
      have length : (v.take 208).length = 208 := by rw [List.length_take,min_eq_left lv]
      exact small _ (by omega) _ (by omega) pos (by omega) sq

set_option maxRecDepth 10000 in
theorem late (h : Avoid) (n : ℕ) :
    ∃ w, run (207+n) = some w ∧ SqFree w ∧ w.take 207 = P := by
  induction n with
  | zero => exact ⟨_,through207.1,through207.2,rfl⟩
  | succ n ih =>
    obtain ⟨w,hr,hw,hp⟩ := ih
    exact (continuation h hr hw hp).2

theorem positive (h : Avoid) : Positive := by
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
    have eq := stays 207
    rw [Nat.add_comm,hr] at eq
    contradiction
  choose w hw using alive
  have path (n : ℕ) : step (w n) = some (w (n+1)) := by
    have p := hw (n+1)
    rw [run,hw,Option.bind_some] at p
    exact p
  have tail : ∀ n ≥ 207, HasCut (w n) := by
    intro n hn
    obtain ⟨v,hr,hv,hp⟩ := late h (n-207)
    rw [Nat.add_sub_of_le hn] at hr
    have eq := Option.some.inj (hr.symm.trans (hw n))
    subst v
    exact (continuation h (hw n) hv hp).1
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
  exact extend 207 tail n

theorem joint_from_F (h : Avoid) :
    (∀ n : ℕ, 1 ≤ n → a n ≠ none) ∧
      ∃ x : ℕ → ℕ, ∀ i : ℕ, ∀ᶠ n in Filter.atTop,
        (a n).bind (fun l => l[i]?) = some (x i) :=
  Registered.joint (positive h)

#print axioms exceptions
#print axioms safe
#print axioms continuation
#print axioms positive
#print axioms joint_from_F

end TernaryInsertions.Anchor
