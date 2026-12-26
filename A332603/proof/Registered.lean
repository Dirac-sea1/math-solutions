import OMAStatements.S_oeis_a332603
import TwoLetters

/-!
# An interior insertion criterion for OEIS A332603

Original registered statement by Sudharsan Rajendiran, following
Grytczuk, Kordulewski and Niewiadomski. No use of the registered
theorem itself. The one remaining input concerns legal positive cuts.
-/

namespace TernaryInsertions.Registered

open OMA.S_oeis_a332603 (a cands run step)

/-- A legal insertion away from the very beginning on every reached word.
The right endpoint is allowed. No density, growth, or survival hypothesis
is included in this condition. -/
def Positive : Prop :=
  ∀ n w, run n = some w →
    ∃ i, 1 ≤ i ∧ i ≤ w.length ∧ ∃ b ∈ alphabet, SqFree (put w i b)

def preferred (w : List ℕ) : List (List ℕ) :=
  (List.range w.length).flatMap fun d =>
    alphabet.map fun b => put w (w.length-d) b

theorem chosen {n : ℕ} {w : List ℕ} (pos : Positive) (reached : run n = some w) :
    ∃ v, step w = some v ∧ SqFree v ∧
      ∃ i, 1 ≤ i ∧ i ≤ w.length ∧ ∃ b ∈ alphabet, v = put w i b := by
  obtain ⟨i,lo,hi,b,hb,ok⟩ := pos n w reached
  have hit : put w i b ∈ preferred w := by
    refine List.mem_flatMap.mpr ⟨w.length-i, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_map.mpr ⟨b,hb,?_⟩
    rw [Nat.sub_sub_self hi]
  let p (u : List ℕ) := decide (OMA.S_oeis_a332603.SqFree u)
  have split : cands w = preferred w ++ (alphabet.map fun x => put w (w.length-w.length) x) := by
    unfold cands
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rfl
  cases h : (preferred w).find? p with
  | none =>
    have e := List.find?_eq_none.mp h _ hit
    exact False.elim (e (decide_eq_true ok))
  | some v =>
    have mem := List.mem_of_find?_eq_some h
    obtain ⟨d,hd,hmem⟩ := List.mem_flatMap.mp mem
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hd
    have selected := List.find?_some h
    change decide (SqFree v) = true at selected
    refine ⟨v,?_,of_decide_eq_true selected,w.length-d,by omega,by omega,
      x,hx,he.symm⟩
    change (cands w).find? p = some v
    rw [split, List.find?_append, h]
    rfl

theorem trajectory (pos : Positive) :
    ∃ (w : ℕ → List ℕ) (k : ℕ → ℕ), (∀ n, run n = some (w n)) ∧
      Chain w k ∧ ∀ n, 1 ≤ k n := by
  have alive (n : ℕ) : ∃ u, run n = some u := by
    induction n with
    | zero => exact ⟨[1],rfl⟩
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv,_⟩ := chosen pos hu
      exact ⟨v,by rw [run,hu,Option.bind_some,hv]⟩
  choose w hw using alive
  have facts (n : ℕ) : SqFree (w (n+1)) ∧
      ∃ i, 1 ≤ i ∧ i ≤ (w n).length ∧ ∃ b ∈ alphabet, w (n+1) = put (w n) i b := by
    obtain ⟨v,hv,h⟩ := chosen pos (hw n)
    have eq := hw (n+1)
    rw [run,hw,Option.bind_some,hv] at eq
    exact Option.some.inj eq ▸ h
  choose k hk using fun n => (facts n).2
  have init : w 0 = [1] := Option.some.inj (hw 0).symm
  refine ⟨w,k,hw,⟨?_,?_,?_,fun n => (hk n).2⟩,fun n => (hk n).1⟩
  · intro n
    induction n with
    | zero => rw [init]; rfl
    | succ n ih =>
      obtain ⟨_,le,b,_,e⟩ := hk n
      rw [e,put,List.length_append,List.length_append,List.length_drop,List.length_take,
        min_eq_left le,List.length_cons,List.length_nil]
      omega
  · intro n
    induction n with
    | zero => rw [init]; simp [Ternary,alphabet]
    | succ n ih =>
      obtain ⟨_,_,b,hb,e⟩ := hk n
      rw [e]
      intro x hx
      simp only [put,List.mem_append,List.mem_singleton] at hx
      rcases hx with (ht|rfl)|hd
      · exact ih x (List.mem_of_mem_take ht)
      · exact hb
      · exact ih x (List.mem_of_mem_drop hd)
  · rintro (_|n)
    · rw [init]; decide
    · exact (facts n).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem twentieth : run 19 = some seed := by
  decide +kernel

theorem joint (pos : Positive) :
    (∀ n : ℕ, 1 ≤ n → a n ≠ none) ∧
      ∃ x : ℕ → ℕ, ∀ i : ℕ, ∀ᶠ n in Filter.atTop, (a n).bind (fun l => l[i]?) = some (x i) := by
  obtain ⟨w,k,hw,chain,hk⟩ := trajectory pos
  have hs : w 19 = seed := Option.some.inj ((hw 19).symm.trans twentieth)
  obtain ⟨x,hx⟩ := from_twenty chain hs (fun n _ => hk n)
  refine ⟨fun n _ => ?_,x,fun i => ?_⟩
  · simp [a,hw]
  · obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hx i)
    apply Filter.eventually_atTop.mpr
    refine ⟨N+1,fun n hn => ?_⟩
    rw [a,hw,Option.bind_some]
    exact hN (n-1) (by omega)

end TernaryInsertions.Registered
