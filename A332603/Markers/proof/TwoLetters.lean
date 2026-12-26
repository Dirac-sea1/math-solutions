import Mathlib.Data.List.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Ternary square-free insertion chains

Each pair of already fixed letters protects all subsequent fixed positions
in the limit. No greedy priority, tie-breaking or global bound on insertion
depth is assumed. The numerical alphabet and square test agree with OMA
oeis-a332603 (statement credit Sudharsan Rajendiran). The nonchalant
process is due to Grytczuk, Kordulewski and Niewiadomski.
-/

namespace TernaryInsertions

abbrev SqFree (w : List ℕ) : Prop :=
  ∀ i < w.length, ∀ m < w.length, 0 < m → i + 2 * m ≤ w.length →
    (w.drop i).take m ≠ (w.drop (i + m)).take m

def alphabet : List ℕ := [1, 2, 3]

def Ternary (w : List ℕ) : Prop := ∀ a ∈ w, a ∈ alphabet

def put (w : List ℕ) (k a : ℕ) : List ℕ := w.take k ++ [a] ++ w.drop k

theorem free_drop {w : List ℕ} (h : SqFree w) (d : ℕ) : SqFree (w.drop d) := by
  intro i hi m hm pos lim
  simp only [List.length_drop] at hi hm lim
  rw [List.drop_drop, List.drop_drop, ← Nat.add_assoc]
  exact h (d+i) (by omega) m (by omega) pos (by omega)

theorem free_take {w : List ℕ} (h : SqFree w) (d : ℕ) : SqFree (w.take d) := by
  intro i hi m hm pos lim
  simp only [List.length_take] at hi hm lim
  rw [List.drop_take, List.take_take, min_eq_left (by omega), List.drop_take,
      List.take_take, min_eq_left (by omega)]
  exact h i (by omega) m (by omega) pos (by omega)

/-- No square begins at the first letter. -/
def frontOK (w : List ℕ) : Bool :=
  (List.range (w.length/2)).all fun i =>
    w.take (i+1) != (w.drop (i+1)).take (i+1)

theorem front_pass {w : List ℕ} (h : SqFree w) : frontOK w = true := by
  apply List.all_eq_true.mpr
  intro i hi
  rw [List.mem_range] at hi
  have e := h 0 (by omega) (i+1) (by omega) (by omega) (by omega)
  simpa using e

/-- All ternary words of a given length that pass each prefix test. -/
def windows : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (windows n).flatMap fun t => (alphabet.map (fun a => a::t)).filter frontOK

theorem covered (w : List ℕ) (t : Ternary w) (h : SqFree w) :
    w ∈ windows w.length := by
  induction w with
  | nil => simp [windows]
  | cons a w ih =>
    rw [List.length_cons, windows]
    have hs : SqFree w := free_drop h 1
    have ts : Ternary w := fun b hb => t b (List.mem_cons_of_mem _ hb)
    refine List.mem_flatMap.mpr ⟨w, ih ts hs, List.mem_filter.mpr ⟨?_, front_pass h⟩⟩
    exact List.mem_map.mpr ⟨a, t a List.mem_cons_self, rfl⟩

/-- The three marks 012101, 012102010, 0121020121 in first-occurrence notation. -/
def rank (w : List ℕ) : ℕ :=
  match w with
  | a :: b :: c :: t =>
    if a == c then 1
    else if t.take 3 == [b,a,b] || t.take 6 == [b,a,c,a,b,a] ||
        t.take 7 == [b,a,c,a,b,c,b] then 2 else 0
  | _ => 0

def clean (w : List ℕ) : Bool :=
  (List.range w.length).all fun i => frontOK (w.drop i)

theorem clean_pass {w : List ℕ} (h : SqFree w) : clean w = true :=
  List.all_eq_true.mpr fun i _ => front_pass (free_drop h i)

def goodMove (w : List ℕ) (j a : ℕ) : Bool :=
  let v := put w (j+2) a
  decide (rank (v.take 11) + (if j = 0 then 1 else 0) ≤ rank w) || !clean v

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem all_moves :
    (windows 11).all (fun w => (List.range 9).all fun j =>
      alphabet.all fun a => goodMove w j a) = true := by
  decide +kernel

theorem move_bound {w : List ℕ} {i a : ℕ} (hw : w ∈ windows 11)
    (lo : 2 ≤ i) (hi : i < 11) (ha : a ∈ alphabet) (hv : SqFree (put w i a)) :
    rank ((put w i a).take 11) + (if i = 2 then 1 else 0) ≤ rank w := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp all_moves w hw)
    (i-2) (List.mem_range.mpr (by omega))
  have e := List.all_eq_true.mp h a ha
  have eq : i - 2 = 0 ↔ i = 2 := by omega
  simpa [goodMove, Nat.sub_add_cancel lo, eq, clean_pass hv] using e

theorem put_drop (w : List ℕ) {d k : ℕ} (a : ℕ)
    (hd : d ≤ k) (hk : k ≤ w.length) :
    (put w k a).drop d = put (w.drop d) (k-d) a := by
  have small : d ≤ (w.take k).length := by simp only [List.length_take]; omega
  rw [put, put, List.append_assoc, List.drop_append_of_le_length small, List.drop_take,
      List.drop_drop, Nat.add_sub_of_le hd, List.append_assoc]

theorem put_take (w : List ℕ) {d k : ℕ} (a : ℕ)
    (hd : k ≤ d) (hk : k ≤ w.length) :
    (put w k a).take (d+1) = put (w.take d) k a := by
  have len : (w.take k ++ [a]).length = k+1 := by
    simp [List.length_take, min_eq_left hk]
  rw [put, put, List.take_append, List.take_of_length_le (by omega), len,
      List.take_take, min_eq_left hd, List.drop_take, Nat.add_sub_add_right]

theorem put_late (w : List ℕ) {d k : ℕ} (a : ℕ)
    (hd : d ≤ k) (hk : k ≤ w.length) :
    (put w k a).take d = w.take d := by
  have small : d ≤ (w.take k).length := by simp only [List.length_take]; omega
  rw [put, List.append_assoc, List.take_append_of_le_length small,
      List.take_take, min_eq_left hd]

theorem tail_bound {w : List ℕ} {i a : ℕ}
    (t : Ternary w) (h : SqFree w) (len : 11 ≤ w.length)
    (lo : 2 ≤ i) (hi : i ≤ w.length) (ha : a ∈ alphabet) (hv : SqFree (put w i a)) :
    rank ((put w i a).take 11) + (if i = 2 then 1 else 0) ≤ rank (w.take 11) := by
  by_cases e : 11 ≤ i
  · simp [put_late w a e hi, show i ≠ 2 by omega]
  have t' : Ternary (w.take 11) := fun b hb => t b (List.mem_of_mem_take hb)
  have hw := covered _ t' (free_take h 11)
  rw [List.length_take, min_eq_left len] at hw
  have same : (put w i a).take 12 = put (w.take 11) i a :=
    put_take w (d := 11) a (by omega) hi
  have ok := free_take hv 12
  rw [same] at ok
  have r := move_bound hw lo (by omega) ha ok
  rw [← same, List.take_take] at r
  exact r

/-- A chain starting with a single letter, indexed from zero.
The initial letter and all choices are arbitrary. -/
structure Chain (w : ℕ → List ℕ) (k : ℕ → ℕ) : Prop where
  size : ∀ n, (w n).length = n+1
  letters : ∀ n, Ternary (w n)
  free : ∀ n, SqFree (w n)
  next : ∀ n, k n ≤ (w n).length ∧ ∃ a ∈ alphabet, w (n+1) = put (w n) (k n) a

def score (j : ℕ) (w : List ℕ) : ℕ := rank ((w.drop (j-2)).take 11)

theorem rank_step {w : ℕ → List ℕ} {k : ℕ → ℕ} (chain : Chain w k)
    {n j : ℕ} (base : 2 ≤ j) (len : j+9 ≤ n+1) (cut : j ≤ k n) :
    score j (w (n+1)) + (if k n = j then 1 else 0) ≤ score j (w n) := by
  obtain ⟨hi,a,ha,eq⟩ := chain.next n
  have after : (w (n+1)).drop (j-2) = put ((w n).drop (j-2)) (k n - (j-2)) a := by
    rw [eq, put_drop _ _ (by omega) hi]
  have clean' := free_drop (chain.free (n+1)) (j-2)
  rw [after] at clean'
  have t' : Ternary ((w n).drop (j-2)) :=
    fun b hb => chain.letters n b (List.mem_of_mem_drop hb)
  have u : ((w n).drop (j-2)).length = n+1-(j-2) := by rw [List.length_drop, chain.size]
  have v := chain.size n
  have r := tail_bound t' (free_drop (chain.free n) _)
    (by omega) (by omega) (by omega) ha clean'
  simp only [show (k n - (j-2) = 2) ↔ k n = j by omega, ← after] at r
  exact r

/-- A natural potential can decrease only finitely often. -/
theorem exhaust {k : ℕ → ℕ} {j a : ℕ} (f : ℕ → ℕ)
    (lower : ∀ n ≥ a, j ≤ k n)
    (moves : ∀ n ≥ a, f (n+1) + (if k n = j then 1 else 0) ≤ f n) :
    ∃ N, ∀ n ≥ N, j+1 ≤ k n := by
  classical
  have ex : ∃ r, ∃ m ≥ a, f m = r := ⟨f a,a,le_rfl,rfl⟩
  obtain ⟨m,hm,em⟩ := Nat.find_spec ex
  have minimal (n : ℕ) (hn : a ≤ n) : f m ≤ f n :=
    by rw [em]; exact Nat.find_min' ex ⟨n,hn,rfl⟩
  have fixed (n : ℕ) (hn : m ≤ n) : f n = f m := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have e := moves n (by omega)
      have b := minimal (n+1) (by omega)
      omega
  refine ⟨m,fun n hn => ?_⟩
  have h := moves n (by omega)
  rw [fixed n hn, fixed (n+1) (by omega)] at h
  have c := lower n (by omega)
  split at h <;> omega

/-- A fixed cut cannot recur once smaller cuts are avoided. -/
theorem advance_cut {w : ℕ → List ℕ} {k : ℕ → ℕ} (chain : Chain w k)
    {j : ℕ} (base : 2 ≤ j) (prev : ∃ N, ∀ n ≥ N, j ≤ k n) :
    ∃ N, ∀ n ≥ N, j+1 ≤ k n := by
  obtain ⟨N,hN⟩ := prev
  apply exhaust (a := N+j+9) (fun n => score j (w n))
  · exact fun n hn => hN n (by omega)
  · exact fun n hn => rank_step chain base (by omega) (hN n (by omega))

theorem cuts_escape {w : ℕ → List ℕ} {k : ℕ → ℕ} (chain : Chain w k)
    (start : ∃ N, ∀ n ≥ N, 2 ≤ k n) (i : ℕ) : ∃ N, ∀ n ≥ N, i < k n := by
  have soon (j : ℕ) : ∃ N, ∀ n ≥ N, j+2 ≤ k n := by
    induction j with
    | zero => exact start
    | succ j ih =>
      rw [show j+1+2 = j+2+1 by omega]
      exact advance_cut chain (by omega) ih
  obtain ⟨N,h⟩ := soon i
  exact ⟨N,fun n hn => by have := h n hn; omega⟩

theorem converges {w : ℕ → List ℕ} {k : ℕ → ℕ} (chain : Chain w k)
    (start : ∃ N, ∀ n ≥ N, 2 ≤ k n) :
    ∃ x : ℕ → ℕ, ∀ i : ℕ, ∀ᶠ n in Filter.atTop, (w n)[i]? = some (x i) := by
  have each (i : ℕ) : ∃ x, ∀ᶠ n in Filter.atTop, (w n)[i]? = some x := by
    obtain ⟨N,hN⟩ := cuts_escape chain start i
    have enough := lt_of_lt_of_le (hN N le_rfl) (chain.next N).1
    refine ⟨(w N)[i],Filter.eventually_atTop.mpr ⟨N,?_⟩⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact List.getElem?_eq_some_iff.mpr ⟨enough,rfl⟩
    | succ n hn ih =>
      obtain ⟨hk,a,_,e⟩ := chain.next n
      have eq := put_late (w n) (d := i+1) a (hN n hn) hk
      rw [e, ← List.getElem?_take_of_succ, eq, List.getElem?_take_of_succ, ih]
  exact ⟨fun i => Classical.choose (each i),fun i => Classical.choose_spec (each i)⟩

/-- Checking two visible letters and their one-letter insertions suffices
to see that an unchanged pair excludes cuts 0 and 1. -/
theorem pair_check :
    (windows 2).all (fun w => (List.range 2).all fun i =>
      alphabet.all fun a => !clean (put w i a) || ((put w i a).take 2 != w)) = true := by
  decide +kernel

theorem two_letters {w : ℕ → List ℕ} {k : ℕ → ℕ} (chain : Chain w k)
    (fixed : ∃ p : List ℕ, ∀ᶠ n in Filter.atTop, (w n).take 2 = p) :
    ∃ x : ℕ → ℕ, ∀ i : ℕ, ∀ᶠ n in Filter.atTop, (w n)[i]? = some (x i) := by
  obtain ⟨p,hp⟩ := fixed
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hp
  apply converges chain
  refine ⟨N+1,fun n hn => ?_⟩
  by_contra! small
  obtain ⟨hi,a,ha,eq⟩ := chain.next n
  have after : (w (n+1)).take 3 = put ((w n).take 2) (k n) a := by
    rw [eq, put_take (d := 2) _ _ (by omega) hi]
  have t : Ternary ((w n).take 2) := fun b hb => chain.letters n b (List.mem_of_mem_take hb)
  have hw := covered _ t (free_take (chain.free n) 2)
  rw [List.length_take, chain.size, min_eq_left (by omega)] at hw
  have e := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp pair_check _ hw) _ (List.mem_range.mpr small)) _ ha
  have pass := clean_pass (free_take (chain.free (n+1)) 3)
  rw [← after, pass, List.take_take, show min 2 3 = 2 by decide,
    hN (n+1) (by omega), hN n (by omega)] at e
  simp at e

/-! ## Positive cuts after the twentieth word -/

def seed : List ℕ := [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3]

def seeds : List (List ℕ) :=
  [[1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3],
   [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,2,1,2],
   [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,2,3,1],
   [1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3],
   [1,2,3,1,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1],
   [1,2,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1],
   [1,2,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,2],
   [1,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2],
   [1,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,2,1],
   [1,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,2,3],
   [1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1],
   [1,3,2,3,1,2,3,2,1,3,1,2,3,1,3,2,1,2,3,1],
   [1,3,2,3,1,2,3,2,1,3,1,2,3,1,3,2,1,2,3,2],
   [1,3,2,3,1,2,3,2,1,3,1,2,3,1,3,2,1,3,1,2],
   [1,3,2,3,1,2,3,2,1,3,1,2,3,1,3,2,3,1,2,1],
   [1,3,2,3,1,2,3,2,1,3,1,2,3,1,3,2,3,1,2,3],
   [1,3,2,3,1,3,2,1,3,1,2,3,1,3,2,1,2,3,1,2]]

def weight : List ℕ → ℕ
  | 1 :: 2 :: 1 :: _ => 3
  | 1 :: 3 :: 2 :: 1 :: _ => 2
  | 1 :: 2 :: 3 :: _ => 1
  | _ => 0

def arc (w : List ℕ) (j a : ℕ) : Bool :=
  let v := put w (j+1) a
  let s := v.take 20
  !clean v || (decide (s ∈ seeds) &&
    decide (weight s + (if j = 0 then 1 else 0) ≤ weight w))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem graph :
    seeds.all (fun w => (List.range 19).all fun j =>
      alphabet.all fun a => arc w j a) = true := by
  decide +kernel

theorem seed_step {w : List ℕ} {i a : ℕ} (state : w.take 20 ∈ seeds)
    (lo : 1 ≤ i) (hi : i ≤ w.length) (ha : a ∈ alphabet) (hv : SqFree (put w i a)) :
    (put w i a).take 20 ∈ seeds ∧
    weight ((put w i a).take 20) + (if i = 1 then 1 else 0) ≤ weight (w.take 20) := by
  by_cases endcut : 20 ≤ i
  · simp [put_late w a endcut hi, show i ≠ 1 by omega, state]
  have after : (put w i a).take 21 = put (w.take 20) i a :=
    put_take w (d := 20) a (by omega) hi
  have h := List.all_eq_true.mp (List.all_eq_true.mp graph _ state)
    (i-1) (List.mem_range.mpr (by omega))
  have e := List.all_eq_true.mp h a ha
  have eq : i - 1 = 0 ↔ i = 1 := by omega
  have pass := clean_pass (free_take hv 21)
  simpa [arc, Nat.sub_add_cancel lo, eq, ← after, pass, List.take_take,
    show min 20 21 = 20 by decide] using e

theorem from_twenty {w : ℕ → List ℕ} {k : ℕ → ℕ} (chain : Chain w k)
    (start : w 19 = seed) (positive : ∀ n ≥ 19, 1 ≤ k n) :
    ∃ x : ℕ → ℕ, ∀ i : ℕ, ∀ᶠ n in Filter.atTop, (w n)[i]? = some (x i) := by
  have reachable (n : ℕ) (hn : 19 ≤ n) : (w n).take 20 ∈ seeds := by
    induction n, hn using Nat.le_induction with
    | base => rw [start]; decide
    | succ n hn ih =>
      obtain ⟨hi,a,ha,e⟩ := chain.next n
      have clean' := chain.free (n+1)
      rw [e] at clean' ⊢
      exact (seed_step ih (positive n hn) hi ha clean').1
  apply converges chain
  apply exhaust (j := 1) (a := 19) (fun n => weight ((w n).take 20)) positive
  intro n hn
  obtain ⟨hi,a,ha,e⟩ := chain.next n
  have clean' := chain.free (n+1)
  rw [e] at clean' ⊢
  exact (seed_step (reachable n hn) (positive n hn) hi ha clean').2

end TernaryInsertions
