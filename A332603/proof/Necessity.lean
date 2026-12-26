import Registered
import ExcursionSound

/-!
# The legal positive cut is necessary

At a purported last failure of the positive-cut condition, the old
word becomes an immutable suffix. A surviving run must then give an
infinite positive excursion, contradicting the finite result.
-/

namespace TernaryInsertions.Registered

open OMA.S_oeis_a332603 (a cands run step)
open Excursion (Word Move finite_excursion)

def HasCut (w : Word) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ w.length ∧ ∃ b ∈ alphabet, SqFree (put w i b)

def Best (w v : Word) (i : ℕ) : Prop :=
  i ≤ w.length ∧
    (∃ b ∈ alphabet, v = put w i b) ∧ SqFree v ∧
    ∀ j, i < j → j ≤ w.length → ∀ b ∈ alphabet, ¬SqFree (put w j b)

/-- The first successful trial has no legal competitor at a larger cut. -/
theorem best {w v : Word} (h : step w = some v) : ∃ i, Best w v i := by
  classical
  let t (d : ℕ) := alphabet.map fun b => put w (w.length-d) b
  let p (u : Word) := decide (SqFree u)
  change ((List.range (w.length+1)).flatMap t).find? p = some v at h
  have ok := List.find?_some h
  change decide (SqFree v) = true at ok
  have ex : ∃ d, d < w.length+1 ∧ v ∈ t d := by
    obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
    exact ⟨d,List.mem_range.mp hd,hm⟩
  let d := Nat.find ex
  have spec : d < w.length+1 ∧ v ∈ t d := Nat.find_spec ex
  obtain ⟨b,hb,he⟩ := List.mem_map.mp spec.2
  refine ⟨w.length-d,by omega,⟨b,hb,he.symm⟩,of_decide_eq_true ok,?_⟩
  have no : ((List.range d).flatMap t).find? p = none := by
    rw [show w.length+1 = d+(w.length+1-d) by omega,
      List.range_add, List.flatMap_append, List.find?_append] at h
    cases q : ((List.range d).flatMap t).find? p with
    | none => rfl
    | some u =>
      rw [q] at h
      have uv : u = v := Option.some.inj h
      obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some q)
      rw [List.mem_range] at hr
      have low : d ≤ r := Nat.find_min' ex ⟨by omega,uv ▸ hm⟩
      omega
  intro j hij le c hc feasible
  have mem : put w j c ∈ (List.range d).flatMap t := by
    refine List.mem_flatMap.mpr ⟨w.length-j,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_map.mpr ⟨c,hc,?_⟩
    rw [Nat.sub_sub_self le]
  exact List.find?_eq_none.mp no _ mem (decide_eq_true feasible)

theorem best_cut {w v : Word} {i : ℕ} (h : Best w v i) : HasCut w ↔ 1 ≤ i := by
  obtain ⟨le,⟨b,hb,e⟩,ok,prior⟩ := h
  constructor
  · rintro ⟨j,hj,lj,c,hc,free⟩
    by_contra! low
    exact prior j (by omega) lj c hc free
  · exact fun pos => ⟨i,pos,le,b,hb,e ▸ ok⟩

theorem through_left (x W : Word) (i b : ℕ) (hi : i ≤ x.length) :
    put (x++W) i b = put x i b ++ W := by
  rw [put,put,List.take_append_of_le_length hi,
    List.drop_append_of_le_length hi,List.append_assoc (x.take i ++ [b])]

theorem through_right (x W : Word) (i b : ℕ) (hi : x.length ≤ i) :
    put (x++W) i b = x ++ put W (i-x.length) b := by
  rw [put,put,List.take_append,List.drop_append,List.take_of_length_le hi,
    List.drop_eq_nil_of_le hi,List.nil_append]
  simp only [List.append_assoc]

/-- A word with no positive cut can only be extended on its left. -/
theorem restrict {x W v : Word} (locked : ¬ HasCut W)
    (legal : HasCut (x++W)) (hv : step (x++W) = some v) :
    ∃ y, v = y ++ W ∧ Move W x y ∧ y.length = x.length+1 := by
  obtain ⟨i,hi⟩ := best hv
  have pos := (best_cut hi).mp legal
  obtain ⟨le,⟨b,hb,e⟩,ok,prior⟩ := hi
  rw [List.length_append] at le
  have within : i ≤ x.length := by
    by_contra! far
    rw [e, through_right _ _ _ _ (by omega)] at ok
    have bad := free_drop ok x.length
    rw [List.drop_append_length] at bad
    exact locked ⟨i-x.length,by omega,by omega,b,hb,bad⟩
  rw [through_left _ _ _ _ within] at e
  refine ⟨put x i b,e,⟨i,pos,within,b,hb,rfl,e ▸ ok,?_⟩,?_⟩
  · intro j hj lj c hc
    rw [← through_left _ W _ _ lj]
    exact prior j hj (by rw [List.length_append]; omega) c hc
  · simp only [put,List.length_append,List.length_take,min_eq_left within,
      List.length_drop,List.length_cons,List.length_nil]
    omega

theorem infinite_prefix {W : Word} {u : ℕ → Word}
    (locked : ¬HasCut W) (init : ∃ b, u 0 = b :: W)
    (path : ∀ n, step (u n) = some (u (n+1)))
    (legal : ∀ n, HasCut (u n)) :
    ∃ X : ℕ → Word, (∀ n, u n = X n ++ W) ∧ (X 0).length = 1 ∧
      ∀ n, Move W (X n) (X (n+1)) := by
  let X (n : ℕ) := (u n).take (n+1)
  have factor (n : ℕ) : u n = X n ++ W ∧ (X n).length = n+1 := by
    induction n with
    | zero =>
      obtain ⟨b,hb⟩ := init
      simp [X,hb]
    | succ n ih =>
      have next := path n
      have prev := legal n
      rw [ih.1] at next prev
      obtain ⟨y,eq,_,len⟩ := restrict locked prev next
      have same : X (n+1) = y := by
        unfold X
        rw [eq,← ih.2,← len,List.take_append_length]
      rw [same]
      exact ⟨eq,len.trans (congrArg Nat.succ ih.2)⟩
  refine ⟨X,fun n => (factor n).1,(factor 0).2,?_⟩
  intro n
  have next := path n
  have prev := legal n
  rw [(factor n).1] at next prev
  obtain ⟨y,eq,m,_⟩ := restrict locked prev next
  have yx : y = X (n+1) := List.append_cancel_right (eq.symm.trans (factor (n+1)).1)
  exact yx ▸ m

theorem fixed_head {w v : Word} (hv : step w = some v)
    (same : w[0]? = v[0]?) : HasCut w := by
  obtain ⟨i,hi⟩ := best hv
  apply (best_cut hi).mpr
  by_contra! low
  have z : i = 0 := by omega
  obtain ⟨_,⟨b,hb,e⟩,ok,_⟩ := hi
  rw [z] at e
  have eq : v = b :: w := by simpa [put] using e
  rw [eq] at same ok
  cases w with
  | nil => simp at same
  | cons c r =>
    have cb : c = b := by simpa using same
    exact ok 0 (by simp) 1 (by simp) (by decide) (by simp) (by simp [cb])

theorem facts_of_run {n : ℕ} {w : Word} (h : run n = some w) :
    w.length = n+1 ∧ Ternary w ∧ SqFree w := by
  induction n generalizing w with
  | zero =>
    have eq : w = [1] := Option.some.inj h.symm
    rw [eq]
    exact ⟨rfl,by simp [Ternary,alphabet],by decide⟩
  | succ n ih =>
    rw [run] at h
    cases q : run n with
    | none => simp [q] at h
    | some u =>
      obtain ⟨len,t,_⟩ := ih q
      rw [q,Option.bind_some] at h
      obtain ⟨i,hi,⟨b,hb,e⟩,ok,_⟩ := best h
      refine ⟨?_,?_,ok⟩
      · rw [e,put,List.length_append,List.length_append,List.length_drop,List.length_take,
          min_eq_left hi,List.length_cons,List.length_nil]
        omega
      · rw [e]
        intro x hx
        simp only [put,List.mem_append,List.mem_singleton] at hx
        rcases hx with (ht|rfl)|hd
        · exact t _ (List.mem_of_mem_take ht)
        · exact hb
        · exact t _ (List.mem_of_mem_drop hd)

theorem early (n : ℕ) (hn : n < 5) :
    (run n).bind (fun l => l[0]?) = (run (n+1)).bind (fun l => l[0]?) := by
  interval_cases n <;> decide +kernel

theorem backward {w : ℕ → Word} (hw : ∀ n, run n = some (w n))
    (path : ∀ n, step (w n) = some (w (n+1))) (n : ℕ)
    (future : ∀ m ≥ n+1, HasCut (w m)) : HasCut (w n) := by
  by_cases small : n < 5
  · have same := early n small
    rw [hw,hw,Option.bind_some,Option.bind_some] at same
    exact fixed_head (path n) same
  by_contra locked
  obtain ⟨i,hi⟩ := best (path n)
  have z : i = 0 := by
    by_contra nz
    exact locked ((best_cut hi).mpr (by omega))
  obtain ⟨_,⟨b,_,eq⟩,_,_⟩ := hi
  rw [z] at eq
  let u (m : ℕ) := w (n+1+m)
  have init : ∃ b, u 0 = b :: w n := ⟨b,by simpa [u,put] using eq⟩
  obtain ⟨X,hX,len,chain⟩ := infinite_prefix (u := u) locked init
    (fun m => path (n+1+m)) (fun m => future _ (by omega))
  have e : w (n+1) = X 0 ++ w n := hX 0
  obtain ⟨_,t,ok⟩ := facts_of_run (hw (n+1))
  rw [e] at t ok
  exact finite_excursion chain len t ok (by rw [(facts_of_run (hw n)).1]; omega)

theorem necessary (survive : ∀ n : ℕ, 1 ≤ n → a n ≠ none)
    (stable : ∃ x : ℕ → ℕ, ∀ i : ℕ, ∀ᶠ n in Filter.atTop,
      (a n).bind (fun l => l[i]?) = some (x i)) : Positive := by
  have alive (n : ℕ) : ∃ u, run n = some u := by
    have h := survive (n+1) (by omega)
    rw [a,Nat.add_sub_cancel] at h
    exact Option.ne_none_iff_exists'.mp h
  choose w hw using alive
  have path (n : ℕ) : step (w n) = some (w (n+1)) := by
    have e := hw (n+1)
    rw [run,hw,Option.bind_some] at e
    exact e
  obtain ⟨x,hx⟩ := stable
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hx 0)
  have constant (n : ℕ) (hn : N ≤ n) : (w n)[0]? = some (x 0) := by
    have h := hN (n+1) (by omega)
    rw [a,Nat.add_sub_cancel,hw,Option.bind_some] at h
    exact h
  have tail : ∀ n ≥ N, HasCut (w n) := fun n hn =>
    fixed_head (path n) ((constant n hn).trans (constant (n+1) (by omega)).symm)
  have extend (j : ℕ) (h : ∀ n ≥ j, HasCut (w n)) : ∀ n, HasCut (w n) := by
    induction j with
    | zero => exact fun n => h n (by omega)
    | succ j ih =>
      apply ih
      intro n hn
      rcases hn.eq_or_lt with eq|lt
      · subst n
        exact backward hw path j h
      · exact h n lt
  intro n v hv
  have eq := Option.some.inj (hv.symm.trans (hw n))
  subst v
  exact extend N tail n

theorem equivalence : Positive ↔
    (∀ n : ℕ, 1 ≤ n → a n ≠ none) ∧
      ∃ x : ℕ → ℕ, ∀ i : ℕ, ∀ᶠ n in Filter.atTop,
        (a n).bind (fun l => l[i]?) = some (x i) :=
  ⟨joint,fun h => necessary h.1 h.2⟩

end TernaryInsertions.Registered
