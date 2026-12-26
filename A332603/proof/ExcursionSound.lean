import Excursion
import Mathlib.Logic.Equiv.Basic

/-!
# Why the finite search excludes an infinite positive excursion

The hidden suffix W stays unchanged. A word in the failure list is the
visible left extension whose concatenation with W has already failed.
Rightmost priority on cuts suffices, independently of the tie order.
-/

namespace TernaryInsertions.Excursion

def Move (W x y : Word) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ x.length ∧ ∃ a ∈ alphabet,
    y = put x i a ∧ SqFree (y ++ W) ∧
      ∀ j, i < j → j ≤ x.length → ∀ b ∈ alphabet, ¬ SqFree (put x j b ++ W)

def Failures (W : Word) (f : List Word) : Prop := ∀ z ∈ f, ¬SqFree (z ++ W)

theorem option_iff (x : Word) (i : ℕ) (v : Word) :
    (i,v) ∈ options x ↔ 1 ≤ i ∧ i ≤ x.length ∧ ∃ a ∈ alphabet, v = put x i a := by
  constructor
  · intro h
    obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,e⟩ := List.mem_map.mp hm
    rw [List.mem_range] at hd
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨by omega,by omega,a,ha,rfl⟩
  · rintro ⟨lo,hi,a,ha,rfl⟩
    refine List.mem_flatMap.mpr ⟨x.length-i,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_map.mpr ⟨a,ha,?_⟩
    rw [Nat.sub_sub_self hi]

theorem unblocked {v : Word} (h : SqFree v) (i : ℕ) : blocked v i = false := by
  cases bad : blocked v i
  · rfl
  obtain ⟨⟨p,d⟩,_,yes⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
  obtain ⟨⟨pos,lim⟩,e⟩ := yes
  exact False.elim (h (i-d) (by omega) p (by omega) pos lim e)

theorem permitted {W x v : Word} {i : ℕ} {f : List Word} (hf : Failures W f)
    (opt : (i,v) ∈ options x) (h : SqFree (v ++ W)) :
    (i,v) ∈ available (W.take 6) f x := by
  have left := free_take h (v.length+6)
  rw [List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left] at left
  have earlier_ok : inherited f v = false := by
    cases bad : inherited f v
    · rfl
    obtain ⟨z,hz,e⟩ := List.any_eq_true.mp bad
    rw [beq_iff_eq] at e
    have keep := free_drop h (v.length-z.length)
    rw [List.drop_append_of_le_length (by omega), e] at keep
    exact False.elim (hf z hz keep)
  exact List.mem_filter.mpr ⟨opt,by simp [unblocked left,earlier_ok]⟩

theorem forbidden {W x : Word} {i : ℕ} {f : List Word}
    (hf : Failures W f)
    (prior : ∀ j, i < j → j ≤ x.length → ∀ b ∈ alphabet, ¬ SqFree (put x j b ++ W)) :
    Failures W (earlier (available (W.take 6) f x) i ++ f) := by
  intro z hz
  rcases List.mem_append.mp hz with early|old
  · obtain ⟨⟨j,v⟩,hj,rfl⟩ := List.mem_map.mp early
    obtain ⟨hm,hij⟩ := List.mem_filter.mp hj
    obtain ⟨_,le,b,hb,e⟩ := (option_iff _ _ _).mp (List.mem_filter.mp hm).1
    exact e.symm ▸ prior j (of_decide_eq_true hij) le b hb
  · exact hf z old

theorem no_stop {W : Word} {X : ℕ → Word}
    (chain : ∀ m, Move W (X m) (X (m+1))) (depth m : ℕ)
    {f : List Word} (hf : Failures W f) :
    stop (W.take 6) depth f (X m) ≠ true := by
  induction depth generalizing m f with
  | zero => simp [stop]
  | succ n ih =>
    intro h
    obtain ⟨i,lo,hi,a,ha,e,ok,priority⟩ := chain m
    have opt := (option_iff (X m) i (X (m+1))).mpr ⟨lo,hi,a,ha,e⟩
    have mem := permitted hf opt ok
    rw [stop] at h
    exact ih (m+1) (forbidden hf priority) (List.all_eq_true.mp h _ mem)

theorem normalized {W : Word} {X : ℕ → Word}
    (chain : ∀ m, Move W (X m) (X (m+1)))
    (init : (X 0).length = 1) (ternary : Ternary (X 0 ++ W))
    (clean' : SqFree (X 0 ++ W)) (len : 6 ≤ W.length) (prefix' : W.take 2 = [1,2]) :
    False := by
  have prefix7 := free_take clean' 7
  have t : Ternary ((X 0 ++ W).take 7) := fun a ha => ternary a (List.mem_of_mem_take ha)
  have mem := covered _ t prefix7
  rw [List.length_take, List.length_append, init, min_eq_left (by omega)] at mem
  have h := List.all_eq_true.mp finite _ mem
  have first : ((X 0 ++ W).take 7).take 1 = X 0 := by
    rw [List.take_take, show min 1 7 = 1 by decide,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have tail : ((X 0 ++ W).take 7).drop 1 = W.take 6 := by
    rw [List.drop_take, ← init, List.drop_append_length, init]
  rw [checkStart, first, tail, List.take_take, show min 2 6 = 2 by decide, prefix'] at h
  exact no_stop chain 36 0 (f := []) (by simp [Failures]) h

theorem free_of_map (f : ℕ → ℕ) {w : Word} (h : SqFree (w.map f)) : SqFree w := by
  intro i hi m hm hp lim e
  simp only [SqFree,List.length_map] at h
  have q := congrArg (List.map f) e
  rw [List.map_take,List.map_drop,List.map_take,List.map_drop] at q
  exact h i hi m hm hp lim q

theorem free_map (f : Equiv.Perm ℕ) {w : Word} (h : SqFree w) : SqFree (w.map f) := by
  apply free_of_map f.symm
  simpa [List.map_map,Function.comp_def] using h

theorem put_map (f : ℕ → ℕ) (x : Word) (i b : ℕ) :
    (put x i b).map f = put (x.map f) i (f b) := by
  simp [put]

theorem move_map (f : Equiv.Perm ℕ) {W x y : Word}
    (closed : ∀ a ∈ alphabet, f a ∈ alphabet ∧ f.symm a ∈ alphabet)
    (m : Move W x y) : Move (W.map f) (x.map f) (y.map f) := by
  obtain ⟨i,lo,hi,a,ha,e,ok,earlier_bad⟩ := m
  refine ⟨i,lo,by simpa using hi,f a,(closed a ha).1,?_,?_,?_⟩
  · rw [e,put_map]
  · rw [← List.map_append]
    exact free_map f ok
  · intro j hij le b hb legal
    rw [List.length_map] at le
    apply earlier_bad j hij le (f.symm b) (closed b hb).2
    apply free_of_map f
    rw [List.map_append,put_map,Equiv.apply_symm_apply]
    exact legal

def normalize (a b : ℕ) : Equiv.Perm ℕ :=
  (Equiv.swap a 1).trans (Equiv.swap ((Equiv.swap a 1) b) 2)

theorem properties {a b : ℕ} (ha : a ∈ alphabet) (hb : b ∈ alphabet) (hne : a ≠ b) :
    normalize a b a = 1 ∧ normalize a b b = 2 ∧
      ∀ c ∈ alphabet, normalize a b c ∈ alphabet ∧ (normalize a b).symm c ∈ alphabet := by
  simp [alphabet] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | contradiction | decide

theorem finite_excursion {W : Word} {X : ℕ → Word}
    (chain : ∀ m, Move W (X m) (X (m+1)))
    (init : (X 0).length = 1) (ternary : Ternary (X 0 ++ W))
    (clean' : SqFree (X 0 ++ W)) (len : 6 ≤ W.length) : False := by
  match W with
  | [] => simp at len
  | [_] => simp at len
  | a::b::r =>
    have hd : SqFree (a::b::r) := by
      have h := free_drop clean' (X 0).length
      rw [List.drop_append_length] at h
      exact h
    have ne : a ≠ b := by
      intro eq
      apply hd 0 (by simp) 1 (by simp) (by decide) (by simp)
      simp [eq]
    have ha := ternary a (List.mem_append.mpr (Or.inr List.mem_cons_self))
    have hb := ternary b (List.mem_append.mpr (Or.inr (by simp)))
    obtain ⟨one,two,closed⟩ := properties ha hb ne
    let f := normalize a b
    apply normalized (X := fun m => (X m).map f) (W := (a::b::r).map f)
    · exact fun m => move_map f closed (chain m)
    · simpa using init
    · intro c hc
      rw [← List.map_append] at hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      exact (closed d (ternary d hd)).1
    · rw [← List.map_append]
      exact free_map f clean'
    · simpa using len
    · simp [f,one,two]

end TernaryInsertions.Excursion
