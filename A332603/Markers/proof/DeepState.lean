import DeepCheck
import DeepSeed

/-!
# Physical order before a possible loss of the 207-letter prefix

A smaller cut cannot be hidden by later changes that restore the
same 250-letter prefix. The local rank certifies this on every step.
-/

namespace TernaryInsertions.Anchor.Deep

def window (w : Word) (off n : ℕ) := (w.drop off).take n

theorem noSquare {w : Word} (h : SqFree w) (i p : ℕ) :
    squareAt w i p = false := by
  cases e : squareAt w i p
  · rfl
  simp only [squareAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
  obtain ⟨⟨pos,le⟩,eq⟩ := e
  exact False.elim (h i (by omega) p (by omega) pos le eq)

theorem push {w : Word} {k b off n : ℕ} {table : List Word}
    (cert : closed table n = true) (mem : window w off n ∈ table)
    (lo : off+11 ≤ k) (hi : k ≤ w.length) (hb : b ∈ alphabet)
    (ok : SqFree (put w k b)) : window (put w k b) off n ∈ table := by
  have far : off ≤ k := by omega
  have e := put_drop w b far hi
  have within : k-off ≤ (w.drop off).length := by rw [List.length_drop]; omega
  have good := free_drop ok off
  rw [e] at good
  unfold window
  rw [e]
  by_cases big : n ≤ k-off
  · rw [put_late _ _ big within]
    exact mem
  have pass := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp cert _ mem) (k-off-11) (List.mem_range.mpr (by omega))) b hb
  unfold window at pass
  have eq := put_take (w.drop off) (d := n) b (show k-off ≤ n by omega) within
  simp only [show 11+(k-off-11)=k-off by omega, ← eq, List.take_take,
    min_eq_left (show n ≤ n+1 by omega), Bool.or_eq_true, decide_eq_true_eq] at pass
  rcases pass with bad|valid
  · obtain ⟨t,_,yes⟩ := List.any_eq_true.mp bad
    rw [noSquare (free_take good (n+1))] at yes
    contradiction
  · exact valid

theorem localRank {w : Word} {k b j : ℕ}
    (hw : SqFree w) (t : Ternary w) (len : 272 ≤ w.length)
    (lo : 207 ≤ j) (up : j ≤ 242) (kj : j ≤ k)
    (hi : k ≤ w.length) (hb : b ∈ alphabet) (ok : SqFree (put w k b)) :
    score j (put w k b) + (if k = j then 1 else 0) ≤ score j w := by
  have e := put_drop w (d := j-2) b (by omega) hi
  have clean' := free_drop ok (j-2)
  rw [e] at clean'
  have t' : Ternary (w.drop (j-2)) :=
    fun c hc => t c (List.mem_of_mem_drop hc)
  have u : (w.drop (j-2)).length = w.length-(j-2) := by rw [List.length_drop]
  have r := tail_bound t' (free_drop hw _)
    (by omega) (by omega) (by omega) hb clean'
  simp only [show (k - (j-2) = 2) ↔ k = j by omega, ← e] at r
  exact r

def Track (w : Word) : Prop :=
  ∃ d, 207 ≤ d ∧ d ≤ 242 ∧
    (∀ j, 207 ≤ j → j ≤ d → score j w ≤ score j U) ∧
    ((d < 242 ∧ score d w < score d U) ∨ (d = 242 ∧ window w 231 41 ∈ B))

structure Ready (w : Word) : Prop where
  head : w.take 207 = P
  len : 272 ≤ w.length
  ternary : Ternary w
  free : SqFree w
  left : window w 196 33 ∈ A
  right : Track w

set_option maxRecDepth 10000 in
theorem initial : Ready U := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,?_⟩
  · unfold Ternary
    decide +kernel
  · exact (Anchor.through271.2 : SqFree U)
  · exact ⟨242,by decide,by decide,fun _ _ _ => le_rfl,Or.inr ⟨rfl,by decide +kernel⟩⟩

theorem onward {w : Word} {k b : ℕ} (s : Ready w)
    (lower : 207 ≤ k) (hi : k ≤ w.length) (hb : b ∈ alphabet)
    (ok : SqFree (put w k b)) : Ready (put w k b) := by
  refine ⟨(put_late w b lower hi).trans s.head,?_,?_,ok,
    push closed_A s.left lower hi hb ok,?_⟩
  · have l := s.len
    simp only [put,List.length_append,List.length_drop,List.length_take,min_eq_left hi,
      List.length_cons,List.length_nil]
    omega
  · intro x hx
    simp only [put,List.mem_append,List.mem_singleton] at hx
    rcases hx with (hl|rfl)|hr
    · exact s.ternary _ (List.mem_of_mem_take hl)
    · exact hb
    · exact s.ternary _ (List.mem_of_mem_drop hr)
  · obtain ⟨d,dl,du,ranked,past⟩ := s.right
    have r (j : ℕ) (jl : 207 ≤ j) (ju : j ≤ d) (kj : j ≤ k) :
        score j (put w k b) + (if k = j then 1 else 0) ≤ score j w :=
      localRank s.free s.ternary s.len jl (by omega) kj hi hb ok
    have noninc (j : ℕ) (jl : 207 ≤ j) (ju : j ≤ min d k) :
        score j (put w k b) ≤ score j U := by
      have a := r j jl (by omega) (by omega)
      have b' := ranked j jl (by omega)
      omega
    refine ⟨min d k,by omega,by omega,noninc,?_⟩
    by_cases early : k < d
    · rw [min_eq_right (by omega)]
      have a := r k lower (by omega) le_rfl
      have c := ranked k lower (by omega)
      rw [if_pos rfl] at a
      exact Or.inl ⟨by omega,by omega⟩
    · rw [min_eq_left (by omega)]
      rcases past with ⟨low,lt⟩|⟨rfl,m⟩
      · have a := r d dl le_rfl (by omega)
        exact Or.inl ⟨low,by omega⟩
      · exact Or.inr ⟨rfl,push closed_B m (by omega) hi hb ok⟩

theorem second {w : Word} (s : Ready w) (e : w.take 250 = U.take 250) :
    window w 231 41 ∈ B := by
  obtain ⟨d,dl,du,_,past⟩ := s.right
  rcases past with ⟨low,bad⟩|⟨_,m⟩
  · have eq := congrArg (fun z => (z.drop (d-2)).take 11) e
    rw [List.drop_take,List.take_take,min_eq_left (by omega),List.drop_take,
      List.take_take,min_eq_left (by omega)] at eq
    exact False.elim (ne_of_lt bad (congrArg rank eq))
  · exact m

theorem without_conflict {w : Word} {a l n t : ℕ} {table : List Word}
    (mem : window w a l ∈ table) (fits : n ≤ l)
    (bad : without (w.take t) table a n = true) : False := by
  simp only [without,Bool.and_eq_true,decide_eq_true_eq,List.length_take] at bad
  have e := List.all_eq_true.mp bad.2 _ mem
  unfold window at e
  rw [List.take_take,min_eq_left fits,inside w t a n (by omega)] at e
  simp at e

theorem possible {w : Word} (s : Ready w) (t : ℕ) : ruledOut (w.take t) ≠ true := by
  intro no
  simp only [ruledOut,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at no
  rcases no with (p|a)|⟨e,b⟩
  · obtain ⟨q,_,yes⟩ := List.any_eq_true.mp p
    rw [noSquare (free_take s.free t)] at yes
    contradiction
  · exact without_conflict s.left (by decide) a
  · have le := b
    simp only [without,Bool.and_eq_true,decide_eq_true_eq,List.length_take] at le
    rw [List.take_take,min_eq_left (by omega)] at e
    exact without_conflict (second s e) (by decide) b

#print axioms initial
#print axioms onward
#print axioms possible

end TernaryInsertions.Anchor.Deep
