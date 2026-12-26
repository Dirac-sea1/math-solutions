import PathDescent

/-!
# Combining the finite paths with the two rank comparisons

The horizon N in the comparisons can depend on the outer threshold.
The single witness N+4 suffices for both finite descendant sums.
-/

namespace A372030
open Finset
noncomputable section

def ComparisonsAt (t N : ℕ) : Prop :=
  clippedSum t ≤ err t + oddTotal false N t ∧
  ∀ X : ℚ, 0 ≤ X → X ≤ t →
    evenTotal false N X ≤ rankSum ⌊X⌋₊ + err X + oddTotal true N X

lemma paths_at (t N : ℕ) (h : ComparisonsAt t N) : DescendAt t := by
  let m := N + 4
  refine ⟨m, by unfold m; omega, ?_⟩
  have hstep (x : ℚ) (hx : 0 ≤ x) (hu : x ≤ 2/3) :
      evenTotal false N (x*t) ≤
      (rankSum ⌊x*t⌋₊ + err (x*t)) + loads m (fun y => posSum ⌊x*y*t⌋₊) := by
    have hxt : x*(t:ℚ) ≤ t := by
      linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℚ) t),
        Nat.cast_nonneg (α:=ℚ) t]
    refine (h.2 (x*t) (by positivity) hxt).trans (add_le_add le_rfl ?_)
    apply (path_bound true (by positivity : 0 ≤ x*(t:ℚ)) N m (by unfold m; omega)).trans
    apply loads_le
    intro y _ _
    rw [show y*(x*t) = x*y*t by ring]
    exact up_even_total N
  have hs := loads_le m (fun x => evenTotal false N (x*t))
    (fun x => (rankSum ⌊x*t⌋₊ + err (x*t)) + loads m (fun y => posSum ⌊x*y*t⌋₊)) hstep
  rw [loads_add m (fun x => rankSum ⌊x*t⌋₊ + err (x*t))
    (fun x => loads m (fun y => posSum ⌊x*y*t⌋₊))] at hs
  have hp := path_bound false (Nat.cast_nonneg (α:=ℚ) t) N m (by unfold m; omega)
  unfold doubleLoads
  linarith only [h.1,hs,hp]

theorem paths_of_comparisons (hc : ∀ t : ℕ, 4000000 < t → ∃ N, ComparisonsAt t N) :
    TwoPathInput := by
  intro t ht
  obtain ⟨N,h⟩ := hc t ht
  exact paths_at t N h

end
end A372030
