import PronicRange
import ValidAlphabet

/-!
# The verified and remaining cases for OEIS A382055

A full classification through 51 and an exact infinite class.
For larger unresolved bases we retain the uniform two-place result.
The 8r+6 formula is the previously published construction by mrcoven94.
The target is existence, with no claim of least witnesses.

Source: https://oeis.org/A382055
See UnitEdits and PronicRange for the underlying sources.
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace PronicRange
open PronicEdits

def ExistsRoot (b : ℕ) := ∃ m : ℕ, 1 ≤ m ∧ Good b m

theorem six_mod_eight (b : ℕ) (h : b%8=6) : ExistsRoot b := by
  have p := even_edits b (by omega) (by omega)
  dsimp only at p
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)] at p
  obtain ⟨u,v,_,_,f,g,_⟩ := p
  have pos := (valid_alphabet b (by omega) (by omega)).1
  unfold choose at pos
  rw [if_pos (by omega)] at pos
  refine ⟨root b,pos,?_⟩
  unfold Good
  rw [f]
  exact g

/-- This is an existence theorem. The finite examples are explicit in
PronicRange.witness. The digit-sum obstruction holds in all sizes. -/
theorem verified (b : ℕ) (hb : 3 ≤ b)
    (covered : b ≤ 51 ∨ b%8=6 ∨ b%4=3) : ExistsRoot b ↔ b%4≠3 := by
  constructor
  · rintro ⟨m,_,ok⟩ bad
    exact obstruction _ _ bad ok
  · intro h
    rcases covered with t | e | bad
    · exact ⟨_,examples b hb t h⟩
    · exact six_mod_eight b e
    · exact False.elim (h bad)

/-- The remaining classes. In particular the next unverified member
of the class 2 modulo 8 in this reduction is 58. -/
theorem remaining :
    (∀ b, 3 ≤ b → (ExistsRoot b ↔ b%4≠3)) ↔
      (∀ b, 52 ≤ b →
        (b%8=0 ∨ b%8=1 ∨ b%8=2 ∨ b%8=4 ∨ b%8=5) → ExistsRoot b) := by
  constructor
  · intro all b large classes
    exact (all b (by omega)).mpr (by omega)
  · intro tail b hb
    by_cases split : b ≤ 51 ∨ b%8=6 ∨ b%4=3
    · exact verified b hb split
    · exact ⟨fun _ => by omega,fun _ => tail b (by omega) (by omega)⟩

theorem two_mod_eight :
    (∀ b, 3 ≤ b → b%8=2 → ExistsRoot b) ↔
      (∀ b, 58 ≤ b → b%8=2 → ExistsRoot b) := by
  constructor
  · exact fun all b h => all b (by omega)
  · intro h b hb c
    by_cases big : 58 ≤ b
    · exact h b big c
    · exact (verified b hb (by omega)).mpr (by omega)

/-- The two blocks in each of the four discovery certificates. -/
theorem search_identity {a D p B e H L : ℕ}
    (root : a*(a+1)=H*B+L) (slope : D*(2*a+1)=p*B+e) (t : ℕ) :
    (a+D*t)*(a+D*t+1)=(H+p*t)*B+(L+e*t+D^2*t^2) := by
  linear_combination root + t*slope

#print axioms verified
#print axioms remaining
#print axioms two_mod_eight
#print axioms search_identity
end PronicRange
