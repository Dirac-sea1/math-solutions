import TwoLetters

/-!
# Finite obstruction to a last prepend

Only six initial letters of the frozen word are needed for the
qualitative obstruction. We use a 36-step bound here. The separate
11-letter computation gives 32 and a bound on all subsequent cuts.
-/

namespace TernaryInsertions.Excursion

abbrev Word := List ℕ

def options (x : Word) : List (ℕ × Word) :=
  (List.range x.length).flatMap fun d =>
    alphabet.map fun b => (x.length-d, put x (x.length-d) b)

/-- Sufficient witnesses only. Each pair consists of the period
and the distance back from the insertion to the start of the square. -/
def tests : List (ℕ × ℕ) :=
  [(1,0),(1,1),(2,3),(2,0),(3,1),(3,5),(3,4),(6,2),
   (4,1),(4,2),(8,2),(8,3),(4,7),(8,4),(6,11),(18,3),(18,5),(18,2)]

def blocked (v : Word) (i : ℕ) : Bool :=
  tests.any fun z =>
    let p := z.1
    let j := i-z.2
    decide (0 < p ∧ j+2*p ≤ v.length) &&
      ((v.drop j).take p == (v.drop (j+p)).take p)

def inherited (f : List Word) (v : Word) : Bool :=
  f.any fun z => (v.drop (v.length-z.length) == z)

def available (s : Word) (f : List Word) (x : Word) : List (ℕ × Word) :=
  (options x).filter fun a =>
    !blocked (a.2 ++ s) a.1 && !inherited f a.2

def earlier (l : List (ℕ × Word)) (i : ℕ) : List Word :=
  (l.filter fun z => decide (i < z.1)).map Prod.snd

def stop (s : Word) : ℕ → List Word → Word → Bool
  | 0, _, _ => false
  | n+1, f, x =>
    let l := available s f x
    l.all fun z => stop s n (earlier l z.1 ++ f) z.2

def checkStart (v : Word) : Bool :=
  if (v.drop 1).take 2 == [1,2] then stop (v.drop 1) 36 [] (v.take 1) else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem finite : (windows 7).all checkStart = true := by
  decide +kernel

end TernaryInsertions.Excursion
