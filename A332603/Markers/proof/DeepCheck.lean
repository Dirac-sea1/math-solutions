import DeepInputs

/-!
# Certificates for the 29-letter marker

The local projection checks use only listed square witnesses.
The cut test continues the method of AnchorTest, with the same
finite witnesses and a longer protected word.
-/

namespace TernaryInsertions.Anchor.Deep

abbrev Word := List ℕ

def D : Word := [3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2]

def squareAt (w : Word) (i p : ℕ) : Bool :=
  decide (0 < p ∧ i+2*p ≤ w.length) && ((w.drop i).take p == (w.drop (i+p)).take p)

def probes : List (ℕ × ℕ) :=
  [(1,1),(1,0),(2,3),(2,0),(3,1),(3,5),(3,4),(6,2),(6,10),(6,9),
   (4,7),(8,4),(8,13),(4,1),(8,14),(8,3),(4,5),(13,19),(13,23)]

def closed (states : List Word) (n : ℕ) : Bool :=
  states.all fun w => (List.range (n-11)).all fun j => alphabet.all fun b =>
    let i := 11+j
    let v := put w i b
    (probes.any fun t => squareAt v (i-t.2) t.1) || decide (v.take n ∈ states)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem closed_A : closed A 33 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem closed_B : closed B 41 = true := by
  decide +kernel

def squareProbes : List (ℕ × ℕ) :=
  [(200,6),(197,8),(203,3),(129,71),(204,4),(205,2),(148,58),(183,23)]

def without (o : Word) (states : List Word) (offset count : ℕ) : Bool :=
  decide (offset+count ≤ o.length) &&
    (states.all fun w => (w.take count != (o.drop offset).take count))

def ruledOut (o : Word) : Bool :=
  (squareProbes.any fun t => squareAt o t.1 t.2) ||
  without o A 196 18 ||
  ((o.take 250 == U.take 250) && without o B 231 37)

def forced (i p : ℕ) : Word :=
  let z := Q.take (i+p) ++ (Q.drop i).take p
  z.take 179 ++ z.drop 180

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem partial_test :
    ∀ i < 180, ∀ p < 208, p = 0 ∨ i+2*p ≤ 179 ∨ 208 ≤ i+p ∨
      (let q := min p (208-(i+p))
       (Q.drop i).take q ≠ (Q.drop (i+p)).take q) ∨
      ruledOut (forced i p) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem lock_test :
    ∀ i < 28, ∀ b < 3,
      let v := put P (179+i) (b+1)
      let t := ([(178,1),(179,1),(0,0),(180,1),(179,1),(180,2),(180,1),(178,2),(181,1),(182,1),(180,6),(181,1),(182,1),(183,1),(180,2),(184,2),(183,1),(184,1),(185,1),(184,3),(184,1),(185,1),(181,3),(186,1),(184,2),(187,1),(186,1),(188,1),(187,1),(187,3),(188,1),(189,1),(185,3),(187,2),(189,1),(190,1),(191,1),(191,2),(190,1),(191,1),(192,1),(182,6),(193,1),(192,1),(193,2),(193,1),(191,2),(194,1),(195,1),(194,4),(194,1),(195,1),(196,1),(193,2),(190,4),(196,1),(197,1),(198,2),(198,1),(197,1),(199,1),(198,1),(196,2),(199,1),(200,1),(57,72),(198,2),(200,1),(201,1),(202,1),(202,2),(201,1),(202,1),(203,1),(202,3),(204,1),(203,1),(199,3),(204,1),(202,2),(205,1),(186,11),(206,1),(205,1)] : List (ℕ × ℕ))[3*i+b]?.getD (0,0)
      (v.drop 179).take 29 = D ∨
      (0 < t.2 ∧ t.1 + 2*t.2 ≤ 208 ∧
        (v.drop t.1).take t.2 = (v.drop (t.1+t.2)).take t.2) := by
  decide +kernel

#print axioms closed_A
#print axioms closed_B
#print axioms partial_test
#print axioms lock_test

end TernaryInsertions.Anchor.Deep
