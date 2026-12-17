import Mathlib

/-!
# A finite check of the existence conjecture of OEIS A382055

All positive entries are witnesses. No minimality is required or asserted.
The excluded bases follow from the elementary digit-sum obstruction.

* Bases 3 through 31: Chai Wah Wu, https://oeis.org/A382055
* Bases 32 through 38 (ckpxgfnksd-max): https://github.com/lefttosolve2/open-math-agents/issues/228468
* Bases 40, 41, 42 and 45: https://github.com/Dirac-sea1/math-solutions/tree/main/A382055
* Base 46 uses the public 8r+6 construction by mrcoven94.
* For the remaining bases, see the accompanying arithmetic certificates.

Formalization by OpenAI Codex (GPT-6).
-/

namespace PronicRange

def Good (b m : ℕ) :=
  (Nat.digits b (m*(m+1))).Perm (List.range' 1 (b-2))

theorem obstruction (b m : ℕ) (bad : b%4=3) : ¬ Good b m := by
  intro p
  obtain ⟨t,rfl⟩ : ∃ t, b=4*t+3 := ⟨b/4,by omega⟩
  have base : (4*t+3)%2=1 := by omega
  have eq := Nat.modEq_digits_sum 2 (4*t+3) base (m*(m+1))
  unfold Good at p
  rw [p.sum_eq,show 4*t+3-2=4*t+1 by omega,List.sum_range'] at eq
  have prod : (4*t+1)*(4*t+1-1)*1=(2*t*(4*t+1))*2 := by
    rw [show 4*t+1-1=4*t by omega];ring
  rw [prod,Nat.mul_div_cancel _ (by decide : 0 < (2:ℕ))] at eq
  obtain ⟨d,hd⟩ := Nat.even_mul_succ_self m
  have ev : m*(m+1)%2=0 := by omega
  change m*(m+1)%2=_ at eq
  have e : 2*t*(4*t+1) = 2*(t*(4*t+1)) := by ring
  rw [e] at eq
  omega

#print axioms obstruction

def witness : ℕ → ℕ
  | 4 => 2
  | 5 => 6
  | 6 => 19
  | 8 => 420
  | 9 => 924
  | 10 => 3672
  | 12 => 78880
  | 13 => 431493
  | 14 => 2173950
  | 16 => 71583429
  | 17 => 436726936
  | 18 => 2750336517
  | 20 => 120521201887
  | 21 => 833996387274
  | 22 => 5932255141224
  | 24 => 324116744376715
  | 25 => 2483526997445916
  | 26 => 19463766853506024
  | 28 => 1274294107710603710
  | 29 => 10627079743009611713
  | 30 => 90335862784009245081
  | 32 => 6893868105047411244647
  | 33 => 61812037547132766236239
  | 34 => 563492566551957917452709
  | 36 => 49116308564254399279701680
  | 37 => 469168161404536133439543342
  | 38 => 4547731473843572751611280886
  | 40 => 445764238155309790654088642933
  | 41 => 4504194573910524879040209669995
  | 42 => 46113341807998386308985972720559
  | 44 => 7190537506095363481499924661683063
  | 45 => 53360836190722814158642535518619762
  | 46 => 3645750573925563696180426687079536029
  | 48 => 272761641585322673529187286928557150318
  | 49 => 2149612658134466743012733484569207344280
  | 50 => 28585901065748565051206482901672566951483
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem examples (b : ℕ) (hb : 3 ≤ b) (top : b ≤ 51) (h : b%4 ≠ 3) :
    0 < witness b ∧ Good b (witness b) := by
  unfold Good
  interval_cases b <;> first | omega | decide +kernel

theorem classification (b : ℕ) (hb : 3 ≤ b) (top : b ≤ 51) :
    (¬ ∃ m : ℕ, 1 ≤ m ∧ Good b m) ↔ b%4=3 := by
  constructor
  · intro no
    by_contra allowed
    exact no ⟨_,examples b hb top allowed⟩
  · rintro bad ⟨m,_,h⟩
    exact obstruction b m bad h

#print axioms examples
#print axioms classification

end PronicRange
