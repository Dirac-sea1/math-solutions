import PrefixTests
import DecimalFour
import LowWindows

/-!
# A six-place carry test for the 96 branch of OEIS A379603

We read the first nine digits at the top of z and match six of
them to the tails of three other columns. The small cases, where
there are not enough digits, are checked independently.

Source: https://oeis.org/A379603
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace SquareDecode
open CarryStrip

private def fits (p y w : ℕ) :=
  (100 < p || w==0) && 250*y^2+100*p*w ≤ 26*p^2 &&
    9*26*p^2 ≤ 250*(3*y+1)^2+300*p*(3*w+1)+9

def startPairs : ℕ → List (ℕ × ℕ)
  | 0 => [(0,0)]
  | d+1 => (startPairs d).flatMap fun z =>
     (List.range 4).flatMap fun a =>
       ((List.range 4).filterMap fun b =>
         let y := 10*z.1+a
         let w := 10*z.2+b
         if fits (10^(d+1)) y w then some (y,w) else none)

private theorem approximate14 (P R z v k y w : ℕ) (pp : 1 ≤ P)
    (big : 1000*P ≤ R) (inZ : z < P*R)
    (z1 : y*R ≤ z) (z2 : 3*z ≤ (3*y+1)*R)
    (v1 : w*(10*P*R^2) ≤ v) (v2 : 3*v ≤ (3*w+1)*(10*P*R^2))
    (e : 250*z^2+140*z+20+10*v=k*P^2*R^2) :
    250*y^2+100*P*w ≤ k*P^2 ∧
    9*k*P^2 ≤ 250*(3*y+1)^2+300*P*(3*w+1)+9 := by
  have good : 0<R^2 := by
    have : 0<R := by omega
    positivity
  have err : 1260*z+180 ≤ 9*R^2 := by
    nlinarith only [inZ,Nat.mul_le_mul_right R big, Nat.zero_le z]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ good
    nlinarith only [Nat.pow_le_pow_left z1 2,v1,e,Nat.zero_le z]
  · apply Nat.le_of_mul_le_mul_right _ good
    nlinarith only [Nat.pow_le_pow_left z2 2,v2,e,err]

private theorem permit {n z v s : ℕ} (dz : Small n z) (dv : Small (2*n+1) v)
    (hz : z < 10^n) (hv : v < 10^(2*n-1))
    (eq : 25*z^2+14*z+2+v=26*10^(2*n-1)) (sb : 1 ≤ s) (st : 2*s+3 ≤ n) :
    fits (10^s) (front n z s) (front (2*n+1) v s)=true := by
  let P := 10^s
  let R := 10^(n-s)
  have high : 10^n = P*R := by unfold P R; rw [←pow_add,show s+(n-s)=n by omega]
  have big : 1000*P ≤ R := by
    unfold P R
    rw [show (1000:ℕ)=10^3 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (by omega)
  have size : 10^(2*n+1-s)=10*P*R^2 := by
    unfold P R
    rw [←pow_mul,←pow_succ',←pow_add,show s+1+(n-s)*2=2*n+1-s by omega]
  have e : 250*z^2+140*z+20+10*v=26*P^2*R^2 := by
    have e1 : (10:ℕ)^(2*n-1)*10=P^2*R^2 := by
      rw [←pow_succ,show 2*n-1+1=2*n by omega,mul_comm 2 n,pow_mul,high,mul_pow]
    linear_combination 10*eq+26*e1
  have h := slices dz s (by omega)
  have u := slices dv s (by omega)
  rw [size] at u
  have val := approximate14 P R z v 26 (front n z s) (front (2*n+1) v s)
     (by unfold P;exact Nat.one_le_pow _ _ (by decide)) big (by rwa [←high]) h.1 h.2 u.1 u.2 e
  have zero : 100 < P ∨ front (2*n+1) v s=0 := by
    by_cases h3 : 3 ≤ s
    · left
      exact lt_of_lt_of_le (by decide : 100 < (10:ℕ)^3)
        (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) h3)
    · right;unfold front
      exact Nat.div_eq_of_lt (hv.trans_le (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (by omega)))
  simpa only [fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] using
    And.intro (And.intro zero val.1) val.2

theorem fronts {n z v : ℕ} (dz : Small n z) (dv : Small (2*n-1) v)
    (hz : z < 10^n) (hv : v < 10^(2*n-1))
    (eq : 25*z^2+14*z+2+v=26*10^(2*n-1)) (s : ℕ) (st : 2*s+3 ≤ n) :
    (front n z s,front (2*n+1) v s) ∈ startPairs s := by
  have big : Small (2*n+1) v := by
    intro a _
    by_cases e : a < 2*n-1
    · exact dv a e
    · have g := hv.trans_le (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ))
        (by omega : 2*n-1 ≤ a))
      rw [Nat.div_eq_of_lt g];decide
  have hv' : v<10^(2*n+1) :=
    hv.trans_le (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (by omega))
  induction s with
  | zero => rw [front_zero hz,front_zero hv'];simp [startPairs]
  | succ s ih =>
    have ok := permit dz big hz hv eq (by omega : 1 ≤ s+1) st
    let a := z/10^(n-(s+1))%10
    let b := v/10^(2*n+1-(s+1))%10
    have az : a < 4 := Nat.lt_succ_of_le (dz (n-(s+1)) (by omega))
    have bz : b < 4 := Nat.lt_succ_of_le (big (2*n+1-(s+1)) (by omega))
    rw [startPairs]
    apply List.mem_flatMap.mpr
    refine ⟨_,ih (by omega),List.mem_flatMap.mpr
      ⟨a,List.mem_range.mpr az,List.mem_filterMap.mpr ⟨b,List.mem_range.mpr bz,?_⟩⟩⟩
    rw [front_step n z s (by omega),front_step (2*n+1) v s (by omega)] at ok ⊢
    simp only [a,b,ok,if_true]

#print axioms fronts

def sections : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | d+1, a => (List.range 4).flatMap fun x =>
      (List.range 4).flatMap fun v =>
        if (a+18+3*v)%10=8*x%10 then
          (sections d ((a+18+3*v-8*x)/10)).map (fun u => x+10*u)
        else []

theorem divide_code {d x : ℕ} (dx : Small (d+1) x) : Small d (x/10) := by
  intro j h
  rw [Nat.div_div_eq_div_mul,←pow_succ'];exact dx _ (by omega)

theorem belongs {d a X V : ℕ} (dx : Small d X) (dv : Small d V)
    (eq : a+3*V ≡ 8*X+2 [MOD 10^d]) : X%10^d ∈ sections d a := by
  induction d generalizing a X V with
  | zero => simp [sections,Nat.mod_one]
  | succ d ih =>
    have xu := dx 0 (by omega)
    have vu := dv 0 (by omega)
    simp only [pow_zero,Nat.div_one] at xu vu
    have m := Nat.ModEq.of_dvd (dvd_pow_self 10 (Nat.succ_ne_zero d)) eq
    unfold Nat.ModEq at m
    let c := (a+18+3*(V%10)-8*(X%10))/10
    have p : (a+18+3*(V%10))%10=8*(X%10)%10 := by omega
    have q : a+18+3*(V%10)=8*(X%10)+10*c := by unfold c;omega
    have u := eq.add_right 18
    rw [pow_succ',
      show a+3*V+18=8*(X%10)+10*(c+3*(V/10)) by omega,
      show 8*X+2+18=8*(X%10)+10*(8*(X/10)+2) by omega] at u
    have t := Nat.ModEq.mul_left_cancel' (by decide : (10:ℕ)≠0)
      (Nat.ModEq.add_left_cancel' _ u)
    rw [sections]
    apply List.mem_flatMap.mpr
    refine ⟨X%10,List.mem_range.mpr (Nat.lt_succ_of_le xu),
      List.mem_flatMap.mpr ⟨V%10,List.mem_range.mpr (Nat.lt_succ_of_le vu),?_⟩⟩
    rw [if_pos p]
    apply List.mem_map.mpr
    refine ⟨_,ih (divide_code dx) (divide_code dv) t,?_⟩
    rw [pow_succ', Nat.mod_mul]

def guardSix (y x b : ℕ) :=
  !pass 6 (third 1000000 (50*x+b+(1000000-(8*y+2)%1000000)))

def six :=
  (startPairs 9).all fun t =>
    (List.range 4).all fun a =>
      (sections 6 a).all fun x =>
        (List.range 20).all fun b => guardSix t.1 x b

def finishShort (i j y e x : ℕ) : Bool :=
  let n := 3*i+j
  let T := 10^i
  let z := T/3+T^2*(x+T*(10*y+e))
  let A := 25*z^2+14*z+2
  let B := 26*10^(2*n-1)
  B < A || !pass (2*n-1-3*i) ((B-A)/T^3)

def localTest (i j : ℕ) : Bool :=
  (startPairs (j-1)).all fun t =>
    (List.range 4).all fun e =>
      (sections i 11).all fun x => finishShort i j t.1 e x

def short :=
  (List.range 10).all fun i => (List.range 10).all fun j =>
    !(10 < 3*i+j && i ≤ j && j ≤ i+3) || localTest i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
theorem long_ok : six=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
theorem short_ok : short=true := by decide +kernel

#print axioms long_ok
#print axioms short_ok

end SquareDecode
