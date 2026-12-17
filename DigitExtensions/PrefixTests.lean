import CarryStrip

/-!
# Prefix certificates for the residual c=17 equation of A379603

Inspect the four digit strings from the high end. The polynomial
inequalities use only integers. Each surviving prefix is extended by
every allowed digit. The size parameter limits only the prefix width.
The proof applies to words of arbitrary length.

Source: https://oeis.org/A379603
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace CarryStrip

def Allowed (k p y x u w : ℕ) : Prop :=
  (100 < p ∨ w=0) ∧ 2*y+x ≤ 6*u+2 ∧ 6*u ≤ 2*y+x+1 ∧
  250*y^2+100*p*w ≤ k*p^2 ∧
  9*k*p^2 ≤ 250*(3*y+1)^2+300*p*(3*w+1)+9

private def admissible (k p y x u w : ℕ) : Bool :=
  (100 < p || w==0) && 2*y+x ≤ 6*u+2 && 6*u ≤ 2*y+x+1 &&
  250*y^2+100*p*w ≤ k*p^2 &&
  9*k*p^2 ≤ 250*(3*y+1)^2+300*p*(3*w+1)+9

private def result (d k y x : ℕ) : Bool :=
  k==23 && ((d==3 && x≤3) || (d==9 && x≤33) ||
    (d==13 && x==33 && (y==3033003000313 || y==3033003000320)))

private def tree (d k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, y, x, _, _ => result d k y x
  | n+1, p, y, x, u, w =>
    (List.range 4).all fun a => [0,3].all fun c =>
      (List.range 4).all fun f =>
        (List.range 4).all fun g =>
          let Y := 10*y+a
          let X := 10*x+c
          let U := 10*u+f
          let W := 10*w+g
          !admissible k (10*p) Y X U W || tree d k n (10*p) Y X U W

private def sweep (d : ℕ) : Bool :=
  [3,4,23].all (fun k => tree d k d 1 0 0 0 0)

set_option maxHeartbeats 12000000 in
private theorem three : sweep 3=true := by decide +kernel

set_option maxHeartbeats 12000000 in
private theorem nine : sweep 9=true := by decide +kernel

set_option maxHeartbeats 12000000 in
private theorem thirteen : sweep 13=true := by decide +kernel

def front (l x k : ℕ) := x/10^(l-k)

theorem front_zero {x w : ℕ} (h : x < 10^w) : front w x 0=0 := by
  simpa only [front,Nat.sub_zero] using Nat.div_eq_of_lt h

theorem front_step (w x s : ℕ) (h : s < w) :
    front w x (s+1) = 10*front w x s + x/10^(w-(s+1))%10 := by
  unfold front
  rw [show w-s=w-(s+1)+1 by omega,pow_succ,←Nat.div_div_eq_div_mul,
    add_comm (10*_),Nat.mod_add_div]

/-- No infinite search is needed to justify a restriction on the first
few digits. This follows any actual solution down a finite tree. -/
theorem certify (j n k Y X U v d : ℕ) (hj : d+4 ≤ j) (hn : j ≤ n)
    (hy : Y < 10^j) (hx : X < 10^(j-2)) (hu : U < 10^j) (hv : v < 10^(2*n+1))
    (dy : Small j Y) (du : Small j U) (dv : Small (2*n+1) v)
    (dx : ∀ r, 2 ≤ r → r < j-2 → X/10^r%10=0 ∨ X/10^r%10=3)
    (good : ∀ s, 1 ≤ s → s ≤ d →
      Allowed k (10^s) (front j Y s) (front (j-2) X s)
        (front j U s) (front (2*n+1) v s))
    (ks : k=3 ∨ k=4 ∨ k=23) (choice : d=3 ∨ d=9 ∨ d=13) :
    k=23 ∧ ((d=3 ∧ front (j-2) X d ≤ 3) ∨ (d=9 ∧ front (j-2) X d ≤ 33) ∨
      (d=13 ∧ front (j-2) X d = 33 ∧
        (front j Y d=3033003000313 ∨ front j Y d=3033003000320))) := by
  have proof : sweep d=true := by
    rcases choice with rfl|rfl|rfl
    · exact three
    · exact nine
    · exact thirteen
  have z := List.all_eq_true.mp proof k (by simpa using ks)
  have visit (r s : ℕ) (rs : r+s=d)
      (tr : tree d k r (10^s) (front j Y s) (front (j-2) X s)
          (front j U s) (front (2*n+1) v s)=true) :
      result d k (front j Y d) (front (j-2) X d) = true := by
    induction r generalizing s with
    | zero =>
      rw [show s=d by omega] at tr
      exact tr
    | succ r ih =>
      let a := Y/10^(j-(s+1))%10
      let c := X/10^(j-2-(s+1))%10
      let f := U/10^(j-(s+1))%10
      let g := v/10^(2*n+1-(s+1))%10
      have ok : admissible k (10^(s+1)) (front j Y (s+1)) (front (j-2) X (s+1))
          (front j U (s+1)) (front (2*n+1) v (s+1))=true := by
        have h := good (s+1) (by omega) (by omega)
        unfold Allowed at h
        simpa only [admissible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using h
      rw [tree] at tr
      have a1 := List.all_eq_true.mp tr a (List.mem_range.mpr (Nat.lt_succ_of_le (dy (j-(s+1)) (by omega))))
      have co : c=0 ∨ c=3 := dx (j-2-(s+1)) (by omega) (by omega)
      have a2 := List.all_eq_true.mp a1 c (by simpa using co)
      have a3 := List.all_eq_true.mp a2 f (List.mem_range.mpr (Nat.lt_succ_of_le (du (j-(s+1)) (by omega))))
      have a4 := List.all_eq_true.mp a3 g (List.mem_range.mpr (Nat.lt_succ_of_le (dv (2*n+1-(s+1)) (by omega))))
      apply ih (s+1) (by omega)
      rw [pow_succ',front_step j Y s (by omega),front_step (j-2) X s (by omega),
        front_step j U s (by omega),front_step (2*n+1) v s (by omega)] at ok ⊢
      dsimp only [a,c,f,g] at a4
      simpa only [ok,Bool.not_true,Bool.false_or] using a4
  have g := visit d 0 (by omega) (by
    rw [pow_zero,front_zero hy,front_zero hx,front_zero hu,front_zero hv];exact z)
  simpa only [result,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc,or_assoc] using g

#print axioms certify

private theorem align (B X Y U x y u rx ry ru : ℕ) (_p : 0<B)
    (eq : 3*U=50*X+Y)
    (xe : rx+B*x=X) (ye : ry+100*B*y=Y) (ue : ru+100*B*u=U)
    (xr : 3*rx+1 ≤ B) (yr : 3*ry+1 ≤ 100*B) (ur : 3*ru+1 ≤ 100*B) :
    2*y+x ≤ 6*u+2 ∧ 6*u ≤ 2*y+x+1 := by
  constructor
  · by_contra! bad
    have h := Nat.mul_le_mul_left B (show 6*u+3 ≤ 2*y+x by omega)
    nlinarith only [ue,ye,xe,eq,h,ur,_p,Nat.zero_le ry,Nat.zero_le rx]
  · by_contra! bad
    have h := Nat.mul_le_mul_left B (show 2*y+x+2 ≤ 6*u by omega)
    nlinarith only [ue,ye,xe,eq,h,xr,yr,_p,Nat.zero_le ru]

private theorem approximate (P R z v k y w : ℕ) (pp : 1 ≤ P)
    (big : 1000*P ≤ R) (inZ : z < P*R)
    (z1 : y*R ≤ z) (z2 : 3*z ≤ (3*y+1)*R)
    (v1 : w*(10*P*R^2) ≤ v) (v2 : 3*v ≤ (3*w+1)*(10*P*R^2))
    (e : 250*z^2+170*z+30+10*v=k*P^2*R^2) :
    250*y^2+100*P*w ≤ k*P^2 ∧
    9*k*P^2 ≤ 250*(3*y+1)^2+300*P*(3*w+1)+9 := by
  have good : 0<R^2 := by
    have : 0<R := by omega
    positivity
  have err : 1530*z+270 ≤ 9*R^2 := by
    nlinarith only [inZ,Nat.mul_le_mul_right R big, Nat.zero_le z]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ good
    nlinarith only [Nat.pow_le_pow_left z1 2,v1,e,Nat.zero_le z]
  · apply Nat.le_of_mul_le_mul_right _ good
    nlinarith only [Nat.pow_le_pow_left z2 2,v2,e,err]

theorem slices {w x : ℕ} (h : Small w x) (s : ℕ) (_l : s ≤ w) :
    front w x s*10^(w-s) ≤ x ∧ 3*x ≤ (3*front w x s+1)*10^(w-s) := by
  have c := cap h (w-s) (by omega)
  have e := Nat.mod_add_div x (10^(w-s))
  unfold front
  constructor <;> nlinarith only [c,e,Nat.zero_le (x%10^(w-s))]

theorem allowed_prefix (j i n k X Y U z v s : ℕ) (hj : j < i) (n0 : n=3*i+j)
    (rel : 3*U=50*X+Y) (row : Y=z/(10^i)^3)
    (dx : Small i X) (dy : Small j Y) (du : Small j U)
    (dz : Small n z) (dv : Small (2*n+1) v)
    (hz : z < 10^n) (hv : v < 10^(2*n-1))
    (eq : 25*z^2+17*z+3+v=k*10^(2*n-1)) (sb : 1 ≤ s) (st : s+4 ≤ j) :
    Allowed k (10^s) (front j Y s) (front (j-2) X s)
        (front j U s) (front (2*n+1) v s) := by
  let B := 10^(j-2-s)
  let P := 10^s
  let R := 10^(n-s)
  have sy : 10^(j-s)=100*B := by
    unfold B;rw [show (100:ℕ)=10^2 by decide,←pow_add,show 2+(j-2-s)=j-s by omega]
  have a := Nat.mod_add_div X B
  have b := Nat.mod_add_div Y (10^(j-s))
  have c := Nat.mod_add_div U (10^(j-s))
  have fy := cap dy (j-s) (by omega)
  have fu := cap du (j-s) (by omega)
  rw [sy] at b c fy fu
  have both := align B X Y U _ _ _ _ _ _ (by unfold B;positivity) rel a b c
    (cap dx (j-2-s) (by omega)) fy fu
  have f : front j Y s = front n z s := by
    unfold front
    rw [row,Nat.div_div_eq_div_mul,←pow_mul,←pow_add,show i*3+(j-s)=n-s by omega]
  have high : 10^n = P*R := by unfold P R; rw [←pow_add,show s+(n-s)=n by omega]
  have big : 1000*P ≤ R := by
    unfold P R
    rw [show (1000:ℕ)=10^3 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (by omega)
  have size : 10^(2*n+1-s)=10*P*R^2 := by
    unfold P R
    rw [←pow_mul,←pow_succ',←pow_add,show s+1+(n-s)*2=2*n+1-s by omega]
  have e : 250*z^2+170*z+30+10*v=k*P^2*R^2 := by
    have e1 : (10:ℕ)^(2*n-1)*10=P^2*R^2 := by
      rw [←pow_succ,show 2*n-1+1=2*n by omega,mul_comm 2 n,pow_mul,high,mul_pow]
    linear_combination 10*eq+k*e1
  have h := slices dz s (by omega)
  have u := slices dv s (by omega)
  rw [size] at u
  have val := approximate P R z v k (front n z s) (front (2*n+1) v s)
     (by unfold P;exact Nat.one_le_pow _ _ (by decide)) big (by rwa [←high]) h.1 h.2 u.1 u.2 e
  have zero : 100 < P ∨ front (2*n+1) v s=0 := by
    by_cases h3 : 3 ≤ s
    · left
      exact lt_of_lt_of_le (by decide : 100 < (10:ℕ)^3)
        (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) h3)
    · right;unfold front
      exact Nat.div_eq_of_lt (hv.trans_le (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (by omega)))
  rw [←f] at val
  unfold Allowed
  refine ⟨zero,?_,?_,val⟩
  · unfold front; rw [sy]; exact both.1
  · unfold front; rw [sy]; exact both.2

#print axioms allowed_prefix

end CarryStrip
