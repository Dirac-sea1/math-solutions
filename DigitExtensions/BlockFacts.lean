import CarryStrip

/-!
# Decomposing the restricted decimal equations, OEIS A379603

An i-place suffix preceded by i zeroes has a forced value. Separating
the next four blocks gives a linear equation and a quadratic equation
with one common carry. Used for both the 89 and 96 endings.
Source: https://oeis.org/A379603
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace CarryStrip

theorem div_part {a b c : ℕ} (h : a ∣ b+a*c) : a ∣ b := by
  simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h (dvd_mul_right a c)

/-- Expose the two linear and the two quadratic blocks without
performing a search. -/
theorem stack (T K z u Z v w V W H J R c d : ℕ)
    (pt : 0 < T) (ze : z=u+T^2*Z)
    (ve : v=w+T^2*(V+T*(W+T*(H+T*(J+T*R)))))
    (low : 25*u^2+c*u+d+w=3*T^2)
    (eq : 25*z^2+c*z+d+v=K*T^6) :
    ∃ q P : ℕ, 0 < q ∧
      3+(50*u+c)*Z+V+T*W=T^2*q ∧
      q+(25*Z^2+H+T*J)=T^2*P := by
  let M := 3+(50*u+c)*Z+V+T*W
  let G := 25*Z^2+H+T*J
  have exp : M+T^2*(G+T^2*R)=T^2*(T^2*K) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < T^2)
    unfold M G
    rw [ze,ve] at eq
    linear_combination eq-low
  have dvdM : T^2 ∣ M := by
    have h : T^2 ∣ M+T^2*(G+T^2*R) := ⟨_,exp⟩
    exact div_part h
  obtain ⟨q,hq⟩ := dvdM
  rw [hq,← mul_add] at exp
  have t := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < T^2) exp
  rw [←add_assoc] at t
  have dvdG : T^2 ∣ q+G := by
    have h : T^2 ∣ q+G+T^2*R := ⟨_,t⟩
    exact div_part h
  obtain ⟨P,hP⟩ := dvdG
  unfold M at hq
  unfold G at hP
  refine ⟨q,P,?_,hq,hP⟩
  · by_contra! b
    rw [show q=0 by omega,mul_zero] at hq;omega

theorem packets (T v : ℕ) :
    v=v%T^2+T^2*(v/T^2%T+T*(v/T^3%T+T*(v/T^4%T+T*(v/T^5%T+T*(v/T^6))))) := by
  have col (k : ℕ) : v/T^k%T+T*(v/T^(k+1))=v/T^k := by
    rw [pow_succ,←Nat.div_div_eq_div_mul,Nat.mod_add_div]
  rw [col 5,col 4,col 3,col 2,Nat.mod_add_div]

theorem extract_small {w x i : ℕ} (d : Small w x) (k l : ℕ)
    (h : k*i+l ≤ w) : Small l (x/(10^i)^k%10^l) := by
  rw [←pow_mul,mul_comm i k]; exact cut d (k*i) l h

theorem start {n i z v k c d : ℕ} (hc : 13 ≤ c ∧ c ≤ 17) (hd : 2 ≤ d ∧ d ≤ 3) (hi : 0 < i) (lt : i < n)
    (dz : Small n z) (dv : Small (2*n-1) v)
    (e : 25*z^2+c*z+d+v=k*10^(2*n-1)) (b : z%10^(2*i) < 10^i) :
    let T := 10^i
    let u := z%T^2
    3*u+1=T ∧ 25*u^2+c*u+d+v%T^2=3*T^2 := by
  intro T u
  have pow : T^2=10^(2*i) := by unfold T;rw [←pow_mul,mul_comm i 2]
  have du : Small i (z%10^(2*i)) := by
    intro a ha
    rw [DecimalZeroBlock.column _ _ a (Nat.ModEq.of_dvd
      (show 10^(a+1) ∣ 10^(2*i) from pow_dvd_pow _ (by omega)) (Nat.mod_modEq z (10^(2*i))))]
    exact dz _ (by omega)
  have dw : Small (2*i) (v%10^(2*i)) := by
    simpa only [pow_zero,Nat.div_one] using cut dv 0 (2*i) (by omega)
  have p := Nat.mod_modEq z (10^(2*i))
  have same := (((p.pow 2).mul_left 25).add (p.mul_left c)).add_right d |>.add
    (Nat.mod_modEq v (10^(2*i)))
  have m : 10^(2*i) ∣ 25*z^2+c*z+d+v := by
    rw [e]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  unfold u
  rw [pow]
  exact DecimalZeroBlock.rigidity i _ _ c d hi b du (Nat.mod_lt _ (by positivity))
    dw hc.1 hc.2 hd.1 hd.2
    ((same.dvd_iff (dvd_refl _)).mpr m)


#print axioms stack
#print axioms start
end CarryStrip
