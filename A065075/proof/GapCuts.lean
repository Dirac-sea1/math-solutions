import ReachableRanks

/-!
# Decimal boundary estimates for A065075

The high carry in the last position controls earlier carries, with at most
one exception. Divisibility is applied at a prime that does not divide the
high part after the full string of zeros has been removed.
-/

namespace A065075Gap
open A065075Exit OMA.S_oeis_a065075

def Near (x y t : ℕ) : Prop := x≤y+t ∧ y≤x+t

theorem Near.symm {x y t : ℕ} (h : Near x y t) : Near y x t := ⟨h.2,h.1⟩

theorem Near.combine {x y z t : ℕ} (h : Near x y t) (g : Near z y t) :
    Near x z (2*t) := by
  unfold Near at *
  omega

def HasCut (e m t j q : ℕ) : Prop := ∃ z, Near (z*10^q) (e+j*m) t

private theorem prime_factor {z a l : ℕ} (hz : ¬ 10 ∣ z) (ha : 0<a)
    (hs : a<10^l) : ¬ 10^(4*l) ∣ a*z := by
  intro hd
  have aux (p : ℕ) (hp : p.Prime) (ht : p ∣ 10) (hx : ¬ p ∣ z) : False := by
    have hu := (hp.coprime_pow_of_not_dvd (m:=4*l) hx).symm
    have hdiv : p^(4*l) ∣ a :=
      hu.dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd ht (4*l)).trans hd)
    have hlow : 10^l ≤ p^(4*l) := by
      rw [pow_mul]
      have h2 := hp.two_le
      exact Nat.pow_le_pow_left (by nlinarith [Nat.pow_le_pow_left h2 4]) _
    exact (not_lt.mpr (hlow.trans (Nat.le_of_dvd ha hdiv))) hs
  by_cases h2 : 2 ∣ z
  · exact aux 5 (by decide) (by decide)
      (fun h5 => hz ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5))
  · exact aux 2 (by decide) (by decide) h2

private theorem close_multiple {u v R t : ℕ} (hr : t<R)
    (h : Near (u*R) (v*R) t) : u=v := by
  unfold Near at h
  rcases lt_trichotomy u v with hlt|heq|hgt
  · have := Nat.mul_le_mul_right R (show u+1≤v by omega)
    rw [add_mul,one_mul] at this
    omega
  · exact heq
  · have := Nat.mul_le_mul_right R (show v+1≤u by omega)
    rw [add_mul,one_mul] at this
    omega

private theorem three_points {e m i a d R t x y z : ℕ}
    (hr : 2*(i+a+d)*t<R)
    (h1 : Near (x*R) (e+i*m) t)
    (h2 : Near (y*R) (e+(i+a)*m) t)
    (h3 : Near (z*R) (e+(i+a+d)*m) t) :
    a*z+d*x=(a+d)*y := by
  apply close_multiple hr
  unfold Near at *
  have ha := Nat.mul_le_mul_left a h3.1
  have hb := Nat.mul_le_mul_left d h1.1
  have hc := Nat.mul_le_mul_left (a+d) h2.2
  have ha' := Nat.mul_le_mul_left a h3.2
  have hb' := Nat.mul_le_mul_left d h1.2
  have hc' := Nat.mul_le_mul_left (a+d) h2.1
  constructor <;> nlinarith only [ha,hb,hc,ha',hb',hc',Nat.zero_le (i*t)]

private theorem cut_pair_lt {e m n t q z l i j : ℕ}
    (hr : 2*n*t<10^q) (hn : n<10^l)
    (hc : Near (z*10^q) (e+n*m) t) (hz : ¬10 ∣ z)
    (hi : i<j) (hj : j<n)
    (h1 : HasCut e m t i (q+4*l)) (h2 : HasCut e m t j (q+4*l)) : False := by
  obtain ⟨x,hx⟩ := h1
  obtain ⟨y,hy⟩ := h2
  rw [Nat.add_comm q, pow_add, ← mul_assoc] at hx hy
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hi.le
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hj.le
  subst j n
  have heq := three_points hr hx hy hc
  apply prime_factor (a:=a) hz (by omega) (by omega : a<10^l)
  have hx' : 10^(4*l) ∣ d*(x*10^(4*l)) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hy' : 10^(4*l) ∣ (a+d)*(y*10^(4*l)) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  rw [← heq] at hy'
  exact (Nat.dvd_add_iff_left hx').mpr hy'

theorem cut_unique {e m n t q z l i j : ℕ}
    (hr : 2*n*t<10^q) (hn : n<10^l)
    (hc : Near (z*10^q) (e+n*m) t) (hz : ¬10 ∣ z)
    (hi : i<n) (hj : j<n)
    (h1 : HasCut e m t i (q+4*l)) (h2 : HasCut e m t j (q+4*l)) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (cut_pair_lt hr hn hc hz h hj h1 h2).elim
  · exact h
  · exact (cut_pair_lt hr hn hc hz h hi h2 h1).elim

private theorem strip (x : ℕ) (hx : 0<x) : ∃ a z, ¬10 ∣ z ∧ x=z*10^a := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases ht : 10 ∣ x
    · obtain ⟨b,rfl⟩ := ht
      obtain ⟨a,z,hz,hb⟩ := ih b (by omega) (by omega)
      refine ⟨a+1,z,hz,?_⟩
      rw [hb,pow_succ]
      ring
    · exact ⟨0,x,ht,by simp⟩

theorem cut_power {e m t n b : ℕ} (hbig : t<e+n*m) (hc : HasCut e m t n b) :
    ∃ a z, ¬10 ∣ z ∧ Near (z*10^(b+a)) (e+n*m) t := by
  obtain ⟨x,hx⟩ := hc
  have hx' : 0<x := by
    by_contra! h
    have := hx.2
    rw [show x=0 by omega,zero_mul] at this
    omega
  obtain ⟨a,z,hz,he⟩ := strip x hx'
  refine ⟨a,z,hz,?_⟩
  rw [he, mul_assoc, ← pow_add, Nat.add_comm a b] at hx
  exact hx

theorem score_bound {x q : ℕ} (hx : x<10^q) : digitSum x≤9*q := by
  induction q generalizing x with
  | zero =>
    have hz : x=0 := by simpa using hx
    simp [hz,digitSum]
  | succ q ih =>
    by_cases hz : x=0
    · simp [hz,digitSum]
    rw [pow_succ] at hx
    have hb := ih ((Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr hx)
    unfold digitSum at hb ⊢
    rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero hz),List.sum_cons]
    omega

theorem split_score {x q : ℕ} :
    digitSum x = digitSum (x/10^q)+digitSum (x%10^q) := by
  have ht : x%10^q < 10^q := Nat.mod_lt _ (by positivity)
  have := concat (x/10^q) (x%10^q) q ht
  rw [mul_comm,Nat.div_add_mod] at this
  exact this

private theorem cross_cut {e m j t x y q : ℕ}
    (hx : Near x (e+j*m) t) (hy : Near y (e+j*m) t)
    (hlt : x/10^q < y/10^q) : HasCut e m t j q := by
  have hh : x < y/10^q * 10^q := (Nat.div_lt_iff_lt_mul (by positivity)).mp hlt
  have := Nat.div_mul_le_self y (10^q)
  refine ⟨y/10^q,?_⟩
  unfold Near at *
  omega

theorem no_cut {e m j t x y q : ℕ}
    (hx : Near x (e+j*m) t) (hy : Near y (e+j*m) t)
    (hc : ¬ HasCut e m t j q) : x/10^q=y/10^q := by
  rcases lt_trichotomy (x/10^q) (y/10^q) with h|h|h
  · exact (hc (cross_cut hx hy h)).elim
  · exact h
  · exact (hc (cross_cut hy hx h)).elim

theorem no_cut_score {e m j t x y q : ℕ}
    (hx : Near x (e+j*m) t) (hy : Near y (e+j*m) t)
    (hc : ¬ HasCut e m t j q) : digitSum x≤digitSum y+9*q := by
  rw [split_score (x:=x) (q:=q),split_score (x:=y) (q:=q),no_cut hx hy hc]
  have := score_bound (Nat.mod_lt x (show 0<10^q by positivity))
  omega

private theorem nines (a : ℕ) : digitSum (10^a-1)=9*a := by
  induction a with
  | zero => decide
  | succ a ih =>
    have ha : 0<10^a := by positivity
    rw [show 10^(a+1)-1=(10^a-1)*10^1+9 by rw [pow_succ]; omega,
        concat _ _ _ (by decide),ih]
    have hd : digitSum 9=9 := by decide
    omega

theorem last_digit {z : ℕ} (hz : ¬10 ∣ z) : digitSum (z-1)+1=digitSum z := by
  have hn : z%10 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hz
  have small (x : ℕ) (h : x<10) : digitSum x=x := by
    by_cases hx : x=0
    · simp [hx,digitSum]
    unfold digitSum
    rw [Nat.digits_def' (by decide : 1<10) (by omega : 0<x),
      Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]
    simp
  have h0 : z/10*10^1+z%10=z := by rw [pow_one,mul_comm,Nat.div_add_mod]
  have h1 : z-1=z/10*10^1+(z%10-1) := by omega
  have h2 := concat (z/10) (z%10) 1 (by omega)
  rw [h0, small (z%10) (by omega)] at h2
  rw [h1, concat _ _ _ (by omega), small (z%10-1) (by omega)]
  omega

theorem above_cut {x z b a : ℕ}
    (h1 : z*10^(b+a)≤x) (h2 : x<z*10^(b+a)+10^b) :
    digitSum z ≤ digitSum x ∧ digitSum x≤digitSum z+9*b := by
  let r := x-z*10^(b+a)
  have hr : r<10^b := by unfold r; omega
  have he : x=z*10^(b+a)+r := by unfold r; omega
  have hs := concat z r (b+a) (hr.trans_le
    (Nat.pow_le_pow_right (by decide : 0<10) (by omega)))
  rw [← he] at hs
  have := score_bound hr
  omega

theorem below_cut {x z b a : ℕ}
    (h1 : x<z*10^(b+a)) (h2 : z*10^(b+a)≤x+10^b) :
    digitSum (z-1)+9*a ≤ digitSum x ∧ digitSum x≤digitSum (z-1)+9*a+9*b := by
  have hz : 0<z := by
    by_contra! h
    rw [show z=0 by omega,zero_mul] at h1
    omega
  let r := x+10^b-z*10^(b+a)
  have hr : r<10^b := by unfold r; omega
  have hh : z*10^(b+a)=(z-1)*10^(b+a)+(10^a-1)*10^b+10^b := by
    have ha : 0<10^a := by positivity
    rw [pow_add]
    nth_rw 1 [show z=z-1+1 by omega]
    have hd := Nat.sub_add_cancel (show 1≤10^a by omega)
    calc
      _ = (z-1)*(10^b*10^a)+((10^a-1)+1)*10^b := by rw [hd]; ring
      _ = _ := by ring
  have he : x=(z-1)*10^(b+a)+((10^a-1)*10^b+r) := by unfold r; omega
  have hsmall : (10^a-1)*10^b+r < 10^(b+a) := by
    have ha : 0<10^a := by positivity
    have heq : 10^(b+a)=(10^a-1)*10^b+10^b := by
      rw [Nat.add_comm b a,pow_add]
      calc
        _ = (10^a-1+1)*10^b := by rw [Nat.sub_add_cancel (show 1≤10^a by omega)]
        _ = _ := by ring
    omega
  have hscore := score_bound hr
  rw [he,concat _ _ _ hsmall,concat _ _ _ hr,nines]
  omega

#print axioms cut_unique
#print axioms cut_power
#print axioms no_cut_score
#print axioms last_digit
#print axioms below_cut
#print axioms above_cut
end A065075Gap
