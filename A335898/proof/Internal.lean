import Barrier

/-!
# A scaled plateau in the interior of the dyadic interval

Starting from the plateau of height six on [42,54], a drop of exactly
one after the plateau repeats at every doubling. Unlike the constructions
near powers of two, the normalized heights of these terms approach 3/2.
-/

namespace BookerAlkanOffsets

open OMA.S_oeis_a335898

variable {k v d u l r : ℕ}

private lemma scale_threshold (v x y r : ℕ) (pos : 1 ≤ y)
    (h : 2*v*x+2 ≤ 2*y*r) :
    2*(2*v)*(2*v*x+2)+2 ≤ 2*(2*y)*(2*v*r+1) := by
  nlinarith only [pos, Nat.mul_le_mul_left (4*v) h]

lemma Barrier.next (B : Barrier k v d u l r) :
    Barrier (k+1) (2*v) (2*d) (2*v*u+2) (2*v*l+2) (2*v*r+1) := by
  have hp := P_ge k
  have vl := B.lower
  have vh := B.upper
  have dl := B.dpos
  have dh := B.dlt
  have hlock := B.lock
  have sm := B.next_start
  have hmid := Nat.mul_le_mul_left (2*v) B.middle
  refine ⟨by rw [P_succ]; omega,by rw [P_succ]; omega,by omega,by omega,by omega,
    by omega,?_,B.next_cap,?_,?_,?_,?_,?_⟩
  · have := Nat.mul_le_mul_right r (show 2*d ≤ 2*v by omega)
    omega
  · rw [P_succ]
    exact scale_threshold v u _ r (by omega) B.enter
  · exact scale_threshold v l _ r dl B.lock
  · exact fun n hn => (B.extend n (by omega)).1
  · exact fun n hl hh => (B.extend n (by omega)).2.1 hl
  · exact fun n hl hh => (B.extend n (by omega)).2.2 hl

theorem Barrier.endpoint (B : Barrier k v d u l r) :
    a (2*v*r+1) = v+a r := by
  have hp := P_ge k
  have hv := B.lower
  have hr : 0 < r := Nat.zero_lt_of_lt B.stop
  have hlock := B.lock
  have e : 2*v*l+2 ≤ 2*v*r-1 := by
    have := Nat.mul_lt_mul_of_pos_right (show 2*d < 2*v by have := B.dlt; omega) hr
    omega
  have pos : 1 ≤ 2*v*r-1 := by omega
  have last := B.next.plateau (2*v*r) (by omega) (by omega)
  have pen := B.next.plateau (2*v*r-1) e (by omega)
  have recu := sum_pair pos
  rw [show 2*v*r-1+2=2*v*r+1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ 2*v*r)] at recu
  have q1 : (2*v*r-1)/(2*v) = r-1 := by
    apply Nat.div_eq_of_lt_le
    · have eq : (r-1)*(2*v)+2*v=2*v*r := by
        rw [← Nat.succ_mul, show (r-1).succ = r by omega, Nat.mul_comm r]
      omega
    · rw [Nat.sub_add_cancel hr, Nat.mul_comm r]
      omega
  have q2 : (2*v*r)/(2*v) = r := Nat.mul_div_cancel_left r (by omega)
  unfold b at recu
  rw [pen,last,q1,q2,B.plateau (r-1) (by have := B.stop; omega) (by omega)] at recu
  exact recu

set_option maxRecDepth 8192 in
lemma seed_six : Barrier 0 6 5 35 42 55 ∧ a 55+1=6 := by
  refine ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,?_,?_,?_⟩,by decide +kernel⟩
  · intro n hn
    interval_cases n <;> decide +kernel
  · intro n hl hn
    interval_cases n <;> decide +kernel
  · intro n hl hn
    interval_cases n <;> decide +kernel

theorem scaled_six (k : ℕ) :
    ∃ u l r, Barrier k (6*2^k) (5*2^k) u l r ∧ a r+1 = 6*2^k := by
  induction k with
  | zero => exact ⟨35,42,55,seed_six⟩
  | succ k ih =>
    obtain ⟨u,l,r,B,h⟩ := ih
    rw [show 6*2^(k+1)=2*(6*2^k) by rw [pow_succ]; ring,
        show 5*2^(k+1)=2*(5*2^k) by rw [pow_succ]; ring]
    refine ⟨_,_,_,B.next,?_⟩
    rw [B.endpoint]
    omega

/-- Every internal height in this family is immediately followed by its predecessor. -/
theorem internal_drop (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = 3*2^k ∧ a (n+1)+1 = 3*2^k := by
  cases k with
  | zero => exact ⟨8,by decide +kernel⟩
  | succ k =>
    obtain ⟨u,l,r,B,h⟩ := scaled_six k
    have := B.stop
    have := B.middle
    have := B.start
    rw [show 3*2^(k+1)=6*2^k by rw [pow_succ]; ring]
    refine ⟨r-1,by omega,B.plateau _ (by omega) (by omega),?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)]

end BookerAlkanOffsets
