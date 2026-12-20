import Plateau

/-!
# A sufficient condition for repeating an internal plateau

All index bounds refer to the registered A335898 sequence.  The first
threshold U controls a lower bound d and the second threshold l controls
the plateau. The exclusive endpoint is r. The anchor value P k comes from
the dyadic bands, based on the extension argument of connoranderson.
-/

namespace BookerAlkanOffsets

open OMA.S_oeis_a335898

theorem prefix_bound (k n : ℕ) (hn : n < M k) : a n ≤ P k := by
  induction k with
  | zero =>
    rw [M] at hn
    by_cases h : n < 3
    · interval_cases n <;> decide
    exact ((bands 0).past n (Nat.le_of_not_gt h) hn).2
  | succ k ih =>
    by_cases h : L k ≤ n
    · exact ((bands (k+1)).past n h hn).2
    have := (bands k).hlm
    rw [P_succ]
    exact (ih (by omega)).trans (by omega)

structure Barrier (k v d u l r : ℕ) : Prop where
  lower : P k ≤ v
  upper : v ≤ 2*P k
  dpos : 1 ≤ d
  dlt : d < v
  start : L k < u
  middle : u ≤ l
  stop : l < r
  cap : r ≤ M (k+1)
  enter : 2*v*u+2 ≤ 2*P k*r
  lock : 2*v*l+2 ≤ 2*d*r
  before : ∀ n, n < r → a n ≤ v
  bound : ∀ n, u ≤ n → n < r → d ≤ a n
  plateau : ∀ n, l ≤ n → n < r → a n = v

variable {k v d u l r : ℕ}

lemma Barrier.next_cap (B : Barrier k v d u l r) :
    2*v*r+1 ≤ M (k+1+1) := by
  rw [M,P_succ]
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ B.upper) B.cap) 1

lemma Barrier.next_start (B : Barrier k v d u l r) :
    L (k+1) ≤ 2*v*u := by
  rw [L]
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 B.lower) (show L k+1 ≤ u from B.start)
  nlinarith [P_ge k]

/-- Only the previous upper bound and the dyadic anchor are needed up to
the first threshold. -/
lemma Barrier.early (B : Barrier k v d u l r) (n : ℕ) (hn : n ≤ 2*v*u+2) :
    a n ≤ 2*v := by
  by_cases old : n < M (k+1)
  · have := prefix_bound _ _ old
    rw [P_succ] at this
    exact this.trans (Nat.mul_le_mul_left _ B.lower)
  have hp := P_ge (k+1)
  have hm := M_ge (k+1)
  have hs := (bands (k+1)).hlm
  have he := B.enter
  have cap := B.next_cap
  have floor := B.lower
  have samples (j : ℕ) (jl : n ≤ j+2) (jh : j < n) : b j ≤ v := by
    have lo : L (k+1) ≤ j := by omega
    have hi : j ≤ 2*P (k+1)*M (k+1) := by
      rw [M] at cap
      have := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 floor)
      omega
    have h := ((bands (k+1)).extend j lo hi).1
    rw [P_succ] at h
    apply B.before
    apply (Nat.div_lt_iff_lt_mul (show 0 < a j by have := P_ge k; omega)).mpr
    rw [Nat.mul_comm r]
    exact (jh.trans_le (hn.trans he)).trans_le (Nat.mul_le_mul_right r h)
  have eq := sum_pair (show 1 ≤ n-2 by omega)
  rw [Nat.sub_add_cancel (show 2 ≤ n by omega)] at eq
  have := samples (n-2) (by omega) (by omega)
  have := samples (n-2+1) (by omega) (by omega)
  omega

theorem Barrier.extend (B : Barrier k v d u l r) :
    ∀ n, n ≤ 2*v*r →
      a n ≤ 2*v ∧ (2*v*u+2 ≤ n → 2*d ≤ a n) ∧ (2*v*l+2 ≤ n → a n = 2*v) := by
  have hp := P_ge k
  have lower := B.lower
  have mid := Nat.mul_le_mul_left (2*v) B.middle
  have lock := B.lock
  have enter := B.enter
  have start := B.next_start
  have endcap := B.next_cap
  rw [M] at endcap
  have hu : 1 ≤ u := (bands k).hd.trans ((bands k).hdl.trans B.start.le)
  have upos : 2 ≤ 2*v*u := by nlinarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro cap
    by_cases low : n < 2*v*u+2
    · exact ⟨B.early _ (by omega), by omega, by omega⟩
    have sample (j : ℕ) (jl : n ≤ j+2) (jh : j < n) :
        d ≤ b j ∧ b j ≤ v ∧ (2*v*l+2 ≤ n → b j = v) := by
      obtain ⟨a1,a2,a3⟩ := ih j jh (by omega)
      have aj : 0 < a j := (BookerAlkan.basic j).2.1 (by omega)
      have left : u ≤ j/a j := by
        apply (Nat.le_div_iff_mul_le aj).mpr
        rw [Nat.mul_comm u]
        exact (Nat.mul_le_mul_right u a1).trans (by omega)
      have right : j/a j < r := by
        apply (Nat.div_lt_iff_lt_mul aj).mpr
        rw [Nat.mul_comm r]
        by_cases done : 2*v*l+2 ≤ j
        · rw [a3 done]
          omega
        by_cases entered : 2*v*u+2 ≤ j
        · exact (show j < 2*d*r by omega).trans_le (Nat.mul_le_mul_right r (a2 entered))
        have lo : L (k+1) ≤ j := by omega
        have h := ((bands (k+1)).extend j lo (by omega)).1
        rw [P_succ] at h
        exact (show j < 2*P k*r by omega).trans_le (Nat.mul_le_mul_right r h)
      refine ⟨B.bound _ left right,B.before _ right,fun hn => B.plateau _ ?_ right⟩
      apply (Nat.le_div_iff_mul_le aj).mpr
      rw [Nat.mul_comm l]
      exact (Nat.mul_le_mul_right l a1).trans (by omega)
    have eq := sum_pair (show 1 ≤ n-2 by omega)
    rw [Nat.sub_add_cancel (show 2 ≤ n by omega)] at eq
    obtain ⟨h0,h1,h2⟩ := sample (n-2) (by omega) (by omega)
    obtain ⟨g0,g1,g2⟩ := sample (n-2+1) (by omega) (by omega)
    exact ⟨by omega,by omega,fun h => by rw [eq,h2 h,g2 h]; omega⟩

end BookerAlkanOffsets
