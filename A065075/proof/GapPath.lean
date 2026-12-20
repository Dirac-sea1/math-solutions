import GapCuts

/-!
# Path bounds and the phase at one time for A065075

Each parameter D in the chosen congruence class uses the same offset e.
The comparison with the affine positions e+j*m is independent of the
particular occurrence of this offset in the original orbit.
-/

namespace A065075Gap
open A065075Rank OMA.S_oeis_a065075

structure Scale (k m e : ℕ) : Prop where
  large : 100≤k
  lower : 10^(k-1)≤ m
  upper : m<10^k
  offset : e<10^(3*k)

def err (k : ℕ) := 500*k*k

def digits (k : ℕ) := Nat.clog 10 (2*k+1)

def base (k : ℕ) := 3*digits k+4

def score (D e i : ℕ) := D+digitSum (blockPoint D e i)

variable {k m e D j : ℕ}

private theorem grows (k : ℕ) (hk : 10≤k) : 100000*k*k<10^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

theorem Scale.large_m (h : Scale k m e) : 10000*k*k< m := by
  have hk := h.large
  have hp := grows k (by omega)
  have hh := h.lower
  have heq : 10^k = 10^(k-1)*10 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤k)]
  rw [heq] at hp
  nlinarith

private theorem log_factor (a : ℕ) (ha : 2≤a) : 20*(a+1)≤10^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ]
    omega

theorem digits_bound (hk : 100≤k) : 1≤digits k ∧ 10*digits k≤k := by
  unfold digits
  have hh := Nat.pow_pred_clog_lt_self (b:=10) (x:=2*k+1) (by omega)
  rw [Nat.pred_eq_sub_one] at hh
  have hu := Nat.le_pow_clog (by decide : 1<10) (2*k+1)
  have hmin : 3≤Nat.clog 10 (2*k+1) := by
    by_contra! h
    have hn := Nat.pow_le_pow_right (by decide : 0<10)
      (show Nat.clog 10 (2*k+1)≤2 by omega)
    norm_num at hn
    omega
  have hx := log_factor (Nat.clog 10 (2*k+1)-1) (by omega)
  omega

theorem digits_power (k : ℕ) : 2*k<10^digits k :=
  Nat.le_pow_clog (by decide : 1<10) (2*k+1)

theorem err_bound (k : ℕ) : 2*(2*k)*err k < 10^base k := by
  unfold base err
  have hh := digits_power k
  rw [pow_add,Nat.mul_comm 3,pow_mul]
  have hd := Nat.pow_le_pow_left (show 2*k+1 ≤ 10^digits k by omega) 3
  norm_num
  nlinarith [Nat.zero_le (k^3)]

theorem err_small (hk : 100≤k) : 2*err k < 10^base k := by
  have h := err_bound k
  nlinarith [Nat.mul_le_mul_right (err k) (show 2≤2*(2*k) by omega)]

theorem Scale.ceiling (h : Scale k m e) (hj : j≤2*k) :
    e+j*m+err k < 10^(4*k) := by
  have hk := h.large
  have hp := grows k (by omega)
  have hs := h.upper
  have he := h.offset
  have hm := Nat.mul_le_mul hj hs.le
  rw [Nat.mul_comm 3 k,pow_mul] at he
  rw [Nat.mul_comm 4 k,pow_mul]
  unfold err
  set z := 10^k
  have hz : 100≤z := by nlinarith
  have h2 : 2*k≤z := by nlinarith
  have hu := Nat.mul_le_mul_right z h2
  have hv : 2*z^2≤z^3 := by nlinarith [Nat.mul_le_mul_right (z^2) hz]
  have hw := Nat.mul_le_mul_right (z^3) hz
  nlinarith

theorem Scale.line (h : Scale k m e) (hd : Near D m (100*k)) (hj : j≤2*k) :
    Near (blockPoint D e j) (e+j*m) (j*(136*k)) := by
  induction j with
  | zero => simp [Near,blockPoint]
  | succ j ih =>
    have hj' : j≤2*k := by omega
    have hprev := ih hj'
    have hu := h.ceiling hj'
    have hh : j*(136*k) ≤ err k := by
      unfold err
      nlinarith
    have hb := score_bound (q:=4*k)
      (show blockPoint D e j < 10^(4*k) by have := hprev.1; omega)
    rw [blockPoint, Nat.succ_mul, Nat.succ_mul]
    unfold Near at *
    omega

theorem Scale.near (h : Scale k m e) (hd : Near D m (100*k)) (hj : j≤2*k) :
    Near (blockPoint D e j) (e+j*m) (err k) := by
  have hh : j*(136*k) ≤ err k := by
    unfold err
    nlinarith
  have hp := h.line hd hj
  unfold Near at *
  omega

theorem Scale.inside (h : Scale k m e) (hd : Near D m (100*k)) (hj : j≤2*k) :
    blockPoint D e j < 10^(4*k) :=
  (h.near hd hj).1.trans_lt (h.ceiling hj)

theorem Scale.height (h : Scale k m e) (hd : Near D m (100*k)) (hj : j≤2*k) :
    digitSum (blockPoint D e j)≤36*k := by
  have := score_bound (h.inside hd hj)
  omega

theorem scale_phase (D e i : ℕ) :
    score D e i ≡ 2^i*(D+e) [MOD 9] := by
  have aux (j : ℕ) :
      (D+blockPoint D e j) ≡ score D e j [MOD 9] :=
    (Nat.modEq_nine_digits_sum _).add_left D
  induction i with
  | zero =>
    rw [pow_zero,one_mul]
    exact (aux 0).symm
  | succ i ih =>
    refine (aux (i+1)).symm.trans ?_
    rw [blockPoint,← Nat.add_assoc,pow_succ, Nat.mul_comm (2^i),mul_assoc]
    change D+blockPoint D e i+score D e i ≡ 2*(2^i*(D+e)) [MOD 9]
    rw [two_mul]
    exact ((aux i).trans ih).add ih

private theorem phase_cycle (a r : ℕ) (ha : a%3≠0) (hr : r%3≠0) :
    ∃ i<6, (2^i*a)%9=r%9 := by
  have h : ∀ u v : Fin 9, u.val%3≠0 → v.val%3≠0 →
      ∃ i : Fin 6, (2^i.val*u.val)%9=v.val := by decide
  obtain ⟨i,hi⟩ := h ⟨a%9,Nat.mod_lt _ (by decide)⟩
    ⟨r%9,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega)
  exact ⟨i.val,i.isLt,by simpa only [Nat.mul_mod_mod] using hi⟩

theorem same_phase (r : ℕ) (hk : 100≤k) (he : (10+e)%3≠0) (hr : r%3≠0) :
    ∃ n, k≤n ∧ n≤2*k ∧ ∀ a, a%9=1 → score a e n % 9 = r%9 := by
  have ha : (2^k*(10+e))%3≠0 := by
    clear hk
    induction k with
    | zero => simpa
    | succ i ih =>
      rw [pow_succ,Nat.mul_comm (2^i),mul_assoc]
      omega
  obtain ⟨i,hi,hj⟩ := phase_cycle _ r ha hr
  refine ⟨i+k,by omega,by omega,?_⟩
  intro a h
  have hu : (a+e) ≡ (10+e) [MOD 9] := by unfold Nat.ModEq; omega
  have hh := (scale_phase a e (i+k)).trans (hu.mul_left _)
  rw [pow_add,mul_assoc] at hh
  exact hh.trans hj

#print axioms Scale.large_m
#print axioms digits_bound
#print axioms same_phase
#print axioms Scale.near
#print axioms Scale.ceiling
#print axioms err_bound
end A065075Gap
