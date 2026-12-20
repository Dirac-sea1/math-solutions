import FirstStrip
import TwoPhases

/-!
# Unconditional two-stream windows

At target height 8w, the windows are lifted through all levels where the
preceding plateau endpoint is large enough. Only the two smallest starts
need an extra margin and a longer initial window.
-/

namespace BookerAlkanOffsets

def margin (k w : ℕ) : ℕ := if k = 0 then 2*w else w

def Window (k w : ℕ) : Prop :=
  ∃ u : ℕ, (8*w+1)*M k+margin k w ≤ u ∧ u+2*margin k w ≤ (8*w+2)*M k ∧
    ∀ t, u ≤ t → t < u+2*margin k w →
      Good k (t/(8*w)) ∧ Good k (t/(8*w+1))

theorem base_window (w : ℕ) (hw : w = 2 ∨ w = 4) : Window 0 w := by
  rcases hw with rfl|rfl
  · refine ⟨512, by decide, by decide, ?_⟩
    intro t lo hi
    change t < 512+2*4 at hi
    constructor <;> apply good_base <;> omega
  · refine ⟨965, by decide, by decide, ?_⟩
    intro t lo hi
    change t < 965+2*8 at hi
    constructor <;> apply good_base <;> omega

theorem first_two_blocks (k x : ℕ)
    (lo : M (k+1)-1 ≤ x) (hi : x < M (k+1)-1+2*(2*P k))
    (phase : x%3 ≠ (M (k+1)-1)%3) : Good (k+1) x := by
  have hp := P_ge k
  have hm := M_ge k
  rw [M, Nat.add_sub_cancel] at lo hi
  apply good_step k x _ _ phase
  · rw [Nat.add_mul,one_mul]
    omega
  · have l : M k ≤ x/(2*P k) := (Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [Nat.mul_comm]; exact lo)
    have u : x/(2*P k) < M k+2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rw [Nat.add_mul, Nat.mul_comm (M k)]; exact hi)
    exact initial_pair k _ (by omega)

private lemma first_range (k w t d : ℕ) (hw : 2 ≤ w) (low : M k < 4*w)
    (hd : d = 8*w ∨ d = 8*w+1)
    (tl : (8*w+1)*M (k+1) ≤ t) (tu : t < (8*w+2)*M (k+1))
    (phase : (t/d)%3 ≠ (M (k+1)-1)%3) : Good (k+1) (t/d) := by
  have hp := P_ge k
  have mm : M (k+1) ≤ 2*P k*(4*w) := by
    rw [M]
    nlinarith [Nat.mul_le_mul_left (2*P k) (show M k+1 ≤ 4*w by omega)]
  have pos : 0 < d := by omega
  apply first_two_blocks k _ _ _ phase
  · apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    exact le_trans (Nat.mul_le_mul (by omega : d ≤ 8*w+1) (Nat.sub_le _ _)) tl
  · apply (Nat.div_lt_iff_lt_mul pos).mpr
    have e : M (k+1) ≤ M (k+1)-1+2*(2*P k)-2*P k := by omega
    have mid : (8*w+2)*M (k+1) ≤ (M (k+1)+2*P k)*(8*w) := by nlinarith
    exact tu.trans_le (mid.trans (Nat.mul_le_mul (by omega) (by omega)))

theorem first_window (k w : ℕ) (hw : 2 ≤ w) (low : M k < 4*w)
    (high : 4*w ≤ M (k+1)) : Window (k+1) w := by
  let m := M (k+1)
  change 4*w ≤ m at high
  have hm : 1 ≤ m := by omega
  have assemble (u : ℕ) (hl : w ≤ u) (hu : u+2*w ≤ m)
      (ph : ∀ t, (8*w+1)*m+u ≤ t → t < (8*w+1)*m+u+2*w →
        (t/(8*w))%3 ≠ (m-1)%3 ∧ (t/(8*w+1))%3 ≠ (m-1)%3) :
      Window (k+1) w := by
    have bound : (8*w+1)*m+u+2*w ≤ (8*w+2)*m := by nlinarith
    refine ⟨(8*w+1)*m+u,?_,bound,?_⟩
    · change (8*w+1)*m+w ≤ _
      omega
    intro t tl th
    change t < (8*w+1)*m+u+2*w at th
    have tl' : (8*w+1)*m ≤ t := by omega
    have th' := th.trans_le bound
    exact ⟨first_range k w t _ hw low (.inl rfl) tl' th' (ph t tl th).1,
      first_range k w t _ hw low (.inr rfl) tl' th' (ph t tl th).2⟩
  by_cases sm : m ≤ 13*w
  · apply assemble w le_rfl (by omega)
    intro t tl th
    have y : t/(8*w+1) = m := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    have xl : m ≤ t/(8*w) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    have xh : t/(8*w) < m+2 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
    omega
  by_cases med : m ≤ 27*w
  · apply assemble (11*w) (by omega) (by omega)
    intro t tl th
    have y : t/(8*w+1) = m+1 := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    have xl : m+3 ≤ t/(8*w) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    have xh : t/(8*w) < m+5 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
    omega
  obtain ⟨u,hl,hu,ph⟩ := two_phases w ((8*w+1)*m+w) (m-1) hw
  apply assemble (u-(8*w+1)*m) (by omega) (by omega)
  rwa [Nat.add_sub_of_le (show (8*w+1)*m ≤ u by omega)]

private lemma lift_range (k w t d : ℕ) (hw : 2 ≤ w)
    (size : 2*P (k+1) ≤ 8*w) (hd : d = 8*w ∨ d = 8*w+1)
    (tu : t < (8*w+2)*M k*(2*P k))
    (h : Good k (t/(2*P k)/d))
    (phase : (t/d)%3 ≠ (M (k+1)-1)%3) : Good (k+1) (t/d) := by
  rw [P_succ] at size
  apply good_step k _ _ _ phase
  · apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
    have mid : (8*w+2)*(2*P k) ≤ (2*P k+1)*d := by
      nlinarith [Nat.mul_le_mul_left (2*P k+1) (show 8*w ≤ d by omega)]
    apply tu.trans_le
    nlinarith only [Nat.mul_le_mul_right (M k) mid]
  · rw [Nat.div_div_eq_div_mul, Nat.mul_comm d, ← Nat.div_div_eq_div_mul]
    exact h

theorem lift_window (k w : ℕ) (hw : 2 ≤ w) (size : 2*P (k+1) ≤ 8*w)
    (prevWindow : Window k w) : Window (k+1) w := by
  obtain ⟨u,ulo,uhi,good⟩ := prevWindow
  have length : 16*w ≤ margin k w * (2*P k) := by
    cases k with
    | zero => simp [margin, P]; omega
    | succ j =>
      rw [P_succ, margin, if_neg (Nat.succ_ne_zero _)]
      nlinarith [P_ge j]
  obtain ⟨v,vl,vh,ph⟩ := two_phases w (u*(2*P k)) (M (k+1)-1) hw
  have hp := P_ge k
  have vhi : v+2*w ≤ (u+2*margin k w)*(2*P k) := by nlinarith
  have cap := vhi.trans (Nat.mul_le_mul_right _ uhi)
  refine ⟨v,?_,?_,?_⟩
  · rw [M, show margin (k+1) w = w by rfl]
    nlinarith only [vl, length, hw, Nat.mul_le_mul_right (2*P k) ulo]
  · rw [M, show margin (k+1) w = w by rfl]
    nlinarith
  intro t tl th
  change t < v+2*w at th
  have ql := (Nat.le_div_iff_mul_le (show 0 < 2*P k by omega)).mpr (vl.trans tl)
  have qh := (Nat.div_lt_iff_lt_mul (show 0 < 2*P k by omega)).mpr (th.trans_le vhi)
  obtain ⟨g,g'⟩ := good _ ql qh
  exact ⟨lift_range k w t _ hw size (.inl rfl) (th.trans_le cap) g (ph t tl th).1,
    lift_range k w t _ hw size (.inr rfl) (th.trans_le cap) g' (ph t tl th).2⟩

theorem all_windows (k w : ℕ) (hw : w = 2 ∨ w = 4 ∨ 8 ≤ w)
    (size : 2*P k ≤ 8*w) (start : 4*w ≤ M k) : Window k w := by
  induction k with
  | zero =>
    rw [M] at start
    exact base_window w (by omega)
  | succ k ih =>
    by_cases h : M k < 4*w
    · exact first_window k w (by omega) h start
    · apply lift_window k w (by omega) size
      rw [P_succ] at size
      exact ih (by omega) (by omega)

end BookerAlkanOffsets
