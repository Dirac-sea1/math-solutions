import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous near returns of powers of two using an integer coloring. -/

namespace FourRun

private def color (n b : ℕ) : ℕ :=
  100000 * 2^n / b^(Nat.log b (2^n))

private theorem color_ineq (n b : ℕ) (hb : 1 < b) :
    100000 ≤ color n b ∧ color n b < 100000*b := by
  have hp : 0 < b^(Nat.log b (2^n)) := by positivity
  constructor
  · apply (Nat.le_div_iff_mul_le hp).mpr
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by positivity))
  · apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [mul_assoc, ← pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self hb _) (by decide)

private theorem close_ratio {X Y A B z : ℕ} (hy : 0 < Y) (hz : 100000 ≤ z)
    (h₁ : X / Y = z) (h₂ : X*A / (Y*B) = z) (hb : 0 < B) :
    99999*B < 100000*A ∧ 100000*A < 100001*B := by
  have hyb : 0 < Y*B := Nat.mul_pos hy hb
  have h₃ : z*Y ≤ X := (Nat.le_div_iff_mul_le hy).mp h₁.ge
  have h₄ : X < (z+1)*Y := (Nat.div_lt_iff_lt_mul hy).mp (by omega)
  have h₅ : z*(Y*B) ≤ X*A := (Nat.le_div_iff_mul_le hyb).mp h₂.ge
  have h₆ : X*A < (z+1)*(Y*B) := (Nat.div_lt_iff_lt_mul hyb).mp (by omega)
  have ha : 0 < A := Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (Nat.mul_pos (by omega : 0<z) hyb) h₅)
  have s : z*A < (z+1)*B := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le Y)
    calc
      _ = z*Y*A := by ring
      _ ≤ X*A := Nat.mul_le_mul_right A h₃
      _ < _ := h₆
      _ = _ := by ring
  have t : z*B < (z+1)*A := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le Y)
    calc
      _ = z*(Y*B) := by ring
      _ ≤ X*A := h₅
      _ < _ := Nat.mul_lt_mul_of_pos_right h₄ ha
      _ = _ := by ring
  rw [Nat.add_mul, Nat.one_mul] at s t
  rcases le_total A B with h|h
  · have r := Nat.mul_le_mul_right (B-A) hz
    rw [Nat.mul_sub, Nat.mul_sub] at r
    omega
  · have r := Nat.mul_le_mul_right (A-B) hz
    rw [Nat.mul_sub, Nat.mul_sub] at r
    omega

private theorem transfer {i j b : ℕ} (h : i < j) (hb : 1 < b)
    (eq : color i b = color j b) :
    ∃ e : ℕ, 0 < e ∧ 99999*b^e < 100000*2^(j-i) ∧ 100000*2^(j-i) < 100001*b^e := by
  let e := Nat.log b (2^j) - Nat.log b (2^i)
  have y : 0 < b^(Nat.log b (2^i)) := by positivity
  have he : Nat.log b (2^i) ≤ Nat.log b (2^j) :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by decide) h.le)
  have e1 : 100000 * 2^i * 2^(j-i) / (b^(Nat.log b (2^i))*b^e) = color i b := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le h.le, ← pow_add,
      show Nat.log b (2^i)+e=Nat.log b (2^j) from Nat.add_sub_of_le he]
    exact eq.symm
  have r := close_ratio y (color_ineq i b hb).1 rfl e1 (by positivity)
  refine ⟨e, ?_, r⟩
  by_contra! h0
  have small := r.2
  rw [show e = 0 by omega, pow_zero] at small
  have big : 2^1 ≤ (2:ℕ)^(j-i) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem simultaneous (N : ℕ) :
    ∃ M : ℕ, N < M ∧ 60 ∣ M ∧ ∀ b : ℕ, 2 ≤ b → b ≤ 11 →
      ∃ e : ℕ, 0 < e ∧ 99999*b^e < 100000*2^M ∧ 100000*2^M < 100001*b^e := by
  let t := 60 * (N+1)
  let f : ℕ → Fin 10 → Fin 1100000 :=
    fun i b => ⟨color (t*i) (b.val+2),
      (color_ineq (t*i) (b.val+2) (by omega)).2.trans_le (by omega)⟩
  obtain ⟨i,j,hij,hf⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨x,y,h,e⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne h with r|r
    · exact ⟨x,y,r,e⟩
    · exact ⟨y,x,r,e.symm⟩
  have ht : 0 < t := by unfold t; omega
  have h : t*i < t*j := Nat.mul_lt_mul_of_pos_left hij ht
  refine ⟨t*j-t*i, ?_, ?_, ?_⟩
  · have h1 : t * (i+1) ≤ t*j := Nat.mul_le_mul_left t hij
    rw [Nat.mul_succ] at h1
    have h2 : N < t := by unfold t; omega
    omega
  · rw [← Nat.mul_sub]
    exact dvd_mul_of_dvd_left (dvd_mul_right 60 (N+1)) _
  · intro b hb hu
    apply transfer h (by omega)
    have r := congrArg Fin.val (congrFun hf ⟨b-2, by omega⟩)
    change color (t*i) (b-2+2) = color (t*j) (b-2+2) at r
    rwa [Nat.sub_add_cancel hb] at r

#print axioms simultaneous
end FourRun
