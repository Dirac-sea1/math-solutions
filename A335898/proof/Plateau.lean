import OffsetCore

/-!
# Plateau structure for A335898

We use the interval induction of connoranderson, open PR 262882 (extend
and bands), in an indexed form with explicit endpoints. The recurrence
comes from the accepted reduction R1 by @jh005479-sudo.
-/

namespace BookerAlkanOffsets

open OMA.S_oeis_a335898 BookerAlkan

/-- Here the level index starts at zero for the plateau of height four. -/
def P (k : ℕ) : ℕ := 4 * 2^k

def M : ℕ → ℕ
  | 0 => 29
  | k+1 => 2 * P k * M k + 1

def L : ℕ → ℕ
  | 0 => 14
  | k+1 => 2 * P k * L k + 2

def prev : ℕ → ℕ
  | 0 => 3
  | k+1 => L k

theorem P_succ (k : ℕ) : P (k+1) = 2 * P k := by
  unfold P
  rw [pow_succ]
  ring

theorem P_ge (k : ℕ) : 4 ≤ P k := by
  unfold P
  have : 0 < 2^k := Nat.two_pow_pos k
  omega

theorem M_ge (k : ℕ) : 4 * P k ≤ M k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [P_succ, M]
    nlinarith [P_ge k]

structure Plateau (p d l m : ℕ) : Prop where
  hp : 4 ≤ p
  hd : 1 ≤ d
  hdl : d ≤ l
  hlm : 2*l+1 ≤ m
  hml : m ≤ 2*p*l+1
  hdm : 2*p*d+2 ≤ m
  past : ∀ n, d ≤ n → n < m → p ≤ 2*a n ∧ a n ≤ p
  flat : ∀ n, l ≤ n → n < m → a n = p

lemma Plateau.extend {p d l m : ℕ} (h : Plateau p d l m) :
    ∀ n, l ≤ n → n ≤ 2*p*m →
      p ≤ a n ∧ a n ≤ 2*p ∧ (2*p*l+2 ≤ n → a n = 2*p) := by
  have hp := h.hp
  have hd := h.hd
  have hdl := h.hdl
  have hlm := h.hlm
  have hml := h.hml
  have hdm := h.hdm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro lo hi
    by_cases small : n < m
    · rw [h.flat n lo small]
      omega
    have sample (j : ℕ) (near : n ≤ j+2) (lt : j < n) :
        p ≤ 2*b j ∧ b j ≤ p ∧ (2*p*l+2 ≤ n → b j = p) := by
      obtain ⟨aj,aj',eqj⟩ := ih j lt (by omega) (by omega)
      have pos : 0 < a j := by omega
      have left : d ≤ j/a j := by
        apply (Nat.le_div_iff_mul_le pos).mpr
        nlinarith [Nat.mul_le_mul_left d aj']
      have right : j/a j < m := by
        apply (Nat.div_lt_iff_lt_mul pos).mpr
        by_cases later : 2*p*l+2 ≤ j
        · rw [eqj later, Nat.mul_comm]
          omega
        · nlinarith [Nat.mul_le_mul_left m aj, Nat.mul_le_mul_right p hlm]
      obtain ⟨hb,hb'⟩ := h.past _ left right
      refine ⟨hb,hb',fun hn => h.flat _ ?_ right⟩
      apply (Nat.le_div_iff_mul_le pos).mpr
      nlinarith [Nat.mul_le_mul_left l aj']
    have hn : 1 ≤ n-2 := by omega
    have e := sum_pair hn
    rw [Nat.sub_add_cancel (show 2 ≤ n by omega)] at e
    obtain ⟨i,j,s⟩ := sample (n-2) (by omega) (by omega)
    obtain ⟨i',j',s'⟩ := sample (n-2+1) (by omega) (by omega)
    refine ⟨by omega, by omega, fun hx => ?_⟩
    rw [e,s hx,s' hx]
    omega

lemma Plateau.next {p d l m : ℕ} (h : Plateau p d l m) :
    Plateau (2*p) l (2*p*l+2) (2*p*m+1) := by
  have hp := h.hp
  have hd := h.hd
  have hdl := h.hdl
  have hlm := h.hlm
  have hml := h.hml
  refine ⟨by omega, by omega, by nlinarith, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [Nat.mul_le_mul_left (2*p) hlm]
  · exact Nat.add_le_add_right
      (Nat.mul_le_mul (by omega : 2*p ≤ 2*(2*p)) (by omega : m ≤ 2*p*l+2)) 1
  · nlinarith [Nat.mul_le_mul_left (2*p) hlm]
  · intro n hn hn'
    obtain ⟨a1,a2,_⟩ := h.extend n hn (by omega)
    omega
  · intro n hn hn'
    exact (h.extend n (by nlinarith) (by omega)).2.2 hn

set_option maxRecDepth 4096 in
theorem bands (k : ℕ) : Plateau (P k) (prev k) (L k) (M k) := by
  induction k with
  | zero =>
    change Plateau 4 3 14 29
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · intro n hn hn'
      interval_cases n <;> decide +kernel
    · intro n hn hn'
      interval_cases n <;> decide +kernel
  | succ k ih =>
    rw [P_succ,prev,L,M]
    exact ih.next

/-- Bounds around the first two level transitions after a plateau. -/
theorem transition_bounds (k j : ℕ) (lo : 2*P k*M k ≤ j) (hi : j < (2*P k+2)*M k) :
    2*P k ≤ a j ∧ L k ≤ j/a j := by
  have h := bands k
  have hp := h.hp
  have hlm := h.hlm
  have e : 2*P k*L k+2 ≤ 2*P k*M k := by
    nlinarith [Nat.mul_le_mul_left (2*P k) hlm]
  have upper : (2*P k+2)*M k ≤ 2*(2*P k)*(2*P k*M k+1) := by
    apply Nat.mul_le_mul (by omega)
    nlinarith
  obtain ⟨al,au,_⟩ := h.next.extend j (by omega) (by omega)
  refine ⟨al, (Nat.le_div_iff_mul_le (show 0 < a j by omega)).mpr ?_⟩
  nlinarith [Nat.mul_le_mul_left (L k) au,
    Nat.mul_le_mul_left (2*P k) hlm]

theorem sample_low (k j : ℕ) (lo : 2*P k*M k ≤ j) (hi : j < (2*P k+2)*M k)
    (cut : j < M k * a j) : b j = P k := by
  have ⟨aj,l⟩ := transition_bounds k j lo hi
  have pos := P_ge k
  exact (bands k).flat _ l ((Nat.div_lt_iff_lt_mul (by omega : 0 < a j)).mpr cut)

theorem sample_ge (k j : ℕ) (lo : 2*P k*M k ≤ j) (hi : j < (2*P k+2)*M k) :
    P k ≤ b j := by
  have ⟨aj,l⟩ := transition_bounds k j lo hi
  by_cases small : j/a j < M k
  · exact le_of_eq ((bands k).flat _ l small).symm
  have hp := P_ge k
  have hl := (bands k).hml
  have upper : j / a j ≤ 2*P k*M k := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < a j)).mpr
    have h1 : (2*P k+2)*M k ≤ (2*P k*M k+1)*(2*P k) := by
      rw [Nat.mul_comm (2*P k*M k+1)]
      nlinarith [Nat.mul_le_mul_left (2*P k) (show 2*M k ≤ 2*P k*M k by nlinarith)]
    exact hi.trans_le (h1.trans (Nat.mul_le_mul_left _ aj))
  exact ((bands k).extend _ l upper).1

end BookerAlkanOffsets
