import RankOrder

/-!
# A372030. Recovering a complete rank prefix from a clipped one

The cutoff and the ranks are integers and the normalized labels are
rational. Using a ceiling when clipping loses less than two units per
tail point, which the linear reserve absorbs.
-/

namespace A372030
open Finset OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2
noncomputable section

def clipped (t r : ℕ) : ℚ :=
  max 0 (min (t : ℚ) (normal (slot r)) - r)

def clippedSum (t : ℕ) : ℚ := ∑ r ∈ Icc 1 t, clipped t r

def ClipEstimate (n : ℕ) : Prop :=
  ∀ t : ℕ, n ≤ t → 4*t < 9*n →
    clippedSum t ≤ 389/1000000 * (t : ℚ)^2 - 120*n

def ProfileEstimate (n : ℕ) : Prop :=
  ∀ m : ℕ, n ≤ m → 100*m ≤ 215*n →
    profile m ≤ 39/100000 * (m : ℚ)^2 - 120*n

lemma clip_nonneg (t r : ℕ) : 0 ≤ clipped t r := le_max_left .. 

lemma clip_extend {t m : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t)
    (hf : (t : ℚ) - 1 ≤ normal (slot m)) :
    (∑ i ∈ Icc 1 m, clipped t i) +
      ((1/2:ℚ) * ((t : ℚ) - m)^2 - 2*((t : ℚ)-m)) ≤ clippedSum t := by
  let f : ℕ → ℚ := fun k => ∑ i ∈ Icc 1 k, clipped t i
  have aux (k : ℕ) (hk : m ≤ k) (hkt : k ≤ t) :
      f m + ((k : ℚ) - m)*(t-1-(m : ℚ)) -
        ((k : ℚ) - m)*((k : ℚ) - m + 1)/2 ≤ f k := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hprev := ih (by omega)
      have hs : slot m ≤ slot (k+1) := by
        have := slot_spacing hm (k+1-m)
        rw [show m+(k+1-m)=k+1 by omega] at this
        omega
      have hn : normal (slot m) ≤ normal (slot (k+1)) := by
        unfold normal
        gcongr
      have step : (t : ℚ)-1-(k+1 : ℕ) ≤ clipped t (k+1) := by
        apply le_trans _ (le_max_right ..)
        exact sub_le_sub (le_min (by linarith) (hf.trans hn)) le_rfl
      have he : f (k+1) = f k + clipped t (k+1) := by
        unfold f
        rw [sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      rw [he]
      push_cast at step ⊢
      linarith
  have h := aux t hmt le_rfl
  change f m + _ ≤ f t
  have hm' : (m : ℚ) ≤ t := by exact_mod_cast hmt
  linarith

lemma high_slot_bounded (n m : ℕ) (hn : 4000000 < n)
    (hc : ClipEstimate n) (hm : n ≤ m) (hu : 100*m ≤ 215*n) :
    normal (slot m) ≤ ((9*n-1)/4 : ℕ) := by
  let t := (9*n-1)/4
  have hm' : m ≤ t := by unfold t; omega
  have htn : 4*t < 9*n := by unfold t; omega
  have htlo : 9*n ≤ 4*t+4 := by unfold t; omega
  have hclip := hc t (by omega) htn
  by_contra! bad
  have hb : (t : ℚ) < normal (slot m) := bad
  have h := clip_extend (by omega : 1 ≤ m) hm' (by linarith)
  have pos : 0 ≤ ∑ i ∈ Icc 1 m, clipped t i := sum_nonneg fun i _ => clip_nonneg t i
  have he : (100:ℚ)*m ≤ 215*n := by exact_mod_cast hu
  have he' : (4:ℚ)*t < 9*n := by exact_mod_cast htn
  have he'' : (9:ℚ)*n ≤ 4*t+4 := by exact_mod_cast htlo
  have nn : (4000000:ℚ) < n := by exact_mod_cast hn
  have lo : (n:ℚ)/11 ≤ (t:ℚ)-m := by linarith
  have ls := pow_le_pow_left₀ (by positivity) lo 2
  have hs := pow_le_pow_left₀ (by positivity) he'.le 2
  linarith [sq_nonneg (n:ℚ)]

theorem profile_of_clip (n : ℕ) (hn : 4000000 < n) (hc : ClipEstimate n) :
    ProfileEstimate n := by
  intro m hm hu
  let t := max m ⌈normal (slot m)⌉₊
  have hbound := high_slot_bounded n m hn hc hm hu
  have hceil : ⌈normal (slot m)⌉₊ ≤ (9*n-1)/4 := Nat.ceil_le.mpr hbound
  have tm : m ≤ t := le_max_left .. 
  have tr : normal (slot m) ≤ (t:ℚ) := Nat.ceil_le.mp (le_max_right ..)
  have hcap := hc t (by omega) (by unfold t; omega)
  have iden : (∑ i ∈ Icc 1 m, clipped t i) = profile m := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    have hs := slot_spacing hi1 (m-i)
    rw [show i+(m-i)=m by omega] at hs
    have hle : normal (slot i) ≤ normal (slot m) := by
      unfold normal
      have : slot i ≤ slot m := by omega
      gcongr
    rw [clipped, min_eq_right (hle.trans tr), psi]
  by_cases eq : t = m
  · rw [← iden, ← eq]
    change clippedSum t ≤ _
    linarith [sq_nonneg (t:ℚ)]
  have hlt : t-1 < ⌈normal (slot m)⌉₊ := by unfold t at *; omega
  have hfg : (t:ℚ) - 1 ≤ normal (slot m) := by
    have hh := Nat.lt_ceil.mp hlt
    rw [Nat.cast_sub (by omega : 1 ≤ t)] at hh
    norm_num at hh
    exact hh.le
  have h := clip_extend (by omega : 1 ≤ m) tm hfg
  rw [iden] at h
  have tm' : (m:ℚ) ≤ t := by exact_mod_cast tm
  have hmn : (n:ℚ) ≤ m := by exact_mod_cast hm
  have hquad : 389/1000000 * (t:ℚ)^2 ≤
      3895/10000000 * (m:ℚ)^2 + 49/100 * ((t:ℚ) - m)^2 := by
    linarith only [sq_nonneg ((t:ℚ) - 10008/10000*m),
      sq_nonneg ((t:ℚ)-m), sq_nonneg (m:ℚ)]
  have hn' : (4000000:ℚ) < n := by exact_mod_cast hn
  linarith only [h, hcap, hquad, hmn, hn', sq_nonneg ((t:ℚ)-m-100),
    sq_nonneg ((m:ℚ)-20000)]


end
end A372030
