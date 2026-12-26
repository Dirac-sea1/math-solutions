import TwoPathWeights

/-!
# A372030. A finite, non-recursive input for the induction

Every normalized cutoff in this file is rational or an integer. The
double descendant estimate only uses positive errors at strictly shorter
indices when the outer cutoff is below 9n/4.
-/

namespace A372030
open Finset
noncomputable section

def err (x : ℚ) : ℚ := 27*x + 29/50000000*x^2

def DescendAt (t : ℕ) : Prop :=
  ∃ m : ℕ, 4 ≤ m ∧
    clippedSum t ≤ err t +
      loads m (fun x => rankSum ⌊x*t⌋₊ + err (x*t)) +
      doubleLoads m (fun x => posSum ⌊x*t⌋₊)

def TwoPathInput : Prop := ∀ t : ℕ, 4000000 < t → DescendAt t

lemma rank_ramp (hr : ∀ n : ℕ, RankBudget n) (x : ℚ) (hx : 0 ≤ x) :
    rankSum ⌊x⌋₊ + err x ≤ (1/6272+29/50000000)*x^2 + 28*x := by
  have h := hr ⌊x⌋₊
  unfold RankBudget at h
  have l := Nat.floor_le hx
  have sq := pow_le_pow_left₀ (by positivity) l 2
  unfold err
  linarith only [l, sq, h]

lemma single_majorant (hr : ∀ n : ℕ, RankBudget n) (m t : ℕ) (hm : 4 ≤ m) :
    loads m (fun x => rankSum ⌊x*t⌋₊ + err (x*t)) ≤
    ((1/6272+29/50000000) * (t:ℚ)^2)*(687/1000) + (28*t)*(1821/1000) := by
  let F := fun x : ℚ => rankSum ⌊x*t⌋₊ + err (x*t)
  let a : ℚ := (1/6272+29/50000000) * (t:ℚ)^2
  let b : ℚ := 28*t
  have h : loads m F ≤ loads m (fun x => a*x^2+b*x) := by
    apply loads_le
    intro x hx _
    unfold F a b
    linarith only [rank_ramp hr (x*t) (by positivity)]
  have iden : loads m (fun x => b*x) = b*loads m (fun x => x) :=
    loads_cmul m b (fun x => x)
  rw [loads_add m (fun x => a*x^2) (fun x => b*x), loads_cmul, iden] at h
  have bounds := moment_bounds m hm
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left bounds.2 (by unfold a; positivity))
    (mul_le_mul_of_nonneg_left bounds.1 (by unfold b; positivity)))

lemma shorter_bound {n t : ℕ} (hn : 4000000 < n) (ht : n ≤ t)
    (hu : 4*t < 9*n) (hist : ∀ k : ℕ, k < n → Progress k)
    (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 4/9) :
    posSum ⌊x*t⌋₊ ≤ (59/100000 * (t:ℚ)^2)*x^2 + (3/5*t)*x + (-100*t)*retain x := by
  let y : ℚ := x*t
  have hy : 0 ≤ y := by unfold y; positivity
  have hf := Nat.floor_le hy
  have htu : (4:ℚ)*t < 9*n := by exact_mod_cast hu
  have hy' : y < n := by
    unfold y
    linarith only [htu, mul_le_mul_of_nonneg_right hx' (Nat.cast_nonneg (α:=ℚ) t)]
  have hk : ⌊y⌋₊ < n := by exact_mod_cast (hf.trans_lt hy')
  have hist' := hist _ hk
  have sq := pow_le_pow_left₀ (by positivity) hf 2
  unfold retain
  split
  · rename_i hx3
    have hnt : (4000000:ℚ) < t := by exact_mod_cast (lt_of_lt_of_le hn ht)
    have hlow : (300000:ℚ) ≤ y := by
      unfold y
      linarith only [hnt, mul_le_mul_of_nonneg_right hx3 (Nat.cast_nonneg (α:=ℚ) t)]
    have hfk : 300000 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; exact hlow)
    have hfm : (300000:ℚ) ≤ ⌊y⌋₊ := by exact_mod_cast hfk
    have hprod := mul_nonneg (sub_nonneg.mpr hf)
      (show 0 ≤ 59/100000 * (y+(⌊y⌋₊:ℚ)) - 100 by linarith only [hlow,hfm])
    have hb := hist'.2 hfk
    unfold y at *
    linarith only [hprod,hb,hy]
  · have hb := hist'.1
    unfold y at *
    linarith only [hb,sq,hf]

lemma double_majorant {n t : ℕ} (hn : 4000000 < n) (ht : n ≤ t)
    (hu : 4*t < 9*n) (hist : ∀ k : ℕ, k < n → Progress k)
    (m : ℕ) (hm : 4 ≤ m) :
    doubleLoads m (fun x => posSum ⌊x*t⌋₊) ≤
    (59/100000 * (t:ℚ)^2)*(687/1000)^2 + (3/5*t)*(1821/1000)^2 - 100*t*(4457/2205) := by
  let a : ℚ := 59/100000 * (t:ℚ)^2
  let b : ℚ := 3/5*t
  let c : ℚ := -100*t
  have h : doubleLoads m (fun x => posSum ⌊x*t⌋₊) ≤
      doubleLoads m (fun x => a*x^2+b*x+c*retain x) :=
    doubleLoads_le _ _ _ (shorter_bound hn ht hu hist)
  have iden : doubleLoads m (fun x => b*x) = b*doubleLoads m (fun x => x) :=
    doubleLoads_cmul m b (fun x => x)
  rw [doubleLoads_add m (fun x => a*x^2+b*x) (fun x => c*retain x),
    doubleLoads_add m (fun x => a*x^2) (fun x => b*x), iden,
    doubleLoads_cmul, doubleLoads_cmul, doubleLoads_square, doubleLoads_first] at h
  obtain ⟨h1,h2⟩ := moment_bounds m hm
  obtain ⟨z1,z2⟩ := moment_nonneg m
  have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z2 h2 2) (by unfold a; positivity : 0 ≤ a)
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z1 h1 2) (by unfold b; positivity : 0 ≤ b)
  have hc := mul_le_mul_of_nonpos_left (retained m (by omega)) (by unfold c; simp : c ≤ 0)
  unfold a b c at *
  linarith only [h,ha,hb,hc]

theorem clip_of_descent (hr : ∀ n : ℕ, RankBudget n)
    (hd : TwoPathInput) : ConditionalClip := by
  intro n hn hist t ht hu
  obtain ⟨m,hm,step⟩ := hd t (lt_of_lt_of_le hn ht)
  have one := single_majorant hr m t hm
  have two := double_majorant hn ht hu hist m hm
  have low : (n:ℚ) ≤ t := by exact_mod_cast ht
  unfold err at *
  linarith only [step,one,two,low,sq_nonneg (t:ℚ),Nat.cast_nonneg (α:=ℚ) t]

theorem target_of_descent (hr : ∀ n : ℕ, RankBudget n)
    (hf : FiniteProgress) (hd : TwoPathInput) :
    OMA.R_oeis_a372030_R2_H2_R1.H3 := by
  apply exact_target_of_progress
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 4000000
    · exact hf n small
    exact progress_of_clip n (by omega) (hr n) (clip_of_descent hr hd n (by omega) ih)

end
end A372030
