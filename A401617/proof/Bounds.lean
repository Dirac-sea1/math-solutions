import Frequency

/-!
# Induction from large scales to small scales

A level retains a fraction at least 0.882 and every four successive
levels retain a fraction at least 2/3. Two further inequalities on
the number of gaps and misaligned edges are propagated simultaneously.

Source problem https://oeis.org/A401617
Analysis and formalization by OpenAI Codex (GPT-6).
-/

namespace DigitAvoidance
open Finset

noncomputable def mass (M d : ℕ) : ℚ := (survivors M d).card
noncomputable def holes (M d : ℕ) : ℚ := (gaps (survivors M d)).card
noncomputable def switches (M d : ℕ) : ℚ := (edges (survivors M d) (2^(d-1))).card
noncomputable def weight (M d b : ℕ) : ℚ := (active M b d).card * (size b d : ℚ)

structure Stage (M d : ℕ) : Prop where
  main : keep M d * mass M (d+1) ≤ mass M d
  gap : 2^d * holes M d ≤ 31/100 * mass M d
  edge : d ≤ M+1 → 2^d * switches M d ≤ 33/100 * mass M d

theorem positive (M d : ℕ) : 0 ≤ mass M d := by unfold mass;positivity

private theorem kne (M d : ℕ) : 0 ≤ keep M d := (by norm_num : (0:ℚ) ≤ 882/1000).trans (keep_lower M d)

theorem stage_four {M d : ℕ} (ok : ∀ a ≥ d, Stage M a) :
    mass M (d+4) ≤ 3/2*mass M d := by
  let k := keep M
  let F := mass M
  have w : (k d*k (d+1))*(k (d+2)*k (d+3))*F (d+4) ≤ F d := by
    rw [mul_assoc,mul_assoc,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (kne M d)) (ok d le_rfl).main
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (kne M (d+1))) (ok (d+1) (by omega)).main
    exact (mul_le_mul_of_nonneg_left (ok (d+3) (by omega)).main
      (kne M (d+2))).trans (ok (d+2) (by omega)).main
  have p := (mul_le_mul_of_nonneg_right (four_steps M d) (positive M (d+4))).trans w
  linarith only [p]

theorem stage_group {M d : ℕ} (ok : ∀ a ≥ d, Stage M a) (s : ℕ) :
    mass M (d+4*s) ≤ (3/2)^s*mass M d := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show d+4*(s+1)=d+4*s+4 by omega,pow_succ',mul_assoc]
    exact (stage_four (M:=M) (d:=d+4*s) (fun a h => ok a (by omega))).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

private theorem binary_cost {M d : ℕ} (ok : ∀ a > d, Stage M a) :
    ((binaryHits M d).card : ℚ) ≤ 55/1000 * mass M (d+1) := by
  by_cases high : d+4 ≤ M
  · have eq : 32*((binaryHits M d).card : ℚ) ≤ mass M (d+5) +
        (2:ℚ)^(d+4)*switches M (d+5) := by
      unfold mass switches
      rw [show d+5-1=d+4 by omega]
      exact_mod_cast binary_bound M d
    have a := (ok (d+5) (by omega)).edge (by omega)
    rw [show d+5=d+4+1 by omega, pow_succ] at a
    have l : mass M (d+5) ≤ (3/2)^1 * mass M (d+1) :=
      stage_group (d:=d+1) (fun a h => ok a h) 1
    norm_num at l
    linarith only [eq,a,l,positive M (d+1)]
  · rw [binary_empty (by omega : M < d+4),card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (positive M (d+1))

private theorem factor_le {b d : ℕ} (e : Present b d) :
    2*(size b d : ℚ) ≤ boundaryFactor b*2^d := by
  by_cases h : b=4
  · subst b;rw [four_scale e]
    simp [boundaryFactor]
  · have f : (size b d : ℚ) < 2^(d+1) := by exact_mod_cast (size_spec e).2.2
    rw [pow_succ] at f
    unfold boundaryFactor;rw [if_neg h]
    linarith only [f]

private theorem current_bound {M b d : ℕ} (hb : 3 ≤ b) (e : Present b d)
    (ok : ∀ a > d, Stage M a) (u : ℕ) :
    weight M d b ≤ (1/(b:ℚ)^4+boundaryFactor b*(31/100)/2^(4*u+1))*mass M (d+1+4*u) := by
  let a := d+1+4*u
  have gt : d < a := by unfold a;omega
  have w : (b:ℚ)^4 * weight M d b ≤
      mass M a+2*(size b d : ℚ)*holes M a*(b:ℚ)^4 := by
    unfold weight mass holes
    have raw := active_bound (M:=M) e hb gt
    unfold tileWidth at raw
    have h : (b:ℚ)^4*size b d*(active M b d).card ≤ (survivors M a).card+
        2*((b:ℚ)^4*size b d)*(gaps (survivors M a)).card := by exact_mod_cast raw
    linarith only [h]
  have q : 2*(size b d : ℚ)*holes M a ≤
      boundaryFactor b*(31/100)/2^(4*u+1)*mass M a := by
    have p := (ok a gt).gap
    have h := mul_le_mul_of_nonneg_right (factor_le e) (show 0 ≤ holes M a by unfold holes;positivity)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    have pw : (2:ℚ)^a=2^d*2^(4*u+1) := by unfold a;rw [←pow_add,show d+1+4*u=d+(4*u+1) by omega]
    rw [pw] at p
    have y := mul_le_mul_of_nonneg_left p (factor_pos b).le
    linarith only [y,mul_le_mul_of_nonneg_right h (by positivity : (0:ℚ) ≤ 2^(4*u+1))]
  have bp : 0 < (b:ℚ)^4 := by positivity
  apply le_of_mul_le_mul_left _ bp
  rw [add_mul,mul_add,←mul_assoc _ (1/(b:ℚ)^4),mul_div_cancel₀ _ bp.ne',one_mul]
  change (b:ℚ)^4*weight M d b ≤ mass M a+
    (b:ℚ)^4*(boundaryFactor b*(31/100)/2^(4*u+1)*mass M a)
  linarith only [w,mul_le_mul_of_nonneg_left q bp.le]

theorem cost_bound {M d : ℕ} (ok : ∀ a > d, Stage M a) (b : ℕ) (hb : 3 ≤ b) :
    weight M d b ≤ charge b d * mass M (d+1) := by
  unfold charge
  by_cases e : Present b d
  · rw [if_pos e]
    refine (current_bound hb e ok (jumps b)).trans ?_
    have h := stage_group (M:=M) (d:=d+1) (fun a l => ok a l) (jumps b)
    have t := factor_pos b
    unfold price
    rw [mul_comm ((3/2:ℚ)^jumps b),mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · rw [if_neg e,weight,active_zero _ e,card_empty,Nat.cast_zero,zero_mul,zero_mul]

#print axioms cost_bound

private theorem partial_sum {M d : ℕ} (ok : ∀ a > d, Stage M a) :
    ∑ b ∈ bases M, weight M d b ≤ (charge 3 d + otherBudget M d) * mass M (d+1) := by
  rw [←both_budgets,sum_mul]
  exact sum_le_sum (fun b hb => cost_bound ok b (mem_Ico.mp hb).1)

private theorem coefficient_le (M d : ℕ) : charge 3 d + otherBudget M d ≤ 63/1000 := by
  linarith only [(charge_le 3 d).trans price_three,rest_le M d]

private theorem cost_sum {M d : ℕ} (ok : ∀ a > d, Stage M a) :
    (2:ℚ)^d * (∑ b ∈ bases M, ((active M b d).card : ℚ)) ≤ 63/1000 * mass M (d+1) := by
  refine le_trans ?_ ((partial_sum ok).trans
    (mul_le_mul_of_nonneg_right (coefficient_le M d) (positive M (d+1))))
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  unfold weight
  rw [mul_comm]
  by_cases e : Present b d
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast (size_spec e).2.1) (by positivity)
  · simp [active_zero M e]

private theorem main_step {M d : ℕ} (ok : ∀ a > d, Stage M a) :
    keep M d * mass M (d+1) ≤ mass M d := by
  have l : mass M (d+1)-mass M d ≤ (binaryHits M d).card +
      ∑ b ∈ bases M, weight M d b := by
    have p := Nat.cast_le (α:=ℚ) |>.mpr (loss_count M d)
    have t := card_sdiff_add_card_eq_card (survival_mono M (Nat.le_succ d))
    have e : ((survivors M (d+1) \ survivors M d).card : ℚ) + mass M d = mass M (d+1) := by
      unfold mass
      exact_mod_cast t
    rw [← e,add_sub_cancel_right]
    unfold weight
    push_cast at p
    exact p
  unfold keep
  linarith only [l,partial_sum ok,binary_cost ok]

private theorem stage_step {M d : ℕ} (ok : ∀ a > d, Stage M a) : Stage M d := by
  have a := main_step ok
  have b := (mul_le_mul_of_nonneg_right (keep_lower M d) (positive M (d+1))).trans a
  refine ⟨a,?_,?_⟩
  · have f : 2^d * holes M d ≤ 2^d * holes M (d+1) +
        ((survivors M (d+1) \ survivors M d).card : ℚ) := by
      unfold holes
      exact_mod_cast gaps_step M d
    have e : ((survivors M (d+1) \ survivors M d).card : ℚ) + mass M d = mass M (d+1) := by
      unfold mass
      exact_mod_cast card_sdiff_add_card_eq_card (survival_mono M (Nat.le_succ d))
    have u := (ok (d+1) (by omega)).gap
    rw [pow_succ] at u
    linarith only [u,e,b,f,positive M (d+1)]
  · intro h
    by_cases top : d ≤ M
    · have f : switches M d ≤ switches M (d+1) + 2*∑ b ∈ bases M, ((active M b d).card : ℚ) := by
        unfold switches
        rw [Nat.add_sub_cancel]
        exact_mod_cast edges_step M d
      have g := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (2:ℚ)^d)
      have u := (ok (d+1) (by omega)).edge (by omega)
      rw [pow_succ] at u
      linarith only [u,b,g,cost_sum ok,positive M (d+1)]
    · have hi : switches M d=0 := by
        have de : d=M+1 := by omega
        rw [de,switches,survival_end M _ (by omega)]
        have v : edges (range (2^M)) (2^(M+1-1)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          have e := edge_iff.mp hx
          simp only [mem_range,Nat.add_sub_cancel] at e
          exact e.1 (by rw [show x=2^M by omega])
        rw [v,card_empty,Nat.cast_zero]
      rw [hi,mul_zero]
      exact mul_nonneg (by norm_num) (positive _ _)

private theorem terminal (M d : ℕ) (h : M+1 < d) : Stage M d := by
  have main : keep M d ≤ 1 := by
    unfold keep
    linarith only [charge_nonneg 3 d,rest_nonneg M d]
  have e : mass M (d+1)=mass M d := by
    unfold mass
    rw [survival_end _ _ (by omega),survival_end _ _ (by omega)]
  refine ⟨by rw [e];exact mul_le_of_le_one_left (positive _ _) main,?_,fun x => (h.not_ge x).elim⟩
  have z : gaps (survivors M d)=∅ := by
    rw [survival_end _ _ (by omega)]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have t := gap_iff.mp hx
    simp only [mem_range] at t
    omega
  rw [holes,z,card_empty,Nat.cast_zero,mul_zero]
  exact mul_nonneg (by norm_num) (positive _ _)

theorem all_stages (M d : ℕ) : Stage M d := by
  suffices g : ∀ n d, M+2 ≤ n+d → Stage M d from g (M+2) d (by omega)
  intro n
  induction n with
  | zero => exact fun d h => terminal _ _ (by omega)
  | succ n ih => exact fun d h => stage_step (fun z e => ih z (by omega))

/-- Count of survivors below 16^r. -/
theorem abundance (r : ℕ) : (32/3:ℚ)^r ≤ ((survivors (4*r) 0).card : ℚ) := by
  have w := stage_group (M:=4*r) (d:=0) (fun a _ => all_stages _ a) r
  rw [zero_add,mass,survival_end _ _ le_rfl,card_range,Nat.cast_pow,
    Nat.cast_ofNat,pow_mul] at w
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (3/2:ℚ)^r)
  rw [←mul_pow,show (3/2:ℚ)*(32/3)=2^4 by norm_num]
  exact w

#print axioms all_stages
#print axioms abundance

end DigitAvoidance
