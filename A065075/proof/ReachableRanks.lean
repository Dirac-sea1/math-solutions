import ExitCriterion

/-!
# Common actual entrances for A065075

The registered sequence is credited to @bear20252026. The running-total and
decimal-block viewpoint is due to @vick33. This file proves that one small
offset works across a whole progression of prefix sums. It does not assume
that all possible input offsets of a block merge.

For convenience, a usable input here is any actual orbit point in the first
C positions of a block. The first entrance is one such point for the prefixes
chosen in the nonemptiness lemma. All later uses need only actual occurrence.
-/

namespace A065075Rank
open A065075Exit OMA.S_oeis_a065075
open scoped BigOperators

private theorem digit (p j : ℕ) (hj : j<10) :
    digitSum (p*10+j) = digitSum p+j := by
  have hs : digitSum j = j := by
    by_cases h : j=0
    · simp [h,digitSum]
    unfold digitSum
    rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero h),
      Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
    simp
  simpa only [pow_one, hs] using concat p j 1 (by simpa using hj)

private theorem exit_cap (d k t B : ℕ) (hz : 0<B) (hB : d+9*k≤B) (h : t<10^k+B) :
    exitAt d k t < B := by
  induction k generalizing d t B with
  | zero =>
    rw [exitAt]
    split <;> simp only [pow_zero] at h <;> omega
  | succ k ih =>
    let f := fun (z j : ℕ) => exitAt (d+j) k z
    have walk (a : ℕ) (ha : a≤10) :
        (List.range a).foldl f t < (10-a)*10^k+B := by
      induction a with
      | zero =>
        simp only [List.range_zero, List.foldl_nil, Nat.sub_zero]
        rw [pow_succ, Nat.mul_comm] at h
        exact h
      | succ a prev =>
        have hp := prev (by omega)
        rw [show 10-a = (10-(a+1))+1 by omega, add_mul, one_mul] at hp
        rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
        exact ih (d+a) _ ((10-(a+1))*10^k+B) (by omega) (by omega) (by omega)
    rw [exitAt]
    simpa [f] using walk 10 (by decide)

private def OccursAt (d k t : ℕ) : Prop :=
  ∃ p i, digitSum p=d ∧ orbit i=p*10^k+t

open Classical in
private noncomputable def starts (C d k : ℕ) : Finset ℕ :=
  (Finset.range C).filter (OccursAt d k)

private theorem mem_start {C d k t : ℕ} :
    t∈starts C d k ↔ t<C ∧ OccursAt d k t := by
  classical
  simp [starts]

private noncomputable def outs (C d k : ℕ) : Finset ℕ :=
  (starts C d k).image (exitAt d k)

private noncomputable def firstOut (C d k : ℕ) : Finset ℕ :=
  (starts C d (k+1)).image (exitAt d k)

private theorem out_exists {C d k : ℕ} (hd : 0<d)
    (hb : d+9*k<C) (hc : C≤10^k) : (outs C d k).Nonempty := by
  obtain ⟨p,hp,hs,hprev,_,hq⟩ := choose_prefix d 0 (by omega)
  obtain ⟨i,t,he,ht,_⟩ := entrance (k:=k) hp hs hprev hq hd (by omega)
  exact ⟨exitAt d k t,Finset.mem_image.mpr ⟨t,
    mem_start.mpr ⟨by omega,p,i,hs,he⟩, rfl⟩⟩

private theorem out_bound {C d k e : ℕ} (hd : 0<d) (hc : C≤10^k)
    (he : e∈outs C d k) : e < d+9*k := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
  have := (mem_start.mp ht).1
  exact exit_cap d k t (d+9*k) (by omega) (le_refl _) (by omega)

private theorem out_count {C d k : ℕ} (hd : 0<d) (hc : C≤10^k) :
    (outs C d k).card ≤ d+9*k := by
  have h : outs C d k ⊆ Finset.range (d+9*k) :=
    fun _ he => Finset.mem_range.mpr (out_bound hd hc he)
  simpa using Finset.card_le_card h

private theorem first_subset (C d k : ℕ) : firstOut C d k ⊆ outs C d k := by
  apply Finset.image_mono
  intro t ht
  obtain ⟨hc,p,i,hp,hi⟩ := mem_start.mp ht
  refine mem_start.mpr ⟨hc,p*10+0,i,?_,?_⟩
  · rw [digit p 0 (by decide),hp,Nat.add_zero]
  · rw [hi,pow_succ]
    ring

private def finish (d k t : ℕ) : ℕ :=
  [1,2,3,4,5,6,7,8,9].foldl (fun z j => exitAt (d+j) k z) t

private theorem parent_count (C d k : ℕ) :
    (outs C d (k+1)).card ≤ (firstOut C d k).card := by
  have hi : outs C d (k+1) ⊆ (firstOut C d k).image (finish d k) := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_image.mpr ⟨exitAt d k t, Finset.mem_image.mpr ⟨t,ht,rfl⟩,?_⟩
    rw [exitAt]
    change _ = ([0,1,2,3,4,5,6,7,8,9] : List ℕ).foldl
      (fun z j => exitAt (d+j) k z) t
    rw [List.foldl_cons,Nat.add_zero]
    rfl
  exact (Finset.card_le_card hi).trans Finset.card_image_le

private theorem monotone_count (C d k : ℕ) :
    (outs C d (k+1)).card ≤ (outs C d k).card :=
  (parent_count C d k).trans (Finset.card_le_card (first_subset C d k))

private theorem first_at_equal {C d k : ℕ}
    (h : (outs C d k).card=(outs C d (k+1)).card) :
    outs C d k = firstOut C d k := by
  exact (Finset.eq_of_subset_of_card_le (first_subset C d k)
    (h.le.trans (parent_count C d k))).symm

private theorem first_realized {C d k e : ℕ} (hd : 0<d) (hb : d+9*k≤C)
    (he : e∈firstOut C d k) : OccursAt (d+1) k e := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hc,p,i,hp,hi⟩ := mem_start.mp ht
  have h0 := digit p 0 (by decide)
  rw [Nat.add_zero,Nat.add_zero,hp] at h0
  have hi' : orbit i = p*10*10^k+t := by rw [hi,pow_succ]; ring
  have hoop := exit_reached (p:=p*10) (by omega) hi' hc (by omega)
  rw [h0] at hoop
  obtain ⟨n,hn⟩ := hoop.2
  exact ⟨p*10+1,n,by rw [digit p 1 (by decide),hp],hn⟩

private theorem last_subset {C d k : ℕ} (hd : 0<d) (hb : d+9*(k+1)≤C) :
    outs C d (k+1) ⊆ outs C (d+9) k := by
  intro e he
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hc,p,i,hp,hi⟩ := mem_start.mp ht
  let f := fun (z j : ℕ) => exitAt (d+j) k z
  have walk (a : ℕ) (ha : a≤9) :
      (List.range a).foldl f t < C ∧
      ∃ j, orbit j=(p*10+a)*10^k+(List.range a).foldl f t := by
    induction a with
    | zero =>
      simp only [List.range_zero,List.foldl_nil,Nat.add_zero]
      refine ⟨hc,i,?_⟩
      rw [hi,pow_succ]
      ring
    | succ a prev =>
      obtain ⟨ht',j,hj⟩ := prev (by omega)
      have ha' : digitSum (p*10+a)=d+a := by rw [digit p a (by omega),hp]
      have hstep := exit_reached (p:=p*10+a) (by omega) hj ht' (by omega)
      rw [ha'] at hstep
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,← Nat.add_assoc]
      exact hstep
  obtain ⟨hb',j,hj⟩ := walk 9 (by decide)
  have hh : (List.range 9).foldl f t ∈ starts C (d+9) k :=
    mem_start.mpr ⟨hb',p*10+9,j,by rw [digit p 9 (by decide),hp],hj⟩
  have eq : List.range 10=List.range 9++[9] := List.range_succ
  rw [exitAt,eq,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact Finset.mem_image.mpr ⟨_,hh,rfl⟩

private theorem finite_drop (f : ℕ → ℕ) (s : ℕ)
    (hb : f 0 ≤ s) (hstep : ∀ i, f (i+1) ≤ f i) :
    ∃ i ≤ s, f i=f (i+1) := by
  by_contra! h
  have loss (i : ℕ) (hi : i ≤ s+1) : f i+i ≤ s := by
    induction i with
    | zero => exact hb
    | succ i ih =>
      have hprev := ih (by omega)
      have hn := h i (by omega)
      have hu := hstep i
      omega
  have := loss (s+1) (by omega)
  omega

private theorem common_rows (C r L b : ℕ) (hr : 0<r) (hc : C≤10^b) :
    ∃ i≤(L+1)*(r+9*(b+L)), ∀ j≤L,
      (outs C (r+9*j) (b+i+(L-j))).card =
        (outs C (r+9*j) (b+i+(L-j)+1)).card := by
  let row := fun (i j : ℕ) => (outs C (r+9*j) (b+i+(L-j))).card
  let f := fun i => ∑ j ∈ Finset.range (L+1), row i j
  have step (i j : ℕ) : row (i+1) j ≤ row i j := by
    unfold row
    rw [show b+(i+1)+(L-j)=b+i+(L-j)+1 by omega]
    exact monotone_count _ _ _
  have init : f 0≤(L+1)*(r+9*(b+L)) := by
    have hh (j : ℕ) (hj : j∈Finset.range (L+1)) : row 0 j ≤ r+9*(b+L) := by
      have ht := Finset.mem_range.mp hj
      have hpow : C≤10^(b+0+(L-j)) := hc.trans
        (Nat.pow_le_pow_right (by decide : 0<10) (by omega))
      exact (out_count (d:=r+9*j) (by omega) hpow).trans (by omega)
    exact (Finset.sum_le_sum hh).trans (by simp)
  obtain ⟨i,hi,he⟩ := finite_drop f _ init
    (fun i => Finset.sum_le_sum (fun j _ => step i j))
  refine ⟨i,hi,?_⟩
  intro j hj
  rw [← show b+(i+1)+(L-j)=b+i+(L-j)+1 by omega]
  change row i j = row (i+1) j
  by_contra hn
  have hl : row (i+1) j < row i j := lt_of_le_of_ne (step i j) (Ne.symm hn)
  have hlt : f (i+1) < f i := Finset.sum_lt_sum (fun a _ => step i a)
    ⟨j,Finset.mem_range.mpr (by omega),hl⟩
  omega

/-- With the stated room in the decimal widths, a single actual offset
works at every digit sum in the step-nine progression. -/
theorem shared_entry (C r L b : ℕ) (hr : 0<r) (hc : C≤10^b)
    (hroom : r+9*(b+(L+1)*(r+9*(b+L))+L+1)<C) :
    ∃ e<r+9*(b+(L+1)*(r+9*(b+L))+L+1), ∀ j≤L, ∃ p i k,
      C≤10^k ∧ digitSum p=r+9*j+1 ∧ orbit i=p*10^k+e := by
  obtain ⟨i,hi,he⟩ := common_rows C r L b hr hc
  have hpow (k : ℕ) (hk : b≤k) : C≤10^k :=
    hc.trans (Nat.pow_le_pow_right (by decide : 0<10) hk)
  have hb : r+9*(b+i+L)<C := by omega
  have hc' := hpow (b+i+L) (by omega)
  obtain ⟨e,he0⟩ := out_exists hr hb hc'
  have bound := out_bound hr hc' he0
  have nest (j : ℕ) (hj : j≤L) : e∈outs C (r+9*j) (b+i+(L-j)) := by
    induction j with
    | zero => simpa using he0
    | succ j ih =>
      have prev := ih (by omega)
      rw [show b+i+(L-j)=b+i+(L-(j+1))+1 by omega] at prev
      rw [show r+9*(j+1)=r+9*j+9 by omega]
      exact last_subset (by omega) (by omega) prev
  refine ⟨e,by omega,?_⟩
  intro j hj
  have hm := nest j hj
  rw [first_at_equal (he j hj)] at hm
  obtain ⟨p,u,hp,hu⟩ := first_realized (by omega) (by omega) hm
  exact ⟨p,u,_,hpow _ (by omega),hp,hu⟩

private theorem orbit_unit (i : ℕ) : orbit i % 3 ≠ 0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h : orbit i % 3 = digitSum (orbit i) % 3 := Nat.modEq_three_digits_sum _
    rw [orbit]
    omega

private theorem sum_bound {e h : ℕ} (he : e<10^h) : digitSum e≤9*h := by
  induction h generalizing e with
  | zero =>
    have hz : e=0 := by simpa using he
    simp [hz,digitSum]
  | succ h ih =>
    by_cases hz : e=0
    · simp [hz,digitSum]
    rw [pow_succ] at he
    have hb := ih ((Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr he)
    unfold digitSum at hb ⊢
    rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero hz), List.sum_cons]
    omega

private theorem enough_room {r n : ℕ} (hr : r≤9) (hn : 3≤n) :
    r + 9*(4*n + (10^n+1)*(r+9*(4*n+10^n)) + 10^n+1)<10^(3*n) := by
  have hf : 1000 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0<10) hn
  have hs : n≤10^n := by
    exact (Nat.lt_pow_self (by decide : 1<10)).le
  have hc : r+9*(4*n+10^n) ≤ 46*10^n := by omega
  have ha := Nat.mul_le_mul_left (10^n+1) hc
  rw [Nat.mul_comm 3 n,pow_mul]
  set z := 10^n
  have hq : 1000*z ≤ z^2 := by nlinarith
  have hq' := Nat.mul_le_mul_right (z^2) hf
  nlinarith

/-- An unconditional progression of actual terms with an offset at most
27*n. The residue is supplied by the conclusion. -/
theorem decimal_progression (n r : ℕ) (hn : 3≤n) (hr : 0<r) (hr' : r≤9) :
    ∃ h≤27*n, (r+1+h)%3≠0 ∧ ∀ j≤10^n, ∃ u, 1≤u ∧
      a065075 u = r+9*j+1+h := by
  have hw := enough_room hr' hn
  have hc : 10^(3*n) ≤ 10^(4*n) :=
    Nat.pow_le_pow_right (by decide : 0<10) (by omega)
  obtain ⟨e,he',hall⟩ :=
    shared_entry (10^(4*n)) r (10^n) (4*n) hr le_rfl (hw.trans_le hc)
  have he := (he'.trans hw).trans_le hc
  have hsmall := sum_bound (he'.trans hw)
  have found (j : ℕ) (hj : j≤10^n) :
      ∃ i, digitSum (orbit i)=r+9*j+1+digitSum e := by
    obtain ⟨p,i,k,hk,hp,hi⟩ := hall j hj
    refine ⟨i,?_⟩
    rw [hi,concat p e k (he.trans_le hk),hp]
  refine ⟨digitSum e,by omega,?_,?_⟩
  · obtain ⟨i,hi⟩ := found 0 (Nat.zero_le _)
    have h : orbit i % 3 = digitSum (orbit i) % 3 := Nat.modEq_three_digits_sum _
    have := orbit_unit i
    omega
  · intro j hj
    obtain ⟨i,hi⟩ := found j hj
    exact ⟨i+2,by omega,(term i).trans hi⟩

/-- The local sequence of offsets from the common occurrence. -/
def blockPoint (D e : ℕ) : ℕ → ℕ
  | 0 => e
  | j+1 => blockPoint D e j + (D + digitSum (blockPoint D e j))

private theorem follow {p D e i k a : ℕ}
    (hp : digitSum p=D) (hi : orbit i=p*10^k+e)
    (h : blockPoint D e a < 10^k) :
    orbit (i+a)=p*10^k+blockPoint D e a := by
  induction a with
  | zero => exact hi
  | succ a ih =>
    rw [blockPoint] at h
    have ha : blockPoint D e a < 10^k := by omega
    rw [← Nat.add_assoc, orbit, ih ha, concat p _ k ha, hp, blockPoint]
    omega

/-- The same entrance offset yields entire local trajectories of actual
jumps. This is an unconditional existence statement for each scale. -/
theorem shared_trajectories (n r : ℕ) (hn : 3≤n) (hr : 0<r) (hr' : r≤9) :
    ∃ e<10^(3*n), (r+1+e)%3≠0 ∧
      ∀ j≤10^n, ∀ a, blockPoint (r+9*j+1) e a < 10^(4*n) →
        ∃ u, 1≤u ∧ a065075 u = r+9*j+1+digitSum (blockPoint (r+9*j+1) e a) := by
  have hw := enough_room hr' hn
  have hc : 10^(3*n) ≤ 10^(4*n) :=
    Nat.pow_le_pow_right (by decide : 0<10) (by omega)
  obtain ⟨e,he,hall⟩ :=
    shared_entry (10^(4*n)) r (10^n) (4*n) hr le_rfl (hw.trans_le hc)
  refine ⟨e,he.trans hw,?_,?_⟩
  · obtain ⟨p,i,k,hk,hp,hi⟩ := hall 0 (Nat.zero_le _)
    have hm : orbit i % 3 = digitSum (orbit i) % 3 := Nat.modEq_three_digits_sum _
    have he' : e % 3 = digitSum e % 3 := Nat.modEq_three_digits_sum _
    have hu := orbit_unit i
    rw [hi,concat p e k (((he.trans hw).trans_le hc).trans_le hk),hp] at hm
    rw [hi] at hu
    omega
  · intro j hj a ha
    obtain ⟨p,i,k,hk,hp,hi⟩ := hall j hj
    have hh := ha.trans_le hk
    refine ⟨i+a+2,by omega,?_⟩
    rw [term, follow hp hi hh, concat p _ k hh, hp]

#print axioms shared_entry
#print axioms shared_trajectories
#print axioms decimal_progression

end A065075Rank
