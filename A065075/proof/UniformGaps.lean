import GapPath

/-!
# Two-sided uniform proximity in each unit residue for A065075

The bound applies to every target of k >= 100 decimal digits.
The shared-trajectory theorem supplies the same offset for all parameters.
No hypothesis that a prescribed target is attained is used.
-/

namespace A065075Gap
open A065075Rank OMA.S_oeis_a065075

variable {k m e n D U : ℕ}

private theorem path_sum (d x i : ℕ) :
    blockPoint d x i=x+i*d+∑ j ∈ Finset.range i, digitSum (blockPoint d x j) := by
  induction i with
  | zero => simp [blockPoint]
  | succ i ih =>
    rw [blockPoint,Finset.sum_range_succ,Nat.succ_mul]
    omega

/-- A large boundary at the last time allows at most one earlier
boundary at the larger scale. The cost of this exception is at most 36*k. -/
private theorem sum_bound (h : Scale k m e) (hn : n≤2*k)
    (hd : Near D m (100*k)) (hu : Near U m (100*k))
    {q z : ℕ} (hq : base k≤q)
    (hc : Near (z*10^q) (e+n*m) (err k)) (hz : ¬10 ∣ z) :
    (∑ j ∈ Finset.range n, digitSum (blockPoint D e j)) ≤
      (∑ j ∈ Finset.range n, digitSum (blockPoint U e j))+
        n*(9*(q+4*digits k))+36*k := by
  classical
  have hr : 2*n*err k<10^q := by
    have ha := Nat.mul_le_mul_right (err k) (Nat.mul_le_mul_left 2 hn)
    exact (ha.trans_lt (err_bound k)).trans_le (Nat.pow_le_pow_right (by decide) hq)
  have hm := hn.trans_lt (digits_power k)
  obtain ⟨v,hv⟩ : ∃ v, ∀ j<n, HasCut e m (err k) j (q+4*digits k) → j=v := by
    by_cases hsome : ∃ i<n, HasCut e m (err k) i (q+4*digits k)
    · obtain ⟨i,hi,hc'⟩ := hsome
      exact ⟨i,fun j hj hnew => cut_unique hr hm hc hz hj hi hnew hc'⟩
    · push Not at hsome
      exact ⟨0,fun j hj hnew => (hsome j hj hnew).elim⟩
  have hdiff (j : ℕ) (hj : j ∈ Finset.range n) :
      digitSum (blockPoint D e j) ≤
        digitSum (blockPoint U e j) + 9*(q+4*digits k) + (if j=v then 36*k else 0) := by
    have h0 := Finset.mem_range.mp hj
    have h1 := h0.le.trans hn
    split
    · exact (h.height hd h1).trans (by omega)
    · rename_i hne
      have hbad := fun ht => hne (hv j h0 ht)
      have := no_cut_score (h.near hd h1) (h.near hu h1) hbad
      omega
  apply (Finset.sum_le_sum hdiff).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range,smul_eq_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_range]
  split <;> omega

private theorem separate (h : Scale k m e) (hk : k≤n) (hn : n≤2*k)
    (hd : Near D m (100*k)) (hu : Near U m (100*k))
    {q z : ℕ} (hq : base k≤q)
    (hc : Near (z*10^q) (e+n*m) (err k)) (hz : ¬10 ∣ z)
    (hs : D+9*(q+4*digits k)+37≤U) :
    blockPoint D e n < blockPoint U e n := by
  have hh := sum_bound h hn hd hu hq hc hz
  have hspeed := Nat.mul_le_mul_left n hs
  rw [path_sum,path_sum U]
  have := h.large
  nlinarith

private theorem round_up (x : ℕ) : ∃ d, d%9=1 ∧ x≤d ∧ d≤x+8 := by
  by_cases h : x%9≤1
  · exact ⟨9*(x/9)+1,by omega,by omega,by omega⟩
  · exact ⟨9*(x/9)+10,by omega,by omega,by omega⟩

private theorem margins (h : Scale k m e) :
    100*k < m ∧ 100*k+10 < m ∧ err k < m := by
  have := h.large
  unfold err
  constructor
  · nlinarith [h.large_m]
  constructor <;> nlinarith [h.large_m]

private theorem choose_parameter (h : Scale k m e) (hk : k≤n) (hn : n≤2*k)
    {M : ℕ} (hM : Near M m (200*digits k)) :
    ∃ d, d%9=1 ∧ Near d m (100*k) ∧
      M<score d e n+200*digits k ∧ score d e n<M+200*digits k := by
  have hkm := h.large
  have hsize := margins h
  have hp := digits_bound hkm
  have ht : err k<e+n*m := by
    have : 1≤n := by omega
    have hh := Nat.mul_le_mul_right m this
    omega
  have hu := h.ceiling hn
  have herr := err_small hkm
  by_cases hit : HasCut e m (err k) n (base k)
  · obtain ⟨a,z,hz,hc⟩ := cut_power ht hit
    let q := base k+a
    let B := z*10^q
    have hclose : Near B (e+n*m) (err k) := hc
    have hpos : 0<B := by have := hclose.2; omega
    have hlim : B<10^(4*k) := hclose.1.trans_lt hu
    have hb1 : digitSum (z-1)+9*a ≤ 36*k := by
      have hb := below_cut (x:=B-1) (z:=z) (b:=base k) (a:=a)
        (show B-1<B by omega)
        (show B≤B-1+10^base k by omega)
      have hh := score_bound (x:=B-1) (q:=4*k) (by omega)
      omega
    have hb2 : digitSum z ≤ 36*k := by
      have hb := above_cut (x:=B) (z:=z) (b:=base k) (a:=a)
        (show B≤B by omega)
        (show B<B+10^base k by omega)
      have hh := score_bound hlim
      omega
    obtain ⟨d,hd,hd1,hd2⟩ := round_up (M-(digitSum (z-1)+9*a)-100*digits k)
    obtain ⟨u,hs,hs1,hs2⟩ := round_up (M-digitSum z+100*digits k)
    have hd3 : Near d m (100*k) := by unfold Near at hM ⊢; omega
    have hs3 : Near u m (100*k) := by unfold Near at hM ⊢; omega
    have hspeed : d+9*(q+4*digits k)+37 ≤ u := by
      have hl := last_digit hz
      unfold q base
      unfold Near at hM
      omega
    have hcmp : blockPoint d e n < blockPoint u e n :=
      separate h hk hn hd3 hs3 (by unfold q; omega) hclose hz hspeed
    by_cases hbelow : blockPoint d e n < B
    · have hnear := hclose.combine (h.near hd3 hn)
      have hb := below_cut (x:=blockPoint d e n) (z:=z) (b:=base k) (a:=a) hbelow
        (show B≤blockPoint d e n+10^base k by have := hnear.1; omega)
      refine ⟨d,hd,hd3,?_⟩
      unfold score
      unfold base at hb
      unfold Near at hM
      omega
    · have hnear := hclose.combine (h.near hs3 hn)
      have hb := above_cut (x:=blockPoint u e n) (z:=z) (b:=base k) (a:=a)
        (show B≤blockPoint u e n by omega)
        (show blockPoint u e n<B+10^base k by have := hnear.2; omega)
      refine ⟨u,hs,hs3,?_⟩
      unfold score
      unfold base at hb
      unfold Near at hM
      omega
  · let A := e+n*m
    have ha : digitSum (A/10^base k)≤36*k := by
      have ht' : A<10^(4*k) := lt_of_le_of_lt (Nat.le_add_right _ _) hu
      have hh := score_bound ((Nat.div_le_self A (10^base k)).trans_lt ht')
      omega
    obtain ⟨d,hd,hd1,hd2⟩ := round_up (M-digitSum (A/10^base k))
    have hd3 : Near d m (100*k) := by unfold Near at hM ⊢; omega
    have hA : Near A (e+n*m) (err k) := by unfold Near A; omega
    have eq := no_cut (h.near hd3 hn) hA hit
    have hlow := score_bound (Nat.mod_lt (blockPoint d e n) (show 0<10^base k by positivity))
    refine ⟨d,hd,hd3,?_⟩
    unfold score
    rw [split_score (x:=blockPoint d e n) (q:=base k),eq]
    have hlow' : digitSum (blockPoint d e n % 10^base k) ≤ 9*(3*digits k+4) := hlow
    unfold Near at hM
    omega

private theorem choose_index (h : Scale k m e)
    (hall : ∀ j≤10^k, ∀ a, blockPoint (9+9*j+1) e a < 10^(4*k) →
      ∃ u, 1≤u ∧ a065075 u = score (9+9*j+1) e a)
    {r : ℕ} (hk : k≤n) (hn : n≤2*k) (hp : ∀ a, a%9=1 → score a e n % 9 = r%9)
    {M : ℕ} (hM : Near M m (200*digits k)) :
    ∃ u, 1≤u ∧ a065075 u%9=r%9 ∧ M<a065075 u+200*digits k ∧
      a065075 u<M+200*digits k := by
  obtain ⟨d,hres,hd,h1,h2⟩ := choose_parameter h hk hn hM
  have hu := h.upper
  have hm := margins h
  obtain ⟨j,hj,hj'⟩ : ∃ j≤10^k, d=9+9*j+1 := by
    unfold Near at hd
    exact ⟨(d-10)/9,by omega,by omega⟩
  have hc := hall j hj n
  rw [← hj'] at hc
  obtain ⟨u,hi,hterm⟩ := hc (h.inside hd hn)
  exact ⟨u,hi,by rw [hterm,hp _ hres],by rwa [hterm],by rwa [hterm]⟩

/-- On both strict sides of every k-digit positive target, k at least 100,
each of the six permissible residues occurs within the stated distance. -/
theorem uniform_gaps (k m r : ℕ) (hk : 100≤k)
    (hl : 10^(k-1) ≤ m) (hu : m<10^k) (hr : r%3≠0) :
    ∃ i j, 1 ≤ i ∧ 1 ≤ j ∧ a065075 i%9=r%9 ∧ a065075 j%9=r%9 ∧
      a065075 i < m ∧ m < a065075 j ∧
      m < a065075 i + 400 * Nat.clog 10 (2*k+1) ∧
      a065075 j < m + 400 * Nat.clog 10 (2*k+1) := by
  obtain ⟨e,he,he',hall⟩ := shared_trajectories k 9 (by omega) (by decide) (by decide)
  have h : Scale k m e := ⟨hk,hl,hu,he⟩
  obtain ⟨n,hk',hn,hp⟩ := same_phase r hk he' hr
  have hleft : Near (m-200*digits k) m (200*digits k) := by unfold Near; omega
  have hright : Near (m+200*digits k) m (200*digits k) := by unfold Near; omega
  obtain ⟨i,hi,hr1,h1,h2⟩ := choose_index h hall hk' hn hp hleft
  obtain ⟨j,hj,hr2,h3,h4⟩ := choose_index h hall hk' hn hp hright
  have hsmall := digits_bound hk
  have hbig := margins h
  refine ⟨i,j,hi,hj,hr1,hr2,?_⟩
  change a065075 i < m ∧ m < a065075 j ∧
      m < a065075 i + 400*digits k ∧ a065075 j < m+400*digits k
  omega

#print axioms uniform_gaps
end A065075Gap
