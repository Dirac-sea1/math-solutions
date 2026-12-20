import PhaseCounts

/-!
# A two-entrance sufficient condition for a specified A065075 value

The original sequence definition is from @bear20252026. We use
@vick33's interpretation via decimal digit sums of the running totals.
This file proves a spacing restriction on missing generators and then
uses two actual entrance families to give the required jump.
-/

namespace A065075Pair
open OMA.S_oeis_a065075 A065075Exit A065075Budget

def f (x : ℕ) := x + digitSum x

private theorem cut (x : ℕ) : digitSum x = x%10 + digitSum (x/10) := by
  by_cases hx : x=0
  · simp [hx]
  · unfold digitSum
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx),List.sum_cons]

private theorem small (x : ℕ) (h : x < 10) : digitSum x = x := by
  rw [cut, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  simp [digitSum]

private theorem two (a u v : ℕ) (hu : u<10) (hv : v<10) :
    digitSum (100*a+10*u+v) = digitSum a + u + v := by
  rw [cut, show (100*a+10*u+v)/10 = 10*a+u by omega,
    show (100*a+10*u+v)%10=v by omega, cut (10*a+u),
    show (10*a+u)/10=a by omega, show (10*a+u)%10=u by omega]
  omega

private theorem succ_score (x : ℕ) : digitSum (x+1) ≤ digitSum x+1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [cut x, cut (x+1)]
    by_cases eq : x%10=9
    · have := ih (x/10) (by omega)
      rw [show (x+1)/10 = x/10+1 by omega]
      omega
    · rw [show (x+1)/10 = x/10 by omega]
      omega

private theorem rise (x : ℕ) :
    f (x+9) ≤ f x+18 ∧ (x%10≠0 → f (x+9) ≤ f x+9) := by
  unfold f
  rw [cut x,cut (x+9)]
  by_cases hx : x%10=0
  · rw [show (x+9)/10=x/10 by omega]
    omega
  · have := succ_score (x/10)
    rw [show (x+9)/10=x/10+1 by omega]
    omega

private theorem phase (x : ℕ) : f x % 9 = (2*x)%9 := by
  have : x%9 = digitSum x%9 := Nat.modEq_nine_digits_sum _
  unfold f
  omega

variable {x y K m b e e' r : ℕ}

/-- The final upward step over a hole starts at a multiple of ten.
Every later point on the same lattice is strictly above the hole. -/
private theorem last_skip (hy : 17≤y) (h : ¬∃ t, f t=y) :
    ∃ x, x%10=0 ∧ f x+9=y ∧ ∀ j, 0<j → y+9≤f (x+9*j) := by
  let T := (Finset.range y).filter (fun z => (2*z)%9=y%9 ∧ f z<y)
  let z := (5*y)%9
  have hz : z<10 := by dsimp [z]; omega
  have hf : f z=2*z := by unfold f; rw [small z hz]; omega
  have hz' : z∈T := by
    apply Finset.mem_filter.mpr
    have h9 : (2*z)%9=y%9 := by dsimp [z]; omega
    have h8 : z≤8 := by dsimp [z]; omega
    exact ⟨Finset.mem_range.mpr (by omega),h9,by omega⟩
  have hn : T.Nonempty := ⟨z,hz'⟩
  let a := T.max' hn
  have ha : a ∈ T := Finset.max'_mem _ _
  obtain ⟨hr,hl⟩ := (Finset.mem_filter.mp ha).2
  have above (j : ℕ) (hj : 0<j) : y+9≤f (a+9*j) := by
    have he : (2*(a+9*j))%9=y%9 := by omega
    have hp := phase (a+9*j)
    have hu : f (a+9*j) ≠ y := fun eq => h ⟨_,eq⟩
    by_contra! hc
    have below : f (a+9*j) < y := by omega
    have ht : a+9*j ∈ T := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by unfold f at below; omega),he,below⟩
    have hlt : a+9*j ≤ a := Finset.le_max' T _ ht
    omega
  have h1 : y+9≤f (a+9) := by simpa using above 1 (by decide)
  have hp := phase a
  obtain ⟨hu,hs⟩ := rise a
  have ha0 : a%10=0 := by
    by_contra hn0
    have := hs hn0
    omega
  exact ⟨a,ha0,by omega,above⟩

private theorem ten_bound (hx : x%10=0) :
    f (x+90) ≤ f x+99 := by
  have grow (i : ℕ) (hi : i≤10) : f (x+9*i) ≤ f x+9*i+9 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show x+9*(i+1)=x+9*i+9 by omega]
      by_cases hz : i=0
      · subst i
        simpa using (rise x).1
      · have hh := (rise (x+9*i)).2 (by omega)
        have := ih (by omega)
        omega
  simpa using grow 10 (by decide)

/-- No generator on the upper level implies all these starts lie below
it. There are no skips in the interior of either group of ten. -/
private theorem below (hx : x%10=0) (hy : f x+9=y)
    (hk : 0<K) (h : ¬∃ t, f t=y+9*K)
    (i : ℕ) (hi : i≤20) (hK : i≤10 ∨ K=12) :
    f (x+9*i)<y+9*K := by
  induction i with
  | zero => rw [Nat.mul_zero, Nat.add_zero]; omega
  | succ i ih =>
    have hp := ih (by omega) (by omega)
    rw [show x+9*(i+1)=x+9*i+9 by omega]
    have ne : f (x+9*i+9) ≠ y+9*K := fun eq => h ⟨_,eq⟩
    have hu := rise (x+9*i)
    by_cases h0 : i=0
    · subst i
      simp only [Nat.mul_zero,Nat.add_zero] at *
      omega
    by_cases h10 : i=10
    · subst i
      have ht := ten_bound hx
      have h' : f (x+9*10) ≤ f x+99 := ht
      omega
    have hs := hu.2 (by omega)
    have hph := phase (x+9*i)
    have hpx := phase x
    omega

private theorem high_points (hx : x%10=0) (hy : f x+9=y)
    (ha : ∀ j, 0<j → y+9≤f (x+9*j)) :
    (∃ i≤10, y+45 ≤ f (x+9*i)) ∧ (∃ i≤20, y+108 ≤ f (x+9*i)) := by
  let a := x/100
  let t := x/10%10
  have h0 : t < 10 := by dsimp [t]; omega
  have he : x=100*a+10*t+0 := by dsimp [a,t]; omega
  have hd : digitSum x=digitSum a+t := by
    rw [he,two a t 0 h0 (by decide),Nat.add_zero]
  unfold f at hy
  by_cases ht : t=0
  · constructor
    · refine ⟨10,by decide,?_⟩
      unfold f
      rw [show x+9*10=100*a+10*9+0 by omega,two a 9 0 (by decide) (by decide)]
      omega
    · refine ⟨11,by decide,?_⟩
      unfold f
      rw [show x+9*11=100*a+10*9+9 by omega,two a 9 9 (by decide) (by decide)]
      omega
  have h1 := ha (11-t) (by omega)
  unfold f at h1
  rw [show x+9*(11-t)=100*(a+1)+10*0+(t-1) by omega,
    two (a+1) 0 (t-1) (by decide) (by omega)] at h1
  constructor
  · by_cases hb : t≤5
    · refine ⟨10-t,by omega,?_⟩
      unfold f
      rw [show x+9*(10-t)=100*a+10*9+t by omega,two a 9 t (by decide) h0]
      omega
    · refine ⟨10,by decide,?_⟩
      unfold f
      rw [show x+9*10=100*(a+1)+10*(t-1)+0 by omega,
        two (a+1) (t-1) 0 (by omega) (by decide)]
      omega
  · refine ⟨21-t,by omega,?_⟩
    unfold f
    rw [show x+9*(21-t)=100*(a+1)+10*9+(t-1) by omega,
      two (a+1) 9 (t-1) (by decide) (by omega)]
    omega

/-- Every such pair contains a number generated by adding a digit sum. -/
theorem generator_pair (hy : 17≤y) (hk : 0<K) (hK : K≤5 ∨ K=12) :
    (∃ t, f t=y) ∨ (∃ t, f t=y+9*K) := by
  by_cases h : ∃ t, f t=y
  · exact Or.inl h
  right
  by_contra hu
  obtain ⟨x,hx,he,ha⟩ := last_skip hy h
  obtain ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩ := high_points hx he ha
  rcases hK with h5|h12
  · have := below hx he hk hu i (by omega) (.inl hi)
    omega
  · have := below hx he hk hu j hj (.inr h12)
    omega

private theorem score_bound {n t : ℕ} (ht : t<10^n) : digitSum t≤9*n := by
  induction n generalizing t with
  | zero =>
    have : t=0 := by simpa using ht
    simp [this,digitSum]
  | succ n ih =>
    rw [pow_succ] at ht
    have := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr ht)
    rw [cut]
    omega

/-- A given family of genuine inputs supplies time one on the right phase. -/
def Ready (m b r e : ℕ) : Prop :=
  (2*(r+e))%9=m%9 ∧ m+f e<10^b ∧
  ∀ D, m-9*b ≤ D → D ≤ m → D%9=r%9 → Actual D b e

theorem from_generator (hm : 9*b < m) (h : Ready m b r e)
    (hg : ∃ v, f v=m+f e) : ∃ n, 1≤n ∧ a065075 n=m := by
  obtain ⟨hp,hb,huse⟩ := h
  obtain ⟨v,hv⟩ := hg
  have heq := phase e
  have hvq := phase v
  have hm9 : v%9=digitSum v%9 := Nat.modEq_nine_digits_sum _
  unfold f at hb hv heq hvq
  let D := m-digitSum v
  have hlt : v<10^b := by omega
  have hs := score_bound hlt
  have hlo : m-9*b ≤ D := by dsimp [D]; omega
  have hhi : D ≤ m := Nat.sub_le _ _
  have hd : D%9=r%9 := by dsimp [D]; omega
  obtain ⟨p,i,hdp,hx⟩ := huse D hlo hhi hd
  have hnext : orbit (i+1)=p*10^b+v := by
    rw [orbit,hx,concat p e b (by omega),hdp]
    dsimp [D]
    omega
  refine ⟨i+1+2,by omega,?_⟩
  rw [term,hnext,concat p v b hlt,hdp]
  dsimp [D]
  omega

/-- Six differences between the images of true offsets suffice for
an exact hit. Rows used on the two sides need not share a prefix. -/
theorem two_entrances (hlarge : 17 ≤ m) (hm : 9*b < m)
    (left : Ready m b r e) (right : Ready m b r e')
    (hf : f e'=f e+9*K) (hk : 0<K) (hK : K≤5 ∨ K=12) :
    ∃ n, 1≤n ∧ a065075 n=m := by
  rcases generator_pair (y:=m+f e) (by omega) hk hK with h|h
  · exact from_generator hm left h
  · apply from_generator hm right
    rw [hf,← Nat.add_assoc]
    exact h

#print axioms generator_pair
#print axioms from_generator
#print axioms two_entrances

end A065075Pair
