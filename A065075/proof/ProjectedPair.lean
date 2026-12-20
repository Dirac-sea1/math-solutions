import PairCriterion

/-!
# Attaining a specified jump using projected genuine starts

The registered sequence is credited to @bear20252026. Our interpretation via
decimal blocks uses @vick33's reduction. A genuine family at a large scale
projects to a family with a shifted residue at every smaller decimal width.
We allow two different original residues and different widths.
-/

namespace A065075Project
open OMA.S_oeis_a065075 A065075Exit A065075Budget A065075Pair

variable {m n q h E x b r u v K : ℕ}

private theorem cut (x : ℕ) : digitSum x = x%10 + digitSum (x/10) := by
  by_cases hx : x=0
  · simp [hx]
  · unfold digitSum
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx),List.sum_cons]

private theorem small (x : ℕ) (h : x < 10) : digitSum x = x := by
  rw [cut, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  simp [digitSum]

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

private theorem score_bound {t : ℕ} (ht : t < 10^n) : digitSum t ≤ 9*n := by
  induction n generalizing t with
  | zero =>
    have : t=0 := by simpa using ht
    simp [this,digitSum]
  | succ n ih =>
    rw [pow_succ] at ht
    have := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr ht)
    rw [cut]
    omega

/-- A preceding-phase entrance, with every required row realized at some
width at least b. The witnesses can be different for different rows. -/
def Family (m b r e : ℕ) : Prop :=
  (2*(r+e))%9=m%9 ∧
  ∀ D, m-9*b ≤ D → D ≤ m → D%9=r%9 → ∃ w ≥ b, Actual D w e

theorem shorten (ha : Family m (h+q) r (E*10^q+x)) (hm : 9*(h+q) < m)
    (he : E < 10^h) (hx : x < 10^q) : Family m q (r+digitSum E) x := by
  obtain ⟨hp,ha⟩ := ha
  constructor
  · have H : (E*10^q+x)%9=digitSum (E*10^q+x)%9 := Nat.modEq_nine_digits_sum _
    have Hx : x%9=digitSum x%9 := Nat.modEq_nine_digits_sum _
    rw [concat _ _ _ hx] at H
    omega
  intro d hd hd' hr
  have hE := score_bound he
  let D := d-digitSum E
  obtain ⟨w,hw,hw'⟩ := ha D (by dsimp [D]; omega) (by dsimp [D]; omega)
    (by dsimp [D]; omega)
  obtain ⟨p,i,hp',hi⟩ := restrict hw' hw
  refine ⟨q,le_rfl,p*10^h+E,i,?_,?_⟩
  · rw [concat p E h he,hp']
    dsimp [D]
    omega
  · rw [hi,pow_add]
    ring

theorem prepare (ha : Family m b r x) (hx : m+f x < 10^b) : Ready m b r x := by
  refine ⟨ha.1,hx,?_⟩
  intro D hl hu hr
  obtain ⟨w,hw,hw'⟩ := ha.2 D hl hu hr
  exact restrict hw' hw

/-- A short odd distance always gives a generator on one side.
This rule works regardless of agreement modulo nine. -/
theorem odd_gap (hc : h ≤ 9) (ho : h%2=1) :
    (∃ t, f t=u) ∨ (∃ t, f t=u+h) := by
  let g := fun j : ℕ => 10*j+digitSum j
  let S := (Finset.range (u+1)).filter (fun j => g j ≤ u)
  have hn : S.Nonempty := by
    refine ⟨0,?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simp [g,digitSum]⟩
  let j := S.max' hn
  have mem : j∈S := Finset.max'_mem _ _
  have le := (Finset.mem_filter.mp mem).2
  have hi : u < g (j+1) := by
    by_contra! hl
    have hh : j+1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by dsimp [g] at hl; omega),hl⟩
    have : j+1 ≤ j := Finset.le_max' _ _ hh
    omega
  have bound : u ≤ g j+10 := by
    have := succ_score j
    dsimp [g] at *
    omega
  have gen (a : ℕ) (ha : g j ≤ a) (hb : a ≤ g j+18)
      (he : (a-g j)%2=0) : ∃ t, f t=a := by
    let d := (a-g j)/2
    have hd : d < 10 := by dsimp [d]; omega
    refine ⟨j*10^1+d,?_⟩
    rw [f,concat _ _ _ (show d < 10^1 from hd),small _ hd]
    dsimp [d,g] at *
    omega
  by_cases hp : (u-g j)%2=0
  · exact .inl (gen u le (by omega) hp)
  · exact .inr (gen _ (by omega) (by omega) (by omega))

/-- The actual families can have unrelated high digits. Only their projected
images are used in the distance hypothesis. -/
theorem projected_pair {h' q' r' E' x' : ℕ}
    (ha : Family m (h+q) r (E*10^q+x))
    (hb : Family m (h'+q') r' (E'*10^q'+x'))
    (hm : 9*(h+q) < m) (hm' : 9*(h'+q') < m)
    (he : E < 10^h) (he' : E' < 10^h')
    (hx : m+f x < 10^q) (hx' : m+f x' < 10^q')
    (hf : f x'=f x+K)
    (hk : (K ≤ 9 ∧ K%2=1) ∨
      (17 ≤ m ∧ ∃ l, 0 < l ∧ (l ≤ 5 ∨ l=12) ∧ K=9*l)) :
    ∃ i, 1 ≤ i ∧ a065075 i=m := by
  have left := prepare (shorten ha hm he (by unfold f at hx; omega)) hx
  have right := prepare (shorten hb hm' he' (by unfold f at hx'; omega)) hx'
  have hh : (∃ t, f t=m+f x) ∨ (∃ t, f t=m+f x+K) := by
    rcases hk with ⟨h1,h2⟩|⟨h1,l,h2,h3,h4⟩
    · exact odd_gap h1 h2
    · rw [h4]
      exact generator_pair (by omega) h2 h3
  rcases hh with hh|hh
  · exact from_generator (by omega) left hh
  · apply from_generator (by omega) right
    rw [hf,← Nat.add_assoc]
    exact hh

#print axioms shorten
#print axioms odd_gap
#print axioms projected_pair

end A065075Project
