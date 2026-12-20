import ReachableRanks

/-!
# A065075: counting genuine starts that would give one specified jump

The registered definition is credited to @bear20252026. The running totals
and the decimal block principle are due to @vick33. We group actual starts
by their common exit at an earlier width. A successful prospective jump
at a given width would exhaust its whole group if the jump were missing.
-/

namespace A065075Budget
open A065075Exit A065075Rank OMA.S_oeis_a065075

/-- The offset occurs in an actual prefix of score d at width exponent w. -/
def Actual (d w t : ℕ) : Prop :=
  ∃ p i, digitSum p = d ∧ orbit i = p*10^w+t

/-- A forward test anywhere inside the next child of prefix score d+1. -/
def Test (d w e m : ℕ) : Prop :=
  ∃ a, blockPoint (d+1) e a < 10^w ∧
    d+1+digitSum (blockPoint (d+1) e a) = m

/-- Finite computable upper bound on initial classes. -/
def classes (C d b : ℕ) : Finset ℕ :=
  ((Finset.range C).filter (fun t => (d+t)%3 ≠ 0)).image (exitAt d b)

def Hit (m : ℕ) : Prop := ∃ n, 1 ≤ n ∧ a065075 n = m

variable {d w v t u b e z C m : ℕ}

private theorem append (p j : ℕ) (hj : j<10) :
    digitSum (p*10+j) = digitSum p+j := by
  have hs : digitSum j = j := by
    by_cases h : j=0
    · simp [h,digitSum]
    unfold digitSum
    rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero h),
      Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
    simp
  simpa only [pow_one, hs] using concat p j 1 (by simpa using hj)

private theorem shape (h : Actual d (w+1) t) : Actual d w t := by
  obtain ⟨p,i,hp,hi⟩ := h
  refine ⟨p*10+0,i,?_,?_⟩
  · rw [append p 0 (by decide),hp,Nat.add_zero]
  · rw [hi,pow_succ]
    ring

theorem restrict (h : Actual d v t) (hl : w≤v) : Actual d w t := by
  induction v, hl using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih (shape h)

private theorem unit (i : ℕ) : orbit i % 3 ≠ 0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h : orbit i % 3 = digitSum (orbit i) % 3 := Nat.modEq_three_digits_sum _
    rw [orbit]
    omega

theorem in_classes (h : Actual d w t) (hc : C≤10^b)
    (hb : b≤w) (ht : t<C) : exitAt d b t ∈ classes C d b := by
  obtain ⟨p,i,hp,hi⟩ := restrict h hb
  have h0 := unit i
  have hi3 : orbit i%3 = digitSum (orbit i)%3 := Nat.modEq_three_digits_sum _
  have ht3 : t%3 = digitSum t%3 := Nat.modEq_three_digits_sum _
  rw [hi,concat p t b (ht.trans_le hc),hp] at hi3
  exact Finset.mem_image.mpr ⟨t,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,by omega⟩,rfl⟩

/-- Agreement at a lower exit persists through all the enclosing blocks
whose remaining digit sums are prescribed. -/
theorem carry_exit (hb : b≤w) (h : exitAt d b t = exitAt d b u) :
    exitAt d w t = exitAt d w u := by
  induction w, hb using Nat.le_induction with
  | base => exact h
  | succ w _ ih =>
    rw [exitAt, exitAt]
    have hl : List.range 10 = 0 :: [1,2,3,4,5,6,7,8,9] := by decide
    rw [hl]
    exact congrArg (fun y => [1,2,3,4,5,6,7,8,9].foldl
      (fun z j => exitAt (d+j) w z) y) ih

private theorem follow {p D i a : ℕ}
    (hp : digitSum p=D) (hi : orbit i=p*10^w+e)
    (h : blockPoint D e a < 10^w) :
    orbit (i+a)=p*10^w+blockPoint D e a := by
  induction a with
  | zero => exact hi
  | succ a ih =>
    rw [blockPoint] at h
    have ha : blockPoint D e a < 10^w := by omega
    rw [← Nat.add_assoc, orbit, ih ha, concat p _ w ha, hp, blockPoint]
    omega

theorem realize (hd : 0<d) (ht : Actual d (w+1) t)
    (htest : Test d w (exitAt d w t) m) : Hit m := by
  obtain ⟨p,i,hp,hi⟩ := ht
  have h0 : digitSum (p*10)=d := by
    simpa only [Nat.add_zero,hp] using append p 0 (by decide)
  have hi' : orbit i = p*10*10^w+t := by rw [hi,pow_succ]; ring
  have hstep := exit_reached (B:=t+d+9*w+1) (p:=p*10) (by omega) hi'
    (by omega) (by omega)
  rw [h0] at hstep
  obtain ⟨n,hn⟩ := hstep.2
  have h1 : digitSum (p*10+1)=d+1 := by rw [append p 1 (by decide),hp]
  obtain ⟨a,ha,he⟩ := htest
  refine ⟨n+a+2,by omega,?_⟩
  rw [term,follow h1 hn ha,concat _ _ w ha,h1,he]

/-- If a tested start and a later actual start share their base class,
the specified value is attained. The earlier start need not itself be real. -/
theorem pair_hit (hd : 0<d) (hb : b≤w) (hv : w<v)
    (htest : Test d w (exitAt d w t) m) (hu : Actual d v u)
    (heq : exitAt d b t = exitAt d b u) : Hit m := by
  rw [carry_exit hb heq] at htest
  exact realize hd (restrict hu hv) htest

/-- Each label (w,z) represents a successful test at exponent w from
some genuine start in class z. Different labels may end at the same exit. -/
def Ticket (C d b m w z : ℕ) : Prop :=
  b≤w ∧ ∃ t<C, Actual d w t ∧ exitAt d b t = z ∧ Test d w (exitAt d w t) m

private theorem distinct_widths (hd : 0<d) (hm : ¬Hit m)
    (h : Ticket C d b m w z) (h' : Ticket C d b m v z) : v≤w := by
  obtain ⟨hb,t,_,_,he,htest⟩ := h
  obtain ⟨_,u,_,hu,he',_⟩ := h'
  by_contra! hl
  exact hm (pair_hit hd hb hl htest hu (he.trans he'.symm))

/-- A value missing from the sequence permits fewer successful tickets
than there are initial classes. One more class is reserved for a genuine
input above the entire range of observations. -/
theorem ticket_bound (hd : 0<d) (hc : C≤10^b) (hb : b≤v)
    (hv : d+9*v<C) (hm : ¬Hit m) (T : Finset (ℕ × ℕ))
    (ht : ∀ p∈T, p.1<v ∧ Ticket C d b m p.1 p.2) :
    T.card < (classes C d b).card := by
  have hinj : Set.InjOn Prod.snd (↑T : Set (ℕ × ℕ)) := by
    intro p hp r hr he
    have hp' := (ht p hp).2
    have hr' := (ht r hr).2
    change p.2 = r.2 at he
    rw [he] at hp'
    exact Prod.ext (le_antisymm (distinct_widths hd hm hr' hp')
      (distinct_widths hd hm hp' hr')) he
  have sub : T.image Prod.snd ⊆ classes C d b := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hw,t,htc,ha,he,_⟩ := (ht p hp).2
    rw [← he]
    exact in_classes ha hc hw htc
  obtain ⟨p,hp,hs,hprev,_,hq⟩ := choose_prefix d 0 (by omega)
  have hroom := hv.trans_le
    (hc.trans (Nat.pow_le_pow_right (by decide : 0<10) hb))
  obtain ⟨i,u,hi,hu,_⟩ := entrance hp hs hprev hq hd hroom
  have peak : Actual d v u := ⟨p,i,hs,hi⟩
  have hmem := in_classes peak hc hb (hu.trans hv)
  have absent : exitAt d b u ∉ T.image Prod.snd := by
    intro hex
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hex
    obtain ⟨hw,hw',t,_,_,het,htt⟩ := ht r hr
    exact hm (pair_hit hd hw' hw htt peak (het.trans he))
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_lt_card ⟨sub,fun reverse => absent (reverse hmem)⟩

/-- Actual output data. It is enough to identify an occurrence somewhere
in the initial C positions of the block. -/
def Observed (C d w e : ℕ) : Prop :=
  ∃ t<C, Actual d w t ∧ exitAt d w t = e

/-- Moving to the last child changes the row while retaining the exit. -/
theorem last_child (hd : 0<d) (hb : d+9*(w+1)≤C)
    (h : Observed C d (w+1) e) : Observed C (d+9) w e := by
  obtain ⟨t,hc,⟨p,i,hp,hi⟩,rfl⟩ := h
  let f := fun (z j : ℕ) => exitAt (d+j) w z
  have walk (a : ℕ) (ha : a≤9) :
      (List.range a).foldl f t < C ∧
      ∃ j, orbit j=(p*10+a)*10^w+(List.range a).foldl f t := by
    induction a with
    | zero =>
      simp only [List.range_zero,List.foldl_nil,Nat.add_zero]
      refine ⟨hc,i,?_⟩
      rw [hi,pow_succ]
      ring
    | succ a prev =>
      obtain ⟨ht',j,hj⟩ := prev (by omega)
      have ha' : digitSum (p*10+a)=d+a := by rw [append p a (by omega),hp]
      have hstep := exit_reached (p:=p*10+a) (by omega) hj ht' (by omega)
      rw [ha'] at hstep
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,← Nat.add_assoc]
      exact hstep
  obtain ⟨ht,j,hj⟩ := walk 9 (by decide)
  refine ⟨_,ht,⟨p*10+9,j,by rw [append p 9 (by decide),hp],hj⟩,?_⟩
  have eq : List.range 10=List.range 9++[9] := List.range_succ
  conv_rhs => rw [exitAt,eq,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem reindex (a l : ℕ) (ha : 0<a) (hb : a+9*(w+l)≤C)
    (h : Observed C a (w+l) e) : Observed C (a+9*l) w e := by
  induction l generalizing w with
  | zero => simpa using h
  | succ l ih =>
    have h' : Observed C (a+9*l) (w+1) e :=
      ih (by omega) (by rw [show w+1+l=w+(l+1) by omega]; exact h)
    rw [show a+9*(l+1)=a+9*l+9 by omega]
    exact last_child (by omega) (by omega) h'

/-- In particular, distinct pairs of exponent and outgoing offset give
at most one less than the full base image if the value is absent. -/
theorem observation_bound (hd : 0<d) (hc : C≤10^b) (hb : b≤v)
    (hv : d+9*v<C) (hm : ¬Hit m) (T : Finset (ℕ × ℕ))
    (ht : ∀ p∈T, b≤p.1 ∧ p.1<v ∧ Observed C d p.1 p.2 ∧ Test d p.1 p.2 m) :
    T.card < (classes C d b).card := by
  have hex (p : ℕ × ℕ) (hp : p∈T) := (ht p hp).2.2.1
  unfold Observed at hex
  choose! t ht' using hex
  let f := fun p : ℕ × ℕ => (p.1, exitAt d b (t p))
  have hinj : Set.InjOn f (↑T : Set (ℕ × ℕ)) := by
    intro p hp r hr he
    have hw := congrArg Prod.fst he
    have heq := congrArg Prod.snd he
    change p.1=r.1 at hw
    change exitAt d b (t p) = exitAt d b (t r) at heq
    have heq' := carry_exit (ht p hp).1 heq
    have he1 := (ht' p hp).2.2
    have he2 := (ht' r hr).2.2
    rw [he1,hw,he2] at heq'
    exact Prod.ext hw heq'
  rw [← Finset.card_image_of_injOn hinj]
  apply ticket_bound hd hc hb hv hm
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hlo,hhi,_,hpass⟩ := ht p hp
  obtain ⟨h1,h2,h3⟩ := ht' p hp
  rw [← h3] at hpass
  exact ⟨hhi,hlo,t p,h1,h2,rfl,hpass⟩

/-- A finite sufficient condition for one exact value on the true orbit.
The tested pairs may have been observed in different, lower rows. -/
theorem observed_hit (hd : 0<d) (hc : C≤10^b) (hb : b≤v)
    (hv : d+9*v<C) (T : Finset (ℕ × ℕ))
    (ht : ∀ p∈T, b≤p.1 ∧ p.1<v ∧ Test d p.1 p.2 m ∧
      ∃ a l, 0<a ∧ a+9*l=d ∧ Observed C a (p.1+l) p.2)
    (hs : (classes C d b).card ≤ T.card) :
    ∃ n, 1 ≤ n ∧ a065075 n = m := by
  by_contra hm
  have weaker (p : ℕ × ℕ) (hp : p∈T) :
      b≤p.1 ∧ p.1<v ∧ Observed C d p.1 p.2 ∧ Test d p.1 p.2 m := by
    obtain ⟨hlo,hhi,hpass,a,l,ha,he,ho⟩ := ht p hp
    have ho' := reindex a l ha (by omega) ho
    rw [he] at ho'
    exact ⟨hlo,hhi,ho',hpass⟩
  exact (not_lt_of_ge hs) (observation_bound hd hc hb hv hm T weaker)

#print axioms observed_hit
#print axioms reindex
#print axioms observation_bound
#print axioms pair_hit
#print axioms ticket_bound

end A065075Budget
