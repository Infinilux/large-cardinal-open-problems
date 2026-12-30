import MarkerTree

namespace Chromatic

def prefixNeighborhood (p : Branch) (n : Nat) : Neighborhood :=
  (List.range n).map (fun i => (i,Constraint.eq (p i)))

theorem admits_prefix {p : Branch} {n : Nat} {q : Marker} :
    Admits (prefixNeighborhood p n) q ↔ ∀ i < n, q i = some (p i) := by
  constructor
  · intro h i hi
    exact h (i,.eq (p i)) (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  · intro h c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact h i (List.mem_range.mp hi)

theorem admits_cons {N : Neighborhood} {p : Marker} {c : Nat × Constraint} :
    Admits (c :: N) p ↔ c.2.holds (p c.1) ∧ Admits N p := by
  constructor
  · exact fun h => ⟨h c (by simp),fun d hd => h d (by simp [hd])⟩
  · intro h d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h.1
    · exact h.2 d hd

theorem leaf_prefix {p x : Branch} {n : Nat}
    (h : Admits (prefixNeighborhood p n) (asMarker x)) :
    ∀ i < n, x i = p i :=
  fun i hi => Option.some.inj (admits_prefix.mp h i hi)

theorem finite_parent_prefix {s : Nat → Marker} {p : Marker} (h : Converges s p)
    {b : Branch} {n : Nat} (hp : ∀ i < n, p i = some (b i)) :
    Eventually (fun j => ∀ i < n, s j i = some (b i)) := by
  obtain ⟨K,hK⟩ := admits_eventually h (admits_prefix.mpr hp)
  exact ⟨K,fun j hj => admits_prefix.mp (hK j hj)⟩

-- From a convergent marker with the desired finite prefix and an infinite
-- coordinate e, sample leaves from distinct immediate children with
-- successively larger finite values at e.
theorem localize_one_leaf {X : Type} {d : Nat} (F : X → Branch)
    (T : MarkedTree X d) (hT : T.Good F) (N : Neighborhood)
    (hN : Admits N (T.root F)) :
    ∃ x : Fin d → Nat, Admits N (asMarker (F (T.erase.eval x))) := by
  obtain ⟨U,hU,hN'⟩ := localize F T hT N hN
  obtain ⟨E,hE,_⟩ := hU.erase_prunes.embed
  exact ⟨E (fun _ => 0),by rw [hE]; exact hN' _⟩

theorem choose_infty_leaf {X : Type} {d : Nat} (F : X → Branch)
    {p : Marker} {T : Nat → MarkedTree X d} (hT : (MarkedTree.node p T).Good F)
    {b : Branch} {e : Nat} (hp : ∀ i < e, p i = some (b i))
    (he : p e = none) (lo value : Nat) :
    ∃ j ≥ lo, ∃ x : Fin d → Nat,
      (∀ i < e, F ((T j).erase.eval x) i = b i) ∧ value < F ((T j).erase.eval x) e := by
  let N : Neighborhood := (e,.above value) :: prefixNeighborhood b e
  have hN : Admits N p := admits_cons.mpr ⟨by change Above (p e) value; rw [he]; trivial,
    admits_prefix.mpr hp⟩
  obtain ⟨K,hK⟩ := admits_eventually hT.2 hN
  let j := max K lo
  obtain ⟨x,hx⟩ := localize_one_leaf F (T j) (hT.1 j) N (hK j (by omega))
  have h := admits_cons.mp hx
  exact ⟨j,by omega,x,leaf_prefix h.2,h.1⟩

theorem infinity_leaf_sequence {X : Type} {d : Nat} (F : X → Branch)
    {p : Marker} {T : Nat → MarkedTree X d} (hT : (MarkedTree.node p T).Good F)
    {b : Branch} {e : Nat} (hp : ∀ i < e, p i = some (b i))
    (he : p e = none) :
    ∃ j : Nat → Nat, ∃ x : Nat → (Fin d → Nat),
      Increasing j ∧ Increasing (fun n => F ((T (j n)).erase.eval (x n)) e) ∧
      ∀ n i, i < e → F ((T (j n)).erase.eval (x n)) i = b i := by
  let Sel := Nat × (Fin d → Nat)
  let next (lo value : Nat) : Sel :=
    let h := choose_infty_leaf F hT hp he lo value
    ⟨Classical.choose h, Classical.choose (Classical.choose_spec h).2⟩
  have hn : ∀ lo value, lo ≤ (next lo value).1 ∧
      (∀ i < e, F ((T (next lo value).1).erase.eval (next lo value).2) i = b i) ∧
      value < F ((T (next lo value).1).erase.eval (next lo value).2) e := by
    intro lo value
    let h := choose_infty_leaf F hT hp he lo value
    exact ⟨(Classical.choose_spec h).1,Classical.choose_spec (Classical.choose_spec h).2⟩
  let seq : Nat → Sel := Nat.rec (next 0 0) (fun _ prev =>
    next (prev.1+1) (F ((T prev.1).erase.eval prev.2) e))
  let j := fun n => (seq n).1
  let x := fun n => (seq n).2
  refine ⟨j,x, increasing_of_steps (fun n => ?_), increasing_of_steps (fun n => ?_), ?_⟩
  · exact Nat.lt_of_succ_le (hn (j n+1) (F ((T (j n)).erase.eval (x n)) e)).1
  · exact (hn (j n+1) (F ((T (j n)).erase.eval (x n)) e)).2.2
  · intro n i hi
    cases n with
    | zero => exact (hn 0 0).2.1 i hi
    | succ n => exact (hn (j n+1) (F ((T (j n)).erase.eval (x n)) e)).2.1 i hi

-- Root-level and next-level separation for arbitrary samples from distinct children.
def tupleAt {d : Nat} (a b : Nat) (x : Fin d → Nat) : Fin (d+2) → Nat :=
  Fin.cases a (Fin.cases b x)

theorem tupleAt_outer {d : Nat} {a b c e : Nat} {x y : Fin d → Nat} (h : a ≠ c) :
    FinFirstDiff (tupleAt a b x) (tupleAt c e y) 0 :=
  ⟨h,fun k hk => False.elim (Fin.not_lt_zero k hk)⟩

theorem tupleAt_inner {d : Nat} {a b e : Nat} {x y : Fin d → Nat} (h : b ≠ e) :
    FinFirstDiff (tupleAt a b x) (tupleAt a e y) 1 := by
  refine ⟨h,fun k hk => ?_⟩
  have he : k = 0 := Fin.ext (by rw [Fin.lt_def] at hk; change k.val < 1 at hk; rw [Fin.val_zero]; omega)
  rw [he]; rfl

theorem increasing_injective {f : Nat → Nat} (hf : Increasing f) : Injective f := by
  intro i j he
  rcases Nat.lt_trichotomy i j with hh | hh | hh
  · have := hf i j hh; omega
  · exact hh
  · have := hf j i hh; omega

theorem sampled_lattice {d : Nat} {r : Fin (d+2) → Nat}
    {g : (Fin (d+2) → Nat) → Branch} (hg : FinGrid r g)
    {a : Nat → Nat} (ha : Injective a) {b : Nat → Nat → Nat}
    (hb : ∀ i, Injective (b i)) (x : Nat → Nat → (Fin d → Nat)) :
    Lattice (fun i j => g (tupleAt (a i) (b i j) (x i j))) (r 0) (r 1) :=
  ⟨fun _i _k _j _l h => hg _ _ 0 (tupleAt_outer (fun he => h (ha he))),
    fun i _j _l h => hg _ _ 1 (tupleAt_inner (fun he => h (hb i he)))⟩

-- If a sample of a two-level lattice maps into a single homogeneous set,
-- it contradicts an arbitrary Katetov reduction, regardless of injectivity.
theorem lattice_image_forbidden {C D : Type} {u : Nat → C} {v : Nat → D}
    {B : Branch → Prop} {F : Branch → Branch} (hF : Reduction u v B F)
    {g : Nat → Nat → Branch} {r s : Nat} (hg : Lattice g r s)
    (hB : ∀ i j, B (g i j)) (hv : v r ≠ v s) {c : C}
    (hc : MonoColor u (fun x => ∃ i j, F (g i j) = x) c) : False := by
  have hp := hF _ (mono_small hc)
  exact lattice_positive hg hv (small_mono hp (fun x hx => by
    obtain ⟨i,j,rfl⟩ := hx
    exact ⟨hB i j,i,j,rfl⟩))


def MarkedTree.child {X : Type} {d : Nat} (T : MarkedTree X (d+1)) (n : Nat) :
    MarkedTree X d :=
  match T with
  | .node _ children => children n

theorem MarkedTree.node_eq {X : Type} {d : Nat}
    (F : X → Branch) (T : MarkedTree X (d+1)) :
    T = .node (T.root F) T.child := by
  cases T; rfl

theorem MarkedTree.child_good {X : Type} {d : Nat} {F : X → Branch}
    {T : MarkedTree X (d+1)} (hT : T.Good F) :
    (∀ i, (T.child i).Good F) ∧ Converges (fun i => (T.child i).root F) (T.root F) := by
  cases T; exact hT

def sampleImage {X : Type} {d : Nat} (F : X → Branch)
    (T : Nat → MarkedTree X (d+1)) (a : Nat → Nat) (b : Nat → Nat → Nat)
    (x : Nat → Nat → Fin d → Nat) : Branch → Prop :=
  fun z => ∃ i j, F (((T (a i)).child (b i j)).erase.eval (x i j)) = z

def NoMonoLattice {C X : Type} (u : Nat → C) {d : Nat} (F : X → Branch)
    (T : Nat → MarkedTree X (d+1)) : Prop :=
  ∀ a, Injective a → ∀ b, (∀ i, Injective (b i)) → ∀ x c,
    ¬ MonoColor u (sampleImage F T a b x) c

theorem noMono_of_reduction {C D : Type} {u : Nat → C} {v : Nat → D}
    {B : Branch → Prop} {F : Branch → Branch} (hF : Reduction u v B F)
    {d : Nat} {p : Marker} {T : Nat → MarkedTree Branch (d+1)}
    {r : Fin (d+2) → Nat}
    (hgrid : FinGrid r ((MarkedTree.node p T).erase.eval))
    (hB : ∀ x, B ((MarkedTree.node p T).erase.eval x))
    (hv : v (r 0) ≠ v (r 1)) : NoMonoLattice u F T := by
  intro a ha b hb x c hc
  apply lattice_image_forbidden hF (sampled_lattice hgrid ha hb x) (fun i j => hB _) hv
    (c := c)
  have he : ∀ i j, (MarkedTree.node p T).erase.eval (tupleAt (a i) (b i j) (x i j)) =
    ((T (a i)).child (b i j)).erase.eval (x i j) := by
    intro i j
    change (T (a i)).erase.eval (Fin.cases (b i j) (x i j)) = _
    cases T (a i) <;> rfl
  exact fun z w hz hw n hn => hc z w
    (by obtain ⟨i,j,hh⟩ := hz; exact ⟨i,j,by rw [← he]; exact hh⟩)
    (by obtain ⟨i,j,hh⟩ := hw; exact ⟨i,j,by rw [← he]; exact hh⟩)
    n hn

theorem infinite_marker_rows_forbidden {C X : Type} {u : Nat → C}
    {d : Nat} {F : X → Branch} {T : Nat → MarkedTree X (d+1)}
    (hn : NoMonoLattice u F T) (hT : ∀ i, (T i).Good F)
    {b : Branch} {e : Nat} {a : Nat → Nat} (ha : Increasing a)
    (hp : ∀ i k, k < e → (T (a i)).root F k = some (b k))
    (he : ∀ i, (T (a i)).root F e = none) : False := by
  have hex : ∀ i, ∃ j : Nat → Nat, ∃ x : Nat → (Fin d → Nat),
      Increasing j ∧ Increasing (fun n => F (((T (a i)).child (j n)).erase.eval (x n)) e) ∧
        ∀ n k, k < e → F (((T (a i)).child (j n)).erase.eval (x n)) k = b k := by
    intro i
    apply infinity_leaf_sequence F (p := (T (a i)).root F) (T := (T (a i)).child)
    · rw [← (T (a i)).node_eq F]; exact hT (a i)
    · exact hp i
    · exact he i
  let j := fun i => Classical.choose (hex i)
  let x := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hchoice := fun i => Classical.choose_spec (Classical.choose_spec (hex i))
  let value := fun i n => F (((T (a i)).child (j i n)).erase.eval (x i n)) e
  obtain ⟨f,hf,hdisj⟩ := disjoint_refinement value (fun i => (hchoice i).2.1)
  let row := fun i n => j i (f i n)
  let leaf := fun i n => x i (f i n)
  have hrow : ∀ i, Injective (row i) :=
    fun i => increasing_injective (fun n m h => (hchoice i).1 _ _ (hf i n m h))
  apply hn a (increasing_injective ha) row hrow leaf (u e)
  intro z w hz hw n hdiff
  obtain ⟨i,k,rfl⟩ := hz
  obtain ⟨j,l,rfl⟩ := hw
  have hs : FirstDiff
      (F (((T (a i)).child (row i k)).erase.eval (leaf i k)))
      (F (((T (a j)).child (row j l)).erase.eval (leaf j l))) e := by
    refine ⟨?_,fun m hm => ((hchoice i).2.2 (f i k) m hm).trans
      ((hchoice j).2.2 (f j l) m hm).symm⟩
    intro eq
    obtain ⟨hi,hk⟩ := hdisj i k j l eq
    subst j; subst l
    exact hdiff.1 rfl
  rw [firstDiff_unique hdiff hs]

theorem select_increasing {P : Nat → Prop} (v : Nat → Nat)
    (h : ∀ lo value, ∃ i ≥ lo, P i ∧ value < v i) :
    ∃ a, Increasing a ∧ Increasing (fun n => v (a n)) ∧ ∀ n, P (a n) := by
  let next := fun lo value => Classical.choose (h lo value)
  have hn : ∀ lo value, lo ≤ next lo value ∧ P (next lo value) ∧ value < v (next lo value) :=
    fun lo value => Classical.choose_spec (h lo value)
  let a : Nat → Nat := Nat.rec (next 0 0) (fun _ prev => next (prev+1) (v prev))
  refine ⟨a,increasing_of_steps (fun n => Nat.lt_of_succ_le (hn (a n+1) (v (a n))).1),
    increasing_of_steps (fun n => (hn (a n+1) (v (a n))).2.2),fun n => ?_⟩
  cases n with
  | zero => exact (hn 0 0).2.1
  | succ n => exact (hn (a n+1) (v (a n))).2.1

def UniformCross {C X : Type} (u : Nat → C) {d : Nat}
    (F : X → Branch) (T : Nat → MarkedTree X d) : Prop :=
  ∃ c : C, ∃ depth : Nat → Nat, ∀ i j, i < j →
    u (depth i) = c ∧ ∀ x y : Fin d → Nat,
      FirstDiff (F ((T i).erase.eval x)) (F ((T j).erase.eval y)) (depth i)

-- Case A of the candidate canonization proof: first infinite coordinate
-- of the limiting marker.  Duplicate infinite markers would yield a
-- monochromatic lattice; otherwise localize children to distinct finite values.
theorem cross_infinite_parent {C X : Type} {u : Nat → C} {d : Nat}
    {F : X → Branch} {p : Marker} {T : Nat → MarkedTree X (d+1)}
    (hT : (MarkedTree.node p T).Good F) (hn : NoMonoLattice u F T)
    {b : Branch} {e : Nat} (hp : ∀ i < e, p i = some (b i)) (he : p e = none) :
    ∃ a, Increasing a ∧ ∃ U : Nat → MarkedTree X (d+1),
      (∀ i, MarkedPrunes (T (a i)) (U i)) ∧ UniformCross u F U := by
  classical
  obtain ⟨K,hK⟩ := finite_parent_prefix hT.2 hp
  have hbound : ¬ Unbounded (fun i => (T i).root F e = none) := by
    intro hub
    have hub' : Unbounded (fun i => K ≤ i ∧ (T i).root F e = none) := by
      intro n
      obtain ⟨m,hm,h⟩ := hub (max n K)
      exact ⟨m,by omega,by omega,h⟩
    obtain ⟨a,ha,hmem⟩ := unbounded_enumeration hub'
    exact infinite_marker_rows_forbidden hn hT.1 ha
      (fun i => hK (a i) (hmem i).1) (fun i => (hmem i).2)
  obtain ⟨N,hN⟩ := not_unbounded_bound hbound
  have hdiv : ∀ value, Eventually (fun i => Above ((T i).root F e) value) := by
    have h := hT.2 e
    rw [he] at h
    exact h
  let val := fun i => ((T i).root F e).getD 0
  have hex : ∀ lo value, ∃ i ≥ lo, (K ≤ i ∧ N ≤ i) ∧ value < val i := by
    intro lo value
    obtain ⟨M,hM⟩ := hdiv value
    let i := max lo (max K (max N M))
    have hi : N ≤ i := by omega
    have hne := hN i hi
    have hh := hM i (by omega)
    refine ⟨i,by omega,⟨by omega,hi⟩,?_⟩
    change value < ((T i).root F e).getD 0
    cases hx : (T i).root F e with
    | none => exact False.elim (hne hx)
    | some q =>
      change Above ((T i).root F e) value at hh
      rw [hx] at hh
      exact hh
  obtain ⟨a,ha,hval,hmem⟩ := select_increasing val hex
  have hfinite : ∀ i, (T (a i)).root F e = some (val (a i)) := by
    intro i
    have hneg := hN (a i) (hmem i).2
    change (T (a i)).root F e = some (((T (a i)).root F e).getD 0)
    cases hh : (T (a i)).root F e with
    | none => exact False.elim (hneg hh)
    | some q => rfl
  let Q := fun i => (e,Constraint.eq (val (a i))) :: prefixNeighborhood b e
  have hQ : ∀ i, Admits (Q i) ((T (a i)).root F) :=
    fun i => admits_cons.mpr ⟨hfinite i,admits_prefix.mpr (hK (a i) (hmem i).1)⟩
  have hloc := fun i => localize F (T (a i)) (hT.1 _) (Q i) (hQ i)
  let U := fun i => Classical.choose (hloc i)
  have hU := fun i => Classical.choose_spec (hloc i)
  refine ⟨a,ha,U,fun i => (hU i).1,u e,fun _ => e,fun i j hij => ⟨rfl,fun x y => ?_⟩⟩
  have hx := admits_cons.mp ((hU i).2 x)
  have hy := admits_cons.mp ((hU j).2 y)
  have hxe : F ((U i).erase.eval x) e = val (a i) := Option.some.inj hx.1
  have hye : F ((U j).erase.eval y) e = val (a j) := Option.some.inj hy.1
  exact ⟨by rw [hxe,hye]; exact Nat.ne_of_lt (hval i j hij),
    fun k hk => (leaf_prefix hx.2 k hk).trans (leaf_prefix hy.2 k hk).symm⟩


def ConstantSamples {X : Type} {d : Nat} (F : X → Branch)
    (T : MarkedTree X (d+1)) (b : Branch) : Prop :=
  Unbounded (fun j => ∃ x : Fin d → Nat, F ((T.child j).erase.eval x) = b)

theorem constant_rows_forbidden {C X : Type} {u : Nat → C}
    {d : Nat} {F : X → Branch} {T : Nat → MarkedTree X (d+1)}
    (hn : NoMonoLattice u F T) {b : Nat → Branch} {a : Nat → Nat} (ha : Increasing a)
    (hs : ∀ i, ConstantSamples F (T (a i)) (b i)) {c : C}
    (hc : MonoColor u (fun y => ∃ i, b i = y) c) : False := by
  have hex := fun i => unbounded_enumeration (hs i)
  let j := fun i => Classical.choose (hex i)
  have hj := fun i => Classical.choose_spec (hex i)
  let x := fun i n => Classical.choose ((hj i).2 n)
  have hx := fun i n => Classical.choose_spec ((hj i).2 n)
  apply hn a (increasing_injective ha) j (fun i => increasing_injective (hj i).1) x c
  intro z w hz hw n hd
  exact hc z w (by obtain ⟨i,j,rfl⟩ := hz; exact ⟨i,(hx i j).symm⟩)
    (by obtain ⟨i,j,rfl⟩ := hw; exact ⟨i,(hx i j).symm⟩) n hd

theorem choose_departing_leaf {X : Type} {d : Nat} (F : X → Branch)
    (T : MarkedTree X (d+1)) (hT : T.Good F)
    {b : Branch} (hp : T.root F = asMarker b) (hn : ¬ ConstantSamples F T b)
    (lo depth : Nat) :
    ∃ j ≥ lo, ∃ x : Fin d → Nat, ∃ e > depth,
      FirstDiff b (F ((T.child j).erase.eval x)) e := by
  obtain ⟨N,hN⟩ := not_unbounded_bound hn
  have hgood := T.child_good hT
  have hprefix : Admits (prefixNeighborhood b (depth+1)) (T.root F) := by
    rw [hp]; exact admits_prefix.mpr (fun _ _ => rfl)
  obtain ⟨K,hK⟩ := admits_eventually hgood.2 hprefix
  let j := max lo (max N K)
  obtain ⟨x,hx⟩ := localize_one_leaf F (T.child j) (hgood.1 j)
    _ (hK j (by omega))
  have hne : b ≠ F ((T.child j).erase.eval x) := fun he => hN j (by omega) ⟨x,he.symm⟩
  obtain ⟨e,he⟩ := firstDiff_of_ne hne
  have hgt : depth < e := by
    apply Classical.byContradiction
    intro hh
    exact he.1 (leaf_prefix hx e (by omega)).symm
  exact ⟨j,by omega,x,e,hgt,he⟩

theorem departing_leaf_sequence {X : Type} {d : Nat} (F : X → Branch)
    (T : MarkedTree X (d+1)) (hT : T.Good F) {b : Branch}
    (hp : T.root F = asMarker b) (hn : ¬ ConstantSamples F T b) :
    ∃ j : Nat → Nat, ∃ x : Nat → (Fin d → Nat), ∃ e : Nat → Nat,
      Increasing j ∧ Increasing e ∧
        ∀ n, FirstDiff b (F ((T.child (j n)).erase.eval (x n))) (e n) := by
  let Sel := Nat × (Fin d → Nat) × Nat
  let next (lo depth : Nat) : Sel :=
    let h := choose_departing_leaf F T hT hp hn lo depth
    let hx := (Classical.choose_spec h).2
    ⟨Classical.choose h,Classical.choose hx,Classical.choose (Classical.choose_spec hx)⟩
  have hnext : ∀ lo depth, lo ≤ (next lo depth).1 ∧ depth < (next lo depth).2.2 ∧
      FirstDiff b (F ((T.child (next lo depth).1).erase.eval (next lo depth).2.1))
        (next lo depth).2.2 := by
    intro lo depth
    let h := choose_departing_leaf F T hT hp hn lo depth
    let hx := (Classical.choose_spec h).2
    exact ⟨(Classical.choose_spec h).1,Classical.choose_spec (Classical.choose_spec hx)⟩
  let seq : Nat → Sel := Nat.rec (next 0 0) (fun _ prev => next (prev.1+1) prev.2.2)
  let j := fun n => (seq n).1
  let x := fun n => (seq n).2.1
  let e := fun n => (seq n).2.2
  exact ⟨j,x,e,increasing_of_steps (fun n => Nat.lt_of_succ_le (hnext (j n+1) (e n)).1),
    increasing_of_steps (fun n => (hnext (j n+1) (e n)).2.1),
    fun n => by cases n with
    | zero => exact (hnext 0 0).2.2
    | succ n => exact (hnext (j n+1) (e n)).2.2⟩

theorem departing_rows_forbidden {k : Nat} {X : Type} {u : Nat → Fin k}
    {d : Nat} {F : X → Branch} {T : Nat → MarkedTree X (d+1)}
    (hT : ∀ i, (T i).Good F) (hn : NoMonoLattice u F T)
    {b : Branch} {a : Nat → Nat} (ha : Increasing a)
    (hp : ∀ i, (T (a i)).root F = asMarker b)
    (hnot : ∀ i, ¬ ConstantSamples F (T (a i)) b) : False := by
  have h : ∀ i, ∃ j : Nat → Nat, ∃ x : Nat → (Fin d → Nat), ∃ e : Nat → Nat,
      Increasing j ∧ Increasing e ∧
        ∀ n, FirstDiff b (F (((T (a i)).child (j n)).erase.eval (x n))) (e n) :=
    fun i => departing_leaf_sequence F (T (a i)) (hT _) (hp i) (hnot i)
  let j := fun i => Classical.choose (h i)
  let x := fun i => Classical.choose (Classical.choose_spec (h i))
  let e := fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (h i)))
  have hchoice := fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h i)))
  have hcol : ∀ i, ∃ c : Fin k, ∃ f, Increasing f ∧ ∀ n, u (e i (f n)) = c := by
    intro i
    obtain ⟨c,hc⟩ := unbounded_finite_color (fun n => u (e i n))
    obtain ⟨f,hf,hm⟩ := unbounded_enumeration hc
    exact ⟨c,f,hf,hm⟩
  let c := fun i => Classical.choose (hcol i)
  let f := fun i => Classical.choose (Classical.choose_spec (hcol i))
  have hf := fun i => Classical.choose_spec (Classical.choose_spec (hcol i))
  obtain ⟨color,hcolor⟩ := unbounded_finite_color c
  obtain ⟨s,hs,hsc⟩ := unbounded_enumeration hcolor
  let E := fun i n => e (s i) (f (s i) n)
  have hE : ∀ i, Increasing (E i) :=
    fun i m n hmn => (hchoice (s i)).2.1 _ _ ((hf (s i)).1 m n hmn)
  obtain ⟨t,ht,hdisj⟩ := disjoint_refinement E hE
  let a' := fun i => a (s i)
  let j' := fun i n => j (s i) (f (s i) (t i n))
  let x' := fun i n => x (s i) (f (s i) (t i n))
  let e' := fun i n => E i (t i n)
  apply hn a' (increasing_injective (fun i j h => ha _ _ (hs i j h))) j'
    (fun i => increasing_injective (fun m n h => (hchoice (s i)).1 _ _
      ((hf (s i)).1 _ _ (ht i m n h)))) x' color
  intro z w hz hw n hd
  obtain ⟨i,m,rfl⟩ := hz
  obtain ⟨k,l,rfl⟩ := hw
  have hleft : FirstDiff b (F (((T (a' i)).child (j' i m)).erase.eval (x' i m))) (e' i m) :=
    (hchoice (s i)).2.2 _
  have hright : FirstDiff b (F (((T (a' k)).child (j' k l)).erase.eval (x' k l))) (e' k l) :=
    (hchoice (s k)).2.2 _
  have hcolor' : ∀ i n, u (e' i n) = color :=
    fun i n => ((hf (s i)).2 (t i n)).trans (hsc i)
  rcases Nat.lt_trichotomy (e' i m) (e' k l) with hh | hh | hh
  · rw [firstDiff_unique hd (firstDiff_min hleft hright hh)]
    exact hcolor' i m
  · obtain ⟨he,hm⟩ := hdisj i m k l hh
    subst k; subst l
    exact False.elim (hd.1 rfl)
  · rw [firstDiff_unique hd (firstDiff_symm (firstDiff_min hright hleft hh))]
    exact hcolor' k l

theorem duplicate_finite_markers_bounded {k : Nat} {X : Type} {u : Nat → Fin k}
    {d : Nat} {F : X → Branch} {T : Nat → MarkedTree X (d+1)}
    (hT : ∀ i, (T i).Good F) (hn : NoMonoLattice u F T) (b : Branch) :
    ¬ Unbounded (fun i => (T i).root F = asMarker b) := by
  classical
  intro hub
  by_cases hconstant : Unbounded (fun i => (T i).root F = asMarker b ∧ ConstantSamples F (T i) b)
  · obtain ⟨a,ha,hm⟩ := unbounded_enumeration hconstant
    apply constant_rows_forbidden hn ha (fun i => (hm i).2) (c := u 0)
    intro z w hz hw n hd
    obtain ⟨i,rfl⟩ := hz
    obtain ⟨j,rfl⟩ := hw
    exact False.elim (hd.1 rfl)
  · obtain ⟨N,hN⟩ := not_unbounded_bound hconstant
    have hub' : Unbounded (fun i => (T i).root F = asMarker b ∧ ¬ ConstantSamples F (T i) b) := by
      intro n
      obtain ⟨m,hm,he⟩ := hub (max n N)
      exact ⟨m,by omega,he,fun hh => hN m (by omega) ⟨he,hh⟩⟩
    obtain ⟨a,ha,hm⟩ := unbounded_enumeration hub'
    exact departing_rows_forbidden hT hn ha (fun i => (hm i).1) (fun i => (hm i).2)

def MarkerDeparture (q : Marker) (b : Branch) (e : Nat) : Prop :=
  q e ≠ some (b e) ∧ ∀ m < e, q m = some (b m)

theorem marker_departure_exists {q : Marker} {b : Branch} (h : q ≠ asMarker b) :
    ∃ e, MarkerDeparture q b e := by
  classical
  have hex : ∃ e, q e ≠ some (b e) := by
    apply Classical.byContradiction
    intro hn
    exact h (funext fun i => Classical.byContradiction fun he => hn ⟨i,he⟩)
  obtain ⟨e,he,hmin⟩ := least_nat hex
  exact ⟨e,he,fun m hm => Classical.byContradiction fun hn => by have := hmin m hn; omega⟩

-- Case B: parent's marker is an actual branch.  Once duplicate markers
-- are excluded, first departures tend to infinity; equal colors are selected
-- by the finite pigeonhole principle and leaf images localized.
theorem cross_finite_parent {k : Nat} {X : Type} {u : Nat → Fin k}
    {d : Nat} {F : X → Branch} {b : Branch} {T : Nat → MarkedTree X (d+1)}
    (hT : (MarkedTree.node (asMarker b) T).Good F) (hn : NoMonoLattice u F T) :
    ∃ a, Increasing a ∧ ∃ U : Nat → MarkedTree X (d+1),
      (∀ i, MarkedPrunes (T (a i)) (U i)) ∧ UniformCross u F U := by
  classical
  obtain ⟨N,hN⟩ := not_unbounded_bound (duplicate_finite_markers_bounded hT.1 hn b)
  let depth : Nat → Nat := fun i =>
    if h : N ≤ i then Classical.choose (marker_departure_exists (hN i h)) else 0
  have hdepth : ∀ i ≥ N, MarkerDeparture ((T i).root F) b (depth i) := by
    intro i hi
    simp only [depth,dite_eq_left hi]
    exact Classical.choose_spec (marker_departure_exists (hN i hi))
  have hex : ∀ lo value, ∃ i ≥ lo, N ≤ i ∧ value < depth i := by
    intro lo value
    obtain ⟨K,hK⟩ := finite_parent_prefix hT.2 (b := b) (n := value+1) (fun _ _ => rfl)
    let i := max lo (max N K)
    have hh := hdepth i (by omega)
    have hgt : value < depth i := by
      apply Classical.byContradiction
      intro he
      exact hh.1 (hK i (by omega) (depth i) (by omega))
    exact ⟨i,by omega,by omega,hgt⟩
  obtain ⟨a,ha,hdep,hmem⟩ := select_increasing depth hex
  obtain ⟨c,hc⟩ := unbounded_finite_color (fun n => u (depth (a n)))
  obtain ⟨f,hf,hfc⟩ := unbounded_enumeration hc
  let A := fun i => a (f i)
  let D := fun i => depth (A i)
  let Q := fun i => (D i,Constraint.neq (b (D i))) :: prefixNeighborhood b (D i)
  have hQ : ∀ i, Admits (Q i) ((T (A i)).root F) := fun i =>
    admits_cons.mpr ⟨(hdepth (A i) (hmem (f i))).1,
      admits_prefix.mpr (hdepth (A i) (hmem (f i))).2⟩
  have hloc := fun i => localize F (T (A i)) (hT.1 _) (Q i) (hQ i)
  let U := fun i => Classical.choose (hloc i)
  have hU := fun i => Classical.choose_spec (hloc i)
  have hdiff : ∀ i x, FirstDiff b (F ((U i).erase.eval x)) (D i) := by
    intro i x
    have h := admits_cons.mp ((hU i).2 x)
    refine ⟨fun he => h.1 (congrArg some he.symm),fun m hm => (leaf_prefix h.2 m hm).symm⟩
  refine ⟨A,fun i j h => ha _ _ (hf i j h),U,fun i => (hU i).1,
    c,D,fun i j hij => ⟨hfc i,fun x y => ?_⟩⟩
  exact firstDiff_min (hdiff i x) (hdiff j y) (hdep _ _ (hf i j hij))

theorem cross_separation {k : Nat} {X : Type} {u : Nat → Fin k}
    {d : Nat} {F : X → Branch} {p : Marker} {T : Nat → MarkedTree X (d+1)}
    (hT : (MarkedTree.node p T).Good F) (hn : NoMonoLattice u F T) :
    ∃ a, Increasing a ∧ ∃ U : Nat → MarkedTree X (d+1),
      (∀ i, MarkedPrunes (T (a i)) (U i)) ∧ UniformCross u F U := by
  classical
  let b := fun i => (p i).getD 0
  by_cases he : ∃ e, p e = none
  · obtain ⟨e,he,hmin⟩ := least_nat he
    have hp : ∀ i < e, p i = some (b i) := by
      intro i hi
      change p i = some ((p i).getD 0)
      cases h : p i with
      | none => have := hmin i h; omega
      | some n => rfl
    exact cross_infinite_parent hT hn hp he
  · have hp : p = asMarker b := by
      funext i
      change p i = some ((p i).getD 0)
      cases h : p i with
      | none => exact False.elim (he ⟨i,h⟩)
      | some n => rfl
    rw [hp] at hT
    exact cross_finite_parent hT hn

#print axioms infinity_leaf_sequence
#print axioms sampled_lattice
#print axioms lattice_image_forbidden
#print axioms noMono_of_reduction
#print axioms cross_infinite_parent
#print axioms cross_finite_parent
#print axioms cross_separation
end Chromatic
