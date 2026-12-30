import CrossSeparation

namespace Chromatic

theorem uniform_cross_prune {C X : Type} {u : Nat → C} {d : Nat}
    {F : X → Branch} {T U : Nat → MarkedTree X d} (h : UniformCross u F T)
    {a : Nat → Nat} (ha : Increasing a) (hp : ∀ i, MarkedPrunes (T (a i)) (U i)) :
    UniformCross u F U := by
  obtain ⟨c,depth,hc⟩ := h
  refine ⟨c,fun i => depth (a i),fun i j hij => ?_⟩
  obtain ⟨E,hE,_⟩ := (hp i).erase_prunes.embed
  obtain ⟨G,hG,_⟩ := (hp j).erase_prunes.embed
  exact ⟨(hc _ _ (ha i j hij)).1,fun x y => by
    rw [← hE x,← hG y]
    exact (hc _ _ (ha i j hij)).2 (E x) (G y)⟩

theorem no_constant_samples_after_cross {C X : Type} {u : Nat → C} {d : Nat}
    {F : X → Branch} {T : Nat → MarkedTree X (d+1)}
    (hn : NoMonoLattice u F T) (hc : UniformCross u F T) :
    ¬ Unbounded (fun i => ∃ b, ConstantSamples F (T i) b) := by
  intro hub
  obtain ⟨a,ha,hm⟩ := unbounded_enumeration hub
  let b := fun i => Classical.choose (hm i)
  have hb := fun i => Classical.choose_spec (hm i)
  obtain ⟨color,depth,hcolor⟩ := hc
  apply constant_rows_forbidden hn ha hb (c := color)
  intro z w hz hw n hd
  obtain ⟨i,rfl⟩ := hz
  obtain ⟨j,rfl⟩ := hw
  have lift : ∀ i, ∃ x : Fin (d+1) → Nat, F ((T (a i)).erase.eval x) = b i := by
    intro i
    obtain ⟨k,_,x,hx⟩ := hb i 0
    refine ⟨Fin.cases k x,?_⟩
    have he : ∀ W : MarkedTree X (d+1), W.erase.eval (Fin.cases k x) =
        (W.child k).erase.eval x := by intro W; cases W; rfl
    rw [he]
    exact hx
  obtain ⟨x,hx⟩ := lift i
  obtain ⟨y,hy⟩ := lift j
  rcases Nat.lt_trichotomy i j with hh | hh | hh
  · have h := (hcolor (a i) (a j) (ha i j hh)).2 x y
    rw [hx,hy] at h
    rw [firstDiff_unique hd h]
    exact (hcolor _ _ (ha i j hh)).1
  · subst j; exact False.elim (hd.1 rfl)
  · have h := (hcolor (a j) (a i) (ha j i hh)).2 y x
    rw [hx,hy] at h
    rw [firstDiff_unique hd (firstDiff_symm h)]
    exact (hcolor _ _ (ha j i hh)).1

-- Base of the finite-height induction.  A height-one good marked tree
-- without a constant infinite sample admits an actual uniform cross
-- family, by the two cases of the parent's marker.
theorem height_one_uniform {k : Nat} {X : Type} {u : Nat → Fin k}
    {F : X → Branch} (T : MarkedTree X 1) (hT : T.Good F)
    (hn : ∀ b, ¬ ConstantSamples F T b) :
    ∃ a, Increasing a ∧ UniformCross u F (fun i => T.child (a i)) := by
  classical
  let p := T.root F
  let b := fun i => (p i).getD 0
  by_cases he : ∃ e, p e = none
  · obtain ⟨e,he,hmin⟩ := least_nat he
    have hp : ∀ i < e, p i = some (b i) := by
      intro i hi
      change p i = some ((p i).getD 0)
      cases h : p i with
      | none => have := hmin i h; omega
      | some n => rfl
    have hgood : (MarkedTree.node p T.child).Good F := by
      rw [← T.node_eq F]; exact hT
    obtain ⟨j,x,hj,hvalue,hprefix⟩ := infinity_leaf_sequence F hgood hp he
    refine ⟨j,hj,u e,fun _ => e,fun i j' hij => ⟨rfl,fun y z => ?_⟩⟩
    have hy : y = x i := funext fun t => Fin.elim0 t
    have hz : z = x j' := funext fun t => Fin.elim0 t
    subst y; subst z
    exact ⟨Nat.ne_of_lt (hvalue i j' hij),fun m hm =>
      (hprefix i m hm).trans (hprefix j' m hm).symm⟩
  · have hp : p = asMarker b := by
      funext i
      change p i = some ((p i).getD 0)
      cases h : p i with
      | none => exact False.elim (he ⟨i,h⟩)
      | some n => rfl
    obtain ⟨j,x,depth,hj,hdep,hfirst⟩ := departing_leaf_sequence F T hT hp (hn b)
    obtain ⟨c,hc⟩ := unbounded_finite_color (fun n => u (depth n))
    obtain ⟨f,hf,hfc⟩ := unbounded_enumeration hc
    refine ⟨fun i => j (f i),fun i k h => hj _ _ (hf i k h),c,fun i => depth (f i),
      fun i k hik => ⟨hfc i,fun y z => ?_⟩⟩
    have hy : y = x (f i) := funext fun t => Fin.elim0 t
    have hz : z = x (f k) := funext fun t => Fin.elim0 t
    subst y; subst z
    exact firstDiff_min (hfirst (f i)) (hfirst (f k)) (hdep _ _ (hf i k hik))

theorem unbounded_list_color {X : Type} (L : List X) (f : Nat → X)
    (h : ∀ i, f i ∈ L) : ∃ c, Unbounded (fun i => f i = c) := by
  let P := fun c n => ∃ i ≥ n, f i = c
  obtain ⟨c,_,hc⟩ := finite_prefix_choice L P
    (fun c a b hab h => by obtain ⟨i,hi,hc⟩ := h; exact ⟨i,by omega,hc⟩)
    (fun n => ⟨f n,h n,n,Nat.le_refl _,rfl⟩)
  exact ⟨c,hc⟩

theorem uniform_cross_prefix_agreement {C X : Type} {u : Nat → C} {d : Nat}
    {F : X → Branch} {T : Nat → MarkedTree X d} {c : C} {depth : Nat → Nat}
    (h : ∀ i j, i < j → u (depth i) = c ∧ ∀ x y : Fin d → Nat,
      FirstDiff (F ((T i).erase.eval x)) (F ((T j).erase.eval y)) (depth i)) :
    ∀ i x y n, n < depth i → F ((T i).erase.eval x) n = F ((T i).erase.eval y) n := by
  intro i x y n hn
  have hx := (h i (i+1) (by omega)).2 x (fun _ => 0)
  have hy := (h i (i+1) (by omega)).2 y (fun _ => 0)
  exact (hx.2 n hn).trans (hy.2 n hn).symm


theorem firstDiff_cons {d : Nat} {a : Nat} {x y : Fin d → Nat} {i : Fin d}
    (h : FinFirstDiff x y i) : FinFirstDiff (Fin.cases a x) (Fin.cases a y) i.succ := by
  refine ⟨h.1,fun j hj => ?_⟩
  revert hj
  refine Fin.cases ?_ (fun j => ?_) j
  · intro _; rfl
  · intro hj
    exact h.2 j (Fin.succ_lt_succ_iff.mp hj)

theorem eval_child {X : Type} {d : Nat} (T : MarkedTree X (d+1))
    (a : Nat) (x : Fin d → Nat) :
    T.erase.eval (Fin.cases a x) = (T.child a).erase.eval x := by
  cases T; rfl

theorem grid_child {d : Nat} {r : Fin (d+1) → Nat} {T : MarkedTree Branch (d+1)}
    (h : FinGrid r T.erase.eval) (a : Nat) :
    FinGrid (fun j => r j.succ) (T.child a).erase.eval := by
  intro x y i hi
  simpa only [eval_child] using h (Fin.cases a x) (Fin.cases a y) i.succ (firstDiff_cons hi)

theorem belongs_pruned {d : Nat} {T U : MarkedTree Branch d}
    (h : MarkedPrunes T U) {B : Branch → Prop} (hb : ∀ x, B (T.erase.eval x)) :
    ∀ x, B (U.erase.eval x) := by
  obtain ⟨E,hE,_⟩ := h.erase_prunes.embed
  exact fun x => by rw [← hE x]; exact hb (E x)

theorem grid_pruned {d : Nat} {T U : MarkedTree Branch d}
    (h : MarkedPrunes T U) {r : Fin d → Nat} (hg : FinGrid r T.erase.eval) :
    FinGrid r U.erase.eval :=
  pruned_grid h.erase_prunes id hg

theorem MarkedPrunes.trans {X : Type} {d : Nat} {T U V : MarkedTree X d}
    (h : MarkedPrunes T U) (h' : MarkedPrunes U V) : MarkedPrunes T V := by
  induction h with
  | leaf x => cases h'; exact .leaf x
  | node f hf h ih =>
    cases h' with
    | node g hg h' =>
      exact .node (fun i => f (g i)) (fun i j hij => hf _ _ (hg i j hij))
        (fun i => ih (g i) (h' i))

theorem MarkedPrunes.refl {X : Type} {d : Nat} (T : MarkedTree X d) :
    MarkedPrunes T T := by
  induction T with
  | leaf x => exact .leaf x
  | node p T ih => exact .node id (fun i j h => h) ih

-- Canonize a height-one tree; actual depths of its one color are obtained
-- from a pair of retained children.
theorem height_one_canonized {k : Nat} {u : Nat → Fin k}
    {F : Branch → Branch} (T : MarkedTree Branch 1) (hT : T.Good F)
    (hn : ∀ b, ¬ ConstantSamples F T b) :
    ∃ U : MarkedTree Branch 1, MarkedPrunes T U ∧
      ∃ t : Fin 1 → Nat, (∀ i j, i < j → t i < t j) ∧
      Canonized u F U.erase.eval (fun i => u (t i)) ∧
      ∀ i, ∃ x y, FinFirstDiff x y i ∧ FirstDiff (F (U.erase.eval x)) (F (U.erase.eval y)) (t i) := by
  obtain ⟨a,ha,c,depth,hcross⟩ := height_one_uniform (u := u) T hT hn
  let U : MarkedTree Branch 1 := .node (T.root F) (fun i => T.child (a i))
  have hp : MarkedPrunes T U := by
    exact (by rw [T.node_eq F]; exact .node a ha (fun i => MarkedPrunes.refl _))
  have hcolor : u (depth 0) = c := (hcross 0 1 (by omega)).1
  refine ⟨U,hp,fun _ => depth 0,fun i j h => ?_,?_,?_⟩
  · have hi : i.val = 0 := by have := i.isLt; omega
    have hj : j.val = 0 := by have := j.isLt; omega
    rw [Fin.lt_def] at h
    omega
  · intro x y i hi
    have hei : i = 0 := Fin.ext (by rw [Fin.val_zero]; have := i.isLt; omega)
    subst i
    rcases Nat.lt_or_gt_of_ne hi.1 with hh | hh
    · exact ⟨depth (x 0),(hcross _ _ hh).2 _ _,(hcross _ _ hh).1.trans hcolor.symm⟩
    · exact ⟨depth (y 0),firstDiff_symm ((hcross _ _ hh).2 _ _),(hcross _ _ hh).1.trans hcolor.symm⟩
  · intro i
    have hei : i = 0 := Fin.ext (by rw [Fin.val_zero]; have := i.isLt; omega)
    subst i
    exact ⟨fun _ => 0,fun _ => 1,⟨by decide,fun k hk => False.elim (Fin.not_lt_zero k hk)⟩,
      (hcross 0 1 (by omega)).2 _ _⟩

-- The color of a split of a canonized grid is independent of which leaf pair
-- realizes that split.  Joining uniformly canonized children preserves this.
theorem join_canonized {k : Nat} {u : Nat → Fin k} {d : Nat}
    {F : Branch → Branch} {T : Nat → MarkedTree Branch d} {p : Marker}
    {c : Fin k} {depth : Nat → Nat} {colors : Fin d → Fin k}
    (hcross : ∀ i j, i < j → u (depth i) = c ∧ ∀ x y : Fin d → Nat,
      FirstDiff (F ((T i).erase.eval x)) (F ((T j).erase.eval y)) (depth i))
    (hcanon : ∀ i, Canonized u F (T i).erase.eval colors) :
    Canonized u F (MarkedTree.node p T).erase.eval (Fin.cases c colors) := by
  intro x y i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro hi
    rcases Nat.lt_or_gt_of_ne hi.1 with h | h
    · exact ⟨depth (x 0),(hcross _ _ h).2 _ _,(hcross _ _ h).1⟩
    · exact ⟨depth (y 0),firstDiff_symm ((hcross _ _ h).2 _ _),(hcross _ _ h).1⟩
  · intro hi
    have he : x 0 = y 0 := hi.2 0 (by rw [Fin.lt_def,Fin.val_zero,Fin.val_succ]; omega)
    have hd : FinFirstDiff (fun q => x q.succ) (fun q => y q.succ) j :=
      ⟨hi.1,fun q hq => hi.2 q.succ (Fin.succ_lt_succ_iff.mpr hq)⟩
    obtain ⟨n,hn,hcol⟩ := hcanon (x 0) _ _ j hd
    exact ⟨n,by change FirstDiff (F ((T (x 0)).erase.eval _)) (F ((T (y 0)).erase.eval _)) n
                rw [← he]; exact hn,hcol⟩


theorem join_actual_levels {k l : Nat} {u : Nat → Fin k} {v : Nat → Fin l}
    {B : Branch → Prop} {F : Branch → Branch} (hF : Reduction u v B F)
    {d : Nat} {T : Nat → MarkedTree Branch (d+1)} {p : Marker}
    {r : Fin (d+2) → Nat} (hg : FinGrid r (MarkedTree.node p T).erase.eval)
    (hB : ∀ x, B ((MarkedTree.node p T).erase.eval x)) (hv : v (r 0) ≠ v (r 1))
    {c : Fin k} {depth : Nat → Nat} {colors : Fin (d+1) → Fin k}
    (hcross : ∀ i j, i < j → u (depth i) = c ∧ ∀ x y : Fin (d+1) → Nat,
      FirstDiff (F ((T i).erase.eval x)) (F ((T j).erase.eval y)) (depth i))
    (hcanon : ∀ i, Canonized u F (T i).erase.eval colors)
    {t : Fin (d+1) → Nat} (ht : ∀ i j, i < j → t i < t j)
    (hreal : ∀ i, ∃ x y, FinFirstDiff x y i ∧
      FirstDiff (F ((T 0).erase.eval x)) (F ((T 0).erase.eval y)) (t i)) :
    ∃ s : Fin (d+2) → Nat, (∀ i j, i < j → s i < s j) ∧
      Canonized u F (MarkedTree.node p T).erase.eval (fun i => u (s i)) ∧
      ∀ i, ∃ x y, FinFirstDiff x y i ∧
        FirstDiff (F ((MarkedTree.node p T).erase.eval x))
          (F ((MarkedTree.node p T).erase.eval y)) (s i) := by
  have hjoined := join_canonized hcross hcanon (p := p)
  have hcol : ∀ i, u (t i) = colors i := by
    intro i
    obtain ⟨x,y,hxy,hd⟩ := hreal i
    obtain ⟨n,hn,hc⟩ := hcanon 0 x y i hxy
    rw [firstDiff_unique hd hn]
    exact hc
  have hroot : u (depth 0) = c := (hcross 0 1 (by omega)).1
  have hneq : c ≠ colors 0 := by
    intro he
    apply hv
    exact canonical_color_consistency hF hg hB hjoined 0 1 he
  have hle : depth 0 ≤ t 0 := by
    obtain ⟨x,y,_,hd⟩ := hreal 0
    apply Classical.byContradiction
    intro hn
    exact hd.1 (uniform_cross_prefix_agreement hcross 0 x y (t 0) (by omega))
  have hlt : depth 0 < t 0 := by
    apply Classical.byContradiction
    intro hn
    have he : depth 0 = t 0 := by omega
    exact hneq (hroot.symm.trans ((congrArg u he).trans (hcol 0)))
  let s : Fin (d+2) → Nat := Fin.cases (depth 0) t
  have hcolors : (fun i => u (s i)) = Fin.cases c colors :=
    funext fun i => Fin.cases hroot hcol i
  refine ⟨s,?_,?_,?_⟩
  · intro i j
    revert j
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact False.elim (Fin.not_lt_zero _ h)
      · intro _
        change depth 0 < t j
        have hle : t 0 ≤ t j := by
          by_cases he : j = 0
          · rw [he]; exact Nat.le_refl _
          · have hz : 0 < j := by
              rw [Fin.lt_def,Fin.val_zero]
              have hh : j.val ≠ 0 := fun hh => he (Fin.ext (by simpa only [Fin.val_zero] using hh))
              omega
            exact Nat.le_of_lt (ht 0 j hz)
        exact Nat.lt_of_lt_of_le hlt hle
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact False.elim (Fin.not_lt_zero _ h)
      · intro h; exact ht i j (Fin.succ_lt_succ_iff.mp h)
  · rw [hcolors]
    exact hjoined
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨Fin.cases 0 (fun _ => 0),Fin.cases 1 (fun _ => 0),
        ⟨by change 0 ≠ 1; decide,fun k hk => False.elim (Fin.not_lt_zero k hk)⟩,?_⟩
      rw [eval_child,eval_child]
      exact (hcross 0 1 (by omega)).2 _ _
    · obtain ⟨x,y,hxy,hd⟩ := hreal j
      refine ⟨Fin.cases 0 x,Fin.cases 0 y,firstDiff_cons hxy,?_⟩
      rw [eval_child,eval_child]
      exact hd


def CanonOutcome {k : Nat} (u : Nat → Fin k) (F : Branch → Branch)
    {d : Nat} (T : MarkedTree Branch d) : Prop :=
  ∃ U : MarkedTree Branch d, MarkedPrunes T U ∧
    ∃ t : Fin d → Nat, (∀ i j, i < j → t i < t j) ∧
      Canonized u F U.erase.eval (fun i => u (t i)) ∧
      ∀ i, ∃ x y, FinFirstDiff x y i ∧
        FirstDiff (F (U.erase.eval x)) (F (U.erase.eval y)) (t i)

theorem canonize_tree {k l : Nat} {u : Nat → Fin k} {v : Nat → Fin l}
    {B : Branch → Prop} {F : Branch → Branch} (hF : Reduction u v B F)
    (d : Nat) (T : MarkedTree Branch (d+1)) (hT : T.Good F)
    (r : Fin (d+1) → Nat) (hg : FinGrid r T.erase.eval)
    (hB : ∀ x, B (T.erase.eval x))
    (hadj : ∀ i j : Fin (d+1), j.val = i.val+1 → v (r i) ≠ v (r j))
    (hbase : d = 0 → ∀ b, ¬ ConstantSamples F T b) :
    CanonOutcome u F T := by
  induction d with
  | zero => exact height_one_canonized T hT (hbase rfl)
  | succ d ih =>
    cases T with
    | node p T =>
      have hv : v (r 0) ≠ v (r 1) := hadj 0 1 rfl
      obtain ⟨a,ha,U,hU,hcross⟩ := cross_separation hT (noMono_of_reduction hF hg hB hv)
      let W : MarkedTree Branch (d+2) := .node p U
      have hW : MarkedPrunes (.node p T) W := .node a ha hU
      have hgW := grid_pruned hW hg
      have hBW := belongs_pruned hW hB
      obtain ⟨N,hN⟩ := not_unbounded_bound (no_constant_samples_after_cross
        (noMono_of_reduction hF hgW hBW hv) hcross)
      let A := fun i => N+i
      have hA : Increasing A := fun i j h => Nat.add_lt_add_left h N
      have hchild : ∀ i, CanonOutcome u F (U (A i)) := by
        intro i
        apply ih (U (A i)) ((hU (A i)).good (hT.1 _)) (fun j => r j.succ)
          (grid_child hgW (A i)) (fun x => by change B ((W.child (A i)).erase.eval x); rw [← eval_child W (A i) x]; exact hBW _)
        · intro a b hab
          exact hadj a.succ b.succ (by simp only [Fin.val_succ]; omega)
        · intro _ b h
          exact hN (A i) (Nat.le_add_right N i) ⟨b,h⟩
      let V := fun i => Classical.choose (hchild i)
      have hV := fun i => Classical.choose_spec (hchild i)
      let t := fun i => Classical.choose (hV i).2
      have ht := fun i => Classical.choose_spec (hV i).2
      let col : Nat → Fin (d+1) → Fin k := fun i j => u (t i j)
      obtain ⟨colors,hcols⟩ := unbounded_list_color (functionList k (d+1)) col
        (fun i => mem_functionList k (d+1) (col i))
      obtain ⟨f,hf,hfm⟩ := unbounded_enumeration hcols
      let Z := fun i => V (f i)
      let Ztree : MarkedTree Branch (d+2) := .node p Z
      have hZ : MarkedPrunes W Ztree :=
        .node (fun i => A (f i)) (fun i j h => hA _ _ (hf i j h)) (fun i => (hV (f i)).1)
      have hcrossZ := uniform_cross_prune hcross (fun i j h => hA _ _ (hf i j h))
        (fun i => (hV (f i)).1)
      obtain ⟨c,depth,hc⟩ := hcrossZ
      have hcanon : ∀ i, Canonized u F (Z i).erase.eval colors := by
        intro i
        have h := (ht (f i)).2.1
        change Canonized u F (Z i).erase.eval (col (f i)) at h
        rw [hfm i] at h
        exact h
      obtain ⟨s,hs,hcanonZ,hreal⟩ := join_actual_levels hF
        (grid_pruned hZ hgW) (belongs_pruned hZ hBW) hv hc hcanon
        ((ht (f 0)).1) ((ht (f 0)).2.2)
      exact ⟨Ztree,hW.trans hZ,s,hs,hcanonZ,hreal⟩


theorem adjacent_runs_different {D : Type} (v : Nat → D) {a b : Nat}
    (h : runIndex v b = runIndex v a+1) : v a ≠ v b := by
  classical
  obtain ⟨n,hn,hmin⟩ := least_nat (P := fun n => runIndex v n = runIndex v b) ⟨b,rfl⟩
  cases n with
  | zero => change 0 = runIndex v b at hn; omega
  | succ n =>
    have hprev : runIndex v n ≠ runIndex v b := fun he => by have := hmin n he; omega
    have hle := runIndex_le_succ v n
    rw [hn] at hle
    have hstep : runIndex v (n+1) ≤ runIndex v n+1 := by rw [runIndex]; split <;> omega
    rw [hn] at hstep
    have heq : runIndex v n = runIndex v a := by omega
    have hne : v n ≠ v (n+1) := by
      intro hh
      have hsame : runIndex v (n+1) = runIndex v n := by rw [runIndex]; simp [hh]
      exact hprev (hsame.symm.trans hn)
    exact fun hh => hne ((run_constant v n a heq).trans (hh.trans (run_constant v b (n+1) hn.symm)))

theorem run_canonization {k l : Nat} (u : Nat → Fin k) (v : Nat → Fin l)
    {B : Branch → Prop} (hd : Dense B) {F : Branch → Branch}
    (hF : Reduction u v B F) : RunCanonization u v B F := by
  intro d hd2 r hr
  have hir : ∀ i j, i < j → r i < r j := by
    intro i j hij
    apply Classical.byContradiction
    intro h
    have hm := runIndex_monotone v (r j) (r i) (by omega)
    rw [hr,hr] at hm
    exact (Nat.not_le_of_gt hij) hm
  obtain ⟨g,hg,hB⟩ := finGrid_exists hd r hir
  let T := RawTree.ofGrid d g
  obtain ⟨U,hU,hgood⟩ := marking_exists T F
  have hgT : FinGrid r T.eval := by
    intro x y i hi; simpa only [T,RawTree.eval_ofGrid] using hg x y i hi
  obtain ⟨E,hE,hsep⟩ := hU.embed
  have hgU := pruned_grid hU id hgT
  have hBU : ∀ x, B (U.erase.eval x) := fun x => by
    rw [← hE x,RawTree.eval_ofGrid]; exact hB _
  have hadj : ∀ i j : Fin d, j.val = i.val+1 → v (r i) ≠ v (r j) := by
    intro i j h
    apply adjacent_runs_different
    rw [hr,hr,h]
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨W,hW,t,ht,hcanon,_⟩ := canonize_tree hF d U hgood r hgU hBU hadj
      (fun h => by omega)
    exact ⟨W.erase.eval,t,grid_pruned hW hgU,belongs_pruned hW hBU,ht,hcanon⟩

theorem arbitrary_classification {k l : Nat} (u : Nat → Fin k) (v : Nat → Fin l)
    {B : Branch → Prop} {e : Nat → Branch} (hd : Dense B) (he : Enumerates e B) :
    Katetov u v B B ↔
      ∃ pi : Fin k → Fin l, ∃ t, Increasing t ∧
        ∀ i, Realized v i → pi (u (t i)) = runLabel v i :=
  arbitrary_classification_from_canonization u v hd he
    (fun _F _ hF => run_canonization u v hd hF)


def periodicWord (k : Nat) (hk : 0 < k) (n : Nat) : Fin k :=
  ⟨n % k,Nat.mod_lt _ hk⟩

theorem periodic_runs {k : Nat} (hk : 2 ≤ k) (n : Nat) :
    runIndex (periodicWord k (by omega)) n = n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    have hne : periodicWord k (by omega) n ≠ periodicWord k (by omega) (n+1) := by
      intro he
      have h := congrArg Fin.val he
      change n % k = (n+1) % k at h
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)] at h
      have hm := Nat.mod_lt n (show 0 < k by omega)
      by_cases hlt : n % k + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at h
        omega
      · have heq : n % k + 1 = k := by omega
        rw [heq,Nat.mod_self] at h
        omega
    rw [runIndex,ite_eq_right hne,ih]

theorem central_negative {B : Branch → Prop} {e : Nat → Branch}
    (hd : Dense B) (he : Enumerates e B) :
    ¬ Katetov (periodicWord 2 (by decide)) (periodicWord 3 (by decide)) B B := by
  intro h
  obtain ⟨pi,t,_,hc⟩ := (arbitrary_classification _ _ hd he).mp h
  have hh : ∀ n, pi (periodicWord 2 (by decide) (t n)) = periodicWord 3 (by decide) n := by
    intro n
    have hr := periodic_runs (k := 3) (by decide) n
    have hl := runLabel_spec (periodicWord 3 (by decide)) n
    rw [hr] at hl
    exact (hc n ⟨n,hr⟩).trans hl
  have ne : ∀ a b, a < b → b < 3 →
      (periodicWord 2 (by decide) (t a)).val ≠ (periodicWord 2 (by decide) (t b)).val := by
    intro a b hab hb heq
    have hpi := congrArg pi (Fin.ext heq)
    rw [hh,hh] at hpi
    have hv := congrArg Fin.val hpi
    change a%3 = b%3 at hv
    omega
  have h01 := ne 0 1 (by decide) (by decide)
  have h02 := ne 0 2 (by decide) (by decide)
  have h12 := ne 1 2 (by decide) (by decide)
  have h0 := (periodicWord 2 (by decide) (t 0)).isLt
  have h1 := (periodicWord 2 (by decide) (t 1)).isLt
  have h2 := (periodicWord 2 (by decide) (t 2)).isLt
  omega

#print axioms run_canonization
#print axioms arbitrary_classification
#print axioms central_negative
end Chromatic
