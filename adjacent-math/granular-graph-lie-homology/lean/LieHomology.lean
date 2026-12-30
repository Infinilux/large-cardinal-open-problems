import LieSigns

namespace Granular
attribute [local instance] Classical.propDecidable

-- Signature of the cyclic two-step graph Lie bracket: a nonzero
-- vertex/vertex bracket is a signed central edge. All brackets
-- involving a central edge are zero.
inductive GraphGenerator (n : Nat) where
  | vertex : Fin n → GraphGenerator n
  | central : Fin n → GraphGenerator n
  deriving DecidableEq

noncomputable def bracketBasis {n : Nat} (a b : GraphGenerator (n+1)) :
    Option (GraphGenerator (n+1) × Int) :=
  match a,b with
  | .vertex i,.vertex j =>
    if i=j then none else if nextIndex i=j then some (.central i,1)
      else if nextIndex j=i then some (.central j,-1) else none
  | _,_ => none

theorem bracket_central_left {n : Nat} (i : Fin (n+1)) (a : GraphGenerator (n+1)) :
    bracketBasis (.central i) a=none := by cases a <;> rfl

theorem bracket_central_right {n : Nat} (i : Fin (n+1)) (a : GraphGenerator (n+1)) :
    bracketBasis a (.central i)=none := by cases a <;> rfl

theorem cycle_next_not_two_back {n : Nat} (hn : 2≤n) (i : Fin (n+1)) :
    nextIndex (nextIndex i)≠i := by
  unfold nextIndex
  split
  · rename_i h
    split
    · intro he; have hh := congrArg Fin.val he; change i.val+1+1=i.val at hh; omega
    · rename_i h'; change ¬i.val+1<n at h'; intro he; have hh := congrArg Fin.val he; change 0=i.val at hh; omega
  · split
    · intro he; have hh := congrArg Fin.val he; change 1=i.val at hh; have hi := i.isLt; omega
    · rename_i h; exfalso; apply h; change 0<n; omega

theorem bracket_basis_alternating {n : Nat} (a : GraphGenerator (n+1)) :
    bracketBasis a a=none := by cases a <;> simp [bracketBasis]

theorem bracket_basis_skew {n : Nat} (hn : 2≤n) (i j : Fin (n+1)) :
    bracketBasis (.vertex i) (.vertex j)=
      (bracketBasis (.vertex j) (.vertex i)).map (fun p => (p.1,-p.2)) := by
  unfold bracketBasis
  by_cases he : i=j
  · subst j; simp
  · by_cases hij : nextIndex i=j
    · have hji : nextIndex j≠i := by rw [←hij]; exact cycle_next_not_two_back hn i
      simp [he,Ne.symm he,hij,hji]
    · by_cases hji : nextIndex j=i
      · simp [he,Ne.symm he,hij,hji]
      · simp [he,Ne.symm he,hij,hji]

-- The Chevalley–Eilenberg coordinate differential in the fixed exterior
-- basis (vertices in order, then central edges in order). The reversed
-- operation restores two vertex factors and removes the bracket edge.
noncomputable def ceTerm {K : Type} [Coeff K] {n : Nat}
    (x : ModuleVec K (WedgeMonomial (n+1))) (w : WedgeMonomial (n+1)) (i : Fin (n+1)) : K :=
  if CanPrecede w i then signAct (ceExponent w i) (x (predecessor w i)) else 0

noncomputable def ceD {K : Type} [Coeff K] {n : Nat}
    (x : ModuleVec K (WedgeMonomial (n+1))) : ModuleVec K (WedgeMonomial (n+1)) :=
  fun w => sumK (ceTerm x w) (List.finRange (n+1))

def HasWeight {n : Nat} (mu : Fin n→Nat) (w : WedgeMonomial n) : Prop :=
  ∀ i, wedgeWeight w i=mu i

def WeightSupported {K : Type} [Coeff K] {n : Nat} (mu : Fin n→Nat)
    (x : ModuleVec K (WedgeMonomial n)) : Prop := ∀ w, ¬HasWeight mu w → x w=0

def CEHomogeneous {K : Type} [Coeff K] {n : Nat} (d : Nat)
    (x : ModuleVec K (WedgeMonomial n)) : Prop := ∀ w, wedgeDegree w≠d → x w=0

noncomputable def normalPull {K : Type} [Coeff K] {n : Nat} (mu : Fin (n+1)→Nat)
    (x : ModuleVec K (WedgeMonomial (n+1))) : ModuleVec K (Bits (n+1)) :=
  fun e => if WeightValid (cycleConstraints mu) e then
    signAct (rescale mu e) (x (weightMonomial mu e)) else 0

noncomputable def ceLift {K : Type} [Coeff K] {n : Nat} (mu : Fin (n+1)→Nat)
    (y : ModuleVec K (Bits (n+1))) : ModuleVec K (WedgeMonomial (n+1)) :=
  fun w => if HasWeight mu w then signAct (rescale mu w.edges) (y w.edges) else 0

theorem ce_supported {K : Type} [Coeff K] {n : Nat} (hn : 1≤n) (mu : Fin (n+1)→Nat)
    {x : ModuleVec K (WedgeMonomial (n+1))} (hx : WeightSupported mu x) :
    WeightSupported mu (ceD x) := by
  intro w hw
  unfold ceD
  rw [sumK_congr (g := fun _ => (0:K)) _]
  · exact sumK_zero _
  · intro i hi; unfold ceTerm
    split
    · rename_i he
      have hn' : ¬HasWeight mu (predecessor w i) := fun h => hw (fun j =>
        (predecessor_weight hn _ _ he j).symm.trans (h j))
      rw [hx _ hn',sign_zero]
    · rfl

theorem normalPull_supported {K : Type} [Coeff K] {n : Nat} (mu : Fin (n+1)→Nat)
    (x : ModuleVec K (WedgeMonomial (n+1))) :
    Supported (WeightValid (cycleConstraints mu)) (normalPull mu x) := by
  intro e he; simp [normalPull,he]

theorem ceLift_supported {K : Type} [Coeff K] {n : Nat} (mu : Fin (n+1)→Nat)
    (y : ModuleVec K (Bits (n+1))) : WeightSupported mu (ceLift mu y) := by
  intro w hw; simp [ceLift,hw]

theorem normalPull_lift {K : Type} [Coeff K] {n : Nat} (mu : Fin (n+1)→Nat)
    {y : ModuleVec K (Bits (n+1))} (hy : Supported (WeightValid (cycleConstraints mu)) y) :
    normalPull mu (ceLift mu y)=y := by
  funext e
  by_cases h : WeightValid (cycleConstraints mu) e
  · have he : HasWeight mu (weightMonomial mu e) := residual_weight mu e h
    unfold normalPull ceLift
    rw [ite_eq_left h,ite_eq_left he]
    exact sign_invol _ _
  · simp [normalPull,h,hy e h]

theorem normalPull_inj {K : Type} [Coeff K] {n : Nat} (mu : Fin (n+1)→Nat)
    {x y : ModuleVec K (WedgeMonomial (n+1))}
    (hx : WeightSupported mu x) (hy : WeightSupported mu y)
    (he : normalPull mu x=normalPull mu y) : x=y := by
  funext w
  by_cases hw : HasWeight mu w
  · have hvalid := (cycle_valid_iff mu w.edges).mpr ⟨w.verts,hw⟩
    have h := congrFun he w.edges
    unfold normalPull at h
    rw [ite_eq_left hvalid,ite_eq_left hvalid,weightMonomial_unique mu w hw] at h
    have hh := congrArg (signAct (rescale mu w.edges)) h
    simpa only [sign_invol] using hh
  · rw [hx w hw,hy w hw]

theorem ce_term_bridge {K : Type} [Coeff K] {n : Nat} (hn : 1≤n)
    (mu : Fin (n+1)→Nat) (x : ModuleVec K (WedgeMonomial (n+1)))
    {e : Bits (n+1)} (he : WeightValid (cycleConstraints mu) e) (i : Fin (n+1)) :
    signAct (rescale mu e) (ceTerm x (weightMonomial mu e) i)=
      term (WeightValid (cycleConstraints mu)) (normalPull mu x) e i := by
  unfold ceTerm term
  by_cases hi : e i=true
  · have hiff := valid_predecessor_iff hn mu he hi
    by_cases hl : WeightValid (cycleConstraints mu) (clear e i)
    · have hp := hiff.mp hl
      rw [ite_eq_left hp,ite_eq_left ⟨he,hi,hl⟩,ce_sign_normalized hn mu e i he hp,
        predecessor_eq hn mu he hp]
      unfold normalPull
      rw [ite_eq_left hl,sign_compose,sign_compose,rescale_clear mu e i hi]
      unfold signAct
      have hpar : (rescale mu (clear e i)+edgeSign mu i+
        (beforeCount e i+edgeSign mu i))%2=(beforeCount e i+rescale mu (clear e i))%2 := by omega
      rw [hpar]
    · have hn' : ¬CanPrecede (weightMonomial mu e) i := fun h => hl (hiff.mpr h)
      rw [ite_eq_right hn',ite_eq_right (fun h : WeightValid (cycleConstraints mu) e ∧ e i=true ∧
        WeightValid (cycleConstraints mu) (clear e i) => hl h.2.2),sign_zero]
  · have hn' : ¬CanPrecede (weightMonomial mu e) i := fun h => hi h.1
    rw [ite_eq_right hn',ite_eq_right (fun h : WeightValid (cycleConstraints mu) e ∧ e i=true ∧
      WeightValid (cycleConstraints mu) (clear e i) => hi h.2.1),sign_zero]

theorem ce_chain_bridge {K : Type} [Coeff K] {n : Nat} (hn : 1≤n)
    (mu : Fin (n+1)→Nat) (x : ModuleVec K (WedgeMonomial (n+1))) :
    normalPull mu (ceD x)=cubeD (WeightValid (cycleConstraints mu)) (normalPull mu x) := by
  funext e
  by_cases he : WeightValid (cycleConstraints mu) e
  · unfold normalPull
    rw [ite_eq_left he]
    change signAct (rescale mu e) (ceD x (weightMonomial mu e)) =
      cubeD (WeightValid (cycleConstraints mu)) (normalPull mu x) e
    unfold ceD cubeD
    rw [sign_sum]
    exact sumK_congr _ (fun i _ => ce_term_bridge hn mu x he i)
  · unfold normalPull
    rw [ite_eq_right he]
    exact (d_supported _ _ _ he).symm

theorem normalPull_zero {K : Type} [Coeff K] {n : Nat} (mu : Fin (n+1)→Nat) :
    normalPull mu (vzero : ModuleVec K (WedgeMonomial (n+1)))=vzero := by
  funext e; simp [normalPull,vzero,sign_zero]

theorem ce_square_on_weight {K : Type} [Coeff K] {n : Nat} (hn : 1≤n)
    (mu : Fin (n+1)→Nat) {x : ModuleVec K (WedgeMonomial (n+1))}
    (hx : WeightSupported mu x) : ceD (ceD x)=vzero := by
  apply normalPull_inj mu (ce_supported hn mu (ce_supported hn mu hx)) (by intro w hw; rfl)
  rw [ce_chain_bridge hn,ce_chain_bridge hn,cube_square (weight_convex _),normalPull_zero]

theorem normalPull_homogeneous {K : Type} [Coeff K] {n d : Nat} (mu : Fin (n+1)→Nat)
    (_hd : d≤totalWeight mu) {x : ModuleVec K (WedgeMonomial (n+1))} (hx : CEHomogeneous d x) :
    Homogeneous (totalWeight mu-d) (normalPull mu x) := by
  intro e he
  unfold normalPull
  split
  · rename_i h
    have hh := residual_degree mu e h
    rw [hx _ (by omega),sign_zero]
  · rfl

-- Concentration in genuine homological degree for every vertex weight
-- of every simple cycle of length at least three.
def CEConcentrated (K : Type) [Coeff K] {n : Nat} (mu : Fin (n+1)→Nat) : Prop :=
  ∃ j : Nat, ∀ d≠j, ∀ x : ModuleVec K (WedgeMonomial (n+1)),
    WeightSupported mu x → CEHomogeneous d x → ceD x=vzero →
    ∃ z, WeightSupported mu z ∧ ceD z=x

theorem cycle_lie_granular {K : Type} [Coeff K] (m : Nat) (mu : Fin (m+3)→Nat) :
    CEConcentrated K mu := by
  obtain ⟨j,hj⟩ := weight_cube_concentration (K := K) m mu
  refine ⟨totalWeight mu-j,?_⟩
  intro d hd x hx hg hc
  by_cases hD : d≤totalWeight mu
  · have hgrade := normalPull_homogeneous mu hD hg
    have hsup := normalPull_supported mu x
    have hcyc : cubeD (WeightValid (cycleConstraints mu)) (normalPull mu x)=vzero := by
      rw [←ce_chain_bridge (by omega : 1≤m+2),hc,normalPull_zero]
    have hne : totalWeight mu-d≠j := by omega
    obtain ⟨z,hz,hDz⟩ := hj (totalWeight mu-d) hne _ hsup hgrade hcyc
    refine ⟨ceLift mu z,ceLift_supported mu z,?_⟩
    apply normalPull_inj mu (ce_supported (by omega : 1≤m+2) mu (ceLift_supported mu z)) hx
    rw [ce_chain_bridge (by omega : 1≤m+2),normalPull_lift mu hz,hDz]
  · have hz : x=vzero := by
      funext w
      by_cases h : HasWeight mu w
      · have hh := weight_degree_identity mu w h
        exact hg w (by omega)
      · exact hx w h
    refine ⟨vzero,by intro w hw; rfl,?_⟩
    rw [hz]
    funext w
    unfold ceD
    rw [sumK_congr (g := fun _ => (0:K)) _]
    · exact sumK_zero _
    · intro i hi; unfold ceTerm; split; exact sign_zero _; rfl



theorem bracket_basis_output_central {n : Nat} {a b c : GraphGenerator (n+1)} {z : Int}
    (h : bracketBasis a b=some (c,z)) : ∃ i, c=.central i := by
  cases a with
  | central i => simp [bracketBasis] at h
  | vertex i =>
    cases b with
    | central j => simp [bracketBasis] at h
    | vertex j =>
      change (if i=j then none else if nextIndex i=j then some (GraphGenerator.central i,1)
        else if nextIndex j=i then some (GraphGenerator.central j,-1) else none)=some (c,z) at h
      by_cases he : i=j
      · simp [he] at h
      · by_cases hij : nextIndex i=j
        · rw [ite_eq_right he,ite_eq_left hij] at h
          exact ⟨i,(congrArg Prod.fst (Option.some.inj h)).symm⟩
        · by_cases hji : nextIndex j=i
          · rw [ite_eq_right he,ite_eq_right hij,ite_eq_left hji] at h
            exact ⟨j,(congrArg Prod.fst (Option.some.inj h)).symm⟩
          · simp [he,hij,hji] at h

-- Every iterated bracket on generators vanishes, which verifies the
-- Jacobi identity for the corresponding bilinear two-step bracket.
theorem bracket_basis_nested_zero {n : Nat} {a b c d : GraphGenerator (n+1)} {z : Int}
    (h : bracketBasis a b=some (c,z)) : bracketBasis c d=none ∧ bracketBasis d c=none := by
  obtain ⟨i,rfl⟩ := bracket_basis_output_central h
  exact ⟨bracket_central_left i d,bracket_central_right i d⟩

theorem predecessor_degree {n : Nat} (hn : 1≤n) (w : WedgeMonomial (n+1)) (i : Fin (n+1))
    (h : CanPrecede w i) : wedgeDegree (predecessor w i)=wedgeDegree w+1 := by
  have h1 := degree_raise w.verts i h.2.1
  have h2 := degree_raise (setBit w.verts i true) (nextIndex i)
      (by rw [set_other _ (next_ne_self hn i),h.2.2])
  have h3 := degree_clear w.edges i h.1
  unfold wedgeDegree predecessor
  change edgeDegree (setBit (setBit w.verts i true) (nextIndex i) true)+edgeDegree (clear w.edges i)
    =edgeDegree w.verts+edgeDegree w.edges+1
  omega

-- A boundary primitive can be chosen in homological degree d+1,
-- not merely in the total exterior coordinate space.
theorem restrict_ce_primitive {K : Type} [Coeff K] {n d : Nat} (hn : 1≤n)
    (mu : Fin (n+1)→Nat) {x z : ModuleVec K (WedgeMonomial (n+1))}
    (hg : CEHomogeneous d x) (hz : WeightSupported mu z) (he : ceD z=x) :
    ∃ z', WeightSupported mu z' ∧ CEHomogeneous (d+1) z' ∧ ceD z'=x := by
  let z' := fun w : WedgeMonomial (n+1) => if wedgeDegree w=d+1 then z w else 0
  refine ⟨z',?_,?_,?_⟩
  · intro w hw; simp [z',hz w hw]
  · intro w hw; simp [z',hw]
  · funext w
    by_cases hd : wedgeDegree w=d
    · have h : ceD z' w=ceD z w := by
        unfold ceD
        apply sumK_congr
        intro i hi
        unfold ceTerm
        split
        · rename_i h
          have hd' := predecessor_degree hn w i h
          simp [z',show wedgeDegree (predecessor w i)=d+1 by omega]
        · rfl
      rw [h,he]
    · rw [hg w hd]
      unfold ceD
      rw [sumK_congr (g := fun _ => (0:K)) _]
      · exact sumK_zero _
      · intro i hi; unfold ceTerm
        split
        · rename_i h
          have hd' := predecessor_degree hn w i h
          simp [z',show wedgeDegree (predecessor w i)≠d+1 by omega,sign_zero]
        · rfl

def CEGradedConcentrated (K : Type) [Coeff K] {n : Nat} (mu : Fin (n+1)→Nat) : Prop :=
  ∃ j : Nat, ∀ d≠j, ∀ x : ModuleVec K (WedgeMonomial (n+1)),
    WeightSupported mu x → CEHomogeneous d x → ceD x=vzero →
    ∃ z, WeightSupported mu z ∧ CEHomogeneous (d+1) z ∧ ceD z=x

theorem cycle_lie_graded_granular {K : Type} [Coeff K] (m : Nat) (mu : Fin (m+3)→Nat) :
    CEGradedConcentrated K mu := by
  obtain ⟨j,hj⟩ := cycle_lie_granular (K := K) m mu
  refine ⟨j,?_⟩
  intro d hd x hx hg hc
  obtain ⟨z,hz,he⟩ := hj d hd x hx hg hc
  exact restrict_ce_primitive (by omega : 1≤m+2) mu hg hz he

#print axioms cycle_lie_granular
#print axioms cycle_lie_graded_granular
end Granular
