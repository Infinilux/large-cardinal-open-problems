import FixedDimensionGeometry

/-! Rank computations in finite-dimensional products of infinite
alphabets.  Every definable set uses just finitely many named values
in each coordinate. -/
namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v
section GeneralRank
variable {M : Type u} [Language.graph.Structure M]
theorem modelRankDef_univ : ModelUnaryDef (Set.univ : Set (M)) := by
  exact ⟨⊤,fun _ => by simp⟩

theorem modelRankDef_inter {X Y : Set (M)} (hx : ModelUnaryDef X) (hy : ModelUnaryDef Y) :
    ModelUnaryDef (X∩Y) := by
  obtain ⟨φ,hφ⟩ := hx
  obtain ⟨ψ,hψ⟩ := hy
  exact ⟨φ ⊓ ψ,fun x => (and_congr (hφ x) (hψ x)).trans BoundedFormula.realize_inf.symm⟩

theorem modelRankDef_compl {X : Set (M)} (hx : ModelUnaryDef X) :
    ModelUnaryDef Xᶜ := by
  obtain ⟨φ,hφ⟩ := hx
  exact ⟨φ.not,fun x => (not_congr (hφ x)).trans BoundedFormula.realize_not.symm⟩

theorem ModelMRge.mono {n : ℕ} {X Y : Set (M)} (h : ModelMRge n X) (hXY : X⊆Y) :
    ModelMRge n Y := by
  -- Use the ordinary monotone lower-bound recursion with disjoint
  -- definable cuts. For a nondefinable X the intersections in Y need
  -- not be disjoint, so this statement is restricted below.
  induction n generalizing X Y with
  | zero => exact (show X.Nonempty from h).mono hXY
  | succ n ih =>
    obtain ⟨D,hD,hdis,hR⟩ := h
    -- Global disjointification of arbitrary definable witnesses.
    let E (i : ℕ) : Set (M) := D i \ ⋃ j∈Finset.range i, D j
    refine ⟨E,?_,?_,?_⟩
    · intro i
      have hUnion : ∀ s : Finset ℕ, ModelUnaryDef (⋃ j∈s, D j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using modelRankDef_compl (modelRankDef_univ (M:=M))
        | insert j s hj ih =>
          rw [Finset.set_biUnion_insert]
          exact (by
            have h := modelRankDef_compl (modelRankDef_inter (modelRankDef_compl (hD j)) (modelRankDef_compl ih))
            simpa [compl_inter] using h)
      exact modelRankDef_inter (hD i) (modelRankDef_compl (hUnion _))
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hi hj
      have hne : i<j ∨ j < i := lt_or_gt_of_ne hij
      rcases hne with hlt|hlt
      · exact hj.2.2 (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hlt,hi.2.1⟩⟩)
      · exact hi.2.2 (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hlt,hj.2.1⟩⟩)
    · intro i
      apply ih (hR i)
      intro x hx
      refine ⟨hXY hx.1,hx.2,?_⟩
      intro h
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      obtain ⟨hj',hxj⟩ := Set.mem_iUnion.mp hj
      exact Set.disjoint_left.mp (hdis (Finset.mem_range.mp hj').ne) ⟨hx.1,hxj⟩ hx

theorem ModelMRge.nonempty {n : ℕ} {X : Set (M)} (h : ModelMRge n X) : X.Nonempty := by
  induction n generalizing X with
  | zero => exact h
  | succ n ih =>
    obtain ⟨D,_,_,hR⟩ := h
    exact (ih (hR 0)).mono Set.inter_subset_left

theorem ModelMRge.one_iff_infinite (X : Set (M)) : ModelMRge 1 X ↔ X.Infinite := by
  constructor
  · rintro ⟨D,hD,hdis,hR⟩
    choose f hf using hR
    have hinj : Injective f := by
      intro i j he
      by_contra hn
      exact (Set.disjoint_left.mp (hdis hn)) (hf i) (he.symm ▸ hf j)
    intro hfin
    have : Finite X := hfin.to_subtype
    let g : ℕ→X := fun i => ⟨f i,(hf i).1⟩
    have : Finite ℕ := Finite.of_injective g (fun i j h => hinj (congrArg Subtype.val h))
    exact _root_.not_finite ℕ
  · intro h
    let e := h.natEmbedding X
    let D (i : ℕ) : Set (M) := { (e i).val }
    refine ⟨D,fun i => ?_,?_,fun i => ⟨(e i).val,(e i).2,by simp [D]⟩⟩
    · let φ : Language.graph.Formula (M ⊕ Unit) :=
        (Term.var (Sum.inr ())).equal (Term.var (Sum.inl (e i).val))
      exact ⟨φ,fun x => Iff.rfl⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hi hj
      exact hij (e.injective (Subtype.ext (hi.2.symm.trans hj.2)))

theorem ModelMRge.lower {n : ℕ} {X : Set (M)} (h : ModelMRge (n+1) X) : ModelMRge n X := by
  obtain ⟨D,_,_,hr⟩ := h
  exact (hr 0).mono Set.inter_subset_left

theorem ModelMRge.le {n m : ℕ} {X : Set (M)} (h : ModelMRge n X) (hm : m≤n) :
    ModelMRge m X := by
  induction n with
  | zero => simpa [Nat.eq_zero_of_le_zero hm] using h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hm with he|hlt
    · exact he ▸ h
    · exact ih h.lower (Nat.le_of_lt_succ hlt)

theorem ModelMRge.union {n : ℕ} {X Y : Set (M)} :
    ModelMRge n (X∪Y) ↔ ModelMRge n X ∨ ModelMRge n Y := by
  constructor
  · induction n generalizing X Y with
    | zero => exact Set.union_nonempty.mp
    | succ n ih =>
      rintro ⟨D,hD,hdis,hr⟩
      have hsplit (i : ℕ) : ModelMRge n (X∩D i) ∨ ModelMRge n (Y∩D i) := by
        apply ih
        rw [← Set.union_inter_distrib_right]
        exact hr i
      let S : Set ℕ := {i | ModelMRge n (X∩D i)}
      have hside : S.Infinite ∨ Sᶜ.Infinite := by
        by_contra! hn
        have h := hn.1.union hn.2
        rw [Set.union_compl_self] at h
        exact Set.infinite_univ h
      rcases hside with hS|hS
      · let e := hS.natEmbedding S
        left
        refine ⟨fun i => D (e i).val,fun i => hD _,?_,fun i => (e i).2⟩
        intro i j hij
        refine (hdis (fun he => hij (e.injective (Subtype.ext he)))).mono ?_ ?_
        all_goals exact Set.inter_subset_inter_left _ Set.subset_union_left
      · let e := hS.natEmbedding Sᶜ
        right
        refine ⟨fun i => D (e i).val,fun i => hD _,?_,fun i => (hsplit _).resolve_left (e i).2⟩
        intro i j hij
        refine (hdis (fun he => hij (e.injective (Subtype.ext he)))).mono ?_ ?_
        all_goals exact Set.inter_subset_inter_left _ Set.subset_union_right
  · exact fun h => h.elim (fun h => h.mono Set.subset_union_left)
      (fun h => h.mono Set.subset_union_right)

theorem ModelMRge.finite_union {n : ℕ} {ι : Type*} (s : Finset ι)
    (X : ι→Set (M)) :
    ModelMRge n (⋃ i∈s,X i) ↔ ∃ i∈s,ModelMRge n (X i) := by
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro h
      exact False.elim (by simpa using h.nonempty)
    · simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert,ModelMRge.union,ih]
    simp

end GeneralRank

variable {d : ℕ} {A : Fin d→Type u}
local instance : Language.graph.Structure (Product A) := (ProductGraph A).structure

/-- Every definable unary set is invariant under coordinate
permutations fixing the finitely many parameters in one formula. -/
theorem productDef_param_support {X : Set (Product A)} (hX : ModelUnaryDef X) :
    ∃ B : Finset (Product A), ∀ σ : ∀ i, Equiv.Perm (A i),
      (∀ x∈B, ∀ i, σ i (x i)=x i) → ∀ x, x∈X ↔ productPerm σ x∈X := by
  obtain ⟨φ,hφ⟩ := hX
  let B := φ.freeVarFinset.toLeft
  refine ⟨B,fun σ hfix x => ?_⟩
  let E := productPermFOEquiv σ
  let v₀ := Sum.elim id (fun _ : Unit => x)
  let v₁ := Sum.elim id (fun _ : Unit => productPerm σ x)
  have hf : (E : Product A→Product A) ∘ (v₀ ∘ Subtype.val : φ.freeVarFinset→Product A) =
      v₁ ∘ Subtype.val := by
    funext p
    rcases p with ⟨j,hj⟩
    cases j with
    | inl y =>
      change productPerm σ y=y
      funext i
      exact hfix y (Finset.mem_toLeft.mpr hj) i
    | inr j => rfl
  let χ : Language.graph.Formula φ.freeVarFinset := φ.restrictFreeVar id
  have he := StrongHomClass.realize_formula E χ
    (v:=v₀ ∘ Subtype.val)
  rw [hf] at he
  have h₀ : χ.Realize (v₀ ∘ Subtype.val) ↔ φ.Realize v₀ :=
    BoundedFormula.realize_restrictFreeVar v₀ (fun _ => rfl)
  have h₁ : χ.Realize (v₁ ∘ Subtype.val) ↔ φ.Realize v₁ :=
    BoundedFormula.realize_restrictFreeVar v₁ (fun _ => rfl)
  exact (hφ x).trans (h₀.symm.trans (he.symm.trans (h₁.trans (hφ _).symm)))

/-- Free coordinates in I, with all others fixed. -/
def productCell (I : Finset (Fin d)) (b : Product A) : Set (Product A) :=
  {x | ∀ i∉I, x i=b i}

def productRestrictedCell (I : Finset (Fin d)) (b : Product A)
    (E : ∀ i, Finset (A i)) : Set (Product A) :=
  {x | x∈productCell I b ∧ ∀ i∈I, x i∉E i}

theorem productCell_fix_coordinate {I : Finset (Fin d)} {b x : Product A}
    (hx : x∈productCell I b) {i : Fin d} {v : A i} (hv : x i=v) :
    x∈productCell (I.erase i) (Function.update b i v) := by
  intro j hj
  by_cases hji : j=i
  · subst j
    simpa using hv
  · rw [Function.update_of_ne hji]
    exact hx j (fun hj' => hj (Finset.mem_erase.mpr ⟨hji,hj'⟩))

theorem productCell_unfix_coordinate {I : Finset (Fin d)} {b x : Product A}
    {i : Fin d} (hi : i∈I) {v : A i}
    (hx : x∈productCell (I.erase i) (Function.update b i v)) :
    x∈productCell I b ∧ x i=v := by
  refine ⟨fun j hj => ?_,?_⟩
  · have hji : j≠i := fun h => hj (h.symm ▸ hi)
    have hh := hx j (fun he => hj (Finset.mem_of_mem_erase he))
    rwa [Function.update_of_ne hji] at hh
  · have hh := hx i (Finset.notMem_erase _ _)
    simpa using hh

/-- Two points generic over two possibly different finite parameter
sets can be moved by the corresponding automorphisms to one common
point in the cell. -/
theorem product_generic_common (hInf : ∀ i, Infinite (A i))
    (I : Finset (Fin d)) (b : Product A) (B C : Finset (Product A))
    (x y : Product A) (hx : x∈productCell I b) (hy : y∈productCell I b)
    (hxB : ∀ i∈I, ∀ a∈B, x i≠a i) (hyC : ∀ i∈I, ∀ a∈C, y i≠a i) :
    ∃ σ τ : (∀ i, Equiv.Perm (A i)),
      (∀ a∈B,∀ i, σ i (a i)=a i) ∧ (∀ a∈C,∀ i,τ i (a i)=a i) ∧
      productPerm σ x=productPerm τ y ∧ productPerm σ x∈productCell I b := by
  let _ (i : Fin d) : Infinite (A i) := hInf i
  have hfresh (i : Fin d) : ∃ z : A i, ∀ a∈B∪C, z≠a i := by
    obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset ((B∪C).image (fun a => a i))
    exact ⟨z,fun a ha he => hz (Finset.mem_image.mpr ⟨a,ha,he.symm⟩)⟩
  choose z hz using hfresh
  let σ (i : Fin d) : Equiv.Perm (A i) := if i∈I then Equiv.swap (x i) (z i) else Equiv.refl _
  let τ (i : Fin d) : Equiv.Perm (A i) := if i∈I then Equiv.swap (y i) (z i) else Equiv.refl _
  refine ⟨σ,τ,?_,?_,?_,?_⟩
  · intro a ha i
    by_cases hi : i∈I
    · simp only [σ,ite_eq_left hi]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm (hxB i hi a ha)) (Ne.symm (hz i a (Finset.mem_union_left _ ha)))
    · simp [σ,hi]
  · intro a ha i
    by_cases hi : i∈I
    · simp only [τ,ite_eq_left hi]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm (hyC i hi a ha)) (Ne.symm (hz i a (Finset.mem_union_right _ ha)))
    · simp [τ,hi]
  · funext i
    change σ i (x i)=τ i (y i)
    by_cases hi : i∈I
    · simp [σ,τ,hi]
    · simpa [σ,τ,hi] using (hx i hi).trans (hy i hi).symm
  · intro i hi
    change σ i (x i)=b i
    simpa [σ,hi] using hx i hi

/-- The rank is at most the number of free directions in a cell.
A hypothetical full-rank definable piece has a point generic over its
parameters, and two such definable pieces necessarily intersect. -/
theorem productCell_upper (hInf : ∀ i, Infinite (A i))
    (n : ℕ) (I : Finset (Fin d)) (hI : I.card=n) (b : Product A) :
    ¬ModelMRge (n+1) (productCell I b) := by
  induction n generalizing I b with
  | zero =>
    rw [ModelMRge.one_iff_infinite]
    intro h
    apply h
    have hE : I=∅ := Finset.card_eq_zero.mp hI
    have hsub : productCell I b⊆{b} := by
      intro x hx
      change x=b
      funext i
      exact hx i (by simp [hE])
    exact (Set.finite_singleton b).subset hsub
  | succ n ih =>
    rintro ⟨D,hD,hdis,hr⟩
    choose B hB using fun i => productDef_param_support (hD i)
    have hgen (i : ℕ) : ∃ x∈productCell I b∩D i, ∀ j∈I, ∀ a∈B i, x j≠a j := by
      by_contra! hn
      let S := (B i).product I
      let C (p : Product A × Fin d) : Set (Product A) :=
        productCell (I.erase p.2) (Function.update b p.2 (p.1 p.2))
      have hs : productCell I b∩D i⊆⋃ p∈S,C p := by
        intro x hx
        obtain ⟨j,hj,a,ha,he⟩ := hn x hx
        exact Set.mem_iUnion.mpr ⟨(a,j),Set.mem_iUnion.mpr
          ⟨Finset.mem_product.mpr ⟨ha,hj⟩,productCell_fix_coordinate hx.1 he⟩⟩
      obtain ⟨⟨a,j⟩,hj,hRank⟩ := (ModelMRge.finite_union S C).mp ((hr i).mono hs)
      have hjI : j∈I := (Finset.mem_product.mp hj).2
      have hcard : (I.erase j).card=n := by rw [Finset.card_erase_of_mem hjI,hI]; omega
      exact ih (I.erase j) hcard (Function.update b j (a j)) hRank
    obtain ⟨x,hx,hxB⟩ := hgen 0
    obtain ⟨y,hy,hyB⟩ := hgen 1
    obtain ⟨σ,τ,hσ,hτ,he,hz⟩ := product_generic_common hInf I b (B 0) (B 1) x y hx.1 hy.1 hxB hyB
    have hz₀ : productPerm σ x∈D 0 := (hB 0 σ hσ x).mp hx.2
    have hz₁ : productPerm σ x∈D 1 := he.symm ▸ (hB 1 τ hτ y).mp hy.2
    exact Set.disjoint_left.mp (hdis (by decide : (0:ℕ)≠1)) ⟨hz,hz₀⟩ ⟨hz,hz₁⟩

/-- Even after finitely many exclusions in each free coordinate, the
cell has Morley rank at least the number of free coordinates. -/
theorem productRestrictedCell_lower (hInf : ∀ i, Infinite (A i))
    (n : ℕ) (I : Finset (Fin d)) (hI : I.card=n)
    (b : Product A) (E : ∀ i, Finset (A i)) :
    ModelMRge n (productRestrictedCell I b E) := by
  induction n generalizing I b with
  | zero =>
    have he : I=∅ := Finset.card_eq_zero.mp hI
    exact ⟨b,fun _ _ => rfl,fun i hi => False.elim (Finset.notMem_empty i (he ▸ hi))⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<I.card)
    let _ : Infinite (A i) := hInf i
    let W : Set (A i) := Set.univ \ ↑(E i)
    have hW : W.Infinite := Set.infinite_univ.sdiff (E i).finite_toSet
    let e := hW.natEmbedding W
    let D (j : ℕ) : Set (Product A) := {x | x i=(e j).val}
    refine ⟨D,fun j => coordinateFiber_definable hInf i (e j).val,?_,?_⟩
    · intro j l hj
      rw [Set.disjoint_left]
      intro x hx hy
      exact hj (e.injective (Subtype.ext (hx.2.symm.trans hy.2)))
    · intro j
      have hc : (I.erase i).card=n := by rw [Finset.card_erase_of_mem hi,hI]; omega
      have hr := ih (I.erase i) hc (Function.update b i (e j).val)
      apply hr.mono
      intro x hx
      have ⟨hcell,hval⟩ := productCell_unfix_coordinate hi hx.1
      refine ⟨⟨hcell,fun k hk => ?_⟩,hval⟩
      by_cases he : k=i
      · subst k
        rw [hval]
        exact (e j).2.2
      · exact hx.2 k (Finset.mem_erase.mpr ⟨he,hk⟩)

theorem productSphere_rank (hInf : ∀ i, Infinite (A i))
    (o : Product A) (r : ℕ) (hr : r≤d) :
    ModelMRge r {x | productDistance o x=r} ∧
      ¬ModelMRge (r+1) {x | productDistance o x=r} := by
  constructor
  · let I := Finset.univ.image (Fin.castLE hr)
    have hc : I.card=r := by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hr),Finset.card_univ,Fintype.card_fin]
    let E (i : Fin d) : Finset (A i) := {o i}
    apply (productRestrictedCell_lower hInf r I hc o E).mono
    intro x hx
    change (unequal o x).card=r
    have he : unequal o x=I := by
      ext i
      rw [mem_unequal]
      constructor
      · intro hn
        by_contra hi
        exact hn (hx.1 i hi).symm
      · intro hi he
        exact hx.2 i hi (by simp [E,he])
    rw [he,hc]
  · intro h
    let S := Finset.univ.filter (fun I : Finset (Fin d) => I.card=r)
    have hs : {x : Product A | productDistance o x=r} ⊆ ⋃ I∈S,productCell I o := by
      intro x hx
      let I := unequal o x
      refine Set.mem_iUnion.mpr ⟨I,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,?_⟩⟩
      intro i hi
      by_contra hn
      exact hi (mem_unequal.mpr (Ne.symm hn))
    obtain ⟨I,hI,hRank⟩ := (ModelMRge.finite_union S (fun I => productCell I o)).mp (h.mono hs)
    exact productCell_upper hInf r I (Finset.mem_filter.mp hI).2 o hRank

theorem productUniverse_rank (hInf : ∀ i, Infinite (A i)) :
    ModelMRge d (Set.univ : Set (Product A)) ∧
      ¬ModelMRge (d+1) (Set.univ : Set (Product A)) := by
  let _ (i : Fin d) : Infinite (A i) := hInf i
  let b : Product A := fun i => Classical.choice (inferInstance : Nonempty (A i))
  have hcell : productCell Finset.univ b=Set.univ := by ext x; simp [productCell]
  exact ⟨(productSphere_rank hInf b d le_rfl).1.mono (Set.subset_univ _),
    fun h => productCell_upper hInf d Finset.univ (by simp) b (hcell.symm ▸ h)⟩

/-- The fixed-dimension theory has exact universe rank d, in every
model of the full limit theory. -/
theorem fixed_d_any_model_rank (d : ℕ) (M : Type u) [Language.graph.Structure M]
    [M ⊨ dimensionLimitTheory d] :
    ModelMRge d (Set.univ : Set M) ∧ ¬ModelMRge (d+1) (Set.univ : Set M) := by
  obtain ⟨A,hInf,⟨e⟩⟩ := (fixed_d_model_classification d M).mp inferInstance
  obtain ⟨hl,hu⟩ := productUniverse_rank hInf
  refine ⟨?_,?_⟩
  · simpa only [Set.preimage_univ] using modelMRge_preimage e hl
  · intro h
    exact hu (by simpa only [Set.preimage_univ] using modelMRge_preimage e.symm h)

/-- The rank-r sphere statement holds for every graph model, not
just the selected coordinate representation. -/
theorem fixed_d_any_model_sphere_rank (d : ℕ) (M : Type u)
    [Language.graph.Structure M] [M ⊨ dimensionLimitTheory d]
    (H : SimpleGraph M) (hH : H.structure=(inferInstance : Language.graph.Structure M))
    (o : M) (r : ℕ) (hr : r≤d) :
    ModelMRge r {x | graphDistEq H r o x} ∧ ¬ModelMRge (r+1) {x | graphDistEq H r o x} := by
  obtain ⟨A,hInf,⟨e⟩⟩ := (fixed_d_model_classification d M).mp inferInstance
  let J := ProductGraph A
  let _ : Language.graph.Structure (Product A) := J.structure
  have hDist (x : M) : graphDistEq H r o x ↔ productDistance (e o) (e x)=r := by
    rw [← product_graphDistEq_iff]
    have h₁ : sat H (distanceForm r (0:Fin 2) 1) ![o,x] ↔ graphDistEq H r o x :=
      sat_distanceForm H r 0 1 ![o,x]
    have h₂ : sat J (distanceForm r (0:Fin 2) 1) ![e o,e x] ↔ graphDistEq J r (e o) (e x) :=
      sat_distanceForm J r 0 1 ![e o,e x]
    rw [← h₁,← h₂]
    have he : (e : M→Product A) ∘ (![o,x] : Fin 2→M) = ![e o,e x] := by
      funext j; fin_cases j <;> rfl
    have h₀ : (e : M→Product A) ∘ Empty.elim = Empty.elim := Subsingleton.elim _ _
    have hp := StrongHomClass.realize_boundedFormula e (distanceForm r (0:Fin 2) 1)
      (v := Empty.elim) (xs := ![o,x])
    rw [he,h₀] at hp
    unfold sat
    rw [hH]
    exact hp.symm
  let Y : Set (Product A) := {y | productDistance (e o) y=r}
  let X : Set M := {x | graphDistEq H r o x}
  have hEq : X=e ⁻¹' Y := by ext x; exact hDist x
  obtain ⟨hl,hu⟩ := productSphere_rank hInf (e o) r hr
  change ModelMRge r X ∧ ¬ModelMRge (r+1) X
  rw [hEq]
  refine ⟨modelMRge_preimage e hl,fun h => ?_⟩
  apply hu
  have he : e.symm ⁻¹' (e ⁻¹' Y)=Y := by ext y; simp
  change ModelMRge (r+1) Y
  rw [← he]
  exact modelMRge_preimage e.symm h

#print axioms fixed_d_any_model_sphere_rank
#print axioms fixed_d_any_model_rank
#print axioms productSphere_rank
#print axioms productDef_param_support
end
end HammingLimit
