import FixedAlphabetMorley

/-!
Lower Morley-rank bound for the fixed-alphabet limit theory.
Each finite-coordinate cell can be split into infinitely many definable
pieces with one fewer free nonzero coordinate.

Together with the upper bound this proves rank exactly omega for every
nonempty infinite-direction model-frame.
-/
namespace HammingLimit
open Set Function Finsupp FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v w
variable {K : Type w} [AddCommGroup K] {F : Frame.{u,v}}

/-- A cell with exactly k nonzero coordinates outside S, and fixed
values on S. -/
def rankCell (c : F.C) (S : Finset F.D) (b : F.D→K) (k : ℕ) :
    Set (Vertex K F) :=
  {x | x.comp=c ∧ (∀ d∈S, x.coord d=b d) ∧ (anonSupp (↑S : Set F.D) x).card=k}

def cellRoot (c : F.C) : Vertex K F := ⟨c,0,by simp⟩

theorem cell_has_radius {c : F.C} {S : Finset F.D} {b : F.D→K} {k : ℕ} {x : Vertex K F}
    (hx : x∈rankCell c S b k) :
    graphDistEq (hammingGraph K F) ((S.filter fun d => b d≠0).card+k) (cellRoot c) x := by
  rw [graphDistEq_hamming_iff]
  refine ⟨hx.1.symm,?_⟩
  have hS : x.coord.support=(S.filter fun d => b d≠0) ∪ anonSupp (↑S : Set F.D) x := by
    ext d
    rw [Finset.mem_union,Finset.mem_filter,mem_anonSupp]
    by_cases hd : d∈S
    · rw [Finsupp.mem_support_iff,hx.2.1 d hd]
      simp [hd]
    · simp [hd]
  have hdis : Disjoint (S.filter fun d => b d≠0) (anonSupp (↑S : Set F.D) x) := by
    rw [Finset.disjoint_left]
    intro d h₁ h₂
    exact (mem_anonSupp.mp h₂).2 (Finset.mem_filter.mp h₁).1
  rw [dist_comm]
  change (x.coord-0).support.card = _
  rw [sub_zero,hS,Finset.card_union_of_disjoint hdis,hx.2.2]

/-- Every profile predicate with the two indicated parameters is
first-order definable in the actual graph language. -/
theorem profile_set_unaryDef (r : ℕ) (o a : Vertex K F) :
    UnaryDef {x | Profile (hammingGraph K F) r o x a} := by
  let _ : Language.graph.Structure (Vertex K F) := (hammingGraph K F).structure
  let ψ : GFormula 3 := profileForm r 0 1 2
  let f : Empty ⊕ Fin 3 → Vertex K F ⊕ Unit :=
    Sum.elim Empty.elim ![Sum.inl o,Sum.inr (),Sum.inl a]
  refine ⟨ψ.toFormula.relabel f,fun x => ?_⟩
  rw [Formula.realize_relabel,BoundedFormula.realize_toFormula]
  have he₀ : (Sum.elim id (fun _ : Unit => x) ∘ f) ∘ Sum.inl = Empty.elim :=
    Subsingleton.elim _ _
  have he₁ : (Sum.elim id (fun _ : Unit => x) ∘ f) ∘ Sum.inr = ![o,x,a] := by
    funext i
    fin_cases i <;> rfl
  rw [he₀,he₁]
  exact (sat_profileForm (hammingGraph K F) r (0:Fin 3) 1 2 ![o,x,a]).symm

theorem unaryDef_finite_union {ι : Type*} (s : Finset ι)
    (D : ι→Set (Vertex K F)) (hD : ∀ i, UnaryDef (D i)) :
    UnaryDef (⋃ i∈s,D i) := by
  induction s using Finset.induction_on with
  | empty => simpa using unaryDef_compl (unaryDef_univ (K:=K) (F:=F))
  | insert j s hj ih =>
    rw [Finset.set_biUnion_insert]
    have h := unaryDef_compl (unaryDef_inter (unaryDef_compl (hD j)) (unaryDef_compl ih))
    simpa [compl_inter] using h

theorem rankCell_nonempty_zero (c : F.C) (S : Finset F.D) (b : F.D→K)
    (hS : ∀ d∈S,d∈F.allowed c) :
    (rankCell c S b 0).Nonempty := by
  let p : F.D→₀ K := Finsupp.onFinset S (fun d => if d∈S then b d else 0) (by
    intro d h
    by_contra hn
    exact h (by simp [hn]))
  have hp : p.support⊆S := Finsupp.support_onFinset_subset
  let x : Vertex K F := ⟨c,p,fun d h => hS d (hp (Finsupp.mem_support_iff.mpr h))⟩
  refine ⟨x,rfl,?_,?_⟩
  · intro d hd
    change p d=b d
    simp [p,Finsupp.onFinset_apply,hd]
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    exact (mem_anonSupp.mp hd).2 (hp (mem_anonSupp.mp hd).1)

/-- The old cell of dimension k+1 contains an infinite family of
definable cuts, each containing a cell of dimension k. -/
theorem rankCell_lower [Nontrivial K] (hInf : ∀ c, (F.allowed c).Infinite)
    (k : ℕ) (c : F.C) (S : Finset F.D) (b : F.D→K)
    (hS : ∀ d∈S,d∈F.allowed c) :
    MRge k (rankCell c S b k) := by
  induction k generalizing S b with
  | zero => exact rankCell_nonempty_zero c S b hS
  | succ k ih =>
    obtain ⟨l,hl⟩ := exists_ne (0:K)
    let W : Set F.D := F.allowed c \ ↑S
    have hW : W.Infinite := (hInf c).sdiff S.finite_toSet
    let e := hW.natEmbedding W
    let d (i : ℕ) := (e i).val
    have hdA (i : ℕ) : d i∈F.allowed c := (e i).2.1
    have hdS (i : ℕ) : d i∉S := (e i).2.2
    have hdinj : Injective d := Subtype.val_injective.comp e.injective
    let R := (S.filter fun d => b d≠0).card+(k+1)
    let a (i : ℕ) := neighborAt (cellRoot c) (d i) l (hdA i)
    let D (i : ℕ) : Set (Vertex K F) :=
      {x | Profile (hammingGraph K F) R (cellRoot c) x (a i)}
    have hD (i : ℕ) : UnaryDef (D i) := profile_set_unaryDef R _ _
    let E (i : ℕ) : Set (Vertex K F) := D i \ ⋃ j∈Finset.range i, D j
    refine ⟨E,fun i => unaryDef_inter (hD i) (unaryDef_compl (unaryDef_finite_union _ _ hD)),?_,?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hi hj
      rcases lt_or_gt_of_ne hij with hlt|hlt
      · exact hj.2.2 (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hlt,hi.2.1⟩⟩)
      · exact hi.2.2 (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hlt,hj.2.1⟩⟩)
    · intro i
      let T := S ∪ (Finset.range (i+1)).image d
      let b' (v : F.D) := if v=d i then l else if v∈S then b v else 0
      have hT : ∀ v∈T,v∈F.allowed c := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv|hv
        · exact hS v hv
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
          exact hdA j
      have hr := ih T b' hT
      apply hr.mono
      intro x hx
      have hiT : d i∈T := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
      have hv (v : F.D) (hv : v∈S) : x.coord v=b v := by
        rw [hx.2.1 v (Finset.mem_union_left _ hv)]
        have hn : v≠d i := fun h => hdS i (h ▸ hv)
        simp [b',hn,hv]
      have hdi : x.coord (d i)=l := by
        rw [hx.2.1 _ hiT]
        simp [b']
      have hzero (j : ℕ) (hj : j < i) : x.coord (d j)=0 := by
        have hjT : d j∈T := Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
        rw [hx.2.1 _ hjT]
        have hn : d j≠d i := fun h => (Nat.ne_of_lt hj) (hdinj h)
        simp [b',hn,hdS j]
      have hEq : anonSupp (↑S : Set F.D) x = insert (d i) (anonSupp (↑T : Set F.D) x) := by
        ext v
        rw [mem_anonSupp,Finset.mem_insert,mem_anonSupp]
        constructor
        · rintro ⟨hs,hns⟩
          by_cases he : v=d i
          · exact Or.inl he
          · right
            refine ⟨hs,?_⟩
            intro hT
            rcases Finset.mem_union.mp hT with hs'|hs'
            · exact hns hs'
            · obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hs'
              have hj' := Finset.mem_range.mp hj
              have hjne : j≠i := fun h => he (h ▸ heq).symm
              exact (Finsupp.mem_support_iff.mp hs) (heq ▸ hzero j (by omega))
        · rintro (rfl|⟨hs,hnT⟩)
          · exact ⟨Finsupp.mem_support_iff.mpr (hdi.symm ▸ hl),hdS i⟩
          · exact ⟨hs,fun h => hnT (Finset.mem_union_left _ h)⟩
      have hnew : x∈rankCell c S b (k+1) := by
        refine ⟨hx.1,hv,?_⟩
        rw [hEq,Finset.card_insert_of_notMem (fun h => (mem_anonSupp.mp h).2 hiT),hx.2.2]
      have hp := cell_has_radius hnew
      refine ⟨hnew,?_,?_⟩
      · change Profile (hammingGraph K F) R (cellRoot c) x (a i)
        apply (neighbor_profile_iff _ x R hp _ l (hdA i) hl).mpr
        change d i∈(x.coord-0).support ∧ l=(x.coord-0) (d i)
        rw [sub_zero,hdi]
        exact ⟨Finsupp.mem_support_iff.mpr (hdi.symm ▸ hl),rfl⟩
      · intro h
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
        obtain ⟨hj',hj''⟩ := Set.mem_iUnion.mp hj
        have hjlt := Finset.mem_range.mp hj'
        have hh := ((neighbor_profile_iff _ x R hp _ l (hdA j) hl).mp hj'').2
        change l=(x.coord-0) (d j) at hh
        exact hl (by simpa [sub_zero,hzero j hjlt] using hh)

theorem universe_rank_omega [Finite K] [Nontrivial K] [Nonempty F.C]
    (hInf : ∀ c, (F.allowed c).Infinite) :
    MRgeOmega (Set.univ : Set (Vertex K F)) ∧
      ¬MRgeOmegaSucc (Set.univ : Set (Vertex K F)) := by
  refine ⟨fun k => ?_,universe_not_rank_omega_succ hInf⟩
  obtain ⟨c⟩ := ‹Nonempty F.C›
  exact (rankCell_lower hInf k c ∅ (fun _ => (0:K)) (by simp)).mono (Set.subset_univ _)

/-- All nonempty products with a fixed finite alphabet and infinitely
many directions have exact Morley rank omega, even in arbitrary unions
of components. -/
theorem fixed_q_Morley_rank_omega (q : ℕ) [Fact (1<q)] (F : Frame.{u,v})
    [Nonempty F.C] (hInf : ∀ c, (F.allowed c).Infinite) :
    MRgeOmega (Set.univ : Set (Vertex (ZMod q) F)) ∧
      ¬MRgeOmegaSucc (Set.univ : Set (Vertex (ZMod q) F)) :=
  universe_rank_omega hInf

/-! The actual rank statement for every model in Mathlib's graph
language, rather than only its chosen coordinate presentation. -/
section ArbitraryStructure
variable {M N : Type*} [Language.graph.Structure M] [Language.graph.Structure N]

def ModelUnaryDef (X : Set M) : Prop :=
  ∃ φ : Language.graph.Formula (M⊕Unit), ∀ x : M,
    x∈X ↔ φ.Realize (Sum.elim id (fun _ => x))

def ModelMRge : ℕ → Set M → Prop
  | 0,X => X.Nonempty
  | n+1,X => ∃ D : ℕ→Set M, (∀ i, ModelUnaryDef (D i)) ∧
    Pairwise (fun i j => Disjoint (X∩D i) (X∩D j)) ∧
    ∀ i, ModelMRge n (X∩D i)

def ModelMRgeOmega (X : Set M) : Prop := ∀ n, ModelMRge n X

def ModelMRgeOmegaSucc (X : Set M) : Prop :=
  ∃ D : ℕ→Set M, (∀ i, ModelUnaryDef (D i)) ∧
    Pairwise (fun i j => Disjoint (X∩D i) (X∩D j)) ∧
      ∀ i, ModelMRgeOmega (X∩D i)

theorem modelUnaryDef_inter {X Y : Set M} (hx : ModelUnaryDef X) (hy : ModelUnaryDef Y) :
    ModelUnaryDef (X∩Y) := by
  obtain ⟨φ,hφ⟩ := hx
  obtain ⟨ψ,hψ⟩ := hy
  exact ⟨φ⊓ψ,fun x => (and_congr (hφ x) (hψ x)).trans BoundedFormula.realize_inf.symm⟩

/-- Ordinary Morley-rank lower-bound recursion using pairwise disjoint
definable subsets of the current definable set. -/
def OrdinaryMRge : ℕ → Set M → Prop
  | 0,X => X.Nonempty
  | n+1,X => ∃ D : ℕ→Set M, (∀ i, ModelUnaryDef (D i)) ∧ (∀ i,D i⊆X) ∧
    Pairwise (fun i j => Disjoint (D i) (D j)) ∧ ∀ i, OrdinaryMRge n (D i)

theorem modelMRge_ordinary {n : ℕ} {X : Set M} (hX : ModelUnaryDef X) :
    ModelMRge n X ↔ OrdinaryMRge n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨D,hD,hdis,hr⟩
      exact ⟨fun i => X∩D i,fun i => modelUnaryDef_inter hX (hD i),
        fun _ => Set.inter_subset_left,hdis,
        fun i => (ih (modelUnaryDef_inter hX (hD i))).mp (hr i)⟩
    · rintro ⟨D,hD,hsub,hdis,hr⟩
      have he (i : ℕ) : X∩D i=D i := Set.inter_eq_right.mpr (hsub i)
      refine ⟨D,hD,?_,fun i => ?_⟩
      · intro i j hij
        rw [he,he]
        exact hdis hij
      · rw [he]
        exact (ih (hD i)).mpr (hr i)

theorem modelUnaryDef_mathlib (X : Set M) :
    ModelUnaryDef X ↔ (Set.univ : Set M).Definable₁ Language.graph X := by
  rw [Set.Definable₁,Set.definable_iff_exists_formula_sum]
  constructor
  · rintro ⟨φ,hφ⟩
    let f : M ⊕ Unit → (↑(Set.univ : Set M)) ⊕ Fin 1 :=
      Sum.map (fun x => ⟨x,Set.mem_univ _⟩) (fun _ => 0)
    refine ⟨φ.relabel f,?_⟩
    ext z
    change z 0 ∈ X ↔ (φ.relabel f).Realize (Sum.elim Subtype.val z)
    rw [Formula.realize_relabel,hφ]
    have he : Sum.elim (fun x : ↑(Set.univ : Set M) => x.val) z ∘ f =
      Sum.elim id (fun _ : Unit => z 0) := by funext i; cases i <;> rfl
    rw [he]
  · rintro ⟨φ,hφ⟩
    let f : (↑(Set.univ : Set M)) ⊕ Fin 1 → M ⊕ Unit :=
      Sum.map Subtype.val (fun _ => ())
    refine ⟨φ.relabel f,fun x => ?_⟩
    rw [Formula.realize_relabel]
    have he : Sum.elim id (fun _ : Unit => x) ∘ f =
      Sum.elim (fun a : ↑(Set.univ : Set M) => a.val) (fun _ : Fin 1 => x) := by
      funext i; cases i <;> rfl
    rw [he]
    exact Set.ext_iff.mp hφ (fun _ => x)

theorem modelUnaryDef_preimage (e : M ≃[Language.graph] N)
    {X : Set N} (hX : ModelUnaryDef X) : ModelUnaryDef (e ⁻¹' X) := by
  obtain ⟨φ,hφ⟩ := hX
  let f : N⊕Unit→M⊕Unit := Sum.map e.symm id
  refine ⟨φ.relabel f,fun x => ?_⟩
  rw [Set.mem_preimage,hφ,Formula.realize_relabel]
  have h := StrongHomClass.realize_formula e φ
    (v := Sum.elim id (fun _ : Unit => x) ∘ f)
  have hh : (e : M→N) ∘ (Sum.elim id (fun _ : Unit => x) ∘ f) =
    Sum.elim id (fun _ : Unit => e x) := by
    funext a
    cases a with
    | inl a => exact e.apply_symm_apply a
    | inr a => rfl
  rwa [hh] at h

theorem modelMRge_preimage (e : M ≃[Language.graph] N)
    {n : ℕ} {X : Set N} (h : ModelMRge n X) :
    ModelMRge n (e ⁻¹' X) := by
  induction n generalizing X with
  | zero =>
    obtain ⟨y,hy⟩ := h
    exact ⟨e.symm y,by simpa using hy⟩
  | succ n ih =>
    obtain ⟨D,hD,hdis,hr⟩ := h
    refine ⟨fun i => e ⁻¹' D i,fun i => modelUnaryDef_preimage e (hD i),?_,fun i => ih (hr i)⟩
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    exact (Set.disjoint_left.mp (hdis hij)) ⟨hi.1,hi.2⟩ ⟨hj.1,hj.2⟩

theorem modelMRgeOmega_preimage (e : M ≃[Language.graph] N)
    {X : Set N} (h : ModelMRgeOmega X) :
    ModelMRgeOmega (e ⁻¹' X) :=
  fun n => modelMRge_preimage e (h n)

theorem modelMRgeOmegaSucc_preimage (e : M ≃[Language.graph] N)
    {X : Set N} (h : ModelMRgeOmegaSucc X) :
    ModelMRgeOmegaSucc (e ⁻¹' X) := by
  obtain ⟨D,hD,hdis,hr⟩ := h
  refine ⟨fun i => e ⁻¹' D i,fun i => modelUnaryDef_preimage e (hD i),?_,fun i => modelMRgeOmega_preimage e (hr i)⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro x hi hj
  exact (Set.disjoint_left.mp (hdis hij)) ⟨hi.1,hi.2⟩ ⟨hj.1,hj.2⟩

end ArbitraryStructure

theorem frame_modelMRge (n : ℕ) (X : Set (Vertex K F)) :
    @ModelMRge (Vertex K F) (hammingGraph K F).structure n X ↔ MRge n X := by
  let _ : Language.graph.Structure (Vertex K F) := (hammingGraph K F).structure
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    change (∃ D : ℕ→Set (Vertex K F), (∀ i, UnaryDef (D i)) ∧
      Pairwise (fun i j => Disjoint (X∩D i) (X∩D j)) ∧
      ∀ i, ModelMRge n (X∩D i)) ↔
      (∃ D : ℕ→Set (Vertex K F), (∀ i, UnaryDef (D i)) ∧
      Pairwise (fun i j => Disjoint (X∩D i) (X∩D j)) ∧
      ∀ i, MRge n (X∩D i))
    simp only [ih]

theorem frame_modelMRgeOmega (X : Set (Vertex K F)) :
    @ModelMRgeOmega (Vertex K F) (hammingGraph K F).structure X ↔ MRgeOmega X := by
  let _ : Language.graph.Structure (Vertex K F) := (hammingGraph K F).structure
  exact forall_congr' fun n => frame_modelMRge n X

theorem frame_modelMRgeOmegaSucc (X : Set (Vertex K F)) :
    @ModelMRgeOmegaSucc (Vertex K F) (hammingGraph K F).structure X ↔ MRgeOmegaSucc X := by
  let _ : Language.graph.Structure (Vertex K F) := (hammingGraph K F).structure
  change (∃ D : ℕ→Set (Vertex K F), (∀ i, UnaryDef (D i)) ∧
    Pairwise (fun i j => Disjoint (X∩D i) (X∩D j)) ∧
    ∀ i, ModelMRgeOmega (X∩D i)) ↔ _
  simp only [frame_modelMRgeOmega,MRgeOmegaSucc]

/-- Exact rank omega in every model of the complete fixed-alphabet
limit theory. All definable subsets use genuine first-order graph
formulas with arbitrary parameters. -/
theorem fixed_q_any_model_rank_omega (q : ℕ) [Fact (1<q)]
    (M : Type u) [Language.graph.Structure M] [M ⊨ limitTheory (ZMod q)] :
    ModelMRgeOmega (Set.univ : Set M) ∧ ¬ModelMRgeOmegaSucc (Set.univ : Set M) := by
  obtain ⟨F,hF,hInf,⟨e⟩⟩ := (fixed_q_model_classification q M).mp inferInstance
  let _ : Language.graph.Structure (Vertex (ZMod q) F) := (hammingGraph (ZMod q) F).structure
  let _ : Nonempty F.C := hF
  have ⟨hl,hu⟩ := fixed_q_Morley_rank_omega q F hInf
  refine ⟨?_,?_⟩
  · have h := modelMRgeOmega_preimage e
      ((frame_modelMRgeOmega Set.univ).mpr hl)
    simpa only [Set.preimage_univ] using h
  · intro h
    apply hu
    apply (frame_modelMRgeOmegaSucc Set.univ).mp
    have hh := modelMRgeOmegaSucc_preimage e.symm h
    simpa only [Set.preimage_univ] using hh

#print axioms fixed_q_any_model_rank_omega
#print axioms rankCell_lower
#print axioms fixed_q_Morley_rank_omega
end
end HammingLimit
