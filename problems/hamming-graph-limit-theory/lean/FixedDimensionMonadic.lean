import FixedDimensionGeometry
import FixedAlphabetMonadic
import SimultaneousTypes

/-!
Monadic dichotomy in fixed dimension: two infinite alphabets give an
IP grid after adding one unary predicate; the one-direction complete
graph is stable after arbitrary families of unary predicates.
-/
namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v w
variable {d : ℕ}

abbrev IntProduct (d : ℕ) := Product (fun _ : Fin d => ℤ)

def intRoot (d : ℕ) : IntProduct d := fun _ => 0

def intRow (i : Fin d) (m : ℕ) : IntProduct d :=
  Function.update (intRoot d) i ((m:ℤ)+1)

def intCol (j : Fin d) (n : ℕ) : IntProduct d :=
  Function.update (intRoot d) j ((n:ℤ)+1)

def intCorner (i j : Fin d) (m n : ℕ) : IntProduct d :=
  Function.update (intRow i m) j ((n:ℤ)+1)

theorem intRow_injective (i : Fin d) : Injective (intRow i) := by
  intro m n h
  have he := congrFun h i
  simp [intRow] at he
  omega

theorem intCorner_injective {i j : Fin d} (hij : i≠j) :
    Injective (fun p : ℕ×ℕ => intCorner i j p.1 p.2) := by
  rintro ⟨m,n⟩ ⟨m',n'⟩ he
  have hm := congrFun he i
  have hn := congrFun he j
  simp [intCorner,intRow,Function.update_of_ne hij] at hm
  simp [intCorner] at hn
  exact Prod.ext hm hn

theorem intCorner_ne_root {i j : Fin d} (hij : i≠j) (m n : ℕ) :
    intCorner i j m n≠intRoot d := by
  intro h
  have he := congrFun h i
  simp [intCorner,intRow,intRoot,Function.update_of_ne hij] at he; omega

theorem int_corner_adj {i j : Fin d} (hij : i≠j) (m n : ℕ) :
    (ProductGraph (fun _ : Fin d => ℤ)).Adj (intRow i m) (intCorner i j m n) ∧
      (ProductGraph (fun _ : Fin d => ℤ)).Adj (intCol j n) (intCorner i j m n) := by
  refine ⟨?_,?_⟩
  · exact update_adj _ j _ (by simp [intRow,intRoot,Function.update_of_ne hij.symm]; omega)
  · apply (product_adj_iff _ _).mpr
    refine ⟨i,?_,fun k hk => ?_⟩
    · simp [intCol,intCorner,intRow,intRoot,Function.update_of_ne hij]; omega
    · by_cases hkj : k=j
      · subst k; simp [intCol,intCorner]
      · simp [intCol,intCorner,intRow,Function.update_of_ne hkj,Function.update_of_ne hk]

theorem int_common_neighbors {i j : Fin d} (hij : i≠j) (m n : ℕ) (x : IntProduct d)
    (ha : (ProductGraph (fun _ : Fin d => ℤ)).Adj (intRow i m) x)
    (hb : (ProductGraph (fun _ : Fin d => ℤ)).Adj (intCol j n) x) :
    x=intRoot d ∨ x=intCorner i j m n := by
  obtain ⟨a,ha,ha'⟩ := (product_adj_iff _ _).mp ha
  obtain ⟨b,hb,hb'⟩ := (product_adj_iff _ _).mp hb
  have hi : i=a ∨ i=b := by
    by_contra! hn
    have he := (ha' i hn.1).trans (hb' i hn.2).symm
    simp [intRow,intCol,intRoot,Function.update_of_ne hij] at he; omega
  have hj : j=a ∨ j=b := by
    by_contra! hn
    have he := (ha' j hn.1).trans (hb' j hn.2).symm
    simp [intRow,intCol,intRoot,Function.update_of_ne hij.symm] at he; omega
  rcases hi with hi|hi
  · have hj' : j=b := hj.resolve_left (fun h => hij (hi.trans h.symm))
    left
    funext k
    by_cases hk : k=i
    · subst k
      rw [← hb' i (fun h => hij (h.trans hj'.symm))]
      simp [intCol,Function.update_of_ne hij]
    · rw [← ha' k (fun h => hk (h.trans hi.symm))]
      simp [intRow,Function.update_of_ne hk]
  · have hj' : j=a := hj.resolve_right (fun h => hij (hi.trans h.symm))
    right
    funext k
    by_cases hk : k=j
    · subst k
      rw [← hb' j (fun h => hij (hi.trans h.symm))]
      simp [intCol,intCorner]
    · rw [← ha' k (fun h => hk (h.trans hj'.symm))]
      simp [intCorner,Function.update_of_ne hk]

@[instance_reducible]
def graphUnaryExpansion {M : Type u} (H : SimpleGraph M) (P : Set M) :
    unaryGraphLanguage.Structure M where
  funMap f := Empty.elim f
  RelMap
    | .adj, a => H.Adj (a 0) (a 1)
    | .pred, a => a 0∈P

theorem graphUnaryIP_realize {M : Type u} (H : SimpleGraph M) (P : Set M) (a b : M) :
    @BoundedFormula.Realize unaryGraphLanguage _ (graphUnaryExpansion H P) Empty 2
      monadicIPFormula Empty.elim ![a,b] ↔
        ∃ z∈P, H.Adj a z ∧ H.Adj b z := by
  let _ : unaryGraphLanguage.Structure M := graphUnaryExpansion H P
  rw [monadicIPFormula,BoundedFormula.realize_ex]
  simp only [BoundedFormula.realize_inf,BoundedFormula.Realize]
  rfl

theorem fixed_d_not_monadic_dependent (d : ℕ) (hd : 2≤d) :
    ∃ P : Set (IntProduct d), ∃ a : ℕ→IntProduct d, Injective a ∧
      ∀ s : Finset ℕ, ∃ b : IntProduct d, ∀ m,
        (@BoundedFormula.Realize unaryGraphLanguage _
          (graphUnaryExpansion (ProductGraph (fun _ : Fin d => ℤ)) P) Empty 2
          monadicIPFormula Empty.elim ![a m,b] ↔ m∈s) := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i≠j := by intro h; have he := congrArg Fin.val h; contradiction
  let R (m n : ℕ) : Prop := ∃ s : Finset ℕ, Encodable.decode (α:=Finset ℕ) n=some s ∧ m∈s
  let P : Set (IntProduct d) := {z | ∃ m n, R m n ∧ z=intCorner i j m n}
  refine ⟨P,intRow i,intRow_injective i,fun s => ⟨intCol j (Encodable.encode s),fun m => ?_⟩⟩
  rw [graphUnaryIP_realize]
  have he (n : ℕ) :
      (∃ z∈P, (ProductGraph (fun _ : Fin d => ℤ)).Adj (intRow i m) z ∧
        (ProductGraph (fun _ : Fin d => ℤ)).Adj (intCol j n) z) ↔ R m n := by
    constructor
    · rintro ⟨z,⟨m',n',hR,hz⟩,ha,hb⟩
      rcases int_common_neighbors hij m n z ha hb with hroot|hcorner
      · exact False.elim (intCorner_ne_root hij m' n' (hz.symm.trans hroot))
      · have hp : (m',n')=(m,n) := intCorner_injective hij (hz.symm.trans hcorner)
        have hm : m'=m := congrArg Prod.fst hp
        have hn : n'=n := congrArg Prod.snd hp
        exact hm ▸ hn ▸ hR
    · intro hR
      exact ⟨intCorner i j m n,⟨m,n,hR,rfl⟩,int_corner_adj hij m n⟩
  rw [he]
  simp [R]

/-! Arbitrary unary expansions of the one-direction theory. -/
inductive FamilyRel (I : Type v) : ℕ→Type v
  | adj : FamilyRel I 2
  | pred : I→FamilyRel I 1

def familyLanguage (I : Type v) : Language := ⟨fun _ => Empty,FamilyRel I⟩

def familyGraphMap (I : Type v) : Language.graph →ᴸ familyLanguage I where
  onFunction _ f := Empty.elim f
  onRelation
    | _, .adj => FamilyRel.adj

def familyAdj {I : Type v} {M : Type u} [S : (familyLanguage I).Structure M] (x y : M) : Prop :=
  S.RelMap FamilyRel.adj ![x,y]

def familyColour {I : Type v} {M : Type u} [S : (familyLanguage I).Structure M] (x : M) : Set I :=
  {i | S.RelMap (FamilyRel.pred i) ![x]}

def familyCompleteAxiom (I : Type v) : (familyLanguage I).Sentence :=
  ((BoundedFormula.rel (L:=familyLanguage I) FamilyRel.adj
      ![Term.var (Sum.inr (0:Fin 2)),Term.var (Sum.inr (1:Fin 2))]).iff
    (BoundedFormula.equal (Term.var (Sum.inr (0:Fin 2))) (Term.var (Sum.inr (1:Fin 2)))).not).all.all

theorem familyCompleteAxiom_realize {I : Type v} {M : Type u}
    [(familyLanguage I).Structure M] :
    M ⊨ familyCompleteAxiom I ↔ ∀ x y : M, familyAdj (I:=I) x y ↔ x≠y := by
  unfold familyCompleteAxiom Sentence.Realize Formula.Realize
  simp only [BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_not]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  have he : Fin.snoc (Fin.snoc (default : Fin 0→M) x) y = ![x,y] := by
    funext i; fin_cases i <;> rfl
  rw [he]
  simp [BoundedFormula.Realize,Term.realize,familyAdj]
  have hfun : (fun i : Fin 2 => Term.realize (Sum.elim (default : Empty→M) ![x,y])
      ((![Term.var (Sum.inr (0:Fin 2)),Term.var (Sum.inr (1:Fin 2))] : Fin 2→(familyLanguage I).Term (Empty⊕Fin 2)) i)) = ![x,y] := by
    funext i; fin_cases i <;> rfl
  rw [hfun]

def familySwapEquiv {I : Type v} {M : Type u} [(familyLanguage I).Structure M]
    (hAdj : ∀ x y : M, familyAdj (I:=I) x y ↔ x≠y) (x y : M)
    (hC : familyColour (I:=I) x=familyColour (I:=I) y) :
    M ≃[familyLanguage I] M where
  toEquiv := Equiv.swap x y
  map_fun' f := Empty.elim f
  map_rel' := by
    intro n R a
    cases R with
    | adj =>
      have hr (b : Fin 2→M) : Structure.RelMap (L:=familyLanguage I) FamilyRel.adj b ↔
          familyAdj (I:=I) (b 0) (b 1) := by
        unfold familyAdj
        rw [show b=![b 0,b 1] from by funext i; fin_cases i <;> rfl]
        rfl
      rw [hr,hr]
      change familyAdj (I:=I) (Equiv.swap x y (a 0)) (Equiv.swap x y (a 1)) ↔
        familyAdj (I:=I) (a 0) (a 1)
      rw [hAdj,hAdj]
      exact not_congr (Equiv.injective (Equiv.swap x y)).eq_iff
    | pred j =>
      have hc : ∀ z, j∈familyColour (I:=I) (Equiv.swap x y z) ↔ j∈familyColour (I:=I) z := by
        intro z
        by_cases hx : z=x
        · subst z
          rw [Equiv.swap_apply_left,hC]
        · by_cases hy : z=y
          · subst z
            rw [Equiv.swap_apply_right,hC]
          · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
      have hr (b : Fin 1→M) : Structure.RelMap (L:=familyLanguage I) (FamilyRel.pred j) b ↔
          j∈familyColour (I:=I) (b 0) := by
        change Structure.RelMap (L:=familyLanguage I) (FamilyRel.pred j) b ↔
          Structure.RelMap (L:=familyLanguage I) (FamilyRel.pred j) ![b 0]
        rw [show b=![b 0] from by funext i; fin_cases i; rfl]
        rfl
      rw [hr,hr]
      exact hc (a 0)

def familyProfile {I : Type v} {M : Type u} [(familyLanguage I).Structure M]
    {ι : Type w} (a : ι→M) (x : M) : Set ((familyLanguage I).Formula (ι⊕Unit)) :=
  {φ | φ.Realize (Sum.elim a (fun _ => x))}

def familyTypeCode {I : Type v} {M : Type u} [(familyLanguage I).Structure M]
    {ι : Type w} (a : ι→M) (x : M) : ι ⊕ Set I :=
  if h : ∃ i, a i=x then Sum.inl h.choose else Sum.inr (familyColour (I:=I) x)

theorem familyTypeCode_determines {I : Type v} {M : Type u} [(familyLanguage I).Structure M]
    (hAdj : ∀ x y : M, familyAdj (I:=I) x y ↔ x≠y)
    {ι : Type w} (a : ι→M) {x y : M}
    (he : familyTypeCode (I:=I) a x=familyTypeCode (I:=I) a y) :
    familyProfile (I:=I) a x=familyProfile (I:=I) a y := by
  by_cases hx : ∃ i, a i=x
  · by_cases hy : ∃ i, a i=y
    · simp [familyTypeCode,hx,hy] at he
      have hxy : x=y := hx.choose_spec.symm.trans (he ▸ hy.choose_spec)
      rw [hxy]
    · simp [familyTypeCode,hx,hy] at he
  · have hy : ¬∃ i, a i=y := by
      intro hp
      simp [familyTypeCode,hx,hp] at he
    simp [familyTypeCode,hx,hy] at he
    let E := familySwapEquiv hAdj x y he
    have hEx : E x=y := Equiv.swap_apply_left _ _
    have hEa (i : ι) : E (a i)=a i :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hx ⟨i,h⟩) (fun h => hy ⟨i,h⟩)
    ext φ
    change φ.Realize (Sum.elim a (fun _ => x)) ↔ φ.Realize (Sum.elim a (fun _ => y))
    have h := StrongHomClass.realize_formula E φ (v := Sum.elim a (fun _ : Unit => x))
    have hEq : (E : M→M) ∘ Sum.elim a (fun _ : Unit => x)=Sum.elim a (fun _ : Unit => y) := by
      funext t
      cases t with
      | inl i => exact hEa i
      | inr i => exact hEx
    exact h.symm.trans (by rw [hEq])

/-- The strong stability bound for a complete graph with an arbitrary
family I of unary predicates: over parameters indexed by iota, every
complete one-type is coded injectively by either a named parameter or
a unary colour (a subset of I). In particular the theory is stable in
every infinite cardinal at least 2^|I|. -/
theorem family_complete_graph_stability {I : Type v} (M : Type u)
    [(familyLanguage I).Structure M] [Nonempty M]
    (hAdj : ∀ x y : M, familyAdj (I:=I) x y ↔ x≠y)
    {ι : Type w} (a : ι→M) :
    let _ : (constantsOn ι).Structure M := constantsOn.structure a
    Nonempty (((familyLanguage I)[[ι]].completeTheory M).CompleteType Unit ↪ (ι ⊕ Set I)) := by
  let _ : (constantsOn ι).Structure M := constantsOn.structure a
  let L := familyLanguage I
  let T := L[[ι]].completeTheory M
  change Nonempty (T.CompleteType Unit ↪ (ι⊕Set I))
  obtain ⟨N,hsurj⟩ := simultaneous_type_realization (completeTheory.isComplete L[[ι]] M)
  let _ : L.Structure N := (L.lhomWithConstants ι).reduct N
  have hNAdj : ∀ x y : N, familyAdj (I:=I) x y ↔ x≠y := by
    apply (familyCompleteAxiom_realize (I:=I) (M:=N)).mp
    apply (LHom.realize_onSentence N (L.lhomWithConstants ι) (familyCompleteAxiom I)).mp
    apply N.is_model.realize_of_mem
    change M ⊨ (L.lhomWithConstants ι).onSentence (familyCompleteAxiom I)
    exact (LHom.realize_onSentence M (L.lhomWithConstants ι) _).mpr
      (familyCompleteAxiom_realize.mpr hAdj)
  let b (i : ι) : N := (L.con i : N)
  let f (p : T.CompleteType Unit) : ι⊕Set I := familyTypeCode (I:=I) b (Classical.choose (hsurj p))
  refine ⟨⟨f,fun p p' he => ?_⟩⟩
  have hprof := familyTypeCode_determines hNAdj b he
  have hp : T.typeOf (fun _ : Unit => Classical.choose (hsurj p))=p :=
    Classical.choose_spec (hsurj p)
  have hp' : T.typeOf (fun _ : Unit => Classical.choose (hsurj p'))=p' :=
    Classical.choose_spec (hsurj p')
  apply SetLike.ext
  intro φ
  rw [← hp,← hp',Theory.CompleteType.mem_typeOf,Theory.CompleteType.mem_typeOf]
  let ψ : L.Formula (ι⊕Unit) :=
    BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm φ)
  have hev (z : N) :
      ψ.Realize (Sum.elim b (fun _ : Unit => z)) ↔
        (Formula.equivSentence.symm φ).Realize (fun _ : Unit => z) :=
    BoundedFormula.realize_constantsVarsEquiv
  rw [← hev,← hev]
  exact Iff.of_eq (congrArg (fun S : Set (L.Formula (ι⊕Unit)) => ψ∈S) hprof)

theorem one_product_complete_graph {A : Fin 1→Type u} (x y : Product A) :
    (ProductGraph A).Adj x y ↔ x≠y := by
  rw [product_adj_iff]
  constructor
  · rintro ⟨i,hi,_⟩ he
    exact hi (congrFun he i)
  · intro he
    refine ⟨0,?_,fun j hj => False.elim (hj (Subsingleton.elim _ _))⟩
    intro h
    apply he
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    exact hi.symm ▸ h

theorem fixed_one_graph_complete (M : Type u) [S : Language.graph.Structure M]
    [M ⊨ dimensionLimitTheory 1] (x y : M) :
    S.RelMap Language.adj ![x,y] ↔ x≠y := by
  obtain ⟨A,_,⟨e⟩⟩ := (fixed_d_model_classification 1 M).mp inferInstance
  let _ : Language.graph.Structure (Product A) := (ProductGraph A).structure
  have he : (ProductGraph A).Adj (e x) (e y) ↔ S.RelMap Language.adj ![x,y] :=
    e.map_rel' Language.adj ![x,y]
  exact he.symm.trans ((one_product_complete_graph _ _).trans (not_congr e.injective.eq_iff))

/-- Exact d=1 boundary: every expansion by any unary predicate family
of any model of the one-direction limit has the stability bound.
The graph reduct is taken through the explicit graph-language map. -/
theorem fixed_one_monadically_stable {I : Type v} (M : Type u)
    [(familyLanguage I).Structure M] [Nonempty M]
    (hM : @Theory.Model Language.graph M ((familyGraphMap I).reduct M) (dimensionLimitTheory 1))
    {ι : Type w} (a : ι→M) :
    let _ : (constantsOn ι).Structure M := constantsOn.structure a
    Nonempty (((familyLanguage I)[[ι]].completeTheory M).CompleteType Unit ↪ (ι⊕Set I)) := by
  let _ : Language.graph.Structure M := (familyGraphMap I).reduct M
  let _ : M ⊨ dimensionLimitTheory 1 := hM
  exact family_complete_graph_stability M (fun x y => fixed_one_graph_complete M x y) a

#print axioms fixed_one_monadically_stable
#print axioms fixed_d_not_monadic_dependent
end
end HammingLimit
