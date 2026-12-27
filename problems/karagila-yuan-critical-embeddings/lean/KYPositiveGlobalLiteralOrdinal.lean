import KYPositiveGlobal

/-! The ground-measured ordinal may not be an initial ordinal or an
uncountable cardinal in the external Mathlib universe. The full
positive ultrapower uses only its literal internal ordinal order. -/
namespace KYGroundModel.Positive

open KYForcingNames
open KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge
open KYGroundModel.BoundedUltrapower KYGroundModel.GroundDischarge
open KYFinalRank
open scoped FirstOrder Classical

universe u v

/-- Compare the collapse value with any target value all of whose
members already have matching representatives. No initial ordinal,
cardinality or global surjectivity is involved. -/
theorem collapse_compare_value {X : Type*} {R : X → X → Prop} (c f : X → ZFSet.{u})
    (cMem : ∀ x y, c x ∈ c y ↔ R x y) (fMem : ∀ x y, f x ∈ f y ↔ R x y)
    (cTrans : ∀ y z, z ∈ c y → ∃ x, c x = z) (fInj : Function.Injective f)
    (y : X) (s : ZFSet.{u}) (hy : f y = s)
    (prev : ∀ z ∈ s, ∃ x, f x = z ∧ c x = z) : c y = s := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx⟩ := cTrans y z hz
    have hRel := (cMem x y).1 (hx.symm ▸ hz)
    have hs : f x ∈ s := hy ▸ (fMem x y).2 hRel
    obtain ⟨x',hf',hc'⟩ := prev (f x) hs
    have eq : x = x' := fInj hf'.symm
    have heq : z = f x := hx.symm.trans (eq.symm ▸ hc')
    exact heq.symm ▸ hs
  · intro hz
    obtain ⟨x,hf',hc'⟩ := prev z hz
    exact hc' ▸ (cMem x y).2 ((fMem x y).1 (hf'.symm ▸ hy.symm ▸ hz))

variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}
variable {N : Ambient.Target.{u}}
local notation "W₀" => WType V (acceptable H) F
local notation "X" => (actualW V H F)
local notation "D₀" => groundData O

set_option maxHeartbeats 900000 in
/-- The target of the full W-ultrapower models ZF by elementarity.
The usual bounded-quotient construction gives a W code for every set
restriction of this same full diagonal, not just for the rank endpoint. -/
theorem actual_mathlib_coded_global_from_literal_ordinal_seed
    (model : ZFSyntax.WModelOfZF (WMem (V := V) (S := acceptable H) (F := F)))
    (U a₀ : W₀)
    (C : BaseClosure D₀ WMem) (U' : InternalU D₀) (J : LiftCoding D₀ WMem N)
    (derived : J.Derived U') (uc : UChoice U')
    (same : ∀ s : W₀, WMem s U ↔ U'.Large (fun i => idx i ∈ s.val) ∧ s.val ⊆ J.indexSet.val)
    (indexVal : ∀ i, (J.indexCode i).val = idx i)
    (indexOrdinal : J.indexSet.val.IsOrdinal)
    (identityOK : (groundData O).GraphOK (fun i x => x = J.indexCode i))
    (fixLift : ∀ x : W₀, WMem x J.indexSet → Ambient.toZFSet (J.j x).val = x.val)
    (seedValue : Ambient.toZFSet J.seed.val = J.indexSet.val) :
    ∃ T : Set ZFSet.{u}, TransitivePart T ∧ ZFSyntax.WModelOfZF (fun a b : T => a.val ∈ b.val) ∧
      ∃ e : X ↪ₑ[memLanguage] T,
        (∀ x : W₀, WMem x J.indexSet → (e x).val = x.val) ∧
        ((e J.indexSet).val.IsOrdinal ∧ J.indexSet.val ∈ (e J.indexSet).val ∧
          (e J.indexSet).val ≠ J.indexSet.val) ∧
        (∀ d : W₀, ∃ target graph : W₀, target.val = (e d).val ∧
          ∀ z, z ∈ graph.val ↔ ∃ a : W₀, WMem a d ∧ z = ZFSet.pair a.val (e a).val) ∧
        GlobalUltrapowerLineage idx J.indexSet U T e := by
  let K := J.indexSet
  have hX : Tr X := by
    intro a b hab hb
    exact transitive hb hab
  have hModel : ZFSyntax.WModelOfZF (@Mem X) := model
  let S := evaluatedSetCarrier V H F
  have hx : Ambient.Extensional (WMem (V := V) (S := acceptable H) (F := F)) :=
    fun a b h => extensionality a b h
  obtain ⟨collapse,hc,hm,htr⟩ := ultrapower_transitive_collapse C U' J derived uc a₀ hx
  let c := Ambient.toZFSet ∘ collapse
  have ci : Function.Injective c := fun _ _ h => hc (Ambient.toZFSet_injective h)
  have cM (x y : InternalUltrapower C U') : c x ∈ c y ↔ ultraMem C U' x y :=
    (Ambient.mem_toZFSet_iff _ _).trans (hm x y).symm
  have cT (y : InternalUltrapower C U') (z : ZFSet.{u}) : z ∈ c y → ∃ x, c x = z := by
    obtain ⟨a,rfl⟩ := Ambient.toZFSet_surjective z
    intro hz
    obtain ⟨x,hx'⟩ := htr y a ((Ambient.mem_toZFSet_iff _ _).1 hz)
    exact ⟨x,congrArg Ambient.toZFSet hx'⟩
  have cRec (x : InternalUltrapower C U') (z : ZFSet.{u}) :
      z ∈ c x ↔ ∃ y, ultraMem C U' y x ∧ c y = z := by
    constructor
    · intro hz
      obtain ⟨y,rfl⟩ := cT x z hz
      exact ⟨y,(cM y x).1 hz,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact (cM y x).2 hy
  let T := Set.range c
  let emb (x : InternalUltrapower C U') : T := ⟨c x,x,rfl⟩
  have embBij : Function.Bijective emb := by
    constructor
    · intro a b h
      exact ci (congrArg Subtype.val h)
    · rintro ⟨x,y,rfl⟩
      exact ⟨y,rfl⟩
  have hT : TransitivePart T := by
    rintro a b ha ⟨y,rfl⟩
    exact cT y a ha
  let diag (a : W₀) : InternalUltrapower C U' := classOf C U' (IFun.constant D₀ a)
  let f : W₀ → T := emb ∘ diag
  have elem {n : ℕ} (φ : KaragilaYuan.InternalLos.Formula n) (env : Fin n → W₀) :
      realize (fun a b : T => a.val ∈ b.val) φ (fun i => f (env i)) ↔ realize WMem φ env :=
    (realize_of_bijective_mem_map emb embBij cM φ _).trans (diagonal_elementary C U' uc a₀ φ env)
  let e : X ↪ₑ[memLanguage] T := MembershipLanguage.elementaryEmbedding f elem
  have eEq (a : W₀) : (e a).val = c (diag a) := rfl
  have targetZF : ZFSyntax.WModelOfZF (fun a b : T => a.val ∈ b.val) := by
    intro φ hφ
    have h := (elem φ Fin.elim0).2 (model φ hφ)
    have he : (fun i : Fin 0 => f (Fin.elim0 i)) = (Axioms.emptyEnv : Fin 0 → T) :=
      Subsingleton.elim _ _
    rw [he] at h
    exact h
  let fact := zfFactor C U' J derived
  have fact_const (x : W₀) (hx : WMem x K) : fact (diag x) = x.val :=
    (zfFactor_const C U' J derived x).trans (fixLift x hx)
  have cFix (a : ZFSet.{u}) : ∀ ha : a ∈ K.val, c (diag ⟨a,transitive K.property ha⟩) = a := by
    induction a using ZFSet.mem_wf.induction with
    | h a ih =>
      intro ha
      let x : W₀ := ⟨a,transitive K.property ha⟩
      refine collapse_compare_value c fact cM (zfFactor_mem C U' J derived) cT
        (zfFactor_injective C U' J derived) (diag x) a (fact_const x ha) ?_
      intro b hb
      have hbK := indexOrdinal.isTransitive.mem_trans hb ha
      let y : W₀ := ⟨b,transitive K.property hbK⟩
      exact ⟨diag y,fact_const y hbK,ih b hb hbK⟩
  have fixes (x : W₀) (hx : WMem x K) : (e x).val = x.val :=
    (eEq x).trans (cFix x.val hx)
  let seedFn : IFun D₀ := ⟨J.indexCode,identityOK⟩
  have factSeed : fact (classOf C U' seedFn) = K.val := by
    change Ambient.toZFSet (J.seedValue seedFn).val = _
    rw [seedValue_of_uniform J seedFn true a₀ (fun _ => rfl)]
    exact seedValue
  have cSeed : c (classOf C U' seedFn) = K.val :=
    collapse_compare_value c fact cM (zfFactor_mem C U' J derived) cT
      (zfFactor_injective C U' J derived) _ _ factSeed
      (fun b hb => ⟨diag ⟨b,transitive K.property hb⟩,fact_const ⟨b,transitive K.property hb⟩ hb,cFix b hb⟩)
  have seedUnder : ultraMem C U' (classOf C U' seedFn) (diag K) := by
    change U'.Large (related WMem seedFn (IFun.constant D₀ K))
    exact U'.upwards (groundData O).wholeOK (C.relatedOK seedFn (IFun.constant D₀ K))
      (fun i _ => (J.indexes _).2 ⟨i,rfl⟩) U'.whole
  have moves : (e K).val.IsOrdinal ∧ K.val ∈ (e K).val ∧ (e K).val ≠ K.val := by
    have hMove : K.val ∈ (e K).val := (eEq K).symm ▸ cSeed ▸ (cM _ _).2 seedUnder
    have ordK : realize WMem vonNeumannOneFormula (fun _ => K) := by
      apply (realize_vonNeumannOne WMem K).2
      exact ⟨fun _ _ hy hz => indexOrdinal.isTransitive.mem_trans hz hy,
        fun _ _ _ hx hy hz => indexOrdinal.mem_trans' hz hy hx⟩
    refine ⟨isOrdinal_in_transitive_target (fun hy hz => hT hz hy) (e K)
      ((elem vonNeumannOneFormula (fun _ => K)).2 ordK),hMove,?_⟩
    exact fun h => ZFSet.mem_irrefl _ (h ▸ hMove)
  have idxs (i : ZFSet.{u}) : i ∈ K.val ↔ ∃ j, idx j = i := by
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := (J.indexes ⟨i,transitive K.property hi⟩).1 hi
      exact ⟨j,(indexVal j).symm.trans (congrArg Subtype.val hj)⟩
    · rintro ⟨j,rfl⟩
      exact indexVal j ▸ (J.indexes _).2 ⟨j,rfl⟩
  have restrictions (d : W₀) : ∃ target graph : W₀, target.val = (e d).val ∧
      ∀ z, z ∈ graph.val ↔ ∃ a : W₀, WMem a d ∧ z = ZFSet.pair a.val (e a).val := by
    let s : GroundType S := ⟨{a₀.val,d.val},pair_ground S model a₀.property d.property⟩
    obtain ⟨t,hs,ht,_⟩ := GroundRank.exists_least_ground_transitive S model s
    have h₀ : WMem a₀ t := ht _ hs (ZFSet.mem_pair.2 (.inl rfl))
    have htD : WMem d t := ht _ hs (ZFSet.mem_pair.2 (.inr rfl))
    obtain ⟨target,graph,hTar,hGraph⟩ := coded_restriction_from_set_recursion
      (pairs_of_zf hX hModel) (sep_of_zf hModel) (repl_of_zf hModel)
      (KYGroundModel.SetRecursion.boundedUltrapower_setRecursion X hX hModel)
      (products_of_zf hX hModel) (powers_of_zf hX hModel) K t a₀ U d h₀ ht htD idxs C U' same
      (ultrapower_wellFounded C U' J derived) (ultrapower_extensional C U' uc a₀ hx) c cRec
    refine ⟨target,graph,hTar.trans (eEq d).symm,?_⟩
    intro z
    simpa only [eEq,diag] using hGraph z
  exact ⟨T,hT,targetZF,e,fixes,moves,restrictions,
    ⟨O,C,U',uc,same,c,ci,cM,cT,rfl,eEq⟩⟩

#print axioms actual_mathlib_coded_global_from_literal_ordinal_seed
end KYGroundModel.Positive
