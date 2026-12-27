import KYPositiveLineage
import KYCodedPositiveZF
import KYGroundRank

/-! Full actual W-ultrapower, its elementary constant diagonal, and
internally coded restrictions on all actual W sets. -/
namespace KYGroundModel.Positive

open KYForcingNames
open KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge
open KYGroundModel.BoundedUltrapower KYGroundModel.GroundDischarge
open KYFinalRank
open scoped FirstOrder Classical

universe u v
variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}
variable {N : Ambient.Target.{u}}
local notation "W₀" => WType V (acceptable H) F
local notation "X" => (actualW V H F)
local notation "D₀" => groundData O

/-- The target is literally the entire transitive range of the quotient
collapse, and e is the full constant-function diagonal. -/
def GlobalUltrapowerLineage (idx : I → ZFSet.{u}) (K U : W₀)
    (T : Set ZFSet.{u}) (e : X ↪ₑ[memLanguage] T) : Prop :=
  ∃ O : WCodeOperations V H F idx,
    ∃ C : BaseClosure (groundData O) WMem, ∃ U' : InternalU (groundData O),
      UChoice U' ∧
      (∀ a : W₀, WMem a U ↔ U'.Large (fun i => idx i ∈ a.val) ∧ a.val ⊆ K.val) ∧
      ∃ c : InternalUltrapower C U' → ZFSet.{u},
        Function.Injective c ∧
        (∀ x y, c x ∈ c y ↔ ultraMem C U' x y) ∧
        (∀ yn z, z ∈ c yn → ∃ x, c x = z) ∧
        T = Set.range c ∧
        (∀ a : W₀, (e a).val = c (classOf C U' (IFun.constant (groundData O) a)))

set_option maxHeartbeats 900000 in
/-- The target of the full W-ultrapower models ZF by elementarity.
The usual bounded-quotient construction gives a W code for every set
restriction of this same full diagonal, not just for the rank endpoint. -/
theorem actual_mathlib_coded_global_from_seed
    (model : ZFSyntax.WModelOfZF (WMem (V := V) (S := acceptable H) (F := F)))
    (U a₀ : W₀)
    (C : BaseClosure D₀ WMem) (U' : InternalU D₀) (J : LiftCoding D₀ WMem N)
    (derived : J.Derived U') (uc : UChoice U')
    (same : ∀ s : W₀, WMem s U ↔ U'.Large (fun i => idx i ∈ s.val) ∧ s.val ⊆ J.indexSet.val)
    (indexVal : ∀ i, (J.indexCode i).val = idx i)
    {κ : Cardinal.{u}} (hK : J.indexSet.val = κ.ord.toZFSet)
    (identityOK : (groundData O).GraphOK (fun i x => x = J.indexCode i))
    (fixLift : ∀ x : W₀, WMem x J.indexSet → Ambient.toZFSet (J.j x).val = x.val)
    (seedValue : Ambient.toZFSet J.seed.val = κ.ord.toZFSet) :
    ∃ T : Set ZFSet.{u}, TransitivePart T ∧ ZFSyntax.WModelOfZF (fun a b : T => a.val ∈ b.val) ∧
      ∃ e : X ↪ₑ[memLanguage] T,
        (∀ x : W₀, WMem x J.indexSet → (e x).val = x.val) ∧
        ((e J.indexSet).val.IsOrdinal ∧ κ.ord.toZFSet ∈ (e J.indexSet).val ∧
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
  let D := actualOrdinalCodes κ K hK
  have idxEnd : K = D.endpoint := Subtype.ext hK
  have hFix (i : OrdIndex κ) : Ambient.toZFSet (J.j (D.code i)).val = i.val.toZFSet :=
    (fixLift _ (show WMem (D.code i) K from idxEnd.symm ▸ D.mem_endpoint i)).trans (D.code_value i)
  obtain ⟨T',_,e',e'Eq,_,e'Fix,e'Ord,e'Move⟩ :=
    chosen_collapse_elementary C U' J derived uc a₀ D identityOK hFix seedValue idxEnd c ci cM cT
  have eCompare (a : W₀) : (e a).val = (e' a).val := (eEq a).trans (e'Eq a).symm
  have fixes (x : W₀) (hx : WMem x K) : (e x).val = x.val := by
    have hβ : x.val ∈ κ.ord.toZFSet := hK ▸ hx
    obtain ⟨β,hβ,hx'⟩ := Ordinal.mem_toZFSet_iff.1 hβ
    let b : OrdIndex κ := ⟨β,hβ⟩
    have hb : x = D.code b := Subtype.ext (hx'.symm.trans (D.code_value b).symm)
    rw [hb,eCompare,e'Fix b]
    exact (D.code_value b).symm
  have eK : (e K).val = (e' D.endpoint).val :=
    (eCompare K).trans (congrArg (fun a => (e' a).val) idxEnd)
  have moves : (e K).val.IsOrdinal ∧ κ.ord.toZFSet ∈ (e K).val ∧ (e K).val ≠ K.val := by
    refine ⟨eK.symm ▸ e'Ord,eK.symm ▸ e'Move,?_⟩
    intro he
    exact ZFSet.mem_irrefl _ ((eK.symm.trans (he.trans hK)) ▸ e'Move)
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

#print axioms actual_mathlib_coded_global_from_seed

/-- The collapsed target is even a transitive subclass of this W. Each
admitted function is bounded pointwise by the double union of one
admitted graph, so every collapsed class belongs to the W-coded image
of some W set. This uses no ambient closure of W. -/
theorem globalUltrapowerLineage_subclass
    (model : ZFSyntax.WModelOfZF (WMem (V := V) (S := acceptable H) (F := F)))
    (K U : W₀) (T : Set ZFSet.{u}) (e : X ↪ₑ[memLanguage] T)
    (lin : GlobalUltrapowerLineage idx K U T e)
    (admitted : ∀ d : W₀, (e d).val ∈ X) : T ⊆ X := by
  obtain ⟨O,C,U',_,_,c,_,cM,_,rfl,eEq⟩ := lin
  rintro z ⟨q,rfl⟩
  induction q using Quotient.inductionOn with
  | _ g =>
    obtain ⟨s,hs⟩ := (admissible_representative_iff (O := O) g.val).1 g.property
    let S := evaluatedSetCarrier V H F
    let d : W₀ := ⟨ZFSet.sUnion (ZFSet.sUnion s.val),
      sUnion_ground S model (sUnion_ground S model s.property)⟩
    have hd (i : I) : WMem (g.val i) d := by
      exact ZFSet.mem_sUnion.2 ⟨{idx i,(g.val i).val},
        ZFSet.mem_sUnion.2 ⟨ZFSet.pair (idx i) (g.val i).val,(hs i (g.val i)).2 rfl,
          ZFSet.mem_pair.2 (.inr rfl)⟩,ZFSet.mem_pair.2 (.inr rfl)⟩
    have hClass : ultraMem C U' (classOf C U' g)
        (classOf C U' (IFun.constant (groundData O) d)) :=
      U'.upwards (groundData O).wholeOK (C.relatedOK g (IFun.constant (groundData O) d))
        (fun i _ => hd i) U'.whole
    exact transitive (admitted d) ((eEq d).symm ▸ (cM _ _).2 hClass)

#print axioms globalUltrapowerLineage_subclass

end KYGroundModel.Positive
