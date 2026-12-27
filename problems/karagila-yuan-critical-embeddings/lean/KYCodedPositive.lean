import KYBoundedUltrapower
import KYPositiveMathlibEmbedding

/-! Tie actual W-code admission to the same collapse whose diagonal is
elementary and whose critical point is κ. -/
namespace KYGroundModel.Positive

open KYForcingNames
open KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge
open KYFinalRank
open scoped FirstOrder Classical

universe u v

section ChosenCollapse

variable {I M : Type*} {W : InternalData I M} {base : M → M → Prop}
variable {N : Ambient.Target.{u}}

/-- Track the collapse identity through the critical-point proof, so the
admitted graph can be compared pointwise to the exact elementary map. -/
theorem chosen_collapse_elementary (C : BaseClosure W base) (U : InternalU W)
    (J : LiftCoding W base N) (derived : J.Derived U)
    (uc : UChoice U) (a₀ : M)
    {κ : Cardinal.{u}} (D : OrdinalCodes κ M base)
    (identityOK : W.GraphOK (fun i x => x = J.indexCode i))
    (fixLift : ∀ i : OrdIndex κ, Ambient.toZFSet (J.j (D.code i)).val = i.val.toZFSet)
    (seedValue : Ambient.toZFSet J.seed.val = κ.ord.toZFSet)
    (idxEnd : J.indexSet = D.endpoint)
    (c : InternalUltrapower C U → ZFSet.{u}) (hc : Function.Injective c)
    (cMem : ∀ x y, c x ∈ c y ↔ ultraMem C U x y)
    (cTrans : ∀ y z, z ∈ c y → ∃ x, c x = z) :
    ∃ T : Set ZFSet.{u}, (∀ {x y}, y ∈ T → x ∈ y → x ∈ T) ∧
      ∃ e : M → T,
        (∀ a, (e a).val = c (classOf C U (IFun.constant W a))) ∧
        (∀ {n} (φ : Formula n) (env : Fin n → M),
          realize (fun a b : T => a.val ∈ b.val) φ (fun i => e (env i)) ↔ realize base φ env) ∧
        (∀ i : OrdIndex κ, (e (D.code i)).val = i.val.toZFSet) ∧
        (e D.endpoint).val.IsOrdinal ∧ κ.ord.toZFSet ∈ (e D.endpoint).val := by
  let f := zfFactor C U J derived
  let diag : M → InternalUltrapower C U := fun a => classOf C U (IFun.constant W a)
  have fFix (i : OrdIndex κ) : f (diag (D.code i)) = i.val.toZFSet :=
    (zfFactor_const C U J derived (D.code i)).trans (fixLift i)
  have cFix (i : OrdIndex κ) : c (diag (D.code i)) = i.val.toZFSet := by
    refine wellFounded_lt.induction
      (C := fun j : OrdIndex κ => c (diag (D.code j)) = j.val.toZFSet) i ?_
    intro j ih
    refine collapse_compare_ordinal c f cMem (zfFactor_mem C U J derived) cTrans
      (zfFactor_injective C U J derived) _ _ (fFix j) ?_
    intro β hβ
    let j' : OrdIndex κ := ⟨β,hβ.trans j.property⟩
    exact ⟨diag (D.code j'),fFix j',ih j' hβ⟩
  let s : IFun W := ⟨J.indexCode, identityOK⟩
  have fSeed : f (classOf C U s) = κ.ord.toZFSet := by
    change Ambient.toZFSet (J.seedValue s).val = _
    rw [seedValue_of_uniform J s true a₀ (fun _ => rfl)]
    exact seedValue
  have cSeed : c (classOf C U s) = κ.ord.toZFSet :=
    collapse_compare_ordinal c f cMem (zfFactor_mem C U J derived) cTrans
      (zfFactor_injective C U J derived) _ _ fSeed
      (fun β hβ => ⟨diag (D.code ⟨β,hβ⟩),fFix ⟨β,hβ⟩,cFix ⟨β,hβ⟩⟩)
  have seedUnder : ultraMem C U (classOf C U s) (diag D.endpoint) := by
    change U.Large (related base s (IFun.constant W D.endpoint))
    apply U.upwards W.wholeOK (C.relatedOK s (IFun.constant W D.endpoint)) _ U.whole
    intro i _
    change base (J.indexCode i) D.endpoint
    rw [← idxEnd]
    exact (J.indexes _).2 ⟨i,rfl⟩
  let T := Set.range c
  let emb (x : InternalUltrapower C U) : T := ⟨c x,x,rfl⟩
  let e := emb ∘ diag
  have bij : Function.Bijective emb := by
    constructor
    · intro a b h
      exact hc (congrArg Subtype.val h)
    · rintro ⟨x,y,rfl⟩
      exact ⟨y,rfl⟩
  have hT : ∀ {x y}, y ∈ T → x ∈ y → x ∈ T := by
    rintro x _ ⟨y,rfl⟩ hx
    exact cTrans y x hx
  have elem {n} (φ : Formula n) (env : Fin n → M) :
      realize (fun a b : T => a.val ∈ b.val) φ (fun i => e (env i)) ↔ realize base φ env :=
    (realize_of_bijective_mem_map emb bij cMem φ _).trans
      (diagonal_elementary C U uc a₀ φ env)
  refine ⟨T,hT,e,(fun _ => rfl),elem,cFix,?_,?_⟩
  · exact isOrdinal_in_transitive_target hT (e D.endpoint)
      ((elem vonNeumannOneFormula (fun _ => D.endpoint)).2 D.endpoint_satisfies)
  · have hseed := (cMem (classOf C U s) (diag D.endpoint)).2 seedUnder
    rwa [cSeed] at hseed


end ChosenCollapse

section ActualCoded

open KYGroundModel.BoundedUltrapower

variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}
variable {N : Ambient.Target.{u}}

local notation "W₀" => WType V (acceptable H) F
local notation "X" => (actualW V H F)
local notation "D₀" => groundData O

/-- Elementary rank embedding, transitive admitted target and exact
admitted graph of that very embedding. The local set recursion has been
applied only to the bounded ultrapower relation, not externally to e. -/
theorem actual_mathlib_coded_from_seed
    (hPairs : Pairs X) (hSep : Sep X) (hRep : Repl X) (hRec : SetRecursion X)
    (products : ∀ a b : W₀, ∃ p : W₀, p.val = ZFSet.prod a.val b.val)
    (powers : ∀ a : W₀, ∃ p : W₀, ∀ g : W₀, WMem g p ↔ g.val ⊆ a.val)
    (U t a₀ dom : W₀) (h₀ : WMem a₀ t) (ht : t.val.IsTransitive) (hdom : WMem dom t)
    (C : BaseClosure D₀ WMem) (U' : InternalU D₀) (J : LiftCoding D₀ WMem N)
    (derived : J.Derived U') (uc : UChoice U')
    (same : ∀ s : W₀, WMem s U ↔ U'.Large (fun i => idx i ∈ s.val) ∧ s.val ⊆ J.indexSet.val)
    (indexVal : ∀ i, (J.indexCode i).val = idx i)
    {κ : Cardinal.{u}} (hK : J.indexSet.val = κ.ord.toZFSet)
    (rankSpec : ∀ x : W₀, WMem x dom ↔ ZFSet.rank x.val < Order.succ κ.ord)
    (identityOK : (groundData O).GraphOK (fun i x => x = J.indexCode i))
    (fixLift : ∀ x : W₀, WMem x J.indexSet → Ambient.toZFSet (J.j x).val = x.val)
    (seedValue : Ambient.toZFSet J.seed.val = κ.ord.toZFSet) :
    ∃ target graph : W₀, TransitivePart (target.val : Set ZFSet.{u}) ∧
      ∃ j : rankPart X κ.ord ↪ₑ[memLanguage] (target.val : Set ZFSet.{u}),
        (∀ z, z ∈ graph.val ↔ ∃ a : rankPart X κ.ord, z = ZFSet.pair a.val (j a).val) ∧
        (∀ (b : rankPart X κ.ord) (β : Ordinal.{u}), β < κ.ord →
          b.val = β.toZFSet → (j b).val = b.val) ∧
        (∀ b : rankPart X κ.ord, b.val = κ.ord.toZFSet →
          (j b).val.IsOrdinal ∧ κ.ord.toZFSet ∈ (j b).val ∧ (j b).val ≠ b.val) := by
  let K := J.indexSet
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
  have idxs (i : ZFSet.{u}) : i ∈ K.val ↔ ∃ j, idx j = i := by
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := (J.indexes ⟨i,transitive K.property hi⟩).1 hi
      exact ⟨j,(indexVal j).symm.trans (congrArg Subtype.val hj)⟩
    · rintro ⟨j,rfl⟩
      exact indexVal j ▸ (J.indexes _).2 ⟨j,rfl⟩
  obtain ⟨target,graph,hTarget,hGraph⟩ := coded_restriction_from_set_recursion
    hPairs hSep hRep hRec products powers K t a₀ U dom h₀ ht hdom idxs C U' same
    (ultrapower_wellFounded C U' J derived) (ultrapower_extensional C U' uc a₀ hx) c cRec
  let D := actualOrdinalCodes κ K hK
  have idxEnd : K = D.endpoint := Subtype.ext hK
  have hFix (i : OrdIndex κ) : Ambient.toZFSet (J.j (D.code i)).val = i.val.toZFSet :=
    (fixLift _ (show WMem (D.code i) K from idxEnd.symm ▸ D.mem_endpoint i)).trans (D.code_value i)
  obtain ⟨T,hT,e,ec,elem,efix,eord,emove⟩ :=
    chosen_collapse_elementary C U' J derived uc a₀ D identityOK hFix seedValue idxEnd c ci cM cT
  have etarget : (e dom).val = target.val := (ec dom).trans hTarget.symm
  have domTrans : realize WMem transitiveOneFormula (fun _ => dom) := by
    apply (realize_transitiveOne WMem dom).2
    intro y z hy hz
    exact (rankSpec z).2 ((ZFSet.rank_lt_of_mem hz).trans ((rankSpec y).1 hy))
  have targetTrans : target.val.IsTransitive := by
    rw [← etarget]
    have h := (realize_transitiveOne _ (e dom)).1
      ((elem transitiveOneFormula (fun _ => dom)).2 domTrans)
    intro y hy z hz
    exact h ⟨y,hT (e dom).property hy⟩ ⟨z,hT (hT (e dom).property hy) hz⟩ hy hz
  obtain ⟨r,rEq,rElem⟩ := restrictedEmbedding_actualSet hT e elem dom
  let r' (x : {a : W₀ // WMem a dom}) : {b : ZFSet.{u} // b ∈ target.val} :=
    ⟨(r x).val, etarget ▸ (r x).property⟩
  let domEquiv (a : rankPart X κ.ord) : {x : W₀ // WMem x dom} :=
    ⟨⟨a.val,a.property.1⟩,(rankSpec _).2 (Order.lt_succ_iff.mpr a.property.2)⟩
  have dbij : Function.Bijective domEquiv := by
    constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun z : {x : W₀ // WMem x dom} => z.val.val) h)
    · rintro ⟨a,ha⟩
      exact ⟨⟨a.val,a.property,Order.lt_succ_iff.mp ((rankSpec a).1 ha)⟩,rfl⟩
  let m (a : rankPart X κ.ord) : (target.val : Set ZFSet.{u}) := r' (domEquiv a)
  have mElem {n} (φ : Formula n) (ρ : Fin n → rankPart X κ.ord) :
      realize PartMem φ (m ∘ ρ) ↔ realize PartMem φ ρ := by
    have rbij : Function.Bijective
        (fun b : {x : ZFSet.{u} // x ∈ (e dom).val} =>
          (⟨b.val,etarget ▸ b.property⟩ : {x : ZFSet.{u} // x ∈ target.val})) := by
      constructor
      · intro a b h
        exact Subtype.ext (congrArg (fun z : {x : ZFSet.{u} // x ∈ target.val} => z.val) h)
      · rintro ⟨a,ha⟩
        exact ⟨⟨a,etarget.symm ▸ ha⟩,rfl⟩
    exact (realize_of_bijective_mem_map _ rbij (fun _ _ => Iff.rfl) φ _).trans
      ((rElem φ (domEquiv ∘ ρ)).trans
        (realize_of_bijective_mem_map domEquiv dbij (fun _ _ => Iff.rfl) φ ρ))
  let j := MembershipLanguage.elementaryEmbedding m (fun φ ρ => mElem φ ρ)
  have jEq (a : rankPart X κ.ord) : (j a).val = (e (domEquiv a).val).val :=
    rEq (domEquiv a)
  refine ⟨target,graph,(fun _ _ hb ha => targetTrans _ ha hb),j,?_,?_,?_⟩
  · intro z
    rw [hGraph]
    constructor
    · rintro ⟨a,ha,he⟩
      let b : rankPart X κ.ord := ⟨a.val,a.property,Order.lt_succ_iff.mp ((rankSpec a).1 ha)⟩
      have hb : (j b).val = c (classOf C U' (IFun.constant D₀ a)) :=
        (jEq b).trans (ec a)
      exact ⟨b,hb.symm ▸ he⟩
    · rintro ⟨b,he⟩
      have hb := (jEq b).trans (ec (domEquiv b).val)
      exact ⟨(domEquiv b).val,(domEquiv b).property,hb ▸ he⟩
  · intro b β hβ hb
    let i : OrdIndex κ := ⟨β,hβ⟩
    have he : (domEquiv b).val = D.code i := Subtype.ext (hb.trans (D.code_value i).symm)
    rw [jEq,he,efix i,hb]
  · intro b hb
    have he : (domEquiv b).val = D.endpoint := Subtype.ext hb
    have hw : (j b).val = (e D.endpoint).val := (jEq b).trans (congrArg (Subtype.val ∘ e) he)
    have hin : κ.ord.toZFSet ∈ (j b).val := hw.symm ▸ emove
    exact ⟨hw.symm ▸ eord,hin,fun hm => ZFSet.mem_irrefl _ ((hm.trans hb) ▸ hin)⟩


open KYForcingNames.Atomic (GenericOver obligations)
variable [Preorder P]

/-- Actual W endpoint: U-choice uses the original full name construction;
its graph and target are admitted via the bounded collapse. -/
theorem actual_mathlib_coded_W {top : P} (ht : top ∈ F)
    (htop : ∀ g : G, g • top = top)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundAction : ∀ (g : G) a, V.admits a → V.admits (g • a))
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    (groundSep : GroundSeparation V (Generated H))
    (sepGeneric : GenericOver
      (FirstOrder.obligations (admittedHS V (Generated H)) (admittedHS V (Generated H))) F)
    (J : LiftCoding (groundData O) WMem N)
    (hidx : Function.Injective idx)
    (indexVal : ∀ i, (J.indexCode i).val = idx i)
    (U empty power omega : W₀) (emptyVal : empty.val = ∅)
    (power_spec : ∀ A : W₀, WMem A power ↔ A.val ⊆ J.indexSet.val)
    (derived : ∀ A : W₀, WMem A U ↔ WMem A power ∧ N.rel J.seed (J.j A))
    (natIdx : ℕ → W₀)
    (sourceNat : ∀ n : W₀, WMem n omega ↔ ∃ k, natIdx k = n)
    (targetNat : ∀ n, N.rel n (J.j omega) → ∃ k, J.j (natIdx k) = n)
    (seqApp : ∀ (seq : W₀) (a : ℕ → W₀),
      (∀ z, z ∈ seq.val ↔ ∃ n, ZFSet.pair (natIdx n).val (a n).val = z) →
      ∀ k y, applicationAt WMem J.application seq (natIdx k) y ↔ y = a k)
    (C : GroundCodeClosure V top idx (fun n => (natIdx n).val))
    (FF : WFamilyFormation V H F idx)
    (generic : ∀ family, GenericOver
      (obligations (choicePool top idx family) ∪ codeObligations H I) F)
    (tables : ∀ (D : I → ZFSet.{u}) (family : Name P),
      V.admits family → Name.HS (acceptable H) family →
      ∀ (hrows : ∀ i, ZFSet.pair (idx i) (D i) ∈ Name.val F family)
        (hfun : ∀ i v, ZFSet.pair (idx i) v ∈ Name.val F family → v = D i)
        (m : ℕ) (hm : UniformSupportChoice.FixedAt H m family),
      GroundChoiceTables C
        (groundFormulasFromSelected V ht htop ord groundAction hH hnorm idx D family
          hrows hfun (generic family) m hm))
    (L : BaseClosure (groundData O) WMem) {κ : Cardinal.{u}}
    (indexOrdinal : J.indexSet.val = κ.ord.toZFSet)
    (identityOK : (groundData O).GraphOK (fun i x => x = J.indexCode i))
    (fixLift : ∀ x : W₀, WMem x J.indexSet → Ambient.toZFSet (J.j x).val = x.val)
    (seedValue : Ambient.toZFSet J.seed.val = κ.ord.toZFSet)
    (hPairs : Pairs X) (hRep : Repl X) (hRec : SetRecursion X)
    (products : ∀ a b : W₀, ∃ p : W₀, p.val = ZFSet.prod a.val b.val)
    (powers : ∀ a : W₀, ∃ p : W₀, ∀ g : W₀, WMem g p ↔ g.val ⊆ a.val)
    (t dom : W₀) (h₀ : WMem empty t) (htT : t.val.IsTransitive) (hdom : WMem dom t)
    (rankSpec : ∀ x : W₀, WMem x dom ↔ ZFSet.rank x.val < Order.succ κ.ord) :
    ∃ target graph : W₀, TransitivePart (target.val : Set ZFSet.{u}) ∧
      ∃ j : rankPart X κ.ord ↪ₑ[memLanguage] (target.val : Set ZFSet.{u}),
        (∀ z, z ∈ graph.val ↔ ∃ a : rankPart X κ.ord, z = ZFSet.pair a.val (j a).val) ∧
        (∀ (b : rankPart X κ.ord) (β : Ordinal.{u}), β < κ.ord →
          b.val = β.toZFSet → (j b).val = b.val) ∧
        (∀ b : rankPart X κ.ord, b.val = κ.ord.toZFSet →
          (j b).val.IsOrdinal ∧ κ.ord.toZFSet ∈ (j b).val ∧ (j b).val ≠ b.val) := by
  let sep : WSeparation V H F :=
    fun φ env b => separation_los_internal V H F hH hnorm groundAction ord groundSep
      sepGeneric φ env b
  let J' := normalizedLift J sep
  let bounded : ∀ S hS, (J'.setCode S hS).val ⊆ J'.indexSet.val :=
    normalizedLift_setCode_subset J sep
  let U' := internalSeed J' bounded
  have idx_eq (x : W₀) : WMem x J.indexSet ↔ ∃ i, idx i = x.val := by
    rw [J.indexes]
    exact ⟨fun ⟨i,h⟩ => ⟨i,(indexVal i).symm.trans (congrArg Subtype.val h)⟩,
      fun ⟨i,h⟩ => ⟨i,Subtype.ext ((indexVal i).trans h)⟩⟩
  have hU := derivedSeed_indexedUltra V H F idx U J.indexSet empty emptyVal idx_eq
    N.rel J.j J.seed J.seedIndex J.elementary power power_spec derived
  have hCC := derivedSeed_countablyComplete V H F hH hnorm groundAction ord groundSep
    sepGeneric U J.indexSet omega power natIdx sourceNat N.rel J.j J.seed J.seedIndex
    targetNat J.elementary power_spec derived J.application seqApp
  have sameU (A : W₀) (ha : A.val ∈ U.val) : U'.Large (fun i => idx i ∈ A.val) :=
    ((internalSeed_sameU J' bounded indexVal U power power_spec derived A).1 ha).1
  have uc : UChoice U' := uChoice_groundData ht htop ord groundAction hH hnorm hidx
    C O U hU hCC U' sameU FF generic tables
  exact actual_mathlib_coded_from_seed hPairs sep hRep hRec products powers U t empty dom h₀ htT hdom
    L U' J' (internalSeed_derived J' bounded) uc
    (internalSeed_sameU J' bounded indexVal U power power_spec derived)
    indexVal indexOrdinal rankSpec identityOK fixLift seedValue

end ActualCoded

end KYGroundModel.Positive

#print axioms KYGroundModel.Positive.chosen_collapse_elementary
#print axioms KYGroundModel.Positive.actual_mathlib_coded_from_seed

#print axioms KYGroundModel.Positive.actual_mathlib_coded_W
