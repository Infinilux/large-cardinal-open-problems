import GroundLosChoice
import KYSeedCountable
import KYInternalCriticalPoint
import KYSetRestriction

/-! Positive Q4.1 endpoint on one actual ground-admitted W. The same seed
defines the InternalLos large-set predicate and interprets membership
in the actual W measure object. -/
namespace KYGroundModel.Positive

open KYForcingNames
open KYForcingNames.Atomic (GenericOver obligations)
open KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge

open scoped Classical
universe u v

section SeedTransfer

variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}
variable {N : Ambient.Target.{u}}

local notation "W₀" => WType V (acceptable H) F

abbrev WSeparation (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P) :=
  ∀ {n} (φ : Formula (n+1)) (env : Fin n → WType V (acceptable H) F)
    (b : WType V (acceptable H) F),
    ∃ z : WType V (acceptable H) F, ∀ a : WType V (acceptable H) F,
      WMem a z ↔ WMem a b ∧ realize WMem φ (extend a env)

/-- Trim a trace representative to the actual index set. This does not
alter any graph code, embedding, or seed. -/
noncomputable def normalizedLift (J : LiftCoding (groundData O) WMem N)
    (sep : WSeparation V H F) : LiftCoding (groundData O) WMem N where
  j := J.j
  elementary := J.elementary
  indexSet := J.indexSet
  indexCode := J.indexCode
  indexes := J.indexes
  seed := J.seed
  seedIndex := J.seedIndex
  graphCode := J.graphCode
  application := J.application
  application_correct := J.application_correct
  setCode A h := Classical.choose (sep (n := 1) (.mem 0 1)
    (fun _ => J.setCode A h) J.indexSet)
  setCode_mem A h i := by
    have hsep := Classical.choose_spec (sep (n := 1) (.mem 0 1)
      (fun _ => J.setCode A h) J.indexSet) (J.indexCode i)
    exact hsep.trans (and_iff_right ((J.indexes _).mpr ⟨i,rfl⟩)) |>.trans
      (J.setCode_mem _ _ _)

theorem normalizedLift_setCode_subset (J : LiftCoding (groundData O) WMem N)
    (sep : WSeparation V H F) (A : I → Prop) (hA : (groundData O).SetOK A) :
    ((normalizedLift J sep).setCode A hA).val ⊆ J.indexSet.val := by
  intro z hz
  let B := (normalizedLift J sep).setCode A hA
  let a : W₀ := ⟨z,transitive B.property hz⟩
  have hza : WMem a (Classical.choose (sep (n := 1) (.mem 0 1)
    (fun _ => J.setCode A hA) J.indexSet)) := hz
  exact ((Classical.choose_spec (sep (n := 1) (.mem 0 1)
    (fun _ => J.setCode A hA) J.indexSet) a).mp hza).1

/-- Explicit seed filter on trace codes. The existential is over proofs
of representability, not over a freely chosen external subset. -/
def seedLarge (J : LiftCoding (groundData O) WMem N) (S : I → Prop) : Prop :=
  ∃ hS : (groundData O).SetOK S, N.rel J.seed (J.j (J.setCode S hS))

theorem seedLarge_iff (J : LiftCoding (groundData O) WMem N)
    (S : I → Prop) (hS : (groundData O).SetOK S) :
    seedLarge J S ↔ N.rel J.seed (J.j (J.setCode S hS)) :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨hS,h⟩⟩

def seedInclusion : Formula 3 :=
  Formula.all (((Formula.mem 0 3).and (Formula.mem 0 1)).imp (.mem 0 2))

theorem realize_seedInclusion {A : Type*} (R : A → A → Prop) (S T K : A) :
    realize R seedInclusion (vec3 S T K) ↔
      ∀ z, R z K → R z S → R z T := by
  simp only [seedInclusion,realize_all,realize_imp,realize]
  change (∀ z, R z K ∧ R z S → R z T) ↔ _
  exact ⟨fun h z hK hS => h z ⟨hK,hS⟩,fun h z hz => h z hz.1 hz.2⟩

def seedIntersection : Formula 4 :=
  Formula.all ((Formula.mem 0 1).iff
    ((Formula.mem 0 4).and ((Formula.mem 0 2).and (Formula.mem 0 3))))

theorem realize_seedIntersection {A : Type*} (R : A → A → Prop) (B S T K : A) :
    realize R seedIntersection (vec4 B S T K) ↔
      ∀ z, R z B ↔ R z K ∧ R z S ∧ R z T := by
  simp only [seedIntersection,realize_all,realize_iff,realize]
  rfl

theorem seedLarge_of_criterion (J : LiftCoding (groundData O) WMem N)
    (S : I → Prop) (hS : (groundData O).SetOK S) (z : W₀)
    (zIndex : z.val ⊆ J.indexSet.val)
    (bounded : (J.setCode S hS).val ⊆ J.indexSet.val)
    (trace : ∀ i, WMem (J.indexCode i) z ↔ S i) :
    seedLarge J S ↔ N.rel J.seed (J.j z) := by
  have he : J.setCode S hS = z := by
    apply extensionality
    intro a
    by_cases hk : WMem a J.indexSet
    · obtain ⟨i,rfl⟩ := (J.indexes a).1 hk
      exact (J.setCode_mem S hS i).trans (trace i).symm
    · exact iff_of_false (fun h => hk (bounded h)) (fun h => hk (zIndex h))
  rw [seedLarge_iff J S hS,he]

/-- The seed gives the actual internal ultrafilter laws by elementarity
of bounded inclusion, intersection, and complement. -/
def internalSeed (J : LiftCoding (groundData O) WMem N)
    (bounded : ∀ S hS, (J.setCode S hS).val ⊆ J.indexSet.val) :
    InternalU (groundData O) where
  Large := seedLarge J
  whole := by
    apply (seedLarge_of_criterion J _ O.whole _ (fun _ h => h) (bounded _ _)
      (fun i => iff_true_intro ((J.indexes _).mpr ⟨i,rfl⟩))).2
    exact J.seedIndex
  proper := by
    intro hs
    have hf := (seedLarge_iff J _ O.empty).1 hs
    let B := J.setCode (fun _ => False) O.empty
    have hsource : realize WMem emptyFormula (extend B emptyEnv) := by
      apply (realize_emptyFormula WMem B).2
      intro a ha
      obtain ⟨i,rfl⟩ := (J.indexes a).1 (bounded _ _ ha)
      exact (J.setCode_mem _ O.empty i).1 ha
    have htarget := (J.elementary emptyFormula _).2 hsource
    rw [map_extend,map_empty] at htarget
    exact (realize_emptyFormula N.rel (J.j B)).1 htarget J.seed hf
  upwards := by
    intro S T hS hT hIncl hLarge
    let A := J.setCode S hS
    let B := J.setCode T hT
    have hsource : realize WMem seedInclusion (vec3 A B J.indexSet) := by
      apply (realize_seedInclusion WMem A B J.indexSet).2
      intro a ha hAs
      obtain ⟨i,rfl⟩ := (J.indexes a).1 ha
      exact (J.setCode_mem T hT i).2 (hIncl i ((J.setCode_mem S hS i).1 hAs))
    have htarget : realize N.rel seedInclusion (vec3 (J.j A) (J.j B) (J.j J.indexSet)) := by
      rw [← map_vec3]
      exact (J.elementary _ _).2 hsource
    exact (seedLarge_iff J T hT).2 ((realize_seedInclusion N.rel _ _ _).1 htarget
      J.seed J.seedIndex ((seedLarge_iff J S hS).1 hLarge))
  intersection := by
    intro S T hS hT hSlarge hTlarge
    let A := J.setCode S hS
    let B := J.setCode T hT
    let D := J.setCode (fun i => S i ∧ T i) (O.inter hS hT)
    have hsource : realize WMem seedIntersection (vec4 D A B J.indexSet) := by
      apply (realize_seedIntersection WMem D A B J.indexSet).2
      intro a
      by_cases ha : WMem a J.indexSet
      · obtain ⟨i,rfl⟩ := (J.indexes a).1 ha
        exact (J.setCode_mem _ (O.inter hS hT) i).trans
          (((J.setCode_mem S hS i).symm.and (J.setCode_mem T hT i).symm).trans
            (and_iff_right ha).symm)
      · exact iff_of_false (fun h => ha (bounded _ _ h)) (fun h => ha h.1)
    have htarget : realize N.rel seedIntersection
        (vec4 (J.j D) (J.j A) (J.j B) (J.j J.indexSet)) := by
      rw [← map_vec4]
      exact (J.elementary _ _).2 hsource
    exact (seedLarge_iff J _ (O.inter hS hT)).2
      (((realize_seedIntersection N.rel _ _ _ _).1 htarget J.seed).2
        ⟨J.seedIndex,(seedLarge_iff J S hS).1 hSlarge,(seedLarge_iff J T hT).1 hTlarge⟩)
  complement := by
    intro S hS
    let A := J.setCode S hS
    let B := J.setCode (fun i => ¬ S i) (O.compl hS)
    have hsource : realize WMem relativeComplementFormula (vec3 B J.indexSet A) := by
      apply (realize_relativeComplement WMem B J.indexSet A).2
      intro a
      by_cases ha : WMem a J.indexSet
      · obtain ⟨i,rfl⟩ := (J.indexes a).1 ha
        exact (J.setCode_mem _ (O.compl hS) i).trans
          ((not_congr (J.setCode_mem S hS i).symm).trans (and_iff_right ha).symm)
      · exact iff_of_false (fun h => ha (bounded _ _ h)) (fun h => ha h.1)
    have htarget : realize N.rel relativeComplementFormula
        (vec3 (J.j B) (J.j J.indexSet) (J.j A)) := by
      rw [← map_vec3]
      exact (J.elementary _ _).2 hsource
    exact (seedLarge_iff J _ (O.compl hS)).trans
      (((realize_relativeComplement N.rel _ _ _).1 htarget J.seed).trans
        ((and_iff_right J.seedIndex).trans (not_congr (seedLarge_iff J S hS).symm)))

theorem internalSeed_derived (J : LiftCoding (groundData O) WMem N)
    (bounded : ∀ S hS, (J.setCode S hS).val ⊆ J.indexSet.val) :
    J.Derived (internalSeed J bounded) := by
  intro S hS
  exact seedLarge_iff J S hS

theorem internalSeed_sameU (J : LiftCoding (groundData O) WMem N)
    (bounded : ∀ S hS, (J.setCode S hS).val ⊆ J.indexSet.val)
    (indexVal : ∀ i, (J.indexCode i).val = idx i)
    (U power : W₀) (power_spec : ∀ A : W₀, WMem A power ↔ A.val ⊆ J.indexSet.val)
    (derived : ∀ A : W₀, WMem A U ↔ WMem A power ∧ N.rel J.seed (J.j A))
    (A : W₀) :
    WMem A U ↔ (internalSeed J bounded).Large (fun i => idx i ∈ A.val) ∧ A.val ⊆ J.indexSet.val := by
  let S (i : I) := idx i ∈ A.val
  let hS : (groundData O).SetOK S := ⟨A,rfl⟩
  have hTrace (i : I) : WMem (J.indexCode i) A ↔ S i := by
    change (J.indexCode i).val ∈ A.val ↔ idx i ∈ A.val
    rw [indexVal]
  rw [derived,power_spec]
  constructor
  · rintro ⟨ha,hs⟩
    exact ⟨(seedLarge_of_criterion J S hS A ha (bounded S hS) hTrace).2 hs,ha⟩
  · rintro ⟨hs,ha⟩
    exact ⟨ha,(seedLarge_of_criterion J S hS A ha (bounded S hS) hTrace).1 hs⟩

end SeedTransfer

section SeedCritical

variable {I M : Type*} {W : InternalData I M} {base : M → M → Prop}
variable {N : Ambient.Target.{u}}

def graphUniform (app : Formula 3) (identity : Bool) : Formula 3 :=
  Formula.all ((Formula.mem 0 3).imp (Formula.all ((app.rename (vec3 0 1 2)).imp
    (.eq 0 (if identity then 1 else 3)))))

theorem realize_graphUniform {A : Type*} (R : A → A → Prop) (app : Formula 3)
    (identity : Bool) (g a K : A) :
    realize R (graphUniform app identity) (vec3 g a K) ↔
      ∀ i, R i K → ∀ y, applicationAt R app g i y → y = (if identity then i else a) := by
  cases identity <;> simp only [graphUniform,realize_all,realize_imp,realize,realize_rename,
    map_vec3,applicationAt] <;> rfl

theorem seedValue_of_uniform (J : LiftCoding W base N) (f : IFun W) (b : Bool) (a : M)
    (h : ∀ i, f.val i = if b then J.indexCode i else a) :
    J.seedValue f = if b then J.seed else J.j a := by
  have hsource : realize base (graphUniform J.application b)
      (vec3 (J.graphCode f) a J.indexSet) := (realize_graphUniform base _ _ _ _ _).2 (by
    intro i hi y hy
    obtain ⟨i,rfl⟩ := (J.indexes i).1 hi
    exact ((J.application_correct f i y).1 hy).trans (h i))
  have htarget : realize N.rel (graphUniform J.application b)
      (vec3 (J.j (J.graphCode f)) (J.j a) (J.j J.indexSet)) := by
    rw [← map_vec3]
    exact (J.elementary _ _).2 hsource
  exact (realize_graphUniform N.rel _ _ _ _ _).1 htarget J.seed J.seedIndex _
    (J.seedValue_spec f)

noncomputable def zfFactor (C : BaseClosure W base) (U : InternalU W) (J : LiftCoding W base N)
    (derived : J.Derived U) (x : InternalUltrapower C U) : ZFSet.{u} :=
  Ambient.toZFSet (derivedFactor C U J derived x).val

theorem zfFactor_mem (C : BaseClosure W base) (U : InternalU W) (J : LiftCoding W base N)
    (derived : J.Derived U) (x y : InternalUltrapower C U) :
    zfFactor C U J derived x ∈ zfFactor C U J derived y ↔ ultraMem C U x y :=
  (Ambient.mem_toZFSet_iff _ _).trans (derivedFactor_mem C U J derived x y).symm

theorem zfFactor_injective (C : BaseClosure W base) (U : InternalU W) (J : LiftCoding W base N)
    (derived : J.Derived U) :
    Function.Injective (zfFactor C U J derived) := fun _ _ h =>
  derivedFactor_injective C U J derived (Subtype.ext (Ambient.toZFSet_injective h))

theorem zfFactor_const (C : BaseClosure W base) (U : InternalU W) (J : LiftCoding W base N)
    (derived : J.Derived U) (a : M) :
    zfFactor C U J derived (classOf C U (IFun.constant W a)) = Ambient.toZFSet (J.j a).val := by
  change Ambient.toZFSet (J.seedValue (IFun.constant W a)).val = _
  rw [seedValue_of_uniform J _ false a (fun _ => rfl)]
  rfl

/-- The collapse agrees with its injective membership factor at an
ordinal if it already agrees at representatives of all smaller ordinals. -/
theorem collapse_compare_ordinal {X : Type*} {R : X → X → Prop} (c f : X → ZFSet.{u})
    (cMem : ∀ x y, c x ∈ c y ↔ R x y) (fMem : ∀ x y, f x ∈ f y ↔ R x y)
    (cTrans : ∀ y z, z ∈ c y → ∃ x, c x = z) (fInj : Function.Injective f)
    (y : X) (α : Ordinal.{u}) (hy : f y = α.toZFSet)
    (prev : ∀ β < α, ∃ x, f x = β.toZFSet ∧ c x = β.toZFSet) :
    c y = α.toZFSet := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx⟩ := cTrans y z hz
    have hRel := (cMem x y).1 (hx.symm ▸ hz)
    have hm : f x ∈ α.toZFSet := hy ▸ (fMem x y).2 hRel
    obtain ⟨β,hβ,he⟩ := Ordinal.mem_toZFSet_iff.mp hm
    obtain ⟨x',hf',hc'⟩ := prev β hβ
    have eq : x = x' := fInj (he.symm.trans hf'.symm)
    exact Ordinal.mem_toZFSet_iff.mpr ⟨β,hβ,hc'.symm.trans (eq ▸ hx)⟩
  · intro hz
    obtain ⟨β,hβ,he⟩ := Ordinal.mem_toZFSet_iff.mp hz
    obtain ⟨x,hf',hc'⟩ := prev β hβ
    have hm : f x ∈ f y := by
      rw [hf',hy]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ
    have hc := (cMem x y).2 ((fMem x y).1 hm)
    rwa [hc',he] at hc

/-- Universe-safe alternative to the named-fiber critical-point proof.
The index I is small enough to index actual ground names; ordinal codes
belong to the larger type Set.Iio κ.ord. The original lifted embedding,
not the ultrapower to be constructed, is known to fix the lower ordinals
and take the original κ as its seed. -/
theorem elementary_ultrapower_from_actual_seed (C : BaseClosure W base) (U : InternalU W)
    (J : LiftCoding W base N) (derived : J.Derived U)
    (uc : UChoice U) (a₀ : M) (hExt : Ambient.Extensional base)
    {κ : Cardinal.{u}} (D : OrdinalCodes κ M base)
    (identityOK : W.GraphOK (fun i x => x = J.indexCode i))
    (fixLift : ∀ i : OrdIndex κ, Ambient.toZFSet (J.j (D.code i)).val = i.val.toZFSet)
    (seedValue : Ambient.toZFSet J.seed.val = κ.ord.toZFSet)
    (idxEnd : J.indexSet = D.endpoint) :
    ∃ T : Set ZFSet.{u}, (∀ {x y}, y ∈ T → x ∈ y → x ∈ T) ∧
      ∃ e : M → T,
        (∀ {n} (φ : Formula n) (env : Fin n → M),
          realize (fun a b : T => a.val ∈ b.val) φ (fun i => e (env i)) ↔ realize base φ env) ∧
        (∀ i : OrdIndex κ, (e (D.code i)).val = i.val.toZFSet) ∧
        (e D.endpoint).val.IsOrdinal ∧ κ.ord.toZFSet ∈ (e D.endpoint).val := by
  obtain ⟨collapse,hc,hm,ht⟩ := ultrapower_transitive_collapse C U J derived uc a₀ hExt
  let c := Ambient.toZFSet ∘ collapse
  let f := zfFactor C U J derived
  have cMem (x y : InternalUltrapower C U) : c x ∈ c y ↔ ultraMem C U x y :=
    (Ambient.mem_toZFSet_iff _ _).trans (hm x y).symm
  have cTrans (y : InternalUltrapower C U) (z : ZFSet.{u}) : z ∈ c y → ∃ x, c x = z := by
    obtain ⟨a,rfl⟩ := Ambient.toZFSet_surjective z
    intro hz
    obtain ⟨x,hx⟩ := ht y a ((Ambient.mem_toZFSet_iff _ _).1 hz)
    exact ⟨x,congrArg Ambient.toZFSet hx⟩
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
      exact hc (Ambient.toZFSet_injective (congrArg Subtype.val h))
    · rintro ⟨x,y,rfl⟩
      exact ⟨y,rfl⟩
  have hT : ∀ {x y}, y ∈ T → x ∈ y → x ∈ T := by
    rintro x _ ⟨y,rfl⟩ hx
    exact cTrans y x hx
  have elem {n} (φ : Formula n) (env : Fin n → M) :
      realize (fun a b : T => a.val ∈ b.val) φ (fun i => e (env i)) ↔ realize base φ env :=
    (realize_of_bijective_mem_map emb bij cMem φ _).trans
      (diagonal_elementary C U uc a₀ φ env)
  refine ⟨T,hT,e,elem,cFix,?_,?_⟩
  · exact isOrdinal_in_transitive_target hT (e D.endpoint)
      ((elem vonNeumannOneFormula (fun _ => D.endpoint)).2 D.endpoint_satisfies)
  · have hseed := (cMem (classOf C U s) (diag D.endpoint)).2 seedUnder
    rwa [cSeed] at hseed

end SeedCritical

section ActualW

variable {P I : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}
variable {N : Ambient.Target.{u}}

local notation "W₀" => WType V (acceptable H) F

/-- Actual W's ordinal codes for a single admitted von Neumann cardinal. -/
noncomputable def actualOrdinalCodes (κ : Cardinal.{u}) (K : W₀)
    (hK : K.val = κ.ord.toZFSet) : OrdinalCodes κ W₀ WMem :=
  OrdinalCodes.ofTransitive κ {x | InW V (acceptable H) F x}
    (fun h₁ h₂ => transitive h₁ h₂) (hK ▸ K.property)

/-- The positive endpoint in W. No abstract InternalU, UChoice, indexed
ultrafilter law, or countable completeness is supplied separately.
These are derived for the actual ground-admitted measure and named
sequence graphs. The original lift, name/table admissions, and model
closure interfaces remain explicit mathematical inputs. -/
theorem positive_actualW {top : P} (ht : top ∈ F)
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
    (seedValue : Ambient.toZFSet J.seed.val = κ.ord.toZFSet) :
    ∃ T : Set ZFSet.{u}, (∀ {x y}, y ∈ T → x ∈ y → x ∈ T) ∧
      ∃ e : W₀ → T,
        (∀ {n} (φ : Formula n) (env : Fin n → W₀),
          realize (fun a b : T => a.val ∈ b.val) φ (fun i => e (env i)) ↔ realize WMem φ env) ∧
        (∀ x : W₀, WMem x J.indexSet → (e x).val = x.val) ∧
        (e J.indexSet).val.IsOrdinal ∧ κ.ord.toZFSet ∈ (e J.indexSet).val := by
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
  let D := actualOrdinalCodes κ J.indexSet indexOrdinal
  have idxEnd : J'.indexSet = D.endpoint := Subtype.ext indexOrdinal
  have hFix (i : OrdIndex κ) : Ambient.toZFSet (J'.j (D.code i)).val = i.val.toZFSet := by
    have hm : WMem (D.code i) J.indexSet := idxEnd.symm ▸ D.mem_endpoint i
    exact (fixLift _ hm).trans (D.code_value i)
  obtain ⟨T,hT,e,elem,hF,hO,hMove⟩ := elementary_ultrapower_from_actual_seed
    L U' J' (internalSeed_derived J' bounded) uc empty extensionality D identityOK hFix seedValue idxEnd
  have hex : ∀ x : W₀, WMem x J.indexSet → (e x).val = x.val := by
    intro x hx
    have hm : x.val ∈ κ.ord.toZFSet := indexOrdinal ▸ hx
    obtain ⟨i,hi,he⟩ := Ordinal.mem_toZFSet_iff.mp hm
    let i' : OrdIndex κ := ⟨i,hi⟩
    have hx' : D.code i' = x := Subtype.ext ((D.code_value i').trans he)
    rw [← hx']
    exact (hF i').trans (D.code_value i').symm
  exact ⟨T,hT,e,elem,hex,idxEnd.symm ▸ hO,idxEnd.symm ▸ hMove⟩

end ActualW

section RankRestriction

variable {P : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}

local notation "W₀" => WType V (acceptable H) F

abbrev ActualWRank (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (κ : Cardinal.{u}) := {x : WType V (acceptable H) F // ZFSet.rank x.val < Order.succ κ.ord}

theorem endpoint_rank_lt_succ {κ : Cardinal.{u}} {K : ZFSet.{u}}
    (hK : K = κ.ord.toZFSet) : ZFSet.rank K < Order.succ κ.ord := by
  rw [hK,Ordinal.rank_toZFSet]
  exact Order.lt_succ κ.ord

/-- Restrict to the actual rank segment of W, not its intersection with
an arbitrary external surrogate. The rank set must be an admitted W
object; the bounded rank specification is stated exactly. The image
rank object is transitive and the embedding moves κ within its target. -/
theorem positive_restrict_to_rank {T : Set ZFSet.{u}}
    (hT : ∀ {x y}, y ∈ T → x ∈ y → x ∈ T)
    (e : W₀ → T)
    (elem : ∀ {n} (φ : Formula n) (env : Fin n → W₀),
      realize (fun a b : T => a.val ∈ b.val) φ (fun i => e (env i)) ↔ realize WMem φ env)
    {κ : Cardinal.{u}} (K dom : W₀) (hK : K.val = κ.ord.toZFSet)
    (rankSpec : ∀ x : W₀, WMem x dom ↔ ZFSet.rank x.val < Order.succ κ.ord)
    (fix : ∀ x : W₀, WMem x K → (e x).val = x.val)
    (hOrd : (e K).val.IsOrdinal) (hMove : κ.ord.toZFSet ∈ (e K).val) :
    ∃ target : ZFSet.{u}, target.IsTransitive ∧
      ∃ r : ActualWRank V H F κ → {a : ZFSet.{u} // a ∈ target},
        (∀ {n} (φ : Formula n) (env : Fin n → ActualWRank V H F κ),
          realize (fun a b => a.val ∈ b.val) φ (fun i => r (env i)) ↔
            realize (fun a b => a.val.val ∈ b.val.val) φ env) ∧
        (∀ x, WMem x.val K → (r x).val = x.val.val) ∧
        (r ⟨K,endpoint_rank_lt_succ hK⟩).val.IsOrdinal ∧
        κ.ord.toZFSet ∈ (r ⟨K,endpoint_rank_lt_succ hK⟩).val := by
  have sourceDomTrans : realize WMem transitiveOneFormula (fun _ => dom) := by
    apply (realize_transitiveOne WMem dom).2
    intro y z hy hz
    exact (rankSpec z).2 ((ZFSet.rank_lt_of_mem hz).trans ((rankSpec y).1 hy))
  have targetDomTrans : (e dom).val.IsTransitive := by
    have h := (realize_transitiveOne _ (e dom)).1
      ((elem transitiveOneFormula (fun _ => dom)).2 sourceDomTrans)
    intro y hy z hz
    exact h ⟨y,hT (e dom).property hy⟩ ⟨z,hT (hT (e dom).property hy) hz⟩ hy hz
  obtain ⟨er,eval,elemR⟩ := restrictedEmbedding_actualSet hT e elem dom
  let castDom (x : ActualWRank V H F κ) : {a // WMem a dom} :=
    ⟨x.val,(rankSpec x.val).2 x.property⟩
  have bij : Function.Bijective castDom := by
    constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun z : {a // WMem a dom} => z.val) h)
    · intro a
      exact ⟨⟨a.val,(rankSpec a.val).1 a.property⟩,rfl⟩
  let r := er ∘ castDom
  refine ⟨(e dom).val,targetDomTrans,r,?_,?_,?_,?_⟩
  · intro n φ env
    exact (elemR φ (fun i => castDom (env i))).trans
      (realize_of_bijective_mem_map castDom bij (fun _ _ => Iff.rfl) φ env)
  · intro x hx
    exact (eval (castDom x)).trans (fix x.val hx)
  · exact (eval (castDom ⟨K,endpoint_rank_lt_succ hK⟩)).symm ▸ hOrd
  · exact (eval (castDom ⟨K,endpoint_rank_lt_succ hK⟩)).symm ▸ hMove

end RankRestriction

#print axioms normalizedLift_setCode_subset
#print axioms internalSeed
#print axioms internalSeed_sameU
#print axioms elementary_ultrapower_from_actual_seed
#print axioms positive_actualW
#print axioms positive_restrict_to_rank

end KYGroundModel.Positive
