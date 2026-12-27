import GroundChoiceAtomic
import ActualLosBridge

namespace UniformSupportChoice.ActualNameBridge
open KYForcingNames
open KYForcingNames.Atomic
open KYGroundModel
open KaragilaYuan.InternalLos

universe u v
variable {P I : Type u} [Preorder P] {G : Type v} [Group G] [MulAction G P]
variable {H : ℕ → Subgroup G} {Γ : Set P}

/-- The internal set predicate is exact W-object representability. -/
def WSetCode (V : GroundArena P) (H : ℕ → Subgroup G) (Γ : Set P)
    (idx : I → ZFSet.{u}) (S : I → Prop) : Prop :=
  ∃ a : WType V (acceptable H) Γ, S = fun i => idx i ∈ a.val

/-- The internal graph predicate is exact W-object representability. -/
def WGraphCode (V : GroundArena P) (H : ℕ → Subgroup G) (Γ : Set P)
    (idx : I → ZFSet.{u}) (R : I → WType V (acceptable H) Γ → Prop) : Prop :=
  ∃ a : WType V (acceptable H) Γ, R = fun i x => ZFSet.pair (idx i) x.val ∈ a.val

/-- The ordinary graph/set operations needed by the internal ultrapower.
No witness choice is a field of this structure. -/
structure WCodeOperations (V : GroundArena P) (H : ℕ → Subgroup G) (Γ : Set P)
    (idx : I → ZFSet.{u}) : Prop where
  whole : WSetCode V H Γ idx (fun _ => True)
  empty : WSetCode V H Γ idx (fun _ => False)
  inter : ∀ {S T}, WSetCode V H Γ idx S → WSetCode V H Γ idx T →
    WSetCode V H Γ idx (fun i => S i ∧ T i)
  compl : ∀ {S}, WSetCode V H Γ idx S → WSetCode V H Γ idx (fun i => ¬S i)
  constant : ∀ {S}, WSetCode V H Γ idx S → ∀ a : WType V (acceptable H) Γ,
    WGraphCode V H Γ idx (fun i x => S i ∧ x = a)
  unionGraph : ∀ {R S}, WGraphCode V H Γ idx R → WGraphCode V H Γ idx S →
    WGraphCode V H Γ idx (fun i x => R i x ∨ S i x)

def groundData {V : GroundArena P} {idx : I → ZFSet.{u}} (C : WCodeOperations V H Γ idx) :
    InternalData I (WType V (acceptable H) Γ) where
  SetOK := WSetCode V H Γ idx
  GraphOK := WGraphCode V H Γ idx
  wholeOK := C.whole
  emptyOK := C.empty
  interOK := C.inter
  complOK := C.compl
  constantOnOK := C.constant
  unionGraphOK := C.unionGraph

/-- Formation of the *family of all permissible values* from a coded
relation. It does not select any one of them. -/
def WFamilyFormation (V : GroundArena P) (H : ℕ → Subgroup G) (Γ : Set P)
    (idx : I → ZFSet.{u}) : Prop :=
  ∀ R : I → WType V (acceptable H) Γ → Prop, WGraphCode V H Γ idx R →
    (∀ i, ∃ x, R i x) →
    ∃ (t : Name P) (D : I → ZFSet.{u}), V.admits t ∧ Name.HS (acceptable H) t ∧
      (∀ i, ZFSet.pair (idx i) (D i) ∈ Name.val Γ t) ∧
      (∀ i z, ZFSet.pair (idx i) z ∈ Name.val Γ t → z = D i) ∧
      (∀ i z, z ∈ D i ↔ ∃ x, R i x ∧ x.val = z)

/-- The U-choice premise of Łoś now comes directly from the same actual
ground-admitted W and the same internal measure object. -/
theorem uChoice_groundData {V : GroundArena P} {top : P} (ht : top ∈ Γ)
    (htop : ∀ g : G, g • top = top)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundAction : ∀ (g : G) a, V.admits a → V.admits (g • a))
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    {idx : I → ZFSet.{u}} (hidx : Function.Injective idx) {natIdx : ℕ → ZFSet.{u}}
    (C : GroundCodeClosure V top idx natIdx) (O : WCodeOperations V H Γ idx)
    (U : WType V (acceptable H) Γ) (hU : WIndexedUltra V H Γ idx U)
    (hCC : WCountablyComplete V H Γ natIdx U)
    (U₁ : KaragilaYuan.InternalLos.InternalU (groundData O))
    (sameU : ∀ S : WType V (acceptable H) Γ, S.val ∈ U.val →
      U₁.Large (fun i => idx i ∈ S.val))
    (FF : WFamilyFormation V H Γ idx)
    (generic : ∀ family, GenericOver
      (obligations (choicePool top idx family) ∪ codeObligations H I) Γ)
    (tables : ∀ (D : I → ZFSet.{u}) (family : Name P),
      V.admits family → Name.HS (acceptable H) family →
      ∀ (hrows : ∀ i, ZFSet.pair (idx i) (D i) ∈ Name.val Γ family)
        (hfun : ∀ i v, ZFSet.pair (idx i) v ∈ Name.val Γ family → v = D i)
        (m : ℕ) (hm : FixedAt H m family),
      GroundChoiceTables C
        (groundFormulasFromSelected V ht htop ord groundAction hH hnorm idx D family
          hrows hfun (generic family) m hm)) :
    UChoice U₁ := by
  intro R hR hNonempty
  obtain ⟨family,D,hFam,hHS,hrows,hfun,hValues⟩ := FF R hR hNonempty
  have hD i : ∃ z, z ∈ D i := by
    obtain ⟨x,hx⟩ := hNonempty i
    exact ⟨x.val,(hValues i _).mpr ⟨x,hx,rfl⟩⟩
  obtain ⟨S,N,hu,hd,hN,hmem⟩ := ground_u_choice_selectedGeneric ht htop ord groundAction
    hH hnorm hidx C U hU hCC D family hFam hHS hD hrows hfun (generic family)
    (tables D family hFam hHS hrows hfun)
  refine ⟨(fun i => idx i ∈ S.val),(fun i v => ZFSet.pair (idx i) v.val ∈ N.val),
    ⟨S,rfl⟩,sameU S hu,⟨N,rfl⟩,?_,?_⟩
  · intro i hi
    obtain ⟨z,hz⟩ := (hd i).mp hi
    obtain ⟨v,_,he⟩ := (hValues i z).mp (hmem i z hz)
    refine ⟨v,(show ZFSet.pair (idx i) v.val ∈ N.val from he.symm ▸ hz),?_⟩
    intro w hw
    exact Subtype.ext (hN i w.val v.val hw (he.symm ▸ hz))
  · intro i v hv
    obtain ⟨w,hw,he⟩ := (hValues i v.val).mp (hmem i v.val hv)
    exact ⟨(hd i).mpr ⟨v.val,hv⟩,(Subtype.ext he : w = v) ▸ hw⟩

/-- Full first-order Łoś on the ground-admitted carrier, with U-choice
obtained from its actual ground measure and common-support sequence. -/
theorem los_groundData {V : GroundArena P} {top : P} (ht : top ∈ Γ)
    (htop : ∀ g : G, g • top = top)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundAction : ∀ (g : G) a, V.admits a → V.admits (g • a))
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    {idx : I → ZFSet.{u}} (hidx : Function.Injective idx) {natIdx : ℕ → ZFSet.{u}}
    (C : GroundCodeClosure V top idx natIdx) (O : WCodeOperations V H Γ idx)
    (U : WType V (acceptable H) Γ) (hU : WIndexedUltra V H Γ idx U)
    (hCC : WCountablyComplete V H Γ natIdx U)
    (U₁ : KaragilaYuan.InternalLos.InternalU (groundData O))
    (sameU : ∀ S : WType V (acceptable H) Γ, S.val ∈ U.val →
      U₁.Large (fun i => idx i ∈ S.val))
    (FF : WFamilyFormation V H Γ idx)
    (generic : ∀ family, GenericOver
      (obligations (choicePool top idx family) ∪ codeObligations H I) Γ)
    (tables : ∀ (D : I → ZFSet.{u}) (family : Name P),
      V.admits family → Name.HS (acceptable H) family →
      ∀ (hrows : ∀ i, ZFSet.pair (idx i) (D i) ∈ Name.val Γ family)
        (hfun : ∀ i v, ZFSet.pair (idx i) v ∈ Name.val Γ family → v = D i)
        (m : ℕ) (hm : FixedAt H m family),
      GroundChoiceTables C
        (groundFormulasFromSelected V ht htop ord groundAction hH hnorm idx D family
          hrows hfun (generic family) m hm))
    (base : WType V (acceptable H) Γ → WType V (acceptable H) Γ → Prop)
    (L : BaseClosure (groundData O) base) (dummy : WType V (acceptable H) Γ)
    {n : Nat} (φ : Formula n) (env : Fin n → IFun (groundData O)) :
    KaragilaYuan.InternalLos.realize (ultraMem L U₁) φ (fun i => classOf L U₁ (env i)) ↔
      U₁.Large (evSet base φ env) :=
  los L U₁ (uChoice_groundData ht htop ord groundAction hH hnorm hidx C O U hU hCC
    U₁ sameU FF generic tables) dummy φ env

#print axioms UniformSupportChoice.ActualNameBridge.los_groundData

#print axioms UniformSupportChoice.ActualNameBridge.uChoice_groundData

end UniformSupportChoice.ActualNameBridge

