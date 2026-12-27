import ChoicePool

namespace UniformSupportChoice.ActualNameBridge
open KYForcingNames
open KYForcingNames.Atomic
open KaragilaYuan.InternalLos

universe u v w
variable {P I : Type u} [Preorder P] {G : Type v} [Group G] [MulAction G P]
variable {V : Type w} {H : ℕ → Subgroup G} {Γ : Set P}

/-- Interface into the actual evaluated model. A proof of admissibility
comes from a concrete HS name, never from a metatheoretic function. -/
structure AdmitsActualNames (W : InternalData I V) (H : ℕ → Subgroup G) (Γ : Set P)
    (idx : I → ZFSet.{u}) (value : V → ZFSet.{u}) : Prop where
  sets : ∀ t, Name.HS (acceptable H) t →
    W.SetOK (fun i => idx i ∈ Name.val Γ t)
  graphs : ∀ t, Name.HS (acceptable H) t →
    W.GraphOK (fun i v => ZFSet.pair (idx i) (value v) ∈ Name.val Γ t)

/-- The ordinary formation of set-valued fibers from an internal
set-coded relation, without a choice of any element of these fibers. -/
def ActualFamilyFormation (W : InternalData I V) (H : ℕ → Subgroup G) (Γ : Set P)
    (idx : I → ZFSet.{u}) (value : V → ZFSet.{u}) : Prop :=
  ∀ R : I → V → Prop, W.GraphOK R → (∀ i, ∃ v, R i v) →
    ∃ (family : Name P) (D : I → ZFSet.{u}), Name.HS (acceptable H) family ∧
      (∀ i, ZFSet.pair (idx i) (D i) ∈ Name.val Γ family) ∧
      (∀ i s, ZFSet.pair (idx i) s ∈ Name.val Γ family → s = D i) ∧
      (∀ i z, z ∈ D i ↔ ∃ v, R i v ∧ value v = z)

omit [Preorder P] in
/-- Same measure on the actual model and on the supported code layer. -/
theorem actual_internalMeasure {W : InternalData I V}
    (U : KaragilaYuan.InternalLos.InternalU W) {top : P} (ht : top ∈ Γ)
    (htop : ∀ g : G, g • top = top) (idx : I → ZFSet.{u})
    (hidx : Function.Injective idx) {value : V → ZFSet.{u}}
    (WA : AdmitsActualNames W H Γ idx value)
    (hCC : ∀ N : Set (P × (ℕ × I)), (∃ m, GroundFixedAt H m N) →
      (∀ n, U.Large (fun i => i ∈ realize Γ (groundSlice N n))) →
      U.Large (fun i => ∀ n, i ∈ realize Γ (groundSlice N n))) :
    UniformSupportChoice.InternalU H Γ (LosBridge.measureOf U) := by
  classical
  constructor
  · intro h
    change U.Large (fun i => i ∈ (∅ : Set I)) at h
    exact U.proper (by simpa only [Set.mem_empty_iff_false] using h)
  · intro N hN
    have hS := WA.sets _ (actualSetName_hs top htop idx hN)
    have he :
        (fun i => idx i ∈ Name.val Γ (actualSetName top idx N)) =
        (fun i => i ∈ realize Γ N) := by
      funext i
      exact propext (actualSetName_val ht idx hidx N i)
    rw [he] at hS
    by_cases h : U.Large (fun i => i ∈ realize Γ N)
    · exact Or.inl h
    · exact Or.inr ((U.complement hS).mpr h)
  · intro N hN hl
    change U.Large (fun i => i ∈ ⋂ n, realize Γ (groundSlice N n))
    simpa only [Set.mem_iInter] using hCC N hN hl

/-- The actual HS domain and Kuratowski graph now supply the required
internal U-choice for Łoś over the specified evaluated value carrier. -/
theorem actual_uChoice_for_los {W : InternalData I V}
    (U : KaragilaYuan.InternalLos.InternalU W) {top : P} (ht : top ∈ Γ)
    (htop : ∀ g : G, g • top = top)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    (idx : I → ZFSet.{u}) (hidx : Function.Injective idx)
    (value : V → ZFSet.{u}) (hval : Function.Injective value)
    (WA : AdmitsActualNames W H Γ idx value)
    (FF : ActualFamilyFormation W H Γ idx value)
    (hCC : ∀ N : Set (P × (ℕ × I)), (∃ m, GroundFixedAt H m N) →
      (∀ n, U.Large (fun i => i ∈ realize Γ (groundSlice N n))) →
      U.Large (fun i => ∀ n, i ∈ realize Γ (groundSlice N n)))
    (generic : ∀ t : Name P, GenericOver
      (obligations (choicePool top idx t) ∪ codeObligations H I) Γ) :
    UChoice U := by
  intro R hR hNonempty
  obtain ⟨family,D,hfamily,hrows,hfun,hfiber⟩ := FF R hR hNonempty
  have hD i : ∃ z, z ∈ D i := by
    obtain ⟨v,hv⟩ := hNonempty i
    exact ⟨value v,(hfiber i _).mpr ⟨v,hv,rfl⟩⟩
  obtain ⟨S,N,hs,hn,hLarge,hdom,hunique,hmember⟩ :=
    actual_u_choice_selectedGeneric ht htop ord hH hnorm (actual_internalMeasure U ht htop idx hidx WA hCC)
      idx hidx D family hfamily hD hrows hfun (generic family)
  refine ⟨(fun i => idx i ∈ Name.val Γ S),
    (fun i x => ZFSet.pair (idx i) (value x) ∈ Name.val Γ N),
    WA.sets S hs,hLarge,WA.graphs N hn,?_,?_⟩
  · intro i hi
    obtain ⟨z,hz⟩ := (hdom i).mp hi
    obtain ⟨v,_,he⟩ := (hfiber i z).mp (hmember i z hz)
    have hgraph : ZFSet.pair (idx i) (value v) ∈ Name.val Γ N := by rwa [he]
    exact ⟨v,hgraph,fun w hw => hval (hunique i (value w) (value v) hw hgraph)⟩
  · intro i v hv
    obtain ⟨w,hw,he⟩ := (hfiber i (value v)).mp (hmember i (value v) hv)
    exact ⟨(hdom i).mpr ⟨value v,hv⟩,hval he ▸ hw⟩

/-- Direct actual-name-to-Łoś wrapper, with only the ordinary model
admissibility, fiber formation, Separation and Collection premises. -/
theorem los_from_actual_support {W : InternalData I V}
    (U : KaragilaYuan.InternalLos.InternalU W) {top : P} (ht : top ∈ Γ)
    (htop : ∀ g : G, g • top = top)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    (idx : I → ZFSet.{u}) (hidx : Function.Injective idx)
    (value : V → ZFSet.{u}) (hval : Function.Injective value)
    (WA : AdmitsActualNames W H Γ idx value)
    (FF : ActualFamilyFormation W H Γ idx value)
    (hCC : ∀ N : Set (P × (ℕ × I)), (∃ m, GroundFixedAt H m N) →
      (∀ n, U.Large (fun i => i ∈ realize Γ (groundSlice N n))) →
      U.Large (fun i => ∀ n, i ∈ realize Γ (groundSlice N n)))
    (generic : ∀ t : Name P, GenericOver
      (obligations (choicePool top idx t) ∪ codeObligations H I) Γ)
    {base : V → V → Prop} (C : BaseClosure W base) (dummy : V)
    {n : Nat} (φ : Formula n) (env : Fin n → IFun W) :
    KaragilaYuan.InternalLos.realize (ultraMem C U) φ (fun i => classOf C U (env i)) ↔
      U.Large (evSet base φ env) :=
  los C U (actual_uChoice_for_los U ht htop ord hH hnorm idx hidx value hval WA FF hCC generic)
    dummy φ env

#print axioms UniformSupportChoice.ActualNameBridge.actual_uChoice_for_los
#print axioms UniformSupportChoice.ActualNameBridge.los_from_actual_support

end UniformSupportChoice.ActualNameBridge

