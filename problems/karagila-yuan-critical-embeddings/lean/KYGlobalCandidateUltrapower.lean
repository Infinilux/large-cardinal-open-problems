import KYPositiveGlobal
import KYWBaseClosure

/-! No U-choice assumption is needed to specify a candidate global
W-ultrapower. An arbitrary actual proper W ultrafilter supplies its
exact large-set interpretation on internal trace codes. -/
namespace KYGroundModel.Positive

open KYForcingNames
open KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge
open KYGroundModel.GroundDischarge KYFinalRank
open scoped FirstOrder Classical

universe u v
variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}
local notation "W₀" => WType V (acceptable H) F
local notation "X" => (actualW V H F)
local notation "D₀" => groundData O

/-- Exact full quotient lineage for an arbitrary candidate measure
U∈W. It presupposes the candidate has a genuine full transitive collapse,
not any U-choice, completeness, normality, or connection to a designated
positive measure. -/
def CandidateGlobalUltrapowerLineage (idx : I → ZFSet.{u}) (K U : W₀)
    (T : Set ZFSet.{u}) (e : X ↪ₑ[memLanguage] T) : Prop :=
  ∃ O : WCodeOperations V H F idx,
    ∃ C : BaseClosure (groundData O) WMem, ∃ U' : InternalU (groundData O),
      (∀ a : W₀, WMem a U ↔ U'.Large (fun i => idx i ∈ a.val) ∧ a.val ⊆ K.val) ∧
      ∃ c : InternalUltrapower C U' → ZFSet.{u},
        Function.Injective c ∧
        (∀ x y, c x ∈ c y ↔ ultraMem C U' x y) ∧
        (∀ y z, z ∈ c y → ∃ x, c x = z) ∧
        T = Set.range c ∧
        (∀ a : W₀, (e a).val = c (classOf C U' (IFun.constant (groundData O) a)))

theorem GlobalUltrapowerLineage.toCandidate {K U : W₀} {T : Set ZFSet.{u}}
    {e : X ↪ₑ[memLanguage] T} (h : GlobalUltrapowerLineage idx K U T e) :
    CandidateGlobalUltrapowerLineage idx K U T e := by
  obtain ⟨O,C,U',_,hr⟩ := h
  exact ⟨O,C,U',hr⟩

/-- Normalize an admitted trace by intersecting its admitted code with
the genuine index set. No ambient subset is claimed to be admitted. -/
theorem exact_trace_subset_of_modelOfZF
    (model : ZFSyntax.WModelOfZF (WMem (V := V) (S := acceptable H) (F := F)))
    (K : W₀) (index : ∀ z, z ∈ K.val ↔ ∃ i : I, idx i = z)
    {S : I → Prop} (hS : (groundData O).SetOK S) :
    ∃ a : W₀, a.val ⊆ K.val ∧ ∀ i, idx i ∈ a.val ↔ S i := by
  obtain ⟨A,hA⟩ := hS
  let C := evaluatedSetCarrier V H F
  obtain ⟨B,hB⟩ := WBaseClosure.modelSep C model (KaragilaYuan.InternalLos.Formula.mem 0 1)
    (fun _ : Fin 1 => A) K
  refine ⟨B,?_,?_⟩
  · intro z hz
    exact ((hB ⟨z,transitive B.property hz⟩).1 hz).1
  · intro i
    have hi : idx i ∈ K.val := (index _).2 ⟨i,rfl⟩
    have he := hB ⟨idx i,transitive K.property hi⟩
    change idx i ∈ B.val ↔ idx i ∈ K.val ∧ idx i ∈ A.val at he
    rw [hA]
    exact he.trans (and_iff_right hi)

def candidateTraceLarge (idx : I → ZFSet.{u}) (K U : W₀) (S : I → Prop) : Prop :=
  ∃ a : W₀, WMem a U ∧ a.val ⊆ K.val ∧ ∀ i, idx i ∈ a.val ↔ S i

theorem candidateTraceLarge_iff
    (K U a : W₀) (index : ∀ z, z ∈ K.val ↔ ∃ i : I, idx i = z)
    (S : I → Prop) (ha : a.val ⊆ K.val) (trace : ∀ i, idx i ∈ a.val ↔ S i) :
    candidateTraceLarge idx K U S ↔ WMem a U := by
  constructor
  · rintro ⟨b,hb,hbK,hbS⟩
    have he : b = a := by
      apply Subtype.ext
      ext z
      constructor
      · intro hz
        obtain ⟨i,rfl⟩ := (index z).1 (hbK hz)
        exact (trace i).2 ((hbS i).1 hz)
      · intro hz
        obtain ⟨i,rfl⟩ := (index z).1 (ha hz)
        exact (hbS i).2 ((trace i).1 hz)
    simpa only [he] using hb
  · exact fun h => ⟨a,h,ha,trace⟩

/-- No seed lift and no U-choice is needed to interpret membership in
an arbitrary actual W ultrafilter as the large-set predicate on the
literal internal trace codes. -/
def candidateInternalU
    (model : ZFSyntax.WModelOfZF (WMem (V := V) (S := acceptable H) (F := F)))
    (K U : W₀) (index : ∀ z, z ∈ K.val ↔ ∃ i : I, idx i = z)
    (hU : ActualInternalUltrafilter K U) : InternalU D₀ where
  Large := candidateTraceLarge idx K U
  whole := ⟨K,hU.whole,fun _ h => h,fun i => iff_true_intro ((index _).2 ⟨i,rfl⟩)⟩
  proper := by
    rintro ⟨a,ha,hsub,htrace⟩
    have he : a.val = ∅ := (ZFSet.eq_empty a.val).2 (by
      intro z hz
      obtain ⟨i,rfl⟩ := (index _).1 (hsub hz)
      exact (htrace i).1 hz)
    exact hU.nonempty a he ha
  upwards := by
    intro S T _ hT hInc hLarge
    obtain ⟨a,ha,asub,haS⟩ := hLarge
    obtain ⟨b,bsub,hbT⟩ := exact_trace_subset_of_modelOfZF (O := O) model K index hT
    have hab : a.val ⊆ b.val := by
      intro z hz
      obtain ⟨i,rfl⟩ := (index _).1 (asub hz)
      exact (hbT i).2 (hInc i ((haS i).1 hz))
    exact ⟨b,hU.upwards a b hab bsub ha,bsub,hbT⟩
  intersection := by
    intro S T hS hT hSlarge hTlarge
    obtain ⟨a,ha,asub,haS⟩ := hSlarge
    obtain ⟨b,hb,bsub,hbT⟩ := hTlarge
    obtain ⟨d,dsub,hd⟩ := exact_trace_subset_of_modelOfZF (O := O) model K index (O.inter hS hT)
    have he : d.val = a.val ∩ b.val := by
      ext z
      rw [ZFSet.mem_inter]
      constructor
      · intro hz
        obtain ⟨i,rfl⟩ := (index _).1 (dsub hz)
        obtain ⟨hi,hj⟩ := (hd i).1 hz
        exact ⟨(haS i).2 hi,(hbT i).2 hj⟩
      · rintro ⟨hz,hw⟩
        obtain ⟨i,rfl⟩ := (index _).1 (asub hz)
        exact (hd i).2 ⟨(haS i).1 hz,(hbT i).1 hw⟩
    exact ⟨d,hU.intersection a b d he ha hb,dsub,hd⟩
  complement := by
    intro S hS
    obtain ⟨a,asub,ha⟩ := exact_trace_subset_of_modelOfZF (O := O) model K index hS
    obtain ⟨b,bsub,hb⟩ := exact_trace_subset_of_modelOfZF (O := O) model K index (O.compl hS)
    have hc (z : ZFSet.{u}) : z ∈ b.val ↔ z ∈ K.val ∧ z ∉ a.val := by
      constructor
      · intro hz
        have hk := bsub hz
        refine ⟨hk,?_⟩
        obtain ⟨i,rfl⟩ := (index _).1 hk
        exact fun hn => (hb i).1 hz ((ha i).1 hn)
      · rintro ⟨hk,hn⟩
        obtain ⟨i,rfl⟩ := (index _).1 hk
        exact (hb i).2 (fun ht => hn ((ha i).2 ht))
    exact (candidateTraceLarge_iff K U b index _ bsub hb).trans
      ((hU.complement a b asub hc).trans (not_congr (candidateTraceLarge_iff K U a index S asub ha).symm))

theorem candidateInternalU_same
    (model : ZFSyntax.WModelOfZF (WMem (V := V) (S := acceptable H) (F := F)))
    (K U : W₀) (index : ∀ z, z ∈ K.val ↔ ∃ i : I, idx i = z)
    (hU : ActualInternalUltrafilter K U) (a : W₀) :
    WMem a U ↔ (candidateInternalU (O := O) model K U index hU).Large (fun i => idx i ∈ a.val) ∧
      a.val ⊆ K.val := by
  constructor
  · intro h
    have hk := hU.onIndex a h
    exact ⟨⟨a,h,hk,fun _ => Iff.rfl⟩,hk⟩
  · rintro ⟨h,ha⟩
    exact (candidateTraceLarge_iff K U a index _ ha (fun _ => Iff.rfl)).1 h

#print axioms GlobalUltrapowerLineage.toCandidate
#print axioms candidateInternalU
#print axioms candidateInternalU_same

/-- Any laws/representation witnessing the same actual candidate measure
induce this very large-set interpretation on admissible sets. -/
theorem candidateInternalU_large_unique
    (model : ZFSyntax.WModelOfZF (WMem (V := V) (S := acceptable H) (F := F)))
    (K U : W₀) (index : ∀ z, z ∈ K.val ↔ ∃ i : I, idx i = z)
    (hU : ActualInternalUltrafilter K U) (U' : InternalU D₀)
    (same : ∀ a : W₀, WMem a U ↔ U'.Large (fun i => idx i ∈ a.val) ∧ a.val ⊆ K.val)
    (S : I → Prop) (hS : (groundData O).SetOK S) :
    (candidateInternalU (O := O) model K U index hU).Large S ↔ U'.Large S := by
  obtain ⟨a,ha,htrace⟩ := exact_trace_subset_of_modelOfZF (O := O) model K index hS
  have he : (fun i => idx i ∈ a.val) = S := funext fun i => propext (htrace i)
  exact (candidateTraceLarge_iff K U a index S ha htrace).trans
    ((same a).trans ((and_iff_left ha).trans (he ▸ Iff.rfl)))

#print axioms candidateInternalU_large_unique

end KYGroundModel.Positive
