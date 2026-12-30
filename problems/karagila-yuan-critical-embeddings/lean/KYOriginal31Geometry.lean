import KYOriginalSupportConjugation
import KYOriginal31NativeSwap

/-! Discharge the literal swap, natural row action, and support obligations
of the §3.1 cofinal-family proof from the actual original condition pool. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableMove
open PortableCohen.Original31
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1350000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M z₀
local notation "z₂" => InternalOmega.succ R M z₁
local notation "Bit" => upair R M z₀ z₁
local notation "Ω" => InternalOmega.omega R M
local notation "cell" => single R M z₀
local notation "entry" => PortableCohen.tuple R M

variable {D Cuts : A} (X : OriginalAction R M D Cuts)

theorem OriginalAction.rowPerm {a g : A} (ha : R a D) (hg : R g X.G) :
    RowPerm R M g z₀ a z₀ a :=
  ((X.groups g).1 hg).2.permutes a ha z₀ ((mem_single R M _ _).2 rfl) a
    ((X.width a a).2 ⟨ha,rfl⟩)

theorem OriginalAction.move_bits {g p q a : A} (hg : R g X.G) (ha : R a D)
    (hAct : CondMove R M X.Act g p q)
    (ξ ζ : {i : A // R i a}) (he : RowValue R M g z₀ a z₀ ξ.val ζ.val)
    (δ b : A) :
    R (entry a z₀ ξ.val δ b) p ↔ R (entry a z₀ ζ.val δ b) q := by
  have hImg := ((X.actions g p q).1 hAct).2.2.2
  have hp := ((X.actions g p q).1 hAct).2.1
  have st := X.rowPerm R M ha hg
  constructor
  · intro h
    exact (hImg _).2 ⟨_,h,(move_entry R M).2 ⟨ζ.val,rfl,he⟩⟩
  · intro h
    obtain ⟨x,hx,hm⟩ := (hImg _).1 h
    obtain ⟨i,e,hR⟩ := (move_to_entry R M).1 hm
    obtain ⟨_,_,_,L',hL',hi,_⟩ := entry_key R M (((X.pool R M) p).1 hp).valid (e ▸ hx)
    have hL := ((X.width a L').1 hL').2
    have eq := st.one ζ.val ζ.property i (hL ▸ hi) ξ.val ξ.property ⟨hR,he⟩
    exact eq ▸ (e ▸ hx)

def OriginalAction.stageActions {B I Inc : A} (keys : RowKeyPool R M D B)
    (hI : ∀ e, R e I ↔ FiniteSupport R M B e)
    (inc : OriginalIncidence R M I X.G Inc)
    (orbit : OrbitAction R M X.Q X.G I Inc X.Act z₀) :
    StageActions R M X.Q D X.G I Inc X.Act z₀ z₀ z₁ where
  topCondition := orbit.topCondition
  topLargest := orbit.topLargest
  topFixed := orbit.topFixed
  seedIn := (hI z₀).2 (finite_zero R M B)
  rows a ha := {
    column := fun g hg => decodeColumn R M (X.rowPerm R M ha hg)
    moves := by
      intro g hg ξ
      let iso := X.iso R M hg
      exact ⟨iso.send,iso.receive,fun p q δ _ _ _ h =>
        X.move_bits R M hg ha h ξ _ ((decodeColumn_spec R M _ _ _).1 rfl) δ z₁⟩
    support := by
      intro ξ
      let i := single R M (pair R M a ξ.val)
      refine ⟨i,original_singleton_support R M keys hI ha ξ.property,fun g hg hInc => ?_⟩
      apply (decodeColumn_spec R M (X.rowPerm R M ha hg) ξ ξ).2
      exact .inr ⟨rfl,fun ⟨j,hj⟩ =>
        ((inc i g).1 hInc).2.2 a ξ.val j ((mem_single R M _ _).2 rfl) hj⟩ }

theorem OriginalAction.canonical_swap_laws {B I Inc K : A}
    (keys : RowKeyPool R M D B) (hI : ∀ e, R e I ↔ FiniteSupport R M B e)
    (inc : OriginalIncidence R M I X.G Inc)
    (orbit : OrbitAction R M X.Q X.G I Inc X.Act z₀)
    (active : ∀ a, R a D → R Ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a)
    (cut : ∀ δ, R δ Cuts → CodedOrdinal R δ) (cutPos : ∀ δ, R δ Cuts → R z₀ δ)
    (hK : CodedOrdinal R K) (hKne : ∃ b, R b K) (subD : sub R D K) :
    SwapLaws R M X.Q D X.G I Inc X.Act z₀ z₀ z₁
      (X.stageActions R M keys hI inc orbit) K := by
  let P := X.pool R M
  let S := X.groups
  let T := X.actions
  let hC := X.widths
  have hn₀ : R z₀ cell := (mem_single R M _ _).2 rfl
  have hzBit : R z₀ Bit := (mem_upair R M _ _ _).2 (.inl rfl)
  have hoBit : R z₁ Bit := (mem_upair R M _ _ _).2 (.inr rfl)
  have nat := InternalOmega.omega_inductive R M
  have hTwo (a : A) (ha : R a D) : ∃ L, Edge R X.L a L ∧ R z₂ L := by
    have h := active a ha
    exact ⟨a,(X.width a a).2 ⟨ha,rfl⟩,h.2.1.1.1 z₂ Ω (nat.2 z₁ (nat.2 z₀ nat.1)) h.1⟩
  have size {a p : A} (ha : R a D) (hp : R p X.Q) : PortableCohen.StageSize R M p a a :=
    Classical.choice (actual_stage_size R M P hC hp ((X.width a a).2 ⟨ha,rfl⟩))
  have swap_mem (a ξ ζ : A) (ha : R a D) (hξ : R ξ a) (hζ : R ζ a) (hne : ξ ≠ ζ) :
      R (PortableCohen.literalSwap R M a z₀ ξ ζ z₀) X.G :=
    literalSwap_in_pool R M P S cutPos hTwo hC ((X.width a a).2 ⟨ha,rfl⟩) hξ hζ hn₀ hzBit hne
  refine ⟨actual_pool_functional R M P,
    original_add_compatible_merge R M X.width X.widths X.conditions active cut,
    (zero_ne_one R M).symm,
    fun a ha x y hx hy => (active a ha).2.1.1.1 y x hy hx,?_,?_,?_,?_,?_⟩
  · intro a ha p hp ξ _
    exact PortableCohen.StageSize.fresh_other_row R M (size ha hp)
      (active a ha).2.1 (active a ha).1 z₀ ξ
  · intro a ha p hp
    exact PortableCohen.StageSize.fresh_column R M (size ha hp) (active a ha).2.1
  · intro a ξ ζ δ ha hξ hζ hδ hne
    have e := (X.width a a).2 ⟨ha,rfl⟩
    have h₁ : Key R D cell X.L Bit a z₀ ξ δ z₁ := ⟨ha,hn₀,hoBit,a,e,hξ,hδ⟩
    have h₂ : Key R D cell X.L Bit a z₀ ζ δ z₀ := ⟨ha,hn₀,hzBit,a,e,hζ,hδ⟩
    exact pool_two_writes R M P cutPos hTwo h₁ h₂ (.inr (.inl hne))
  · intro m hm
    obtain ⟨b,hb,hBound⟩ := above_support_swap_incident R M hK hKne subD keys hI inc hm
    refine ⟨b,hb,fun a ha hba ξ ζ hξ hζ hne => ?_⟩
    let g := PortableCohen.literalSwap R M a z₀ ξ ζ z₀
    have hg : R g X.G := swap_mem a ξ ζ ha hξ hζ hne
    refine ⟨hg,hBound a ha hba ξ ζ hg,?_⟩
    change decodeColumn R M (X.rowPerm R M ha hg) ⟨ξ,hξ⟩ = ⟨ζ,hζ⟩
    exact (decodeColumn_spec R M _ _ _).2
      ((rowValue_literalSwap R M hne a z₀ ξ ζ).2
        (by simp [PortableCohen.swappedRow]))
  · intro a p ξ ζ ha hp hξ hζ hne
    obtain ⟨q,hq,hAct⟩ := literal_action_total R M P S T hC (swap_mem a ξ ζ ha hξ hζ hne) p hp
    exact ⟨q,hq,hAct,literalSwap_cond_bitImage R M T hne hAct⟩

#print axioms OriginalAction.stageActions
#print axioms OriginalAction.canonical_swap_laws
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

