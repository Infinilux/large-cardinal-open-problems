
import KYCanonicalRankInputs

/-! §5 wrapper at the concrete Easton/Cohen system. The only remaining
forcing read of a candidate value is actual membership in the translated
image graph on branches whose translated guard is active. -/
namespace KYFinalRank

open FirstOrder KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel Cardinal KYEastonCohen KYCohenNames
open scoped FirstOrder Classical

universe u
variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs
local notation "RowsAt" => KYCohenNames.Rows I

abbrev ConcreteW (V : GroundArena ℙ) (L : Subgroup RowsAt) (Γ : Set ℙ) :=
  EvalW V (blockFix I L) Γ

structure CanonicalReady (V : GroundArena ℙ) (L : Subgroup RowsAt)
    (Γ : Set ℙ) (κ : Ordinal.{u}) (p₀ : ℙ) (code : ∀ a, D a → ZFSet.{u})
    (sel : ∀ a, I a) : Prop where
  coord_mem : coordinateSet stage ∈ rankPart (ConcreteW V L Γ) κ
  family_mem : Name.val Γ (globalFamily p₀ code) ∈ rankPart (ConcreteW V L Γ) κ
  pick_mem : ∀ n, Name.val Γ (canonicalPick p₀ code sel n) ∈ rankPart (ConcreteW V L Γ) κ
  translated_mem :
    ∀ n (g : L), Name.val Γ (g.val • canonicalPick p₀ code sel n) ∈ rankPart (ConcreteW V L Γ) κ



theorem concreteCanonicalReady (V : GroundArena ℙ) (L : Subgroup RowsAt)
    {p₀ : ℙ} {Γ : Set ℙ} (ht : p₀∈Γ) (hTop : ∀ g : RowsAt, g • p₀=p₀)
    {κ : Ordinal.{u}} (hκ : KYRankGraph.SuccClosed κ) (hs : ∀ a, stage a<κ)
    (code : ∀ a, D a → ZFSet.{u}) (γ : A → Ordinal.{u})
    (hγ : ∀ a, γ a<κ) (hω : ∀ a, Ordinal.omega0≤γ a)
    (hc : ∀ a d, (code a d).rank<γ a) (sel : ∀ a, I a)
    (admA : V.admits (Name.check p₀ (coordinateSet stage)))
    (admC : V.admits (globalFamily p₀ code))
    (admF : ∀ n, V.admits (canonicalPick p₀ code sel n))
    (admMoved : ∀ n (g : L), V.admits (g.val • canonicalPick p₀ code sel n)) :
    CanonicalReady V L Γ κ p₀ code sel := by
  obtain ⟨ha,hc',hf,hm⟩ :=
    canonical_graphs_rankPart V L ht hTop hκ hs code γ hγ hω hc sel admA admC admF admMoved
  exact ⟨ha,hc',hf,hm⟩

theorem ordinal_rankPart (V : GroundArena ℙ) (L : Subgroup RowsAt)
    {Γ : Set ℙ} {p₀ : ℙ} (ht : p₀∈Γ) (hTop : ∀ g : RowsAt, g • p₀=p₀)
    {κ β : Ordinal.{u}} (hb : β≤κ) (hAdm : V.admits (Name.check p₀ β.toZFSet)) :
    β.toZFSet ∈ rankPart (ConcreteW V L Γ) κ :=
  ⟨⟨Name.check p₀ β.toZFSet,hAdm,check_hs p₀ (fun g => hTop g.val) _,Name.val_check ht _⟩,
    (Ordinal.rank_toZFSet β).symm ▸ hb⟩

/-- Given actual canonical source names, the translated tail and target
choice hypotheses of the earlier abstract wrapper now follow. The
(g)-branch forcing interface is stated only when (g p ∈ Γ), and says
that the actual interpreted (g z_n) is a value of (e(g f_n)) at η;
it says nothing about whether (p∈g^{-1}Γ) on inactive branches. -/
theorem concrete_N_not_countablyClosed
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (V : GroundArena ℙ) (Γ : Set ℙ) {κ ζ : Ordinal.{u}}
    (hκ : KYRankGraph.SuccClosed κ) (hStage : ∀ a, stage a<κ)
    (hι : Function.Injective stage) (hκcut : κ∈cutoffs)
    (hω : Ordinal.omega0<κ) (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a) :
    let L := allowedRows I ν stage cutoffs hν hcut
    let H := blockFix I L
    let W := ConcreteW V L Γ
    let top : ℙ := topCondition hν hcut
    ∀ (r : CanonicalReady V L Γ κ top code sel) (_ht : top∈Γ)
      (_checkOrd : ∀ β<κ, V.admits (Name.check top β.toZFSet))
      (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W κ ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W κ) (β : Ordinal.{u}), β<κ → b.val=β.toZFSet → (e b).val=b.val) →
      (∀ a, ¬ ∃ g ∈ W, KYRankGraph.ChoiceFor (Name.val Γ (familyName top a (code a))) g) →
      ∀ (η : N), η.val ∈ (e (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ)).val → η.val=ζ.toZFSet → κ≤ζ →
      ∀ (d : ZFSet.{u}), ZFSet.pair η.val d ∈ (e (⟨Name.val Γ (globalFamily top code),r.family_mem⟩ : rankPart W κ)).val →
      ∀ (m : ℕ) (p : ℙ), p∈Γ →
      (∀ {q v}, q∈Γ → q≤v → v∈Γ) →
      (∀ {q v}, q∈Γ → v∈Γ → ∃ w∈Γ, w≤q ∧ w≤v) →
      ∀ z : ℕ → Name ℙ,
        (∀ n, Name.HS (acceptable H) (z n)) →
        V.admits (orbitSeqName H m p top z) →
        (∀ n (g : H m), (g.val : L) • p∈Γ →
          ZFSet.pair η.val (Name.val Γ ((g.val : L) • z n)) ∈ (e ((⟨Name.val Γ (g.val.val • canonicalPick top code sel n),r.translated_mem n g.val⟩ : rankPart W κ))).val) →
        ¬ RelativeCountablyClosed W N := by
  intro L H W top r ht checkOrd N hN e hFix NoLocal η hη hηOrd high d hd m p hp up dir z hz hAdmit hActive
  have hTop (g : RowsAt) : g • top=top := smul_top hν hcut g
  let ordinal (β : Ordinal.{u}) (hb : β<κ) : rankPart W κ :=
    ⟨β.toZFSet,ordinal_rankPart V L ht hTop hb.le (checkOrd β hb)⟩
  let iω := ordinal Ordinal.omega0 hω
  let idx (n : ℕ) := ordinal n ((Ordinal.natCast_lt_omega0 n).trans hω)
  obtain ⟨hFuncC,hFuncF,hFuncMove⟩ := canonical_exact_functionality ht hι hTop code sel
  have hOld := canonical_old_rows V L ht code NoLocal
  have supportBounds :
      ∀ n (g : H m), ∃ (β : Ordinal.{u}) (b : rankPart W κ),
        β<κ ∧ b.val=β.toZFSet ∧ (e b).val=b.val ∧
          AgreeTail (⟨Name.val Γ (canonicalPick top code sel n),r.pick_mem n⟩ : rankPart W κ).val ((⟨Name.val Γ (g.val.val • canonicalPick top code sel n),r.translated_mem n g.val⟩ : rankPart W κ)).val (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ).val b.val := by
    intro n g
    obtain ⟨β,hb,hAgree⟩ := translated_agreement_above_support ht hTop hκ hStage hκcut hν hcut g.val code sel n
    exact ⟨β,ordinal β hb,hb,rfl,hFix (ordinal β hb) β hb rfl,hAgree⟩
  have hOrd (g : H m) (q v : ℙ) : (g.val : L) • q ≤ (g.val : L) • v ↔ q≤v :=
    smul_extends_iff g.val.val q v
  exact not_closed_of_canonical_orbit V H Γ (blockFix_antitone I L) (fun _ => inferInstance)
    hN e (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ) (⟨Name.val Γ (globalFamily top code),r.family_mem⟩ : rankPart W κ) iω rfl (hFix iω _ hω rfl) hFuncC hOld η hη hηOrd high d hd
    m p top hp ht (fun g : L => hTop g.val) up dir hOrd z hz hAdmit (fun n => ⟨Name.val Γ (canonicalPick top code sel n),r.pick_mem n⟩) idx
    (fun n g => (⟨Name.val Γ (g.val.val • canonicalPick top code sel n),r.translated_mem n g.val⟩ : rankPart W κ)) hFuncF (fun n g => hFuncMove n g.val.val) supportBounds
    (canonical_source_selects ht code sel)
    (fun n => hFix (idx n) n ((Ordinal.natCast_lt_omega0 n).trans hω) rfl) hActive

#print axioms KYFinalRank.concreteCanonicalReady
#print axioms KYFinalRank.concrete_N_not_countablyClosed
end KYFinalRank

