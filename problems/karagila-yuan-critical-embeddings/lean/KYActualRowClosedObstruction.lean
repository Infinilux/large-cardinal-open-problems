import KYRankBoundedClosure
import KYFinalRankOrbit
import KYFinalRankSelector
import KYConcreteRankNoClosure
import KYConcreteFinalAssembly
import KYConcreteAtomicGraph
import KYConcreteGroundAtomic
import KYConcreteGroundAtomicCodes
import KYConcreteGroundAtomicRaw
import KYConcreteGroundAtomicIncidence
import KYConcreteNegativeFromGround
import KYLiteralNegativeEndpoint
import KYActualSourceNegative

/-! Exact re-use of the project’s actual §5 orbit, selectors, forcing and
source-model construction, changing only the terminal closure demand
from all sequences in the rank segment to actual choice graphs of
a row in that segment. -/

namespace KYFinalRank

open FirstOrder KYForcingNames KYForcingNames.Name
open KYGroundModel UniformSupportChoice.ActualNameBridge
open scoped FirstOrder

universe u

variable {P G : Type u} [Preorder P] [Group G] [MulAction G P]
theorem not_rowClosed_of_actual_orbit
    (V : GroundArena P) (H : ℕ → Subgroup G) (Γ : Set P) (hH : Antitone H)
    (hnorm : ∀ n, (H n).Normal) {κ ζ : Ordinal.{u}} {N : Set ZFSet.{u}}
    (hN : TransitivePart N) (e : rankPart (EvalW V H Γ) κ ↪ₑ[memLanguage] N)
    (A C I : rankPart (EvalW V H Γ) κ) (hI : I.val=ωSet) (hI' : (e I).val=I.val)
    (hC : Functional C.val)
    (hOld : ∀ i ∈ A.val, ∃ d, ZFSet.pair i d ∈ C.val ∧ RowsOn ωSet d ∧
      ¬ ∃ g ∈ EvalW V H Γ, KYRankGraph.ChoiceFor d g)
    (η : N) (hη : η.val ∈ (e A).val) (hηOrd : η.val=ζ.toZFSet) (hhigh : κ≤ζ)
    (d : ZFSet.{u}) (hD : ZFSet.pair η.val d ∈ (e C).val)
    (m : ℕ) (p top : P) (hp : p ∈ Γ) (ht : top ∈ Γ) (htop : ∀ g : G, g • top = top)
    (up : ∀ {q r}, q ∈ Γ → q ≤ r → r ∈ Γ)
    (dir : ∀ {q r}, q ∈ Γ → r ∈ Γ → ∃ s ∈ Γ, s ≤ q ∧ s ≤ r)
    (ord : ∀ (h : H m) (q r : P), (h : G) • q ≤ (h : G) • r ↔ q ≤ r)
    (z : ℕ → Name P) (hz : ∀ n, Name.HS (acceptable H) (z n))
    (hAdmit : V.admits (orbitSeqName H m p top z))
    (f : ℕ → rankPart (EvalW V H Γ) κ) (g : ℕ → H m → rankPart (EvalW V H Γ) κ)
    (hF : ∀ n, Functional (f n).val) (hG : ∀ n h, Functional (g n h).val)
    (bounds : ∀ n (h : H m), ∃ (β : Ordinal.{u}) (b : rankPart (EvalW V H Γ) κ),
      β<κ ∧ b.val=β.toZFSet ∧ (e b).val=b.val ∧ AgreeTail (f n).val (g n h).val A.val b.val)
    (a : ℕ → ZFSet.{u}) (ha : ∀ n, ZFSet.pair η.val (a n) ∈ (e (f n)).val)
    (activeValue : ∀ n (h : H m), (h : G) • p ∈ Γ →
      ZFSet.pair η.val (Name.val Γ ((h : G) • z n)) ∈ (e (g n h)).val)
    (hChoose : Chooses d a) :
    ¬ RelativeRowClosed (EvalW V H Γ) N := by
  have hW := evalW_trans V H Γ
  have active (n : ℕ) (h : H m) (hx : (h : G) • p ∈ Γ) :
      Name.val Γ ((h : G) • z n) = a n := by
    obtain ⟨β,b,hβ,hb,hfix,hT⟩ := bounds n h
    exact actual_high_values_eq hW hN e (f n) (g n h) A b η hβ hhigh hb hηOrd hfix hη
      (hF n) (hG n h) hT _ _ (activeValue n h hx) (ha n)
  let w := Name.val Γ (orbitSeqName H m p top z)
  have hw : w ∈ EvalW V H Γ :=
    ⟨orbitSeqName H m p top z,hAdmit,orbitSeq_hs H hH hnorm m p top htop z hz,rfl⟩
  have hSeq : SeqGraph w a := orbitSeq_val H m p top z Γ hp ht up dir ord a active
  exact not_rowClosed_of_rank_elementary hW hN e A C I hI hI' hC hOld η hη d w hD hw a hSeq hChoose

end KYFinalRank

namespace KYFinalRank
open FirstOrder
open scoped FirstOrder
universe u
theorem not_rowClosed_of_canonical_orbit {P G : Type u} [Preorder P] [Group G] [MulAction G P]
    (V : KYGroundModel.GroundArena P) (H : ℕ → Subgroup G) (Γ : Set P)
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    {κ ζ : Ordinal.{u}} {N : Set ZFSet.{u}}
    (hN : TransitivePart N) (e : rankPart (EvalW V H Γ) κ ↪ₑ[memLanguage] N)
    (A C I : rankPart (EvalW V H Γ) κ) (hI : I.val=ωSet) (hI' : (e I).val=I.val)
    (hC : Functional C.val)
    (hOld : ∀ i ∈ A.val, ∃ d, ZFSet.pair i d ∈ C.val ∧ RowsOn ωSet d ∧
      ¬ ∃ g ∈ EvalW V H Γ, KYRankGraph.ChoiceFor d g)
    (η : N) (hη : η.val ∈ (e A).val) (hηOrd : η.val=ζ.toZFSet) (hhigh : κ≤ζ)
    (d : ZFSet.{u}) (hD : ZFSet.pair η.val d ∈ (e C).val)
    (m : ℕ) (p top : P) (hp : p ∈ Γ) (ht : top ∈ Γ) (htop : ∀ g : G, g • top = top)
    (up : ∀ {q r}, q ∈ Γ → q ≤ r → r ∈ Γ)
    (dir : ∀ {q r}, q ∈ Γ → r ∈ Γ → ∃ s ∈ Γ, s ≤ q ∧ s ≤ r)
    (ord : ∀ (h : H m) (q r : P), (h : G) • q ≤ (h : G) • r ↔ q ≤ r)
    (z : ℕ → KYForcingNames.Name P)
    (hz : ∀ n, KYForcingNames.Name.HS (UniformSupportChoice.ActualNameBridge.acceptable H) (z n))
    (hAdmit : V.admits (orbitSeqName H m p top z))
    (f idx : ℕ → rankPart (EvalW V H Γ) κ)
    (g : ℕ → H m → rankPart (EvalW V H Γ) κ)
    (hF : ∀ n, Functional (f n).val) (hG : ∀ n h, Functional (g n h).val)
    (bounds : ∀ n (h : H m), ∃ (β : Ordinal.{u}) (b : rankPart (EvalW V H Γ) κ),
      β<κ ∧ b.val=β.toZFSet ∧ (e b).val=b.val ∧ AgreeTail (f n).val (g n h).val A.val b.val)
    (hOldChoice : ∀ n, SelectsAtEveryCoord A.val C.val (f n).val (idx n).val)
    (hidx : ∀ n, (e (idx n)).val=natSet n)
    (activeValue : ∀ n (h : H m), (h : G) • p ∈ Γ →
      ZFSet.pair η.val (KYForcingNames.Name.val Γ ((h : G) • z n)) ∈ (e (g n h)).val) :
    ¬ RelativeRowClosed (EvalW V H Γ) N := by
  obtain ⟨a,ha,ha'⟩ := target_choices_at_high_coord (rankPart_trans (evalW_trans V H Γ))
    hN e A C f idx hC hOldChoice hidx η hη d hD
  exact not_rowClosed_of_actual_orbit V H Γ hH hnorm hN e A C I hI hI' hC hOld η hη hηOrd hhigh
    d hD m p top hp ht htop up dir ord z hz hAdmit f g hF hG bounds a ha activeValue ha'

end KYFinalRank

namespace KYFinalRank

open FirstOrder KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel Cardinal KYEastonCohen KYCohenNames
open scoped FirstOrder Classical

universe u
variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs
local notation "RowsAt" => KYCohenNames.Rows I
theorem concrete_N_not_rowClosed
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
        ¬ RelativeRowClosed W N := by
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
  exact not_rowClosed_of_canonical_orbit V H Γ (blockFix_antitone I L) (fun _ => inferInstance)
    hN e (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ) (⟨Name.val Γ (globalFamily top code),r.family_mem⟩ : rankPart W κ) iω rfl (hFix iω _ hω rfl) hFuncC hOld η hη hηOrd high d hd
    m p top hp ht (fun g : L => hTop g.val) up dir hOrd z hz hAdmit (fun n => ⟨Name.val Γ (canonicalPick top code sel n),r.pick_mem n⟩) idx
    (fun n g => (⟨Name.val Γ (g.val.val • canonicalPick top code sel n),r.translated_mem n g.val⟩ : rankPart W κ)) hFuncF (fun n g => hFuncMove n g.val.val) supportBounds
    (canonical_source_selects ht code sel)
    (fun n => hFix (idx n) n ((Ordinal.natCast_lt_omega0 n).trans hω) rfl) hActive

end KYFinalRank

namespace KYFinalRank

open FirstOrder KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel Cardinal KYEastonCohen KYCohenNames
open KYForcingNames.Atomic
open KYCohenNames.ChoiceTruth
open scoped FirstOrder Classical

universe u

variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

/-- Ground admission of the global family already implies admission of
each constituent local graph, through the actual Kuratowski names. -/
theorem concrete_N_not_rowClosed_with_truth
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (V : GroundArena ℙ) (Γ : Set ℙ) {κ ζ : Ordinal.{u}}
    (hκ : KYRankGraph.SuccClosed κ) (hStage : ∀ a, stage a<κ)
    (hι : Function.Injective stage) (hκcut : κ∈cutoffs)
    (hω : Ordinal.omega0<κ) (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a)
    (hI : ∀ a, ν a ≤ #(I a)) (hD : ∀ a, ν a ≤ #(D a))
    (hinj : ∀ a, Function.Injective (code a)) :
    let L := allowedRows I ν stage cutoffs hν hcut
    let H := blockFix I L
    let W := ConcreteW V L Γ
    let top : ℙ := topCondition hν hcut
    ∀ (r : CanonicalReady V L Γ κ top code sel)
      (_checkOrd : ∀ β<κ, V.admits (Name.check top β.toZFSet))
      (_groundPair : ∀ x y, V.admits x → V.admits y → V.admits (pairSetName top x y))
      (_admC : V.admits (globalFamily top code))
      (_generic : GenericOver (FirstOrder.obligations (concretePool hν hcut V) (concretePool hν hcut V)) Γ)
      (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W κ ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W κ) (β : Ordinal.{u}), β<κ → b.val=β.toZFSet → (e b).val=b.val) →
      ∀ (η : N), η.val ∈ (e (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ)).val → η.val=ζ.toZFSet → κ≤ζ →
      ∀ (d : ZFSet.{u}), ZFSet.pair η.val d ∈ (e (⟨Name.val Γ (globalFamily top code),r.family_mem⟩ : rankPart W κ)).val →
      ∀ (m : ℕ) (p : ℙ), p∈Γ →
      ∀ z : ℕ → Name ℙ,
        (∀ n, Name.HS (acceptable H) (z n)) →
        V.admits (orbitSeqName H m p top z) →
        (∀ n (g : H m), (g.val : L) • p∈Γ →
          ZFSet.pair η.val (Name.val Γ ((g.val : L) • z n)) ∈ (e ((⟨Name.val Γ (g.val.val • canonicalPick top code sel n),r.translated_mem n g.val⟩ : rankPart W κ))).val) →
        ¬ RelativeRowClosed W N := by
  intro L H W top r checkOrd groundPair admC generic N hN e hfix η hη hηOrd high d hd m p hp z hz hAdmit hActive
  have ht : top∈Γ := by
    obtain ⟨x,hx⟩ := generic.nonempty
    exact generic.up hx (top_greatest hν hcut x)
  have old (a : A) :
      ¬∃ g ∈ W, KYRankGraph.ChoiceFor (Name.val Γ (familyName top a (code a))) g :=
    actual_noChoice_truthOnly hν hcut a (hI a) (hD a) (code a) (hinj a) V groundPair
      (admits_local_of_global V top code admC a) Γ generic
  exact concrete_N_not_rowClosed hν hcut V Γ hκ hStage hι hκcut hω code sel r ht checkOrd
    N hN e hfix old η hη hηOrd high d hd m p hp generic.up generic.directed z hz hAdmit hActive

end KYFinalRank

namespace KYFinalRank

open FirstOrder KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel Cardinal KYEastonCohen KYCohenNames
open KYForcingNames.Atomic
open KYCohenNames.ChoiceTruth
open scoped FirstOrder Classical

universe u
variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

/-- Actual §5 assembly employing only bounded atomic conditions to
construct the image rows. The final truth and no-choice theorem
still uses the ordinary ground symmetric genericity. -/
theorem concrete_N_not_rowClosed_from_atomic_graph
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (V : GroundArena ℙ) (Γ : Set ℙ) {κ ζ : Ordinal.{u}}
    (hκ : KYRankGraph.SuccClosed κ) (hStage : ∀ a, stage a<κ)
    (hι : Function.Injective stage) (hκcut : κ∈cutoffs)
    (hω : Ordinal.omega0<κ) (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a)
    (hI : ∀ a, ν a ≤ #(I a)) (hD : ∀ a, ν a ≤ #(D a))
    (hinj : ∀ a, Function.Injective (code a)) :
    let L := allowedRows I ν stage cutoffs hν hcut
    let H := blockFix I L
    let W := ConcreteW V L Γ
    let pool := concretePool hν hcut V
    let top : ℙ := topCondition hν hcut
    ∀ (r : CanonicalReady V L Γ κ top code sel)
      (_checkOrd : ∀ β<κ, V.admits (Name.check top β.toZFSet))
      (_groundPair : ∀ x y, V.admits x → V.admits y → V.admits (pairSetName top x y))
      (_groundAction : ∀ (g : L) x, V.admits x → V.admits (g • x))
      (_admC : V.admits (globalFamily top code))
      (_admF : ∀ n, V.admits (canonicalPick top code sel n))
      (_generic : GenericOver (KYForcingNames.FirstOrder.obligations pool pool) Γ)
      (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W κ ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W κ) (β : Ordinal.{u}), β<κ → b.val=β.toZFSet → (e b).val=b.val) →
      ∀ (η : N), η.val ∈ (e (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ)).val →
      η.val=ζ.toZFSet → κ≤ζ →
      ∀ (d : ZFSet.{u}), ZFSet.pair η.val d ∈ (e (⟨Name.val Γ (globalFamily top code),r.family_mem⟩ : rankPart W κ)).val →
      ∀ (m : ℕ) (p : ℙ), p∈Γ →
      ∀ E : Name ℙ, V.admits E → Name.HS (acceptable H) E →
        (∀ g ∈ H m, g • E=E) →
        RepresentsElementaryGraph e (Name.val Γ E) →
        V.admits (Name.check top η.val) →
        V.admits (orbitSeqName H m p top
          (fun n => Name.atomicNestedValueName top E (canonicalPick top code sel n) (Name.check top η.val))) →
        ¬ RelativeRowClosed W N := by
  intro L H W pool top r checkOrd groundPair groundAction admC admF generic N hN e hfix η hη hηOrd high d hd m p hp E admE hsE fixE hGraph admEta admSeq
  have ht : top∈Γ := generic.up hp (top_greatest hν hcut p)
  have hTopAll (g : Rows I) : g • top=top := smul_top hν hcut g
  have hTop (g : L) : g • top=top := hTopAll g.val
  let A₀ : rankPart W κ := ⟨coordinateSet stage,r.coord_mem⟩
  let C₀ : rankPart W κ := ⟨Name.val Γ (globalFamily top code),r.family_mem⟩
  let τ := Name.check top η.val
  let z (n : ℕ) := Name.atomicNestedValueName top E (canonicalPick top code sel n) τ
  have fixTau (g : L) : g • τ=τ := Name.smul_check g top (hTop g) _
  have hE : E∈pool := ⟨admE,hsE⟩
  have hTau : τ∈pool := ⟨admEta,check_hs top hTop η.val⟩
  have hSrc (n : ℕ) : canonicalPick top code sel n∈pool :=
    ⟨admF n,canonicalPick_hs L top hTopAll code sel n⟩
  have hOrd (g : L) (q s : ℙ) : g • q ≤ g • s ↔ q≤s := smul_extends_iff g.val q s
  have closed : ∀ ⦃x y⦄, x∈pool → Name.Child y x → y∈pool :=
    fun _ _ hx hy => admittedHS_child hx hy
  have pairClosed : PairClosed pool top := by
    intro x y hx hy
    exact ⟨groundPair x y hx.1 hy.1,
      pairSetName_hs (blockFix_antitone I L) top hTop hx.2 hy.2⟩
  have atomicGeneric : GenericOver (Atomic.obligations pool) Γ :=
    generic.mono Set.subset_union_left
  have hsZ (n : ℕ) : Name.HS (acceptable H) (z n) := by
    let k := max m (n+1)
    apply Name.hs_atomicNestedValueName hOrd (acceptable H) (H k) ⟨k,le_rfl⟩
      (fun hU hUV => acceptable_upward H _ hU _ hUV) hsE (fun g _ => hTop g)
    · intro g hg
      exact fixE g ((blockFix_antitone I L) (Nat.le_max_left _ _) hg)
    · intro g hg
      change g.val • canonicalPick top code sel n = _
      rw [smul_canonicalPick g.val top (hTop g) code sel n]
      congr 1
      funext a
      have hn := (blockFix_mem I L).mp ((blockFix_antitone I L) (Nat.le_max_right _ _) hg)
        a n (Nat.lt_succ_self n)
      rw [hn]
      rfl
    · exact fun g _ => fixTau g
  have hActive (n : ℕ) (g : H m) (_ : (g.val : L) • p∈Γ) :
      ZFSet.pair η.val (Name.val Γ ((g.val : L) • z n)) ∈
        (e (⟨Name.val Γ (g.val.val • canonicalPick top code sel n),r.translated_mem n g.val⟩ :
          rankPart W κ)).val := by
    let Fg : rankPart W κ :=
      ⟨Name.val Γ (g.val.val • canonicalPick top code sel n),r.translated_mem n g.val⟩
    have hnr : (n : Ordinal.{u}) < κ := (Ordinal.natCast_lt_omega0 n).trans hω
    let idx : rankPart W κ :=
      ⟨natSet n,ordinal_rankPart V L ht hTopAll hnr.le (checkOrd n hnr)⟩
    have hPick : Fg.val = Name.val Γ (canonicalPick top code (fun a => g.val.val a n (sel a)) n) :=
      congrArg (Name.val Γ) (smul_canonicalPick g.val.val top (hTop g.val) code sel n)
    have hSource : SelectsAtEveryCoord A₀.val C₀.val Fg.val idx.val := by
      rw [hPick]
      exact canonical_source_selects ht code (fun a => g.val.val a n (sel a)) n
    have hX := rankPart_trans (κ := κ) (evalW_trans V H Γ)
    obtain ⟨d',B,y,hD,_,hy,_⟩ := elementary_actual_selector hX hN e A₀ C₀ Fg idx hSource η.val hη
    have hF := (canonical_exact_functionality ht hι hTopAll code sel).2.2 n g.val.val
    have hFn := elementary_functional hX hN e Fg hF
    have hτ : Name.val Γ τ=η.val := Name.val_check ht _
    have hOuter : ZFSet.pair (Name.val Γ (g.val • canonicalPick top code sel n)) (e Fg).val ∈
        Name.val Γ E := (hGraph Fg (e Fg).val).mpr rfl
    have hInner : ZFSet.pair (Name.val Γ τ) y ∈ (e Fg).val := hτ.symm ▸ hy
    have hMoved : g.val • canonicalPick top code sel n∈pool :=
      (admittedHS_generated_smul_iff V H (fun _ => inferInstance)
        groundAction g.val (canonicalPick top code sel n)).mpr (hSrc n)
    have hval : Name.val Γ (g.val • z n) = y := by
      change Name.val Γ (g.val • Name.atomicNestedValueName top E
        (canonicalPick top code sel n) τ) = y
      rw [Name.smul_atomicNestedValueName hOrd g.val (hTop g.val) (fixE g.val g.property),fixTau g.val]
      exact Name.val_atomicNestedValueName pool Γ atomicGeneric closed ht pairClosed
        hE hMoved hTau (e Fg).val y hOuter hInner
        (fun v hv => (hGraph Fg v).mp hv)
        (fun v hv => hFn η.val v y (hτ ▸ hv) hy)
    exact hval.symm ▸ hy
  exact concrete_N_not_rowClosed_with_truth hν hcut V Γ hκ hStage hι hκcut hω code sel hI hD hinj
    r checkOrd groundPair admC generic N hN e hfix η hη hηOrd high d hd m p hp z hsZ admSeq hActive

end KYFinalRank

namespace KYFinalRank

open FirstOrder KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.GroundOrbit
open Cardinal KYEastonCohen KYCohenNames
open KYForcingNames.Atomic
open KYCohenNames.ChoiceTruth
open scoped FirstOrder Classical

universe u
variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs
theorem concrete_N_not_rowClosed_from_groundAtomicTables
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (C : CodedGround ℙ) (M : GroundModelZF C) (DC : RootCoding C)
    (nojunk : PowerNames.NoJunk C) (hωGround : ωSet∈C.ground)
    (Γ : Set ℙ) {κ ζ : Ordinal.{u}}
    (hκ : KYRankGraph.SuccClosed κ) (hStage : ∀ a, stage a<κ)
    (hι : Function.Injective stage) (hκcut : κ∈cutoffs)
    (hω : Ordinal.omega0<κ) (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a)
    (hI : ∀ a, ν a ≤ #(I a)) (hD : ∀ a, ν a ≤ #(D a))
    (hinj : ∀ a, Function.Injective (code a)) :
    let V := C.arena
    let L := allowedRows I ν stage cutoffs hν hcut
    let H := blockFix I L
    let W := ConcreteW V L Γ
    let pool := concretePool hν hcut V
    let top : ℙ := topCondition hν hcut
    ∀ (r : CanonicalReady V L Γ κ top code sel)
      (_checkOrd : ∀ β<κ, V.admits (Name.check top β.toZFSet))
      (_groundAction : ∀ (g : L) x, V.admits x → V.admits (g • x))
      (_admC : V.admits (globalFamily top code))
      (_generic : GenericOver (KYForcingNames.FirstOrder.obligations pool pool) Γ)
      (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W κ ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W κ) (β : Ordinal.{u}), β<κ → b.val=β.toZFSet → (e b).val=b.val) →
      ∀ (η : N), η.val ∈ (e (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ)).val →
      η.val=ζ.toZFSet → κ≤ζ →
      ∀ (d : ZFSet.{u}), ZFSet.pair η.val d ∈ (e (⟨Name.val Γ (globalFamily top code),r.family_mem⟩ : rankPart W κ)).val →
      ∀ (m : ℕ) (p : ℙ), p∈Γ →
      ∀ (root τ : GroundType C) (E : Name ℙ), C.decode root.val=some E →
        C.decode τ.val=some (Name.check top η.val) →
        Name.HS (acceptable H) E →
        (∀ g ∈ H m, g • E=E) →
        RepresentsElementaryGraph e (Name.val Γ E) →
        GuardActionTables C DC (H m) root →
        FamilyCodeTable C (canonicalPick top code sel) →
        (∀ B : GroundType C, B.val.IsTransitive →
          ∃ T : GroundType C, ∀ a∈B.val, ∀ b∈B.val, ∀ q (x y : Name ℙ),
            C.decode a=some x → C.decode b=some y →
            (ZFSet.pair (ZFSet.pair a b) (ZFSet.pair (C.condCode q) (natSet 1))∈T.val ↔ MemForce q x y)) →
        ¬ RelativeRowClosed W N := by
  intro V L H W pool top r checkOrd groundAction admC generic N hN e hfix η hη hηOrd high
    d hd m p hp root τ E hroot hτ hsE fixE graph S F allTables
  have groundPair : ∀ x y, V.admits x → V.admits y → V.admits (pairSetName top x y) :=
    fun _ _ => pairSetName_admitted C M DC top
  have admF : ∀ n, V.admits (canonicalPick top code sel n) := by
    intro n
    obtain ⟨a,ha⟩ := F.defined n
    obtain ⟨j,hj,hdec⟩ := F.correct _ _ ha
    have hnj : n=j := natSet_inj hj
    exact ⟨a,(KYGroundModel.GroundHS.pair_components_ground C F.table.property ha).2,hnj.symm ▸ hdec⟩
  have admSeq := orbitSeq_ground_of_boundedMemTables C M DC nojunk p top S F hωGround
    hroot hτ (fun g => fixE g.val g.property) allTables
  exact concrete_N_not_rowClosed_from_atomic_graph hν hcut V Γ hκ hStage hι hκcut hω
    code sel hI hD hinj r checkOrd groundPair groundAction admC admF generic N hN e hfix η hη
    hηOrd high d hd m p hp E ⟨root.val,root.property,hroot⟩ hsE fixE graph
    ⟨τ.val,τ.property,hτ⟩ admSeq

end KYFinalRank

namespace KYFinalRank

open FirstOrder KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.GroundOrbit
open Cardinal KYEastonCohen KYCohenNames
open KYForcingNames.Atomic
open KYCohenNames.ChoiceTruth
open scoped FirstOrder Classical

universe u
variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs
theorem concrete_N_not_rowClosed_from_groundAtomicCodes
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (enc : ℙ → ZFSet.{u}) (inj : Function.Injective enc)
    (Vg : Set ZFSet.{u}) (hVg : ∀ {a b}, a∈b → b∈Vg → a∈Vg)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj Vg hVg))
    (conditions : ZFSet.{u}) (hc : conditions∈Vg) (hcond : ∀ q : ℙ, enc q∈conditions)
    (hωGround : ωSet∈Vg)
    (Γ : Set ℙ) {κ ζ : Ordinal.{u}}
    (hκ : KYRankGraph.SuccClosed κ) (hStage : ∀ a, stage a<κ)
    (hι : Function.Injective stage) (hκcut : κ∈cutoffs)
    (hω : Ordinal.omega0<κ) (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a)
    (hI : ∀ a, ν a ≤ #(I a)) (hD : ∀ a, ν a ≤ #(D a))
    (hinj : ∀ a, Function.Injective (code a)) :
    let C := CanonicalDecoder.codedGround enc inj Vg hVg
    let DC := CanonicalDecoder.rootCoding enc inj Vg hVg conditions hc hcond
    let V := C.arena
    let L := allowedRows I ν stage cutoffs hν hcut
    let H := blockFix I L
    let W := ConcreteW V L Γ
    let pool := concretePool hν hcut V
    let top : ℙ := topCondition hν hcut
    ∀ (r : CanonicalReady V L Γ κ top code sel)
      (_checkOrd : ∀ β<κ, V.admits (Name.check top β.toZFSet))
      (_groundAction : ∀ (g : L) x, V.admits x → V.admits (g • x))
      (_admC : V.admits (globalFamily top code))
      (_generic : GenericOver (KYForcingNames.FirstOrder.obligations pool pool) Γ)
      (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W κ ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W κ) (β : Ordinal.{u}), β<κ → b.val=β.toZFSet → (e b).val=b.val) →
      ∀ (η : N), η.val ∈ (e (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ)).val →
      η.val=ζ.toZFSet → κ≤ζ →
      ∀ (d : ZFSet.{u}), ZFSet.pair η.val d ∈ (e (⟨Name.val Γ (globalFamily top code),r.family_mem⟩ : rankPart W κ)).val →
      ∀ (m : ℕ) (p : ℙ), p∈Γ →
      ∀ (root τ : GroundType C) (E : Name ℙ), C.decode root.val=some E →
        C.decode τ.val=some (Name.check top η.val) →
        Name.HS (acceptable H) E →
        (∀ g ∈ H m, g • E=E) →
        RepresentsElementaryGraph e (Name.val Γ E) →
        GuardActionTables C DC (H m) root →
        FamilyCodeTable C (canonicalPick top code sel) →
        ¬ RelativeRowClosed W N := by
  intro C DC V L H W pool top r checkOrd groundAction admC generic N hN e hfix η hη hηOrd high
    d hd m p hp root τ E hroot hτ hsE fixE graph S F
  let pos : GroundAtomic.PosetCodes C enc :=
    ⟨⟨conditions,hc⟩,S.orderGraph,hcond,S.conditions_exact,S.ord⟩
  exact concrete_N_not_rowClosed_from_groundAtomicTables hν hcut C M DC
    (CanonicalDecoder.codedGround_noJunk enc inj Vg hVg) hωGround Γ hκ hStage hι hκcut hω
    code sel hI hD hinj r checkOrd groundAction admC generic N hN e hfix η hη hηOrd high d hd m p hp
    root τ E hroot hτ hsE fixE graph S F (exactBoundedMemTables_of_codes enc inj Vg hVg M pos)

end KYFinalRank

namespace KYFinalRank

open FirstOrder KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.GroundOrbit
open Cardinal KYEastonCohen KYCohenNames
open KYForcingNames.Atomic
open KYCohenNames.ChoiceTruth
open scoped FirstOrder Classical

universe u
variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs
theorem concrete_N_not_rowClosed_from_rawGroundCodes
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (enc : ℙ → ZFSet.{u}) (inj : Function.Injective enc)
    (Vg : Set ZFSet.{u}) (hVg : ∀ {a b}, a∈b → b∈Vg → a∈Vg)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj Vg hVg))
    (conditions : ZFSet.{u}) (hc : conditions∈Vg) (hcond : ∀ q : ℙ, enc q∈conditions)
    (hωGround : ωSet∈Vg)
    (Γ : Set ℙ) {κ ζ : Ordinal.{u}}
    (hκGround : κ.toZFSet∈Vg) (hStageGround : coordinateSet stage∈Vg)
    (hκ : KYRankGraph.SuccClosed κ) (hStage : ∀ a, stage a<κ)
    (hι : Function.Injective stage) (hκcut : κ∈cutoffs)
    (hω : Ordinal.omega0<κ) (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a)
    (hI : ∀ a, ν a ≤ #(I a)) (hD : ∀ a, ν a ≤ #(D a))
    (hinj : ∀ a, Function.Injective (code a)) :
    let C := CanonicalDecoder.codedGround enc inj Vg hVg
    let DC := CanonicalDecoder.rootCoding enc inj Vg hVg conditions hc hcond
    let V := C.arena
    let L := allowedRows I ν stage cutoffs hν hcut
    let H := blockFix I L
    let W := ConcreteW V L Γ
    let pool := concretePool hν hcut V
    let top : ℙ := topCondition hν hcut
    ∀ (r : CanonicalReady V L Γ κ top code sel)
      (_groundAction : ∀ (g : L) x, V.admits x → V.admits (g • x))
      (_admC : V.admits (globalFamily top code))
      (_generic : GenericOver (KYForcingNames.FirstOrder.obligations pool pool) Γ)
      (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W κ ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W κ) (β : Ordinal.{u}), β<κ → b.val=β.toZFSet → (e b).val=b.val) →
      ∀ (η : N), η.val ∈ (e (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ)).val →
      η.val=ζ.toZFSet → κ≤ζ →
      ∀ (d : ZFSet.{u}), ZFSet.pair η.val d ∈ (e (⟨Name.val Γ (globalFamily top code),r.family_mem⟩ : rankPart W κ)).val →
      ∀ (m : ℕ) (p : ℙ), p∈Γ →
      ∀ (root : GroundType C) (E : Name ℙ), C.decode root.val=some E →
        η.val∈Vg →
        Name.HS (acceptable H) E →
        (∀ g ∈ H m, g • E=E) →
        RepresentsElementaryGraph e (Name.val Γ E) →
        GuardActionTables C DC (H m) root →
        SelectorRawBits C top code sel →
        ¬ RelativeRowClosed W N := by
  intro C DC V L H W pool top r groundAction admC generic N hN e hfix η hη hηOrd high
    d hd m p hp root E hroot hηGround hsE fixE graph S raw
  obtain ⟨F⟩ := canonicalSelectorCodes_fromRawBits C M DC raw hStageGround hωGround
  let q : GroundType C := ⟨C.condCode top,C.transitive (DC.conditionMem top) DC.conditionGround⟩
  let x : GroundType C := ⟨η.val,hηGround⟩
  let τ : GroundType C := ⟨GroundCheck.checkCode q.val x.val,GroundCheck.checkCode_ground C M q x⟩
  have hτ : C.decode τ.val=some (Name.check top η.val) := GroundCheck.checkCode_decodes C M DC top x
  have hcheck : ∀ β<κ, V.admits (Name.check top β.toZFSet) := by
    intro β hβ
    exact GroundCheck.arbitrary_checkName_admitted C M DC top
      (C.transitive (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ) hκGround)
  exact concrete_N_not_rowClosed_from_groundAtomicCodes hν hcut enc inj Vg hVg M
    conditions hc hcond hωGround Γ hκ hStage hι hκcut hω code sel hI hD hinj r hcheck groundAction admC
    generic N hN e hfix η hη hηOrd high d hd m p hp root τ E hroot hτ hsE fixE graph S F

end KYFinalRank

namespace KYFinalRank

open FirstOrder KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.GroundOrbit
open Cardinal KYEastonCohen KYCohenNames
open KYForcingNames.Atomic
open KYCohenNames.ChoiceTruth
open scoped FirstOrder Classical

universe u
variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs
theorem concrete_N_not_rowClosed_from_groundValueIncidence
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (enc : ℙ → ZFSet.{u}) (inj : Function.Injective enc)
    (Vg : Set ZFSet.{u}) (hVg : ∀ {a b}, a∈b → b∈Vg → a∈Vg)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj Vg hVg))
    (conditions : ZFSet.{u}) (hc : conditions∈Vg) (hcond : ∀ q : ℙ, enc q∈conditions)
    (hωGround : ωSet∈Vg)
    (Γ : Set ℙ) {κ ζ : Ordinal.{u}}
    (hκGround : κ.toZFSet∈Vg) (hStageGround : coordinateSet stage∈Vg)
    (hκ : KYRankGraph.SuccClosed κ) (hStage : ∀ a, stage a<κ)
    (hι : Function.Injective stage) (hκcut : κ∈cutoffs)
    (hω : Ordinal.omega0<κ) (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a)
    (hI : ∀ a, ν a ≤ #(I a)) (hD : ∀ a, ν a ≤ #(D a))
    (hinj : ∀ a, Function.Injective (code a)) :
    let C := CanonicalDecoder.codedGround enc inj Vg hVg
    let DC := CanonicalDecoder.rootCoding enc inj Vg hVg conditions hc hcond
    let V := C.arena
    let L := allowedRows I ν stage cutoffs hν hcut
    let H := blockFix I L
    let W := ConcreteW V L Γ
    let pool := concretePool hν hcut V
    let top : ℙ := topCondition hν hcut
    ∀ (r : CanonicalReady V L Γ κ top code sel)
      (_groundAction : ∀ (g : L) x, V.admits x → V.admits (g • x))
      (_admC : V.admits (globalFamily top code))
      (_generic : GenericOver (KYForcingNames.FirstOrder.obligations pool pool) Γ)
      (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W κ ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W κ) (β : Ordinal.{u}), β<κ → b.val=β.toZFSet → (e b).val=b.val) →
      ∀ (η : N), η.val ∈ (e (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ)).val →
      η.val=ζ.toZFSet → κ≤ζ →
      ∀ (d : ZFSet.{u}), ZFSet.pair η.val d ∈ (e (⟨Name.val Γ (globalFamily top code),r.family_mem⟩ : rankPart W κ)).val →
      ∀ (m : ℕ) (p : ℙ), p∈Γ →
      ∀ (root : GroundType C) (E : Name ℙ), C.decode root.val=some E →
        η.val∈Vg →
        Name.HS (acceptable H) E →
        (∀ g ∈ H m, g • E=E) →
        RepresentsElementaryGraph e (Name.val Γ E) →
        GuardActionTables C DC (H m) root →
        SelectedOneBits C code sel →
        ¬ RelativeRowClosed W N := by
  intro C DC V L H W pool top r groundAction admC generic N hN e hfix η hη hηOrd high
    d hd m p hp root E hroot hηGround hsE fixE graph S raw
  obtain ⟨bits⟩ := selectorRawBits_of_selectedOneBits C M DC top raw hStageGround hωGround
    S.conditions_exact
  exact concrete_N_not_rowClosed_from_rawGroundCodes hν hcut enc inj Vg hVg M
    conditions hc hcond hωGround Γ hκGround hStageGround hκ hStage hι hκcut hω code sel hI hD hinj r
    groundAction admC generic N hN e hfix η hη hηOrd high d hd m p hp root E hroot hηGround hsE fixE graph S bits

end KYFinalRank

namespace KYFinalRank

open FirstOrder KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.GroundOrbit
open KYGroundModel.GroundForcing KYGroundModel.GroundNameAction
open Cardinal KYEastonCohen KYCohenNames
open KYForcingNames.Atomic
open KYCohenNames.ChoiceTruth
open scoped FirstOrder Classical

universe u
variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

/-- Derives the actual rank-container obstruction without a supplied
GuardActionTables object, closure of ground-admitted names under
translation, or an abstract GenericOver truth interface. The genuine
coded ground/forcing data, selected value incidence and actual candidate
elementary extension are still explicit hypotheses. -/
theorem concrete_N_not_rowClosed_from_actual_coded_ground
    (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ∈cutoffs, ∃ β, β<δ)
    (enc : ℙ → ZFSet.{u}) (inj : Function.Injective enc)
    (Vg : Set ZFSet.{u}) (hVg : ∀ {a b}, a∈b → b∈Vg → a∈Vg)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj Vg hVg))
    (K : Context (CanonicalDecoder.codedGround enc inj Vg hVg) enc
      (blockFix I (allowedRows I ν stage cutoffs hν hcut)))
    (groupInj : Function.Injective K.supports.groupCode)
    (Γ : Set ℙ) (hn : Γ.Nonempty)
    (up : ∀ {p q}, p ∈ Γ → p ≤ q → q ∈ Γ)
    (dir : ∀ {p q}, p ∈ Γ → q ∈ Γ → ∃ r ∈ Γ, r ≤ p ∧ r ≤ q)
    (meet : ∀ E ∈ GroundConditionSets (CanonicalDecoder.codedGround enc inj Vg hVg) enc,
      (∀ q : ℙ, ∃ r ≤ q, r ∈ E) → ∃ q ∈ Γ, q ∈ E)
    {κ ζ : Ordinal.{u}}
    (hκGround : κ.toZFSet∈Vg) (hStageGround : coordinateSet stage∈Vg)
    (hκ : KYRankGraph.SuccClosed κ) (hStage : ∀ a, stage a<κ)
    (hι : Function.Injective stage) (hκcut : κ∈cutoffs)
    (hω : Ordinal.omega0<κ) (code : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a)
    (hI : ∀ a, ν a ≤ #(I a)) (hD : ∀ a, ν a ≤ #(D a))
    (hinj : ∀ a, Function.Injective (code a)) :
    let C := CanonicalDecoder.codedGround enc inj Vg hVg
    let V := C.arena
    let L := allowedRows I ν stage cutoffs hν hcut
    let H := blockFix I L
    let W := ConcreteW V L Γ
    let top : ℙ := topCondition hν hcut
    ∀ (r : CanonicalReady V L Γ κ top code sel)
      (_admC : V.admits (globalFamily top code))
      (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W κ ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W κ) (β : Ordinal.{u}), β<κ → b.val=β.toZFSet → (e b).val=b.val) →
      ∀ (η : N), η.val ∈ (e (⟨coordinateSet stage,r.coord_mem⟩ : rankPart W κ)).val →
      η.val=ζ.toZFSet → κ≤ζ →
      ∀ (d : ZFSet.{u}), ZFSet.pair η.val d ∈ (e (⟨Name.val Γ (globalFamily top code),r.family_mem⟩ : rankPart W κ)).val →
      ∀ (m : ℕ) (p : ℙ), p∈Γ →
      ∀ (root : GroundType C) (E : Name ℙ), C.decode root.val=some E →
        η.val∈Vg →
        Name.HS (acceptable H) E →
        (∀ g ∈ H m, g • E=E) →
        RepresentsElementaryGraph e (Name.val Γ E) →
        SelectedOneBits C code sel →
        ¬ RelativeRowClosed W N := by
  intro C V L H W top r admC N hN e hfix η hη hηOrd high
    d hd m p hp root E hroot hηGround hsE fixE graph raw
  have hωGround : ωSet ∈ Vg := by
    rw [← omega_eq_ωSet]
    exact actual_omega_in_ground C M
  have groundAction (g : L) (x : Name ℙ) (hx : V.admits x) : V.admits (g • x) :=
    canonicalGround_smul_admitted enc inj Vg hVg M g (K.actions.specialize C enc H K.supports g) x hx
  have generic := genericOver_of_ground_globalMeeting enc inj Vg hVg M H K Γ hn up dir meet
  obtain ⟨actions⟩ := guardActionTables_from_groundZF enc inj Vg hVg M H K groupInj m root
  exact concrete_N_not_rowClosed_from_groundValueIncidence hν hcut enc inj Vg hVg M
    K.poset.conditions.1 K.poset.conditions.2 K.poset.complete hωGround Γ
    hκGround hStageGround hκ hStage hι hκcut hω code sel hI hD hinj r groundAction admC generic
    N hN e hfix η hη hηOrd high d hd m p hp root E hroot hηGround hsE fixE graph actions raw

end KYFinalRank

namespace KYFinalRank
open KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.GroundOrbit
open KYGroundModel.GroundForcing KYGroundModel.GroundNameAction
open Cardinal KYEastonCohen KYCohenNames
open KaragilaYuan.MahloStages
open KaragilaYuan.GroundUltrapower.Actual.GroundConditions
open FirstOrder
open scoped FirstOrder Classical

universe u
variable {μ : Cardinal.{u}}
theorem literal_row_negative_of_W_coded_critical_graph
    (hM : StationaryInaccessibleMahlo μ)
    (Vg : Set ZFSet.{u}) (hVg : ∀ {a b}, a∈b → b∈Vg → a∈Vg)
    (M : GroundModelZF (CanonicalDecoder.codedGround (conditionCode (κ := μ))
      conditionCode_injective Vg hVg))
    (K : Context (CanonicalDecoder.codedGround (conditionCode (κ := μ)) conditionCode_injective Vg hVg)
      (conditionCode (κ := μ)) (literalSupport μ))
    (groupInj : Function.Injective K.supports.groupCode)
    (Γ : Set (GroundCondition μ)) (hn : Γ.Nonempty)
    (up : ∀ {p q}, p∈Γ → p≤q → q∈Γ)
    (dir : ∀ {p q}, p∈Γ → q∈Γ → ∃ r∈Γ, r≤p ∧ r≤q)
    (meet : ∀ E∈GroundConditionSets (CanonicalDecoder.codedGround (conditionCode (κ := μ))
      conditionCode_injective Vg hVg) conditionCode,
      (∀ q : GroundCondition μ, ∃ r≤q, r∈E) → ∃ q∈Γ, q∈E) :
    let C := CanonicalDecoder.codedGround (conditionCode (κ := μ)) conditionCode_injective Vg hVg
    let W := ConcreteW C.arena (literalAllowedRows μ) Γ
    ∀ (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W μ.ord ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W μ.ord) (β : Ordinal.{u}), β<μ.ord →
          b.val=β.toZFSet → (e b).val=b.val) →
      (∃ k : rankPart W μ.ord, k.val=μ.ord.toZFSet ∧ (e k).val≠k.val) →
      ∀ G∈W, RepresentsElementaryGraph e G → ¬ RelativeRowClosed W N := by
  intro C W N hN e hfix hmove G hG hgraph
  let L := literalAllowedRows μ
  let H := literalSupport μ
  let top := literalTop μ
  let enc := conditionCode (κ := μ)
  have ht : top∈Γ := by
    obtain ⟨p,hp⟩ := hn
    exact up hp (top_greatest _ _ p)
  have hTop (g : Rows (LocalIx (κ := μ))) : g • top=top := smul_top _ _ g
  obtain ⟨k,hk,hMove⟩ := hmove
  have hκGround : μ.ord.toZFSet∈C.ground := ordinal_in_ground C
    (GroundRank.rankGround_of_groundZF C M) (acceptable H) Γ _
      (hk ▸ k.property.1) (ZFSet.isOrdinal_toZFSet _)
  have hPEq : K.poset.conditions.val=forcingCode μ := by
    apply ZFSet.ext
    intro x
    exact ⟨fun h => ZFSet.mem_range.mpr (K.poset.exactCode x h),fun h => by
      obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp h
      exact K.poset.complete p⟩
  have hP : forcingCode μ∈C.ground := hPEq ▸ K.poset.conditions.property
  have hωGround : ωSet∈C.ground := omega_eq_ωSet ▸ actual_omega_in_ground C M
  let DC := CanonicalDecoder.rootCoding enc conditionCode_injective Vg hVg
    K.poset.conditions.val K.poset.conditions.property K.poset.complete
  obtain ⟨admC,⟨raw⟩⟩ := literalGlobalFamily_and_zeroSelectedBits_of_groundPoset C M DC top rfl hP hκGround hωGround
  have hStageGround : coordinateSet (literalStage (κ := μ))∈C.ground :=
    literalStageSet_ground_of_forcingCode C M top hκGround hP
  have hκ : KYRankGraph.SuccClosed μ.ord :=
    fun h => (Cardinal.isSuccLimit_ord hM.1.aleph0_lt.le).succ_lt h
  have hω : Ordinal.omega0<μ.ord := by
    rw [←Cardinal.ord_aleph0]
    exact Cardinal.ord_lt_ord.mpr hM.1.aleph0_lt
  let code := ordinalColumn (κ := μ)
  let sel := literalZeroSelector (κ := μ)
  let γ := fun a : Active μ => (literalLocalCard a).ord
  have hγ (a : Active μ) : γ a<μ.ord :=
    Cardinal.ord_lt_ord.mpr (hM.1.isSuccLimit.succ_lt (stageCard_mem a).1)
  have hγω (a : Active μ) : Ordinal.omega0≤γ a := by
    rw [←Cardinal.ord_aleph0]
    exact Cardinal.ord_le_ord.mpr (literalLocalInfinite a)
  have hc (a : Active μ) (d : LocalIx a) : (code a d).rank<γ a := by
    change d.toOrd.val.toZFSet.rank<_
    rw [Ordinal.rank_toZFSet]
    exact d.toOrd.property
  have hI (a : Active μ) : literalLocalCard a ≤ #(LocalIx a) := by
    rw [show #(LocalIx a) = (literalLocalCard a).ord.card from Cardinal.mk_toType _,Cardinal.card_ord]
  have groundAction (g : L) (x : Name (GroundCondition μ)) (hx : C.arena.admits x) :
      C.arena.admits (g • x) :=
    canonicalGround_smul_admitted enc conditionCode_injective Vg hVg M g
      (K.actions.specialize C enc H K.supports g) x hx
  obtain ⟨t⟩ := canonicalSelectorCodes_from_valueIncidence C M DC top raw hStageGround hωGround K.poset.exactCode
  have admF (n : ℕ) : C.arena.admits (canonicalPick top code sel n) := by
    obtain ⟨f,hf⟩ := t.defined n
    obtain ⟨j,hj,hdec⟩ := t.correct _ _ hf
    have hnj : n=j := natSet_inj hj
    exact ⟨f,(GroundHS.pair_components_ground C t.table.property hf).2,hnj.symm ▸ hdec⟩
  have r : CanonicalReady C.arena L Γ μ.ord top code sel :=
    concreteCanonicalReady C.arena L ht hTop hκ literalStage_lt code γ hγ hγω hc sel
      (GroundCheck.arbitrary_checkName_admitted C M DC top hStageGround) admC admF
      (fun n g => groundAction g _ (admF n))
  let coord : rankPart W μ.ord := ⟨coordinateSet literalStage,r.coord_mem⟩
  let family : rankPart W μ.ord := ⟨Name.val Γ (globalFamily top code),r.family_mem⟩
  let f : rankPart W μ.ord := ⟨Name.val Γ (canonicalPick top code sel 0),r.pick_mem 0⟩
  let i : rankPart W μ.ord := ⟨(0 : Ordinal.{u}).toZFSet,
    ordinal_rankPart C.arena L ht hTop bot_le
      (GroundCheck.arbitrary_checkName_admitted C M DC top
        (C.transitive (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hω)) hκGround))⟩
  have hSel : SelectsAtEveryCoord coord.val family.val f.val i.val := by
    change SelectsAtEveryCoord _ _ _ (0 : Ordinal.{u}).toZFSet
    rw [show (0 : Ordinal.{u}).toZFSet=natSet 0 from (by simp [natSet])]
    exact canonical_source_selects ht code sel 0
  have hW : TransitivePart W := evalW_trans C.arena H Γ
  obtain ⟨ζ,η,d,hη,hηOrd,hhigh,hd⟩ := high_row_from_critical hW hN e
    coord k family f i hk hMove hfix (hk.symm ▸ coordinateSet_subset literalStage literalStage_lt)
    (hk.symm ▸ coordinateSet_unbounded literalStage (literalStage_cofinal hM)) hSel
  have hPairW := hW ((hgraph coord (e coord).val).mpr rfl) hG
  have hMinorW := hW (show ({coord.val,(e coord).val} : ZFSet.{u}) ∈
    ZFSet.pair coord.val (e coord).val from ZFSet.mem_pair.mpr (Or.inr rfl)) hPairW
  have hValueW := hW (ZFSet.mem_pair.mpr (Or.inr rfl)) hMinorW
  have hηGround := ordinal_in_ground C (GroundRank.rankGround_of_groundZF C M)
    (acceptable H) Γ η.val (hW hη hValueW) (hηOrd.symm ▸ ZFSet.isOrdinal_toZFSet ζ)
  obtain ⟨E,⟨b,hb,hdec⟩,hsE,hval⟩ := hG
  obtain ⟨m,hm⟩ := ((Name.hs_iff _ _).mp hsE).1
  have hfixE : ∀ g∈H m, g • E=E := fun g hg => MulAction.mem_stabilizer_iff.mp (hm hg)
  have hκcut : μ.ord∈regularCutoffsThrough μ := ⟨μ,hM.1.isRegular,le_rfl,rfl⟩
  exact concrete_N_not_rowClosed_from_actual_coded_ground
    (literalLocalInfinite (μ := μ)) (literalCutoffsPositive (μ := μ))
    enc conditionCode_injective Vg hVg M K groupInj Γ hn up dir meet
    hκGround hStageGround hκ literalStage_lt literalStage_inj hκcut hω code sel hI hI ordinalColumn_inj
    r admC N hN e hfix η hη hηOrd hhigh d hd m top ht ⟨b,hb⟩ E hdec hηGround hsE hfixE
    (hval.symm ▸ hgraph) raw

open Filter KaragilaYuan.NormalMeasureMahlo KaragilaYuan.GroundUltrapower
theorem literal_row_negative_of_W_coded_normal_measure
    (U : Ultrafilter μ.ord.ToType) (hμ : ℵ₀<μ)
    (hc : KaragilaYuan.GroundUltrapower.CompleteBelow U μ)
    (hnon : ∀ i : μ.ord.ToType, ({i} : Set μ.ord.ToType) ∉ (U : Filter μ.ord.ToType))
    (hnorm : PressingDown U)
    (Vg : Set ZFSet.{u}) (hVg : ∀ {a b}, a∈b → b∈Vg → a∈Vg)
    (M : GroundModelZF (CanonicalDecoder.codedGround (conditionCode (κ := μ))
      conditionCode_injective Vg hVg))
    (K : Context (CanonicalDecoder.codedGround (conditionCode (κ := μ)) conditionCode_injective Vg hVg)
      (conditionCode (κ := μ)) (literalSupport μ))
    (groupInj : Function.Injective K.supports.groupCode)
    (Γ : Set (GroundCondition μ)) (hn : Γ.Nonempty)
    (up : ∀ {p q}, p∈Γ → p≤q → q∈Γ)
    (dir : ∀ {p q}, p∈Γ → q∈Γ → ∃ r∈Γ, r≤p ∧ r≤q)
    (meet : ∀ E∈GroundConditionSets (CanonicalDecoder.codedGround (conditionCode (κ := μ))
      conditionCode_injective Vg hVg) conditionCode,
      (∀ q : GroundCondition μ, ∃ r≤q, r∈E) → ∃ q∈Γ, q∈E) :
    let C := CanonicalDecoder.codedGround (conditionCode (κ := μ)) conditionCode_injective Vg hVg
    let W := ConcreteW C.arena (literalAllowedRows μ) Γ
    ∀ (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W μ.ord ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W μ.ord) (β : Ordinal.{u}), β<μ.ord →
          b.val=β.toZFSet → (e b).val=b.val) →
      (∃ k : rankPart W μ.ord, k.val=μ.ord.toZFSet ∧ (e k).val≠k.val) →
      ∀ G∈W, RepresentsElementaryGraph e G → ¬ RelativeRowClosed W N :=
  literal_row_negative_of_W_coded_critical_graph
    (stationaryInaccessibleMahlo_of_normal_measure U hμ hc hnon hnorm) Vg hVg M K groupInj Γ hn up dir meet

end KYFinalRank

namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
open Cardinal Filter Set
open KaragilaYuan KaragilaYuan.GroundUltrapower
open GroundConditions GroundRows ActionPresentation
open KYForcingNames KYGroundModel KYGroundModel.GroundForcing
open KYGroundModel.ForcingTransfer
open KYFinalRank
open scoped FirstOrder Classical

universe u

variable {κ : Cardinal.{u}}
local notation "Head" => GroundCondition κ
local notation "src" => (actualSource (κ := κ))
theorem actualSource_no_rowClosed_transitive_target_for_W_graph
    (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U)
    (F : Set Head) (gF : OrdinaryGeneric src F) :
    let W := actualWSet src F
    ∀ (N : Set ZFSet.{u}), TransitivePart N →
      ∀ g∈W, RankCriticalGraph W κ.ord N g → ¬ RelativeRowClosed W N := by
  intro W N hN g hg hcrit
  let A := src
  obtain ⟨helem,hfix,hmov⟩ := hcrit
  obtain ⟨e,he⟩ := helem.exists_representedEmbedding
  have fix (b : rankPart W κ.ord) (β : Ordinal.{u}) (hβ : β<κ.ord)
      (hb : b.val=β.toZFSet) : (e b).val=b.val := by
    have h := hfix β hβ
    rw [←hb] at h
    exact ((he b b.val).mp h).symm
  have ht : (sourceTop (κ := κ))∈F := by
    obtain ⟨p,hp⟩ := gF.nonempty
    exact gF.up hp (sourceTop_greatest p)
  have htop (s : FullRows κ) : s • (sourceTop (κ := κ))=sourceTop :=
    KYCohenNames.smul_top sourceWidth sourceCutoffPositive s
  have checkκ : A.codeGround.arena.admits (Name.check sourceTop κ.ord.toZFSet) :=
    CanonicalDecoder.Construction.admitted_in_full_ground
      conditionCode conditionCode_injective sourceTransitive _
  let K : rankPart W κ.ord :=
    ⟨κ.ord.toZFSet,ordinal_rankPart A.codeGround.arena (Allowed κ) ht htop le_rfl checkκ⟩
  obtain ⟨v,hv,hpair⟩ := hmov
  have hm : (e K).val≠K.val :=
    fun bad => hv (((he K v).mp hpair).trans bad)
  have groupInj : Function.Injective (A.context.supports.groupCode) :=
    fun g h heq => rowCode_injective (congrArg Subtype.val heq)
  exact literal_row_negative_of_W_coded_normal_measure U hκ hc nonnull normal
    A.carrier A.transitive A.model A.context groupInj
    F gF.nonempty gF.up gF.directed gF.meet N hN e fix ⟨K,rfl,hm⟩ g hg he

theorem actualSource_no_W_coded_rankCritical_rowClosed_embedding
    (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U)
    (F : Set Head) (gF : OrdinaryGeneric src F) :
    let W := actualWSet src F
    ¬ ∃ T∈W, ∃ g∈W, T.IsTransitive ∧ RankCriticalGraph W κ.ord (T : Set ZFSet.{u}) g ∧
      RelativeRowClosed W (T : Set ZFSet.{u}) := by
  intro W he
  obtain ⟨T,_,g,hg,hT,hcrit,hclosed⟩ := he
  exact actualSource_no_rowClosed_transitive_target_for_W_graph U hκ hc nonnull normal F gF
    (T : Set ZFSet.{u}) (fun _ _ ha hb => hT.mem_trans ha hb) g hg hcrit hclosed

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation


namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
open Cardinal Filter Set
open KaragilaYuan KaragilaYuan.GroundUltrapower
open GroundConditions GroundRows ActionPresentation
open KYGroundModel KYFinalRank
open scoped FirstOrder Classical
universe u
variable {κ : Cardinal.{u}}

/-- The same actual Q4.1 source cannot admit closure of a *global*
transitive target whose rank restriction is represented by a genuine
W-coded critical embedding graph. The rank target is not itself
assumed closed. -/
theorem actualSource_no_globalClosed_for_W_rankGraph
    (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U)
    (F : Set (GroundCondition κ)) (gF : OrdinaryGeneric (actualSource (κ := κ)) F)
    (M : Set ZFSet.{u}) (hM : TransitivePart M) (θ : Ordinal.{u}) :
    let W := actualWSet (actualSource (κ := κ)) F
    ∀ g∈W, RankCriticalGraph W κ.ord (rankPart M θ) g → ¬ RelativeCountablyClosed W M := by
  intro W g hg hgraph hcl
  exact actualSource_no_rowClosed_transitive_target_for_W_graph U hκ hc nonnull normal F gF
    (rankPart M θ) (rankPart_trans hM) g hg hgraph (relativeRowClosed_of_rankPart hcl)

#print axioms actualSource_no_globalClosed_for_W_rankGraph

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
