
import KYConcreteGuardedGraph
import KYAtomicNestedImage

/-! The concrete no-closure assembly with the atomic-only image name. The
entire branch has the same statement on the actual rank containers; its
syntactic input only changes the orbit sequence. -/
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
theorem concrete_N_not_countablyClosed_from_atomic_graph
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
        ¬ RelativeCountablyClosed W N := by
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
  exact concrete_N_not_countablyClosed_with_truth hν hcut V Γ hκ hStage hι hκcut hω code sel hI hD hinj
    r checkOrd groundPair admC generic N hN e hfix η hη hηOrd high d hd m p hp z hsZ admSeq hActive

#print axioms KYFinalRank.concrete_N_not_countablyClosed_from_atomic_graph
end KYFinalRank

