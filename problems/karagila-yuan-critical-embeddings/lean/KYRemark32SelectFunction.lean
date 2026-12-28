import KYRemark32SelectTable
import KYPortableEastonHistoryUnion

/-! Select ground-code identifiers for an ordinary short sequence.
Choice is used *inside the ordinary quotient* to pick entries of its
owned evaluation table. This produces a real function code, to which a
separate no-new-short-ground-functions theorem can be applied. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax GroundDischarge GroundHS PortableTrivial
open KYGroundModel.PortableMeasure (NamedChoice)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q top : A) (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
local notation "d" => nativeValues R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q)
local notation "laws" => native_code_laws R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q)
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d laws

include htop in
/-- An ordinary function taking values in an evaluated HS set has an
ordinary function of the same domain taking values in the checked
literal child-code pool. Both graphs live in the same quotient. -/
theorem exists_ordinary_child_selector
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (W : WModelOfZF (genericMem B₀ F hF))
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (AC : NamedChoice (genericMem B₀ F hF) W)
    (a : A₀) (μ : A) (f : (GenericModel B₀ F hF)) (hf : FunctionCode (genericMem B₀ F hF) W f (ordinaryCheckedCode R M Q top ht F hF μ) (classOf B₀ F hF a)) :
    ∃ D : A, (∀ b, R b D ↔ InternalFoundation.child R M Q b a.val) ∧
      ∃ J : (GenericModel B₀ F hF), FunctionCode (genericMem B₀ F hF) W J (ordinaryCheckedCode R M Q top ht F hF μ) (ordinaryCheckedCode R M Q top ht F hF D) ∧
        ∀ i b : A, Edge (genericMem B₀ F hF) W J (ordinaryCheckedCode R M Q top ht F hF i) (ordinaryCheckedCode R M Q top ht F hF b) →
          ∃ n : A₀, n.val=b ∧ R b D ∧ Edge (genericMem B₀ F hF) W f (ordinaryCheckedCode R M Q top ht F hF i) (classOf B₀ F hF n) := by
  obtain ⟨D,read,E,hE,cover⟩ :=
    exists_ordinary_child_evaluation_table R M Q top ht htop F hF W meet a
  let P (i b : (GenericModel B₀ F hF)) := ∃ y, Edge (genericMem B₀ F hF) W f i y ∧ Edge (genericMem B₀ F hF) W E b y
  let φ : Formula 3 := .ex (.ex (.ex ((pairAt 3 2 1).and
    ((pairMemAt 4 2 0).and (pairMemAt 5 1 0)))))
  have hDef : Def (genericMem B₀ F hF) (fun z => ∃ i b, z=pair (genericMem B₀ F hF) W i b ∧ P i b) := by
    refine ⟨2,φ,![f,E],fun z => ?_⟩
    simp only [φ,P,Edge,realize,realize_pairAt_any (genericMem B₀ F hF) W,realize_pairMemAt_any (genericMem B₀ F hF) W]
    exact ⟨by rintro ⟨i,b,y,eq,hf,he⟩; exact ⟨i,b,eq,y,hf,he⟩,
      by rintro ⟨i,b,eq,y,hf,he⟩; exact ⟨i,b,y,eq,hf,he⟩⟩
  obtain ⟨J,hJ,hPick⟩ := PortableEaston.choose_history_rows (genericMem B₀ F hF) W AC (ordinaryCheckedCode R M Q top ht F hF μ) (ordinaryCheckedCode R M Q top ht F hF D) P hDef
    (fun i hi => by
      obtain ⟨y,hy,hiy⟩ := hf.total i hi
      obtain ⟨b,hb,eq⟩ := cover y hy
      exact ⟨ordinaryCheckedCode R M Q top ht F hF b.val,(ordinaryCheckedCode_members R M Q top ht htop F hF meet D _).2
        ⟨b.val,hb,rfl⟩,y,hiy,(hE _).2 ⟨b,hb,congrArg (pair (genericMem B₀ F hF) W (ordinaryCheckedCode R M Q top ht F hF b.val)) eq.symm⟩⟩)
  refine ⟨D,read,J,hJ,fun i b he => ?_⟩
  obtain ⟨y,hy,hyE⟩ := hPick (ordinaryCheckedCode R M Q top ht F hF i) (ordinaryCheckedCode R M Q top ht F hF b) he
  obtain ⟨n,hn,ep⟩ := (hE _).1 hyE
  obtain ⟨eb,ey⟩ := pair_inj (genericMem B₀ F hF) W ep
  have eCode : b=n.val := ordinaryCheckedCode_injective R M Q top ht htop F hF eb
  exact ⟨n,eCode.symm,eCode.symm ▸ hn,ey ▸ hy⟩

#print axioms exists_ordinary_child_selector
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
