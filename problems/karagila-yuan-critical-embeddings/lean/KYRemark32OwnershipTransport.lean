import KYRemark32OwnershipBridge
import KYRemark32OrdinaryEndAtoms
import KYPortableEastonHistoryUnion

/-! Short function graphs in the ordinary extension descend into
the native symmetric model, without changing its generic. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalSeed InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS PortableMove PortableCheck PortableSlice PortableTrivial
open KYGroundModel.PortableMeasure (NamedChoice)
open KYForcingNames.Atomic (GenericOver)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act : A)
local notation "z" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "do₁" => nativeValues R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q)
local notation "laws₁" => native_code_laws R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q)
local notation "A₀" => HSCode R nativeLanguage d
local notation "A₁" => HSCode R nativeLanguage do₁


theorem closedHS_of_selector_edge {D L μ : A} (a : A₀) (fn : FunctionCode R M L μ D)
    (pool : ∀ b, R b D ↔ child R M Q b a.val)
    (i b : A) (he : Edge R M L i b) : ClosedHS R M b Q G I Inc Act z := by
  have hbD : R b D := (@PortableEaston.history_edge_typed A R M μ D L i b fn he).2
  have hbChild : child R M Q b a.val := (pool b).1 hbD
  have haHS : ClosedHS R M a.val Q G I Inc Act z :=
    (native_iff_closedHS R M Q G I Inc Act a.val).1 a.property
  exact @closedHS_child A R M a.val b Q G I Inc Act z haHS hbChild

theorem closedHS_of_tagged_selector_edge {D L μ : A} (a : A₀)
    (fn : FunctionCode R M L μ D)
    (pool : ∀ b, R b D ↔ child R M Q b (ordinaryName R M Q G I Inc Act a).val)
    (i b : A) (he : Edge R M L i b) : ClosedHS R M b Q G I Inc Act z := by
  have heq := name_raw R M Q G I Inc Act a
  exact @closedHS_of_selector_edge A R M Q G I Inc Act D L μ a fn
    (fun b => Eq.mp (congrArg (fun x => R b D ↔ child R M Q b x) heq) (pool b)) i b he

universe v w
theorem transport_ordinary_selector_read {O : Type v} {V : Type w}
    {valid₀ valid₁ : A → Prop}
    (S : O → O → Prop) (N : WModelOfZF S) (e : V → O)
    (val : Subtype valid₀ → V) (ck : A → V) (vo : Subtype valid₁ → O) (co : A → O)
    (tag : Subtype valid₀ → Subtype valid₁) (raw : ∀ b, (tag b).val = b.val)
    (incl : ∀ b, e (val b) = vo (tag b))
    (check : ∀ i, e (ck i) = co i)
    (J f : O) (L : A) (jn : Subtype valid₁) (ejn : vo jn = J)
    (readL : ∀ i b, Edge R M L i b ↔ Edge S N (vo jn) (co i) (co b))
    (D : A) (readJ : ∀ i b, Edge S N J (co i) (co b) →
      ∃ n : Subtype valid₁, n.val = b ∧ R b D ∧ Edge S N f (co i) (vo n))
    (i : A) (b : Subtype valid₀) (hb : Edge R M L i b.val) :
    Edge S N f (e (ck i)) (e (val b)) := by
  have he : Edge S N (vo jn) (co i) (co b.val) := (readL i b.val).1 hb
  have heJ : Edge S N J (co i) (co b.val) :=
    Eq.mp (congrArg (fun f' => Edge S N f' (co i) (co b.val)) ejn) he
  obtain ⟨n,hn,_,hRead⟩ := readJ i b.val heJ
  have en : n = tag b := Subtype.ext (hn.trans (raw b).symm)
  have cb : e (val b) = vo n := (incl b).trans (congrArg vo en.symm)
  exact Eq.mpr (congrArg₂ (Edge S N f) (check i) cb) hRead

#print axioms closedHS_of_tagged_selector_edge
#print axioms transport_ordinary_selector_read
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
