import KYRemark32SequenceName
import KYPortableEastonHistoryUnion

/-! If the stabilizer base is closed under intersections of the given
internal length, an owned table of HS names has one common stabilizer.
The support choices are made by a single internal Choice instance. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalSeed InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS GroundNameAction PortableMove
open KYGroundModel.PortableMeasure (NamedChoice)
set_option Elab.async false
set_option maxHeartbeats 1600000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def CommonSupportOfLength (μ G I Inc : A) : Prop :=
  ∀ F, FunctionCode R M F μ I → ∃ j, R j I ∧
    ∀ g, R g G → R (pair R M j g) Inc →
      ∀ i k, Edge R M F i k → R (pair R M k g) Inc

def supportsAt {n} (a Q G Inc Act z i : Fin n) : Formula n :=
  Axioms.all (Axioms.imp ((Formula.mem 0 G.succ).and (pairMemAt Inc.succ i.succ 0))
    (moveQueryAt a.succ a.succ Q.succ Act.succ 0 z.succ))

theorem realize_supportsAt {n} (a Q G Inc Act z i : Fin n) (ρ : Fin n → A) :
    realize R (supportsAt a Q G Inc Act z i) ρ ↔
      ∀ g, R g (ρ G) → R (pair R M (ρ i) g) (ρ Inc) →
        Moves R M (ρ Q) (ρ Act) g (ρ z) (ρ a) (ρ a) := by
  simp only [supportsAt,realize,Axioms.realize_all,Axioms.realize_imp,realize_pairMemAt_any R M,
    realize_moveQuery R M,and_imp]
  rfl

theorem common_support_of_owned_table {Q G I Inc Act z L μ B : A}
    (AC : NamedChoice R M) (hL : FunctionCode R M L μ B)
    (short : CommonSupportOfLength R M μ G I Inc)
    (hHS : ∀ i b, Edge R M L i b → ClosedHS R M b Q G I Inc Act z) :
    ∃ j, R j I ∧ ∀ g, R g G → R (pair R M j g) Inc →
      ∀ i b, Edge R M L i b → Moves R M Q Act g z b b := by
  let P (i k : A) := ∃ b, Edge R M L i b ∧
    ∀ g, R g G → R (pair R M k g) Inc → Moves R M Q Act g z b b
  let φ : Formula 8 := .ex (.ex (.ex ((pairAt 3 2 1).and
    ((pairMemAt 4 2 0).and (supportsAt 0 5 6 7 8 9 1)))))
  have read : Def R (fun w => ∃ i k, w=pair R M i k ∧ P i k) := by
    refine ⟨7,φ,![L,Q,G,Inc,Act,z,I],fun w => ?_⟩
    simp only [φ,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,realize_supportsAt R M,
      P,Edge]
    constructor
    · rintro ⟨i,k,b,he,hb,hs⟩
      exact ⟨i,k,he,b,hb,hs⟩
    · rintro ⟨i,k,he,b,hb,hs⟩
      exact ⟨i,k,b,he,hb,hs⟩
  obtain ⟨F,hF,hPick⟩ := PortableEaston.choose_history_rows R M AC μ I P read (fun i hi => by
    obtain ⟨b,_,he⟩ := hL.total i hi
    have hb := (closedHS_iff_every_internal_descendant R M b Q G I Inc Act z).1
      (hHS i b he) b (fun _ h _ => h)
    obtain ⟨k,hk,hk'⟩ := (uniformSym_exact R M b Q G I Inc Act z).1 hb.2
    exact ⟨k,hk,b,he,hk'⟩)
  obtain ⟨j,hj,hJ⟩ := short F hF
  refine ⟨j,hj,fun g hg hj' i b he => ?_⟩
  have hi : R i μ := by
    obtain ⟨i',b',hi,_,h⟩ := hL.entries _ he
    exact (pair_inj R M h).1.symm ▸ hi
  obtain ⟨k,_,hK⟩ := hF.total i hi
  obtain ⟨b',he',hb'⟩ := hPick i k hK
  have e := hL.single i b' b he' he
  exact e ▸ hb' g hg (hJ g hg hj' i k hK)

#print axioms common_support_of_owned_table
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
