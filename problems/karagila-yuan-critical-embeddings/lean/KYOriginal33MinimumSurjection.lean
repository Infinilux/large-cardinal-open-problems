import KYOriginal33MinimumTransfer
import KYOriginalSpectorZF
import KYPortableCheckOmega
import KYSyntacticOwnedInjection
import KYPortableMeasureSyntax

/-! From the transferred minimum sentence, extract the actual owned
surjection from the relevant row section onto its index ordinal. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel ZFSyntax GroundHS GroundDischarge
open KYGroundModel.PortableMeasure (Graph)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 520000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

private def minimumValueAt {n} (x b : Fin n) : Formula n :=
  (.mem b x : Formula n).and (FiniteRowTransfer.ba b (.not (.mem 0 x.succ)))

private theorem realize_minimumValueAt {n} (x b : Fin n) (ρ : Fin n → A) :
    realize R (minimumValueAt x b) ρ ↔ R (ρ b) (ρ x) ∧
      ∀ d, R d (ρ b) → ¬ R d (ρ x) := by
  simp only [minimumValueAt,realize,FiniteRowTransfer.realize_ba]
  rfl

theorem owned_minimum_surjection {C I a : A} (ha : R a I) (ord : CodedOrdinal R a)
    (h : FiniteRowTransfer.EveryRowMinimum R C I) :
    ∃ X X' F, IsSpectorFiber R M C a X ∧ sub R X' X ∧ Graph R M F X' a ∧
      ∀ b, R b a → ∃ x, R x X' ∧ ordEdge R M F x b := by
  let min (x b : A) := R b x ∧ ∀ d, R d b → ¬R d x
  obtain ⟨X,_,hX⟩ := exists_spector_fiber R M C a
  let ψ : Def R fun x => ∃ b, R b a ∧ min x b :=
    ⟨1,FiniteRowTransfer.be 1 (minimumValueAt 1 0),![a],fun x => by
      simp only [FiniteRowTransfer.realize_be,realize_minimumValueAt, min]; rfl⟩
  let X' := sep R M X ψ
  have hX' (x : A) : R x X' ↔ R x X ∧ ∃ b, R b a ∧ min x b := mem_sep R M X ψ x
  let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and (minimumValueAt 1 0)))
  have hdef : Def R fun z => ∃ x b, z=pair R M x b ∧ min x b :=
    ⟨0,φ,Fin.elim0,fun z => by
      simp only [φ,realize,realize_pairAt_any R M,realize_minimumValueAt,min]; rfl⟩
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M X' a min hdef
  have cv (x : A) (hx : R x X') : ∃ b, R b a ∧ ordEdge R M F x b := by
    obtain ⟨_,b,hb,hn⟩ := (hX' x).1 hx
    exact ⟨b,hb,(hF x b).2 ⟨hx,hb,hn⟩⟩
  have unique (x b b' : A) (hb : ordEdge R M F x b) (hb' : ordEdge R M F x b') :
      b=b' := by
    obtain ⟨_,hba,hn⟩ := (hF x b).1 hb
    obtain ⟨_,hb'a,hn'⟩ := (hF x b').1 hb'
    rcases ord.2 b b' hba hb'a with eq|lt|lt
    · exact eq
    · exact (hn'.2 b lt hn.1).elim
    · exact (hn.2 b' lt hn'.1).elim
  refine ⟨X,X',F,hX,fun x hx => ((hX' x).1 hx).1,⟨cv,hEnt,unique⟩,?_⟩
  intro b hb
  obtain ⟨x,hx,hbx,hmin⟩ := h a ha b hb
  have hxX : R x X := (hX x).2 (by
    obtain ⟨p,hp,hp'⟩ := hx
    change R (pair R M a x) C
    rw [←(InternalAtomic.PortableCheck.nativePair_iff_pair R M p a x).1 hp']
    exact hp)
  have hsub := (hX' x).2 ⟨hxX,b,hb,hbx,hmin⟩
  exact ⟨x,hsub,(hF x b).2 ⟨hsub,hb,hbx,hmin⟩⟩

#print axioms owned_minimum_surjection
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
