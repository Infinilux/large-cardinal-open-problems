import KYOriginalFiniteSupport
import KYSyntacticCodedGraphTransport
import KYSyntacticPreparedEndpoint

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge GroundHS
open UltrapowerSentence (boundedEx)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 800000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def NumericallyFinite (e : A) : Prop :=
  ∃ n, R n (InternalOmega.omega R M) ∧ ∃ f, CodedInjection R M e n f

def numericallyFiniteAt {n} (e ω : Fin n) : Formula n :=
  boundedEx ω (.ex (injectionAt e.succ.succ 1 0))

theorem realize_numericallyFiniteAt {n} (e ω : Fin n) (env : Fin n → A)
    (hω : env ω=InternalOmega.omega R M) :
    realize R (numericallyFiniteAt e ω) env ↔ NumericallyFinite R M (env e) := by
  simp only [numericallyFiniteAt,realize_model_boundedEx R,realize,realize_injectionAt R M]
  change (∃ n, R n (env ω) ∧ ∃ f, CodedInjection R M (env e) n f) ↔ _
  rw [hω]
  rfl

theorem numericallyFinite_insert {a n F x : A} (hn : R n (InternalOmega.omega R M))
    (hF : CodedInjection R M a n F) : NumericallyFinite R M (insertOne R M x a) := by
  by_cases hx : R x a
  · have eq : insertOne R M x a=a := by
      apply ext R M
      intro y
      rw [mem_insertOne R M]
      exact ⟨fun h => h.elim (fun e => e.symm ▸ hx) id,Or.inr⟩
    exact ⟨n,hn,F,eq.symm ▸ hF⟩
  let G := insertOne R M (pair R M x n) F
  let t := InternalOmega.succ R M n
  have up (j : A) (hj : R j n) : R j t := (InternalOmega.mem_succ R M n j).2 (.inr hj)
  have top : R n t := (InternalOmega.mem_succ R M n n).2 (.inl rfl)
  have read (u v : A) : ordEdge R M G u v ↔ (u=x ∧ v=n) ∨ ordEdge R M F u v := by
    refine (mem_insertOne R M _ _ _).trans ?_
    exact or_congr ⟨pair_inj R M,fun h => congrArg₂ (pair R M) h.1 h.2⟩ Iff.rfl
  refine ⟨t,(InternalOmega.omega_inductive R M).2 n hn,G,?_,?_,?_,?_⟩
  · intro u hu
    rcases (mem_insertOne R M x a u).1 hu with rfl|hu
    · exact ⟨n,top,(read _ _).2 (.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨i,hi,he⟩ := hF.total u hu
      exact ⟨i,up _ hi,(read _ _).2 (.inr he)⟩
  · intro p hp
    rcases (mem_insertOne R M _ _ _).1 hp with rfl|hp
    · exact ⟨x,n,(mem_insertOne R M _ _ _).2 (.inl rfl),top,rfl⟩
    · obtain ⟨u,v,hu,hv,he⟩ := hF.entries p hp
      exact ⟨u,v,(mem_insertOne R M _ _ _).2 (.inr hu),up _ hv,he⟩
  · intro u i j h h'
    rcases (read u i).1 h with ⟨rfl,rfl⟩|h <;> rcases (read _ _).1 h' with ⟨eu,ej⟩|h'
    · exact ej.symm
    · exact (hx (hF.read R M h').1).elim
    · exact (hx (eu ▸ (hF.read R M h).1)).elim
    · exact hF.single _ _ _ h h'
  · intro u v i h h'
    rcases (read u i).1 h with ⟨rfl,rfl⟩|h <;> rcases (read _ _).1 h' with ⟨ev,ei⟩|h'
    · exact ev.symm
    · exact (InternalOmega.not_self R M _ (hF.read R M h').2).elim
    · exact (InternalOmega.not_self R M n (ei ▸ (hF.read R M h).2)).elim
    · exact hF.one _ _ _ h h'

/-- The literal support's internal finite induction yields an actual
numerical injection even when the ground has nonstandard naturals. -/
theorem finite_support_numericallyFinite {Keys e : A}
    (he : FiniteSupport R M Keys e) : NumericallyFinite R M e := by
  let ω := InternalOmega.omega R M
  let d : Def R (NumericallyFinite R M) :=
    ⟨1,numericallyFiniteAt 0 1,![ω],fun u =>
      realize_numericallyFiniteAt R M 0 1 (extend u ![ω]) rfl⟩
  refine finite_induct R M d ?_ ?_ he
  · obtain ⟨G,hG⟩ := coded_inclusion R M
      (show sub R (InternalOmega.zero R M) (InternalOmega.zero R M) from fun _ h => h)
    exact ⟨_,(InternalOmega.omega_inductive R M).1,G,hG⟩
  · rintro m x _ ⟨n,hn,F,hF⟩ _
    exact numericallyFinite_insert R M (x:=x) hn hF

variable {B : Type u} (S : B → B → Prop) (N : WModelOfZF S)
variable (E : EndExtension R S)

/-- In a literal end extension, the checked finite support still carries
an owned injection into a genuine internal natural ordinal. -/
theorem finite_support_numericallyFinite_map {Keys e : A}
    (he : FiniteSupport R M Keys e) : NumericallyFinite S N (E.map e) := by
  obtain ⟨n,hn,F,hF⟩ := finite_support_numericallyFinite R M he
  have ωEq := E.omega_map R S M N
  exact ⟨E.map n,ωEq ▸ (E.mem_iff _ _).2 hn,E.map F,E.codedInjection_map R M S N hF⟩

#print axioms finite_support_numericallyFinite
#print axioms finite_support_numericallyFinite_map
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
