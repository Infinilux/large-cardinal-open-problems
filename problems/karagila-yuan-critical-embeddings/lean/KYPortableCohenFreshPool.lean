import KYPortableCohenFresh
import KYPortableCohenNoChoiceNative

set_option Elab.async false
set_option maxHeartbeats 3200000

/-! Local freshness of the actual forcing pool follows from its
internal stage-size witness. The successor of a small bound is still
below an infinite initial ordinal, by an owned shift graph. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Shift (β x y : A) : Prop :=
  let Ω := InternalOmega.omega R M
  (x=β ∧ y=InternalOmega.zero R M) ∨
    (x≠β ∧ R x Ω ∧ y=InternalOmega.succ R M x) ∨
    (x≠β ∧ ¬ R x Ω ∧ y=x)

def shiftAt {k} (Ω z β x y : Fin k) : Formula k :=
  let first : Formula k := (Formula.eq x β).and (.eq y z)
  let second : Formula k := (Formula.not (.eq x β)).and
    ((Formula.mem x Ω).and (InternalOmega.successorAt x y))
  let third : Formula k := (Formula.not (.eq x β)).and
    ((Formula.not (.mem x Ω)).and (.eq y x))
  Axioms.disj first (Axioms.disj second third)

theorem realize_shiftAt {k} (Ω z β x y : Fin k) (ρ : Fin k → A)
    (hΩ : ρ Ω=InternalOmega.omega R M) (hz : ρ z=InternalOmega.zero R M) :
    realize R (shiftAt Ω z β x y) ρ ↔ Shift R M (ρ β) (ρ x) (ρ y) := by
  simp only [shiftAt,Shift,Axioms.realize_disj,realize,InternalOmega.realize_successorAt R M,hΩ,hz]

theorem coded_succ_inj {a b : A} (_ha : CodedOrdinal R a) (hb : CodedOrdinal R b)
    (he : InternalOmega.succ R M a=InternalOmega.succ R M b) : a=b := by
  have haIn := (InternalOmega.mem_succ R M b a).mp
    (he ▸ (InternalOmega.mem_succ R M a a).mpr (.inl rfl))
  have hbIn := (InternalOmega.mem_succ R M a b).mp
    (he.symm ▸ (InternalOmega.mem_succ R M b b).mpr (.inl rfl))
  rcases haIn with e|h
  · exact e
  rcases hbIn with e|h'
  · exact e.symm
  exact (InternalOmega.not_self R M b (hb.1 b a h' h)).elim

theorem shift_injects_succ {β : A} (hβ : CodedOrdinal R β)
    (hΩ : sub R (InternalOmega.omega R M) β) :
    ∃ F, CodedInjection R M (InternalOmega.succ R M β) β F := by
  let Ω := InternalOmega.omega R M
  let z := InternalOmega.zero R M
  have hz : R z Ω := (InternalOmega.omega_inductive R M).1
  have his (x : A) (hx : R x (InternalOmega.succ R M β)) (hne : x≠β) : R x β :=
    ((InternalOmega.mem_succ R M β x).mp hx).resolve_left hne
  have succNonzero (x : A) : InternalOmega.succ R M x≠z := by
    intro e
    have h : R x z := e ▸ (InternalOmega.mem_succ R M x x).mpr (.inl rfl)
    exact InternalOmega.not_mem_zero R M x h
  let φ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and (shiftAt 3 4 5 1 0)))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ Shift R M β x y) :=
    ⟨3,φ,![Ω,z,β],fun p => by
      simp only [φ,realize,realize_pairAt_any R M]
      apply exists_congr; intro x
      apply exists_congr; intro y
      exact Iff.rfl.and (realize_shiftAt R M 3 4 5 1 0 (extend y (extend x (extend p ![Ω,z,β]))) rfl rfl)⟩
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M (InternalOmega.succ R M β) β (Shift R M β) hφ
  refine ⟨F,CodedInjection.of_trace R M hF hEnt ?_ ?_ ?_⟩
  · intro x hx
    by_cases e : x=β
    · exact ⟨z,hΩ z hz,.inl ⟨e,rfl⟩⟩
    · by_cases h : R x Ω
      · exact ⟨InternalOmega.succ R M x,hΩ _ ((InternalOmega.omega_inductive R M).2 x h),
          .inr (.inl ⟨e,h,rfl⟩)⟩
      · exact ⟨x,his x hx e,.inr (.inr ⟨e,h,rfl⟩)⟩
  · intro x v w _ _ _ hv hw
    rcases hv with ⟨e,hv⟩|⟨e,h,hv⟩|⟨e,h,hv⟩ <;>
      rcases hw with ⟨e',hw⟩|⟨e',h',hw⟩|⟨e',h',hw⟩
    all_goals first | exact hv.trans hw.symm | exact (e' e).elim | exact (e e').elim |
      exact (h' h).elim | exact (h h').elim
  · intro x y v hx hy _ hxv hyv
    rcases hxv with ⟨e,hv⟩|⟨e,h,hv⟩|⟨e,h,hv⟩ <;>
      rcases hyv with ⟨e',hw⟩|⟨e',h',hw⟩|⟨e',h',hw⟩
    · exact e.trans e'.symm
    · exact (succNonzero y (hw.symm.trans hv)).elim
    · exact (h' (hw.symm.trans hv ▸ hz)).elim
    · exact (succNonzero x (hv.symm.trans hw)).elim
    · exact coded_succ_inj R M (CodedOrdinal.member R M hβ (his x hx e))
        (CodedOrdinal.member R M hβ (his y hy e')) (hv.symm.trans hw)
    · have eq : y=InternalOmega.succ R M x := hw.symm.trans hv
      exact (h' (eq.symm ▸ (InternalOmega.omega_inductive R M).2 x h)).elim
    · have eq : x=z := hv.symm.trans hw
      exact (h (eq.symm ▸ hz)).elim
    · have eq : x=InternalOmega.succ R M y := hv.symm.trans hw
      exact (h (eq.symm ▸ (InternalOmega.omega_inductive R M).2 y h')).elim
    · exact hv.symm.trans hw

theorem internal_initial_succ_closed {L β : A} (hL : CodedInitial R M L)
    (hΩ : R (InternalOmega.omega R M) L) (hβ : R β L) :
    R (InternalOmega.succ R M β) L := by
  have hb := CodedOrdinal.member R M hL.1 hβ
  rcases CodedOrdinal.eq_or_mem_of_sub R M (CodedOrdinal.succ R M hb) hL.1
    (CodedOrdinal.succ_sub R M hL.1 hβ) with e|h
  · have hΩ' := (InternalOmega.mem_succ R M β (InternalOmega.omega R M)).mp (e.symm ▸ hΩ)
    have incl : sub R (InternalOmega.omega R M) β := by
      rcases hΩ' with e'|h
      · exact fun x hx => e' ▸ hx
      · exact fun x hx => hb.1 x _ hx h
    exact (CodedInitial.no_injection_to_member R M hL hβ
      (e ▸ shift_injects_succ R M hb incl)).elim
  · exact h

/-- A stage-size witness for the actual tuple slice. No use of an
ambient cardinality or assumed external enumeration of conditions. -/
structure StageSize (p a L : A) where
  slice : A
  bound : A
  map : A
  boundIn : R bound L
  injects : CodedInjection R M slice bound map
  contains : ∀ n i d b, R (tuple R M a n i d b) p → R (tuple R M a n i d b) slice

theorem StageSize.fresh_column {p a L : A} (S : StageSize R M p a L)
    (hL : CodedInitial R M L) :
    ∃ δ, R δ L ∧ FreshColumn R M p a δ :=
  stage_fresh_column R M hL S.boundIn S.injects S.contains

theorem StageSize.fresh_other_row {p a L : A} (S : StageSize R M p a L)
    (hL : CodedInitial R M L) (hΩ : R (InternalOmega.omega R M) L) (n ξ : A) :
    ∃ ζ, R ζ L ∧ ξ≠ζ ∧ FreshRow R M p a n ζ :=
  stage_fresh_other_row R M hL S.boundIn (internal_initial_succ_closed R M hL hΩ S.boundIn)
    S.injects S.contains

#print axioms internal_initial_succ_closed
#print axioms StageSize.fresh_other_row
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
