import KYSyntacticLiteralEastonConditions
import KYPortableCohenFreshPool

set_option Elab.async false
set_option maxHeartbeats 3450000

/-! Two literal writes at one stage belong to the actual internal
Easton pool. A fixed code into two bounds every local slice, and the
single active stage gives the support cutoff. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableCohen (ConditionsFunctional StageSize)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M z₀
local notation "z₂" => InternalOmega.succ R M z₁
local notation "entry" => PortableCohen.tuple R M

theorem zero_ne_one : z₀≠z₁ := by
  intro e
  have h := (InternalOmega.mem_succ R M z₀ z₀).mpr (.inl rfl)
  exact InternalOmega.not_mem_zero R M z₀ (Eq.mp (congrArg (R z₀) e.symm) h)

theorem zero_two : R z₀ z₂ :=
  (InternalOmega.mem_succ R M z₁ z₀).mpr (.inr ((InternalOmega.mem_succ R M z₀ z₀).mpr (.inl rfl)))

theorem one_two : R z₁ z₂ :=
  (InternalOmega.mem_succ R M z₁ z₁).mpr (.inl rfl)

theorem coded_injection_of_two {E x y : A} (hxy : x≠y)
    (hE : ∀ a, R a E → a=x ∨ a=y) : ∃ F, CodedInjection R M E z₂ F := by
  let P (v w : A) := (v=x ∧ w=z₀) ∨ (v=y ∧ w=z₁)
  let φ : Formula 5 := .ex (.ex ((pairAt 2 1 0).and
    (Axioms.disj ((Formula.eq 1 3).and (.eq 0 4)) ((Formula.eq 1 5).and (.eq 0 6)))))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ P x y) :=
    ⟨4,φ,![x,z₀,y,z₁],fun p => by
      simp only [φ,P,realize,realize_pairAt_any R M,Axioms.realize_disj]
      rfl⟩
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M E z₂ P hφ
  refine ⟨F,CodedInjection.of_trace R M hF hEnt ?_ ?_ ?_⟩
  · intro a ha
    rcases hE a ha with e|e
    · exact ⟨z₀,zero_two R M,.inl ⟨e,rfl⟩⟩
    · exact ⟨z₁,one_two R M,.inr ⟨e,rfl⟩⟩
  · rintro a b c _ _ _ (⟨ex,eb⟩|⟨ex,eb⟩) (⟨ey,ec⟩|⟨ey,ec⟩)
    · exact eb.trans ec.symm
    · exact (hxy (ex.symm.trans ey)).elim
    · exact (hxy (ey.symm.trans ex)).elim
    · exact eb.trans ec.symm
  · rintro a b c _ _ _ (⟨ex,ec⟩|⟨ex,ec⟩) (⟨ey,ec'⟩|⟨ey,ec'⟩)
    · exact ex.trans ey.symm
    · exact (zero_ne_one R M (ec.symm.trans ec')).elim
    · exact (zero_ne_one R M (ec'.symm.trans ec)).elim
    · exact ex.trans ey.symm

theorem exists_coordinateSlice (p a : A) : ∃ E, CoordinateSlice R M p a E := by
  let φ : Def R (fun z => ∃ t, z=pair R M a t) :=
    ⟨1,.ex (pairAt 1 2 0),fun _ => a,fun z => by simp only [realize,realize_pairAt_any R M]; rfl⟩
  let E := InternalZF.sep R M p φ
  exact ⟨E,fun z => mem_sep R M p φ z⟩

theorem actual_pool_functional {Q D Ω C Bit Cuts : A} (P : Pool R M Q D Ω C Bit Cuts) :
    ConditionsFunctional R M Q :=
  fun p hp => ((P p).mp hp).single

theorem actual_stage_size {Q D Ω C Bit Cuts p a L : A} (P : Pool R M Q D Ω C Bit Cuts)
    (hC : GraphOn R D C) (hp : R p Q) (hL : Edge R C a L) :
    Nonempty (StageSize R M p a L) := by
  obtain ⟨L',E,J,β,hβ,hL',hE,hJ⟩ := ((P p).mp hp).small a (hC.edge_index hL)
  have e := hC.functional a L' L hL' hL
  exact ⟨⟨E,β,J,e ▸ hβ,hJ,fun n i δ b h => (hE _).mpr ⟨h,_,rfl⟩⟩⟩

theorem two_writes_condition {D Ω C Bit Cuts a n m ξ ζ δ ε b c : A}
    (hCut : ∀ δ, R δ Cuts → R z₀ δ)
    (hC : ∀ a, R a D → ∃ L, Edge R C a L ∧ R z₂ L)
    (h₁ : Key R D Ω C Bit a n ξ δ b) (h₂ : Key R D Ω C Bit a m ζ ε c)
    (separate : n≠m ∨ ξ≠ζ ∨ δ≠ε) :
    Condition R M (upair R M (entry a n ξ δ b) (entry a m ζ ε c)) D Ω C Bit Cuts := by
  let x := entry a n ξ δ b
  let y := entry a m ζ ε c
  let p := upair R M x y
  have apart : x≠y := fun h => by
    obtain ⟨_,e₁,e₂,e₃,_⟩ := PortableCohen.tuple_inj R M h
    rcases separate with h|h|h <;> contradiction
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    rcases (mem_upair R M x y z).mp hz with h|h
    · exact ⟨a,n,ξ,δ,b,h,h₁⟩
    · exact ⟨a,m,ζ,ε,c,h,h₂⟩
  · intro a' k i d u v hU hV
    rcases (mem_upair R M x y _).mp hU with eu|eu <;>
      rcases (mem_upair R M x y _).mp hV with ev|ev
    · exact (PortableCohen.tuple_inj R M (eu.trans ev.symm)).2.2.2.2
    · obtain ⟨_,e₁,e₂,e₃,_⟩ := PortableCohen.tuple_inj R M eu
      obtain ⟨_,f₁,f₂,f₃,_⟩ := PortableCohen.tuple_inj R M ev
      rcases separate with h|h|h
      · exact (h (e₁.symm.trans f₁)).elim
      · exact (h (e₂.symm.trans f₂)).elim
      · exact (h (e₃.symm.trans f₃)).elim
    · obtain ⟨_,e₁,e₂,e₃,_⟩ := PortableCohen.tuple_inj R M eu
      obtain ⟨_,f₁,f₂,f₃,_⟩ := PortableCohen.tuple_inj R M ev
      rcases separate with h|h|h
      · exact (h (f₁.symm.trans e₁)).elim
      · exact (h (f₂.symm.trans e₂)).elim
      · exact (h (f₃.symm.trans e₃)).elim
    · exact (PortableCohen.tuple_inj R M (eu.trans ev.symm)).2.2.2.2
  · intro δ' hδ
    have only (s : A) (hs : Active R M p s) : s=a := by
      obtain ⟨t,ht⟩ := hs
      rcases (mem_upair R M x y _).mp ht with h|h
      · exact (pair_inj R M h).1
      · exact (pair_inj R M h).1
    by_cases ha : R a δ'
    · exact ⟨a,ha,fun s _ _ hs => .inr (only s hs)⟩
    · exact ⟨z₀,hCut δ' hδ,fun s _ hs hP => (ha (only s hP ▸ hs)).elim⟩
  · intro a' ha'
    obtain ⟨L,hL,hTwo⟩ := hC a' ha'
    obtain ⟨E,hE⟩ := exists_coordinateSlice R M p a'
    obtain ⟨J,hJ⟩ := coded_injection_of_two R M apart (fun w hw =>
      (mem_upair R M x y w).mp ((hE w).mp hw).1)
    exact ⟨L,E,J,z₂,hTwo,hL,hE,hJ⟩

theorem pool_two_writes {Q D Ω C Bit Cuts a n m ξ ζ δ ε b c : A}
    (P : Pool R M Q D Ω C Bit Cuts)
    (hCut : ∀ δ, R δ Cuts → R z₀ δ)
    (hC : ∀ a, R a D → ∃ L, Edge R C a L ∧ R z₂ L)
    (h₁ : Key R D Ω C Bit a n ξ δ b) (h₂ : Key R D Ω C Bit a m ζ ε c)
    (separate : n≠m ∨ ξ≠ζ ∨ δ≠ε) :
    R (upair R M (entry a n ξ δ b) (entry a m ζ ε c)) Q :=
  (P _).mpr (two_writes_condition R M hCut hC h₁ h₂ separate)

#print axioms actual_stage_size
#print axioms pool_two_writes
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
