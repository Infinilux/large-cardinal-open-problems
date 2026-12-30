import KYSyntacticSourceMeasuredSquare

/-! Any ordinal below the model's own κ⁺ injects into its κ. The
least ordinal bijective with the domain is selected by internal
Foundation on a finite Separation instance, not ambient recursion. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open PriorEastonStages (bijAt cardAt succCardAt)
open CriticalClosedBound (injectsAt)
open UltrapowerSentence (ontoAt oneToOneAt)
open KYGroundModel.PortableMeasure (realize_arrow)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1250000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

structure CodedBijection (d b F : A) : Prop extends CodedInjection R M d b F where
  onto : ∀ y, R y b → ∃ x, R x d ∧ ordEdge R M F x y

theorem realize_bijAt_internal {n} (f d b : Fin n) (env : Fin n → A) :
    realize R (bijAt f d b) env ↔ CodedBijection R M (env d) (env b) (env f) := by
  simp only [bijAt,ontoAt,oneToOneAt,realize,realize_arrow R M,
    realize_model_boundedAll R,realize_model_boundedEx R,Axioms.realize_imp,realize_pairMemAt_any R M]
  constructor
  · rintro ⟨hF,hS,hI⟩
    refine ⟨⟨hF.total,hF.entries,hF.single,fun x y z hx hy => ?_⟩,hS⟩
    obtain ⟨hxd,hzb⟩ := KYGroundModel.PortableMeasure.edge_read R M hF hx
    obtain ⟨hyd,_⟩ := KYGroundModel.PortableMeasure.edge_read R M hF hy
    exact hI x hxd y hyd z hzb ⟨hx,hy⟩
  · intro hF
    exact ⟨⟨hF.total,hF.entries,hF.single⟩,hF.onto,
      fun x _ y _ z _ h => hF.one x y z h.1 h.2⟩

theorem coded_identity_bij (d : A) : ∃ F, CodedBijection R M d d F := by
  let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and (.eq 1 0)))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ x=y) :=
    ⟨0,φ,Fin.elim0,by intro p; simp only [φ,realize,realize_pairAt_any R M]; rfl⟩
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M d d _ hφ
  exact ⟨F,⟨CodedInjection.of_trace R M hF hEnt
    (fun x hx => ⟨x,hx,rfl⟩) (fun _ _ _ _ _ _ e e' => e.symm.trans e')
    (fun _ _ _ _ _ _ e e' => e.trans e'.symm),
    fun y hy => ⟨y,hy,(hF _ _).2 ⟨hy,hy,rfl⟩⟩⟩⟩

theorem coded_compose_bij {a b c F G : A}
    (hF : CodedBijection R M a b F) (hG : CodedBijection R M b c G) :
    ∃ H, CodedBijection R M a c H := by
  let φ : Formula 3 := .ex (.ex ((pairAt 2 1 0).and
    (.ex ((pairMemAt 4 2 0).and (pairMemAt 5 0 1)))))
  let P x z := ∃ y, ordEdge R M F x y ∧ ordEdge R M G y z
  have hφ : Def R (fun p => ∃ x z, p=pair R M x z ∧ P x z) :=
    ⟨2,φ,![F,G],by intro p; simp only [φ,P,ordEdge,realize,realize_pairAt_any R M,
      realize_pairMemAt_any R M]; rfl⟩
  obtain ⟨H,hH,hEnt⟩ := owned_graph_trace R M a c P hφ
  refine ⟨H,⟨CodedInjection.of_trace R M hH hEnt ?_ ?_ ?_,?_⟩⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := hF.total x hx
    obtain ⟨z,hz,e'⟩ := hG.total y hy
    exact ⟨z,hz,y,e,e'⟩
  · rintro x y z _ _ _ ⟨a,ha,hay⟩ ⟨b,hb,hbz⟩
    have eq := hF.single _ _ _ ha hb
    exact hG.single _ _ _ hay (eq.symm ▸ hbz)
  · rintro x y z _ _ _ ⟨a,ha,haz⟩ ⟨b,hb,hbz⟩
    have eq := hG.one _ _ _ haz hbz
    exact hF.one _ _ _ ha (eq.symm ▸ hb)
  · intro z hz
    obtain ⟨y,hy,ey⟩ := hG.onto z hz
    obtain ⟨x,hx,ex⟩ := hF.onto y hy
    exact ⟨x,hx,(hH _ _).2 ⟨hx,hz,y,ex,ey⟩⟩

def CodedInitial (a : A) : Prop :=
  CodedOrdinal R a ∧ ∀ d, R d a → ¬ ∃ F, CodedBijection R M d a F

theorem realize_cardAt_internal {n} (a : Fin n) (env : Fin n → A) :
    realize R (cardAt a) env ↔ CodedInitial R M (env a) := by
  simp only [cardAt,CodedInitial,realize_model_boundedAll R,realize,
    realize_ordinalAt_internal R M,realize_bijAt_internal R M]
  rfl

def CodedSuccessorCard (bound k a : A) : Prop :=
  R a bound ∧ CodedInitial R M a ∧ R k a ∧
    ∀ d, R d a → ¬ (CodedInitial R M d ∧ R k d)

theorem realize_succCardAt_internal {n} (bound k a : Fin n) (env : Fin n → A) :
    realize R (succCardAt bound k a) env ↔ CodedSuccessorCard R M (env bound) (env k) (env a) := by
  simp only [succCardAt,CodedSuccessorCard,realize_model_boundedAll R,realize,
    realize_cardAt_internal R M]
  rfl

/-- This proof uses the internal least member of the set of α≤d
which are bijective to d. The candidate set is a Separation instance. -/
theorem least_coded_initial_type {d : A} (hd : CodedOrdinal R d) :
    ∃ β F, (β=d ∨ R β d) ∧ CodedInitial R M β ∧ CodedBijection R M β d F := by
  let φ : Formula 2 := .ex (bijAt 0 1 2)
  have hφ : Def R (fun x => ∃ F, CodedBijection R M x d F) :=
    ⟨1,φ,![d],by
      intro x
      simp only [φ,realize,realize_bijAt_internal R M]
      rfl⟩
  let s := InternalOmega.succ R M d
  let X := sep R M s hφ
  have hX (a : A) : R a X ↔ R a s ∧ ∃ F, CodedBijection R M a d F :=
    mem_sep R M _ _ _
  obtain ⟨F,hid⟩ := coded_identity_bij R M d
  obtain ⟨β,hβ,hmin⟩ := membership_setWF R M s X (fun a ha => ((hX a).1 ha).1)
    ⟨d,(hX d).2 ⟨(InternalOmega.mem_succ R M _ _).2 (Or.inl rfl),F,hid⟩⟩
  obtain ⟨hβs,F',hF'⟩ := (hX β).1 hβ
  have hβo := CodedOrdinal.member R M (CodedOrdinal.succ R M hd) hβs
  refine ⟨β,F',(InternalOmega.mem_succ R M _ _).1 hβs,⟨hβo,?_⟩,hF'⟩
  rintro a ha ⟨G,hG⟩
  obtain ⟨J,hJ⟩ := coded_compose_bij R M hG hF'
  have has : R a s := (CodedOrdinal.succ R M hd).1 a β ha hβs
  exact hmin a ((hX a).2 ⟨has,J,hJ⟩) ha

theorem smaller_bijection_at_coded_successor {bound k a d : A}
    (h : CodedSuccessorCard R M bound k a) (hd : R d a) :
    ∃ β F, sub R β k ∧ CodedInitial R M β ∧ CodedBijection R M β d F := by
  have ha := h.2.1.1
  have hk := CodedOrdinal.member R M ha h.2.2.1
  obtain ⟨β,F,hβd,hβ,hF⟩ := least_coded_initial_type R M (CodedOrdinal.member R M ha hd)
  have hβa : R β a := hβd.elim (fun e => e.symm ▸ hd) (fun ht => ha.1 β d ht hd)
  exact ⟨β,F,CodedOrdinal.sub_of_not_mem R M hβ.1 hk
    (fun hkb => h.2.2.2 β hβa ⟨hβ,hkb⟩),hβ,hF⟩

theorem smallness_below_coded_successor {bound k a d : A}
    (h : CodedSuccessorCard R M bound k a) (hd : R d a) :
    ∃ F, CodedInjection R M d k F := by
  obtain ⟨β,F,hβ,_,hF⟩ := smaller_bijection_at_coded_successor R M h hd
  obtain ⟨G,hG⟩ := coded_inverse_onto_window R M hF.toCodedInjection hF.onto
  exact ⟨G,hG.sub_codomain R M hβ⟩

include M in
theorem smallness_below_succCard_formula {n} (bound k a d : Fin n) (env : Fin n → A)
    (h : realize R (succCardAt bound k a) env) (hd : R (env d) (env a)) :
    realize R (injectsAt d k) env :=
  (realize_injectsAt_internal R M d k env).2 (smallness_below_coded_successor R M
    ((realize_succCardAt_internal R M bound k a env).1 h) hd)

#print axioms realize_succCardAt_internal
#print axioms least_coded_initial_type
#print axioms smallness_below_succCard_formula
end KaragilaYuan.SyntacticForcingModel.InternalZF
