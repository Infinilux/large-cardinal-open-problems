import KYSyntacticSuccessorSmallness
import KYSyntacticCardinalPreservationInternal

/-! With no new subsets of the old measurable κ, an end extension
preserves its actual old κ⁺.  Both the old-smallness and old-cardinal
obligations are discharged from the same pure successor formula. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open GlobalUltrapowerSentence (measureAt)
open PriorEastonStages (succCardAt)
open KYGroundModel.PortableMeasure (CompleteMeasure realize_measure)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

/-- Any functional representation can discard non-pair junk by
Separation from the actual domain-times-codomain set. -/
theorem coded_bijection_from_values {d a F : A} (g : A → A)
    (hInto : ∀ x, R x d → R (g x) a)
    (hInj : ∀ x y, R x d → R y d → g x=g y → x=y)
    (hOnto : ∀ y, R y a → ∃ x, R x d ∧ g x=y)
    (hGraph : ∀ x y, R x d → (ordEdge R M F x y ↔ y=g x)) :
    ∃ G, CodedBijection R M d a G := by
  let φ : Formula 2 := .ex (.ex ((pairAt 2 1 0).and (pairMemAt 3 1 0)))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ ordEdge R M F x y) :=
    ⟨1,φ,![F],by
      intro p
      simp only [φ,ordEdge,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
      rfl⟩
  obtain ⟨G,hG,hEnt⟩ := owned_graph_trace R M d a _ hφ
  refine ⟨G,⟨CodedInjection.of_trace R M hG hEnt ?_ ?_ ?_,?_⟩⟩
  · intro x hx
    exact ⟨g x,hInto x hx,(hGraph _ _ hx).2 rfl⟩
  · exact fun x y z hx _ _ hy hz => ((hGraph x y hx).1 hy).trans ((hGraph x z hx).1 hz).symm
  · exact fun x y z hx hy _ h₁ h₂ =>
      hInj x y hx hy (((hGraph x z hx).1 h₁).symm.trans ((hGraph y z hy).1 h₂))
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hOnto y hy
    exact ⟨x,hx,(hG _ _).2 ⟨hx,hy,(hGraph _ _ hx).2 hxy.symm⟩⟩

variable {B : Type v} (S : B → B → Prop) (e : EndExtension R S) (N : WModelOfZF S)

theorem EndExtension.codedOrdinal_map {a : A} (ha : CodedOrdinal R a) :
    CodedOrdinal S (e.map a) := by
  refine ⟨e.transitive_map R S ha.1,fun x y hx hy => ?_⟩
  obtain ⟨x,hx₀,rfl⟩ := e.lift_member a x hx
  obtain ⟨y,hy₀,rfl⟩ := e.lift_member a y hy
  rcases ha.2 x y hx₀ hy₀ with h|h|h
  · exact Or.inl (congrArg e.map h)
  · exact Or.inr (Or.inl ((e.mem_iff _ _).2 h))
  · exact Or.inr (Or.inr ((e.mem_iff _ _).2 h))

theorem EndExtension.codedBijection_map {d a F : A} (hF : CodedBijection R M d a F) :
    CodedBijection S N (e.map d) (e.map a) (e.map F) := by
  have hh (x y : A) :
      ordEdge S N (e.map F) (e.map x) (e.map y) ↔ ordEdge R M F x y :=
    e.edge_iff R S M N F x y
  have entries (p : B) (hp : S p (e.map F)) :
      ∃ x y, S x (e.map d) ∧ S y (e.map a) ∧ p=pair S N x y := by
    obtain ⟨q,hq,rfl⟩ := e.lift_member F p hp
    obtain ⟨x,y,hx,hy,rfl⟩ := hF.entries q hq
    exact ⟨e.map x,e.map y,(e.mem_iff _ _).2 hx,(e.mem_iff _ _).2 hy,e.pair_map R S M N x y⟩
  have read (x y : B) (h : ordEdge S N (e.map F) x y) :
      S x (e.map d) ∧ S y (e.map a) := by
    obtain ⟨x',y',hx,hy,eq⟩ := entries _ h
    obtain ⟨rfl,rfl⟩ := pair_inj S N eq
    exact ⟨hx,hy⟩
  refine ⟨⟨?_,entries,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨x,hx₀,rfl⟩ := e.lift_member d x hx
    obtain ⟨y,hy,eF⟩ := hF.total x hx₀
    exact ⟨e.map y,(e.mem_iff _ _).2 hy,(hh x y).2 eF⟩
  · intro x y z h h'
    obtain ⟨x,_,rfl⟩ := e.lift_member d x (read x y h).1
    obtain ⟨y,_,rfl⟩ := e.lift_member a y (read _ y h).2
    obtain ⟨z,_,rfl⟩ := e.lift_member a z (read _ z h').2
    exact congrArg e.map (hF.single _ _ _ ((hh _ _).1 h) ((hh _ _).1 h'))
  · intro x y z h h'
    obtain ⟨x,_,rfl⟩ := e.lift_member d x (read x z h).1
    obtain ⟨y,_,rfl⟩ := e.lift_member d y (read y z h').1
    obtain ⟨z,_,rfl⟩ := e.lift_member a z (read _ z h).2
    exact congrArg e.map (hF.one _ _ _ ((hh _ _).1 h) ((hh _ _).1 h'))
  · intro y hy
    obtain ⟨y,hy₀,rfl⟩ := e.lift_member a y hy
    obtain ⟨x,hx,eF⟩ := hF.onto y hy₀
    exact ⟨e.map x,(e.mem_iff _ _).2 hx,(hh x y).2 eF⟩

include N in
theorem EndExtension.noNewSquare_at_measured_index
    {k U : A} (hk : CodedOrdinal R k) (hU : CompleteMeasure R M k U)
    (hNoNew : NoNewSubsetsAt R S e k) :
    NoNewSubsetsAt R S e (product R M k k) := by
  obtain ⟨F,hF⟩ := coded_square_of_completeMeasure R M hU hk
  obtain ⟨g,hInto,hGraph,hOne⟩ := hF.function_data R M
  exact e.noNewSubsetsAt_of_old_injection R S M N hNoNew g hInto
    (fun x y hx _ => hGraph x y hx) hOne

theorem EndExtension.codedSuccessorCard_of_measured_noNewSubsets
    {bound k a U : A} (hCard : CodedSuccessorCard R M bound k a)
    (hU : CompleteMeasure R M k U) (hNoNew : NoNewSubsetsAt R S e k) :
    CodedSuccessorCard S N (e.map bound) (e.map k) (e.map a) := by
  have ha := hCard.2.1.1
  have hk := CodedOrdinal.member R M ha hCard.2.2.1
  have ha' := e.codedOrdinal_map R S ha
  obtain ⟨square,hSquare⟩ := coded_square_of_completeMeasure R M hU hk
  have noValues (d : A) (hd : R d a) :
      ¬ ∃ (F : A) (g : A → A),
        (∀ x, R x d → R (g x) a) ∧
        (∀ x y, R x d → R y d → g x=g y → x=y) ∧
        (∀ y, R y a → ∃ x, R x d ∧ g x=y) ∧
        (∀ x y, R x d → (ordEdge R M F x y ↔ y=g x)) ∧
        (∀ x y, ordEdge R M F x y → R x d) := by
    rintro ⟨F,g,hInto,hInj,hOnto,hGraph,_⟩
    exact hCard.2.1.2 d hd (coded_bijection_from_values R M g hInto hInj hOnto hGraph)
  have noNewValues := e.no_smaller_bijection_of_noNewSubsets_internal R M S N hNoNew ha.1
    (membership_setWF S N _) ha'.2
    (fun d hd => by
      obtain ⟨E,hE⟩ := smallness_below_coded_successor R M hCard hd
      exact coded_small_square R M hE hSquare)
    noValues
  have haCard : CodedInitial S N (e.map a) := by
    refine ⟨ha',fun d hd => ?_⟩
    rintro ⟨F,hF⟩
    obtain ⟨g,hInto,hGraph,hInj⟩ := hF.toCodedInjection.function_data S N
    apply noNewValues d hd
    refine ⟨F,g,hInto,hInj,fun y hy => ?_,hGraph⟩
    obtain ⟨x,hx,eF⟩ := hF.onto y hy
    exact ⟨x,hx,((hGraph x y hx).1 eF).symm⟩
  refine ⟨(e.mem_iff _ _).2 hCard.1,haCard,(e.mem_iff _ _).2 hCard.2.2.1,fun z hz => ?_⟩
  rintro ⟨hZ,hkZ⟩
  obtain ⟨d,hd,rfl⟩ := e.lift_member a z hz
  have hkd : R k d := (e.mem_iff _ _).1 hkZ
  obtain ⟨β,F,hβ,hβInit,hF⟩ := smaller_bijection_at_coded_successor R M hCard hd
  have hβd : R β d := by
    have hDo := CodedOrdinal.member R M ha hd
    have hβk := CodedOrdinal.eq_or_mem_of_sub R M hβInit.1 hk hβ
    exact hβk.elim (fun eq => eq.symm ▸ hkd) (fun hmem => hDo.1 β k hmem hkd)
  exact hZ.2 (e.map β) ((e.mem_iff _ _).2 hβd)
    ⟨e.map F,e.codedBijection_map R M S N hF⟩

include M N in
theorem EndExtension.succCardAt_of_measured_noNewSubsets {n} (bound k a U : Fin n)
    (env : Fin n → A)
    (hCard : realize R (succCardAt bound k a) env)
    (hU : realize R (measureAt k U) env)
    (hNoNew : NoNewSubsetsAt R S e (env k)) :
    realize S (succCardAt bound k a) (e.map ∘ env) := by
  exact (realize_succCardAt_internal S N bound k a (e.map ∘ env)).2
    (e.codedSuccessorCard_of_measured_noNewSubsets R M S N
      ((realize_succCardAt_internal R M bound k a env).1 hCard)
      ((realize_measure R M k U env).1 hU) hNoNew)

#print axioms EndExtension.noNewSquare_at_measured_index
#print axioms EndExtension.codedSuccessorCard_of_measured_noNewSubsets
#print axioms EndExtension.succCardAt_of_measured_noNewSubsets
end KaragilaYuan.SyntacticForcingModel.InternalZF
