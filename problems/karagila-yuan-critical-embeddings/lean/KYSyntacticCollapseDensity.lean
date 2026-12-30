import KYSyntacticCollapsePool
import KYSyntacticInitialNoninjection

/-! The two density lemmas for the actual preparatory collapse in an
arbitrary model. Extension adds a single ordered pair to the old graph,
and its size stays small via the measured index's coded square. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure)
open PriorEastonStages (succCardAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1350000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

noncomputable def codedInsert (p z : A) : A :=
  union R M p (single R M z)

theorem mem_codedInsert (p z x : A) : R x (codedInsert R M p z) ↔ R x p ∨ x=z := by
  rw [codedInsert,mem_union R M,mem_single R M]

def InsertTag (p I z l r x t : A) : Prop :=
  (R x p ∧ ∃ v, ordEdge R M I x v ∧ t=pair R M l v) ∨
    (x=z ∧ t=pair R M r r)

def insertTagAt {n} (p I z l r x t : Fin n) : Formula n :=
  Axioms.disj ((Formula.mem x p).and
    (.ex ((pairMemAt I.succ x.succ 0).and (pairAt t.succ l.succ 0))))
    ((Formula.eq x z).and (pairAt t r r))

theorem realize_insertTagAt {n} (p I z l r x t : Fin n) (env : Fin n → A) :
    realize R (insertTagAt p I z l r x t) env ↔
      InsertTag R M (env p) (env I) (env z) (env l) (env r) (env x) (env t) := by
  simp only [insertTagAt,InsertTag,ordEdge,realize,Axioms.realize_disj,
    realize_pairAt_any R M,realize_pairMemAt_any R M]
  rfl

theorem coded_injection_insert {p I z l r K : A} (hI : CodedInjection R M p K I)
    (hl : R l K) (hr : R r K) (hne : l≠r) (hz : ¬ R z p) :
    ∃ H, CodedInjection R M (codedInsert R M p z) (product R M K K) H := by
  let φ : Formula 6 := .ex (.ex ((pairAt 2 1 0).and (insertTagAt 3 4 5 6 7 1 0)))
  have hφ : Def R (fun g => ∃ x t, g=pair R M x t ∧ InsertTag R M p I z l r x t) :=
    ⟨5,φ,![p,I,z,l,r],by
      intro g
      simp only [φ,realize,realize_pairAt_any R M,realize_insertTagAt R M]
      rfl⟩
  obtain ⟨H,hH,hEnt⟩ := owned_graph_trace R M (codedInsert R M p z) (product R M K K) _ hφ
  refine ⟨H,CodedInjection.of_trace R M hH hEnt ?_ ?_ ?_⟩
  · intro x hx
    rcases (mem_codedInsert R M _ _ _).1 hx with hx|rfl
    · obtain ⟨v,hv,e⟩ := hI.total x hx
      exact ⟨_,(pair_mem_product R M _ _ _ _).2 ⟨hl,hv⟩,Or.inl ⟨hx,v,e,rfl⟩⟩
    · exact ⟨_,(pair_mem_product R M _ _ _ _).2 ⟨hr,hr⟩,Or.inr ⟨rfl,rfl⟩⟩
  · rintro x a b _ _ _ (⟨hx,v,ex,ea⟩|⟨ex,ea⟩) (⟨hy,w,ey,eb⟩|⟨ey,eb⟩)
    · exact ea.trans ((congrArg (pair R M l) (hI.single x v w ex ey)).trans eb.symm)
    · exact (hz (ey ▸ hx)).elim
    · exact (hz (ex ▸ hy)).elim
    · exact ea.trans eb.symm
  · rintro x y t _ _ _ (⟨_,v,hx,e₁⟩|⟨ex,e₁⟩) (⟨_,w,hy,e₂⟩|⟨ey,e₂⟩)
    · obtain ⟨_,rfl⟩ := pair_inj R M (e₁.symm.trans e₂)
      exact hI.one _ _ _ hx hy
    · exact (hne ((pair_inj R M (e₁.symm.trans e₂)).1)).elim
    · exact (hne ((pair_inj R M (e₂.symm.trans e₁)).1)).elim
    · exact ex.trans ey.symm

theorem CompleteMeasure.two_indices {K U : A} (hU : CompleteMeasure R M K U) :
    ∃ l r, R l K ∧ R r K ∧ l≠r := by
  obtain ⟨l,hl⟩ := (hU.proper.2 K hU.proper.1).2
  obtain ⟨V,hV,hVtrace⟩ := hU.nonprincipal l hl
  obtain ⟨r,hr⟩ := (hU.proper.2 V hV).2
  exact ⟨l,r,hl,((hVtrace r).1 hr).1,Ne.symm ((hVtrace r).1 hr).2⟩

def CodedCollapseDomain (p x : A) : Prop := ∃ y, ordEdge R M p x y

theorem coded_collapse_add_point {K U D B p x y : A}
    (hU : CompleteMeasure R M K U) (hK : CodedOrdinal R K)
    (hp : CodedCollapseCondition R M K D B p)
    (hx : R x D) (hy : R y B) (hFresh : ¬ CodedCollapseDomain R M p x) :
    CodedCollapseCondition R M K D B (codedInsert R M p (pair R M x y)) := by
  obtain ⟨I,hI⟩ := hp.small
  obtain ⟨l,r,hl,hr,hne⟩ := CompleteMeasure.two_indices R M hU
  obtain ⟨Sq,hSq⟩ := coded_square_of_completeMeasure R M hU hK
  have hFreshPair : ¬ R (pair R M x y) p := fun e => hFresh ⟨y,e⟩
  obtain ⟨G,hG⟩ := coded_injection_insert R M hI hl hr hne hFreshPair
  refine ⟨?_,?_,coded_compose R M hG hSq⟩
  · intro z hz
    rcases (mem_codedInsert R M _ _ _).1 hz with hpz|rfl
    · exact hp.bound z hpz
    · exact (pair_mem_product R M _ _ _ _).2 ⟨hx,hy⟩
  · intro a b c hb hc
    rcases (mem_codedInsert R M _ _ _).1 hb with hbP|eb <;>
      rcases (mem_codedInsert R M _ _ _).1 hc with hcP|ec
    · exact hp.functional a b c hbP hcP
    · obtain ⟨rfl,rfl⟩ := pair_inj R M ec
      exact (hFresh ⟨b,hbP⟩).elim
    · obtain ⟨rfl,rfl⟩ := pair_inj R M eb
      exact (hFresh ⟨c,hcP⟩).elim
    · exact (pair_inj R M (eb.trans ec.symm)).2

theorem coded_collapse_domain_injection {K D B p : A}
    (hp : CodedCollapseCondition R M K D B p)
    (hAll : ∀ x, R x D → CodedCollapseDomain R M p x) :
    ∃ F, CodedInjection R M D p F := by
  let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and (.ex (pairAt 1 2 0))))
  have hφ : Def R (fun z => ∃ x t, z=pair R M x t ∧ ∃ y, t=pair R M x y) :=
    ⟨0,φ,Fin.elim0,by intro z; simp only [φ,realize,realize_pairAt_any R M]; rfl⟩
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M D p _ hφ
  refine ⟨F,CodedInjection.of_trace R M hF hEnt ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨y,hxy⟩ := hAll x hx
    exact ⟨_,hxy,y,rfl⟩
  · rintro x y z _ hy hz ⟨v,rfl⟩ ⟨w,rfl⟩
    exact congrArg (pair R M x) (hp.functional _ _ _ hy hz)
  · rintro x y _ _ _ _ ⟨v,rfl⟩ ⟨w,eq⟩
    exact (pair_inj R M eq).1

theorem coded_collapse_fresh_domain {K D B p : A} (hD : CodedInitial R M D) (hKD : R K D)
    (hp : CodedCollapseCondition R M K D B p) :
    ∃ x, R x D ∧ ¬ CodedCollapseDomain R M p x := by
  classical
  by_contra hn
  have hall (x : A) (hx : R x D) : CodedCollapseDomain R M p x := by
    by_contra hNo
    exact hn ⟨x,hx,hNo⟩
  obtain ⟨F,hF⟩ := coded_collapse_domain_injection R M hp hall
  obtain ⟨I,hI⟩ := hp.small
  exact CodedInitial.no_injection_to_member R M hD hKD (coded_compose R M hF hI)

theorem coded_collapse_domain_dense {K U D B Q p x : A}
    (pool : CodedCollapsePool R M K D B Q)
    (hU : CompleteMeasure R M K U) (hK : CodedOrdinal R K)
    (hB : ∃ b, R b B) (hx : R x D) (hp : R p Q) :
    ∃ q, R q Q ∧ sub R p q ∧ ∃ b, ordEdge R M q x b := by
  classical
  by_cases h : CodedCollapseDomain R M p x
  · exact ⟨p,hp,fun _ h' => h',h⟩
  · obtain ⟨b,hb⟩ := hB
    let q := codedInsert R M p (pair R M x b)
    refine ⟨q,(pool q).2 (coded_collapse_add_point R M hU hK ((pool p).1 hp) hx hb h),?_,?_⟩
    · intro z hz
      exact (mem_codedInsert R M _ _ _).2 (Or.inl hz)
    · exact ⟨b,(mem_codedInsert R M _ _ _).2 (Or.inr rfl)⟩

theorem coded_collapse_range_dense {K U D B Q p b : A}
    (pool : CodedCollapsePool R M K D B Q)
    (hU : CompleteMeasure R M K U) (hD : CodedInitial R M D) (hKD : R K D)
    (hb : R b B) (hp : R p Q) :
    ∃ q, R q Q ∧ sub R p q ∧ ∃ x, ordEdge R M q x b := by
  have hK := CodedOrdinal.member R M hD.1 hKD
  obtain ⟨x,hx,hFresh⟩ := coded_collapse_fresh_domain R M hD hKD ((pool p).1 hp)
  let q := codedInsert R M p (pair R M x b)
  refine ⟨q,(pool q).2 (coded_collapse_add_point R M hU hK ((pool p).1 hp) hx hb hFresh),?_,?_⟩
  · intro z hz
    exact (mem_codedInsert R M _ _ _).2 (Or.inl hz)
  · exact ⟨x,(mem_codedInsert R M _ _ _).2 (Or.inr rfl)⟩

theorem coded_collapse_density_at_successor {K U D B Q bound : A}
    (pool : CodedCollapsePool R M K D B Q) (hU : CompleteMeasure R M K U)
    (hD : CodedSuccessorCard R M bound K D) (hB : ∃ b, R b B) :
    (∀ x, R x D → ∀ p, R p Q → ∃ q, R q Q ∧ sub R p q ∧
      ∃ b, ordEdge R M q x b) ∧
    (∀ b, R b B → ∀ p, R p Q → ∃ q, R q Q ∧ sub R p q ∧
      ∃ x, ordEdge R M q x b) :=
  ⟨fun _ hx _ hp => coded_collapse_domain_dense R M pool hU
      (CodedOrdinal.member R M hD.2.1.1 hD.2.2.1) hB hx hp,
    fun _ hb _ hp => coded_collapse_range_dense R M pool hU hD.2.1 hD.2.2.1 hb hp⟩

#print axioms coded_collapse_domain_dense
#print axioms coded_collapse_range_dense
#print axioms coded_collapse_density_at_successor
end KaragilaYuan.SyntacticForcingModel.InternalZF
