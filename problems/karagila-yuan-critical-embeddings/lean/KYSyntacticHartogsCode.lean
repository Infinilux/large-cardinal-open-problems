import KYSyntacticInitialNoninjection

/-! Exact finite syntax for owned well-order codes, and transport of
a coded ordinal order to the actual image of an injection. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open UltrapowerSentence (boundedAll boundedEx)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1250000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def setOrderWFAt {n} (d rel : Fin n) : Formula n :=
  Axioms.all (Axioms.imp
    ((subAt 0 d.succ).and (.ex (.mem 0 1)))
    (boundedEx 0 (boundedAll 1 (.not (pairMemAt rel.succ.succ.succ 0 1)))))

theorem realize_setOrderWFAt {n} (d rel : Fin n) (env : Fin n → A) :
    realize R (setOrderWFAt d rel) env ↔ SetWF R (env d) (ordEdge R M (env rel)) := by
  simp only [setOrderWFAt,SetWF,ordEdge,realize_model_boundedAll R,realize_model_boundedEx R,
    realize_subAt R,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairMemAt_any R M]
  exact ⟨fun h C hs hn => h C ⟨hs,hn⟩,fun h C p => h C p.1 p.2⟩

def orderLinearAt {n} (d rel : Fin n) : Formula n :=
  boundedAll d (boundedAll d.succ (Axioms.disj (.eq 1 0)
    (Axioms.disj (pairMemAt rel.succ.succ 1 0) (pairMemAt rel.succ.succ 0 1))))

theorem realize_orderLinearAt {n} (d rel : Fin n) (env : Fin n → A) :
    realize R (orderLinearAt d rel) env ↔ OrderLinear R M (env d) (env rel) := by
  simp only [orderLinearAt,OrderLinear,ordEdge,realize_model_boundedAll R,realize,
    Axioms.realize_disj,realize_pairMemAt_any R M]
  exact ⟨fun h x y hx hy => h x hx y hy,fun h x hx y hy => h x y hx hy⟩

private def ordinalPullAt {n} (x y G : Fin n) : Formula n :=
  .ex (.ex ((pairMemAt G.succ.succ x.succ.succ 1).and
    ((pairMemAt G.succ.succ y.succ.succ 0).and (.mem 1 0))))

private def OrdinalPull (G x y : A) : Prop :=
  ∃ a b, ordEdge R M G x a ∧ ordEdge R M G y b ∧ R a b

private theorem realize_ordinalPullAt {n} (x y G : Fin n) (env : Fin n → A) :
    realize R (ordinalPullAt x y G) env ↔ OrdinalPull R M (env G) (env x) (env y) := by
  simp only [ordinalPullAt,OrdinalPull,ordEdge,realize,realize_pairMemAt_any R M]
  rfl

theorem coded_injection_realizes_ordinalType {K β F : A} (hβ : CodedOrdinal R β)
    (hF : CodedInjection R M β K F) :
    ∃ d rel G, sub R d K ∧ sub R rel (product R M d d) ∧
      SetWF R d (ordEdge R M rel) ∧ OrderLinear R M d rel ∧
      InternalOrderIso R M d rel β G := by
  obtain ⟨d,hd,hTo⟩ := coded_image_bijection R M hF
  obtain ⟨G,hG⟩ := coded_inverse_bijection R M hTo
  let φ : Formula 2 := .ex (.ex ((pairAt 2 1 0).and (ordinalPullAt 1 0 3)))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ OrdinalPull R M G x y) :=
    ⟨1,φ,![G],by
      intro p
      simp only [φ,realize,realize_pairAt_any R M,realize_ordinalPullAt R M]
      rfl⟩
  obtain ⟨rel,hRel,hEntries⟩ := owned_graph_trace R M d d _ hφ
  have hBound : sub R rel (product R M d d) := by
    intro p hp
    exact (mem_product R M _ _ _).2 (hEntries p hp)
  have hOrd (x y a b : A) (ea : ordEdge R M G x a) (eb : ordEdge R M G y b) :
      R a b ↔ ordEdge R M rel x y := by
    constructor
    · intro h
      exact (hRel _ _).2 ⟨(hG.toCodedInjection.read R M ea).1,
        (hG.toCodedInjection.read R M eb).1,a,b,ea,eb,h⟩
    · intro h
      obtain ⟨_,_,a',b',ea',eb',h'⟩ := (hRel _ _).1 h
      have heA := hG.single x a' a ea' ea
      have heB := hG.single y b' b eb' eb
      exact heA ▸ heB ▸ h'
  have hLin : OrderLinear R M d rel := by
    intro x y hx hy
    obtain ⟨a,ha,ea⟩ := hG.total x hx
    obtain ⟨b,hb,eb⟩ := hG.total y hy
    rcases hβ.2 a b ha hb with e|e|e
    · exact Or.inl (hG.one x y b (e ▸ ea) eb)
    · exact Or.inr (Or.inl ((hOrd x y a b ea eb).1 e))
    · exact Or.inr (Or.inr ((hOrd y x b a eb ea).1 e))
  have hWF : SetWF R d (ordEdge R M rel) := by
    intro S _ hNon
    let ψ : Formula 3 := .ex ((Formula.mem 0 2).and (pairMemAt 3 0 1))
    have hψ : Def R (fun a => ∃ x, R x S ∧ ordEdge R M G x a) :=
      ⟨2,ψ,![S,G],by
        intro a
        simp only [ψ,ordEdge,realize,realize_pairMemAt_any R M]
        rfl⟩
    obtain ⟨T,hT⟩ := sepExists R M β hψ
    obtain ⟨x,hx⟩ := hNon
    have hxD : R x d := ‹sub R S d› x hx
    obtain ⟨a,ha,ea⟩ := hG.total x hxD
    obtain ⟨b,hb,hmin⟩ := membership_setWF R M β T (fun a ht => ((hT a).1 ht).1)
      ⟨a,(hT a).2 ⟨ha,x,hx,ea⟩⟩
    obtain ⟨_,y,hy,ey⟩ := (hT b).1 hb
    refine ⟨y,hy,fun z hz hZY => ?_⟩
    obtain ⟨c,hc,ez⟩ := hG.total z (‹sub R S d› z hz)
    exact hmin c ((hT c).2 ⟨hc,z,hz,ez⟩) ((hOrd z y c b ez ey).2 hZY)
  exact ⟨d,rel,G,hd,hBound,hWF,hLin,
    ⟨hβ.1,hG.total,hG.entries,hG.single,hG.onto,hOrd⟩⟩

#print axioms realize_setOrderWFAt
#print axioms coded_injection_realizes_ordinalType
end KaragilaYuan.SyntacticForcingModel.InternalZF
