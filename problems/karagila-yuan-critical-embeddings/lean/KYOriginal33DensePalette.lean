import KYOriginal33PaletteRun
import KYOriginal33DecidingCardinal
import KYPortableTailProjection

/-! One omitted ordinal and an actual ground-owned palette with a dense
selection of its head decisions at each input. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.Palette
open InternalLos KYGroundModel ZFSyntax GroundHS GroundDischarge InternalSeed
open KYGroundModel.PortableMeasure (NamedChoice)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1750000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "E" => InternalSeed.Edge R M

def requestAt {n} (J h i k : Fin n) : Formula n :=
 .ex ((pairAt 0 h.succ i.succ).and (pairMemAt J.succ 0 k.succ))

theorem realize_requestAt {n} (J h i k : Fin n) (ρ : Fin n → A) :
    realize R (requestAt J h i k) ρ ↔ E (ρ J) (pair R M (ρ h) (ρ i)) (ρ k) := by
  simp only [requestAt,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,InternalSeed.Edge]
  exact ⟨fun ⟨_,eq,h⟩ => eq ▸ h,fun h => ⟨_,rfl,h⟩⟩

def decisionsAt {n} (G r t i y : Fin n) : Formula n :=
  .ex ((InternalAtomic.PortableTail.factorUnionAt 0 r.succ t.succ).and
    (requestAt G.succ 0 i.succ y.succ))

theorem realize_decisionsAt {n} (G r t i y : Fin n) (ρ : Fin n → A) :
    realize R (decisionsAt G r t i y) ρ ↔
      E (ρ G) (pair R M (union R M (ρ r) (ρ t)) (ρ i)) (ρ y) := by
  simp only [decisionsAt,realize,InternalAtomic.PortableTail.realize_factorUnionAt R M,
    realize_requestAt R M]
  exact ⟨fun ⟨_,eq,h⟩ => eq ▸ h,fun h => ⟨_,rfl,h⟩⟩

def headResponseAt {n} (J G h₀ k s r y : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.imp
    ((requestAt J.succ.succ 1 0 k.succ.succ).and (subAt h₀.succ.succ 1))
    ((subAt 1 r.succ.succ).and
      (decisionsAt G.succ.succ r.succ.succ s.succ.succ 0 y.succ.succ))))

def HeadResponse (J G h₀ k s r y : A) : Prop :=
  ∀ h i, E J (pair R M h i) k → sub R h₀ h →
    sub R h r ∧ E G (pair R M (union R M r s) i) y

theorem realize_headResponseAt {n} (J G h₀ k s r y : Fin n) (ρ : Fin n → A) :
    realize R (headResponseAt J G h₀ k s r y) ρ ↔
      HeadResponse R M (ρ J) (ρ G) (ρ h₀) (ρ k) (ρ s) (ρ r) (ρ y) := by
  simp only [headResponseAt,HeadResponse,Axioms.realize_all,Axioms.realize_imp,
    realize,realize_requestAt R M,realize_subAt R,realize_decisionsAt R M]
  exact ⟨fun p h i a b => p h i ⟨a,b⟩,fun p h i q => p h i q.1 q.2⟩

def tripleAt {n} (q s r y : Fin n) : Formula n :=
  .ex ((pairAt q.succ s.succ 0).and (pairAt 0 r.succ y.succ))

theorem realize_tripleAt {n} (q s r y : Fin n) (ρ : Fin n → A) :
    realize R (tripleAt q s r y) ρ ↔ ρ q = pair R M (ρ s) (pair R M (ρ r) (ρ y)) := by
  simp only [tripleAt,realize,realize_pairAt_any R M]
  exact ⟨fun ⟨_,eq,e⟩ => e ▸ eq,fun h => ⟨_,h,rfl⟩⟩

def replyFormula : Formula 5 :=
  .ex (.ex (.ex ((tripleAt 3 2 1 0).and (headResponseAt 5 6 7 4 2 1 0))))

theorem realize_replyFormula (J G h₀ k q : A) :
    BinaryDecision R replyFormula ![J,G,h₀] k q ↔
      ∃ s r y, q=pair R M s (pair R M r y) ∧ HeadResponse R M J G h₀ k s r y := by
  simp only [BinaryDecision,replyFormula,realize,realize_tripleAt R M,realize_headResponseAt R M]
  rfl

theorem exists_palette_value_graph {F γ T H α : A}
    (hF : FunctionCode R M F γ (product R M T (product R M H α))) :
    ∃ P, (∀ k y, E P k y ↔ ∃ s r, E F k (pair R M s (pair R M r y))) ∧
        (∀ k y z, E P k y → E P k z → y=z) := by
  let test (k y : A) := ∃ q s r, E F k q ∧ q=pair R M s (pair R M r y)
  let ψ : Def R (fun w => ∃ k y, w=pair R M k y ∧ test k y) := by
    refine ⟨1,.ex (.ex ((pairAt 2 1 0).and (.ex (.ex (.ex
      ((pairMemAt 6 4 2).and (tripleAt 2 1 0 3))))))),![F],fun w => ?_⟩
    simp only [realize,realize_pairAt_any R M,realize_pairMemAt_any R M,
      realize_tripleAt R M,test,InternalSeed.Edge]
    rfl
  obtain ⟨P,hP,_⟩ := owned_graph_trace R M γ α test ψ
  have hRead (k y : A) : E P k y ↔ ∃ s r, E F k (pair R M s (pair R M r y)) := by
    refine (hP k y).trans ⟨?_,?_⟩
    · rintro ⟨_,_,q,s,r,hq,rfl⟩
      exact ⟨s,r,hq⟩
    · rintro ⟨s,r,he⟩
      obtain ⟨hk,hU⟩ := history_edge_typed R M hF he
      exact ⟨hk,((pair_mem_product R M H α r y).1
        ((pair_mem_product R M T (product R M H α) s _).1 hU).2).2,_,s,r,he,rfl⟩
  refine ⟨P,hRead,fun k y z hy hz => ?_⟩
  obtain ⟨s,r,hy⟩ := (hRead _ _).1 hy
  obtain ⟨s',r',hz⟩ := (hRead _ _).1 hz
  exact (pair_inj R M (pair_inj R M (hF.single _ _ _ hy hz)).2).2

/-- The request injection enumerates the entire head×β, allowing gaps.
Coded transfinite recursion produces a tail below every selected one,
a missing ordinal, and an owned graph of potential values. -/
theorem exists_omitting_dense_palette
    (AC : NamedChoice R M) {floor γ H T β α J G h₀ t₀ : A}
    (ofloor : CodedOrdinal R floor) (hγ : R γ floor) (hφα : floor=α ∨ R floor α)
    (hα : CodedInitial R M α) (nonempty : ∃ y, R y α)
    (hH : R h₀ H) (hT : R t₀ T) (closed : CodedPrefixClosure R M floor T)
    (requests : CodedInjection R M (product R M H β) γ J)
    (decide : ∀ h i t, R h H → R i β → R t T → sub R h₀ h → sub R t₀ t →
      ∃ r s y, R r H ∧ R s T ∧ R y α ∧ sub R h r ∧ sub R t s ∧
        E G (pair R M (union R M r s) i) y) :
    ∃ F P t missing, FunctionCode R M F γ (product R M T (product R M H α)) ∧
      R t T ∧ sub R t₀ t ∧ R missing α ∧ (∀ k, ¬ E P k missing) ∧
      ∀ h i, R h H → R i β → sub R h₀ h →
        ∃ r s y k, R r H ∧ R s T ∧ R y α ∧ R k γ ∧
          sub R h r ∧ sub R s t ∧ E G (pair R M (union R M r s) i) y ∧
          E F k (pair R M s (pair R M r y)) ∧ E P k y := by
  have next (k t : A) (hk : R k γ) (ht : R t T) (hAt : sub R t₀ t) :
      ∃ s x, R s T ∧ R x (product R M H α) ∧ sub R t s ∧
        BinaryDecision R replyFormula ![J,G,h₀] k (pair R M s x) := by
    by_cases yes : ∃ h i, E J (pair R M h i) k ∧ sub R h₀ h
    · obtain ⟨h,i,hRequest,hh⟩ := yes
      obtain ⟨hhH,hi⟩ := (pair_mem_product R M H β h i).1 (requests.read R M hRequest).1
      obtain ⟨r,s,y,hr,hs,hy,hR,hS,hDec⟩ := decide h i t hhH hi ht hh hAt
      refine ⟨s,pair R M r y,hs,(pair_mem_product R M H α r y).2 ⟨hr,hy⟩,hS,
        (realize_replyFormula R M J G h₀ k _).2 ⟨s,r,y,rfl,?_⟩⟩
      intro h' i' hReq _
      obtain ⟨a,b⟩ := pair_inj R M (requests.one _ _ _ hRequest hReq)
      subst h' i'
      exact ⟨hR,hDec⟩
    · obtain ⟨y,hy⟩ := nonempty
      exact ⟨t,pair R M h₀ y,ht,(pair_mem_product R M H α h₀ y).2 ⟨hH,hy⟩,
        fun _ h => h,(realize_replyFormula R M J G h₀ k _).2
          ⟨t,h₀,y,rfl,fun h i e h' => (yes ⟨h,i,e,h'⟩).elim⟩⟩
  obtain ⟨F,t,hF,ht,hAt,hRec⟩ :=
    exists_tagged_descent R M replyFormula ![J,G,h₀] AC ofloor hγ hT closed next
  obtain ⟨P,hP,hSingle⟩ := exists_palette_value_graph R M hF
  have hγα : R γ α := hφα.elim (fun e => e ▸ hγ) (fun ha => hα.1.1 γ floor hγ ha)
  have hγOrd := CodedOrdinal.member R M ofloor hγ
  obtain ⟨missing,homit,hOmit⟩ : ∃ y, R y α ∧ ∀ k, ¬ E P k y := by
    by_contra! h
    obtain ⟨I,hI⟩ := coded_inclusion R M (show sub R γ γ from fun _ h => h)
    apply no_small_decider_cover R M hγOrd hα hγα hI hSingle
    intro y hy
    obtain ⟨k,he⟩ := h y hy
    obtain ⟨s,r,he'⟩ := (hP k y).1 he
    exact ⟨k,(history_edge_typed R M hF he').1,he⟩
  refine ⟨F,P,t,missing,hF,ht,hAt,homit,hOmit,fun h i hh hi hA => ?_⟩
  obtain ⟨k,hk,he⟩ := requests.total (pair R M h i) ((pair_mem_product R M H β h i).2 ⟨hh,hi⟩)
  obtain ⟨q,_,hq⟩ := hF.total k hk
  obtain ⟨s,x,e,hs,hx,hsT,hDec⟩ := hRec k q hq
  obtain ⟨s',r,y,e',hReply⟩ := (realize_replyFormula R M J G h₀ k q).1 hDec
  obtain ⟨et,ex⟩ := pair_inj R M (e.symm.trans e')
  subst s' x
  have hy := (pair_mem_product R M H α r y).1 hx
  exact ⟨r,s,y,k,hy.1,hs,hy.2,hk,(hReply h i he hA).1,hsT,(hReply h i he hA).2,
    e ▸ hq,(hP k y).2 ⟨s,r,e ▸ hq⟩⟩

#print axioms exists_palette_value_graph
#print axioms exists_omitting_dense_palette
end KaragilaYuan.SyntacticForcingModel.InternalZF.Palette
