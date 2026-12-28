import KYOriginal33BucketFinite
import KYSyntacticInternalOrderType

namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel ZFSyntax GroundHS GroundDischarge
open UltrapowerSentence (boundedEx)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def FirstLabels (D F B L : A) : Prop :=
  ∀ i, R i L ↔ ∃ x, R x B ∧ LeastIndex R M D F x i

def LabelOrder (L O : A) : Prop :=
  ∀ p, R p O ↔ ∃ i j, R i L ∧ R j L ∧ R i j ∧ p=pair R M i j

def FiniteLabelRank (D F B x n : A) : Prop :=
  ∃ i L O C G, LeastIndex R M D F x i ∧ FirstLabels R M D F B L ∧
    LabelOrder R M L O ∧ InternalOrderIso R M L O C G ∧ ordEdge R M G i n

def firstLabelsAt {n} (D F B L : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 L.succ)
    (boundedEx B.succ (leastIndexAt D.succ.succ F.succ.succ 0 1)))

theorem realize_firstLabelsAt {n} (D F B L : Fin n) (env : Fin n → A) :
    realize R (firstLabelsAt D F B L) env ↔ FirstLabels R M (env D) (env F) (env B) (env L) := by
  simp only [firstLabelsAt,Axioms.realize_all,Axioms.realize_equiv,FirstLabels,
    realize,realize_model_boundedEx R,realize_leastIndexAt R M]
  rfl

def labelOrderAt {n} (L O : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 O.succ)
    (boundedEx L.succ (boundedEx L.succ.succ ((Formula.mem 1 0).and (pairAt 2 1 0)))))

theorem realize_labelOrderAt {n} (L O : Fin n) (env : Fin n → A) :
    realize R (labelOrderAt L O) env ↔ LabelOrder R M (env L) (env O) := by
  simp only [labelOrderAt,Axioms.realize_all,Axioms.realize_equiv,LabelOrder,realize,
    realize_model_boundedEx R,realize_pairAt_any R M]
  apply forall_congr'
  intro p
  apply iff_congr Iff.rfl
  change (∃ i, R i (env L) ∧ ∃ j, R j (env L) ∧ R i j ∧ p=pair R M i j) ↔ _
  constructor
  · rintro ⟨i,hi,j,hj,hij,h⟩; exact ⟨i,j,hi,hj,hij,h⟩
  · rintro ⟨i,j,hi,hj,hij,h⟩; exact ⟨i,hi,j,hj,hij,h⟩

def finiteLabelRankAt {n} (D F B x k : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.ex
    ((leastIndexAt D.succ.succ.succ.succ.succ F.succ.succ.succ.succ.succ x.succ.succ.succ.succ.succ 4).and
      ((firstLabelsAt D.succ.succ.succ.succ.succ F.succ.succ.succ.succ.succ B.succ.succ.succ.succ.succ 3).and
        ((labelOrderAt 3 2).and ((internalIsoAt 3 2 1 0).and (pairMemAt 0 4 k.succ.succ.succ.succ.succ)))))))))

theorem realize_finiteLabelRankAt {n} (D F B x k : Fin n) (env : Fin n → A) :
    realize R (finiteLabelRankAt D F B x k) env ↔
      FiniteLabelRank R M (env D) (env F) (env B) (env x) (env k) := by
  simp only [finiteLabelRankAt,FiniteLabelRank,realize,realize_leastIndexAt R M,
    realize_firstLabelsAt R M,realize_labelOrderAt R M,realize_internalIsoAt R M,realize_pairMemAt_any R M]
  rfl

theorem exists_label_order (D F B : A) : ∃ L O, FirstLabels R M D F B L ∧ LabelOrder R M L O := by
  let ψ : Def R (fun i => ∃ x, R x B ∧ LeastIndex R M D F x i) :=
    ⟨3,boundedEx 1 (leastIndexAt 3 4 0 1),![B,D,F],fun i => by
      simp only [realize_model_boundedEx R,realize_leastIndexAt R M]; rfl⟩
  let L := sep R M D ψ
  have hL : FirstLabels R M D F B L := by
    intro i
    exact (mem_sep R M D ψ i).trans
      ⟨And.right,fun ⟨x,hx,hi⟩ => ⟨hi.1,x,hx,hi⟩⟩
  let ψ' : Def R (fun p => ∃ i j, p=pair R M i j ∧ R i j) :=
    ⟨0,.ex (.ex ((pairAt 2 1 0).and (.mem 1 0))),Fin.elim0,fun p => by
      simp only [realize,realize_pairAt_any R M]; rfl⟩
  let O := sep R M (product R M L L) ψ'
  refine ⟨L,O,hL,fun p => (mem_sep R M _ ψ' p).trans ?_⟩
  constructor
  · rintro ⟨h,i,j,rfl,hij⟩
    exact ⟨i,j,((pair_mem_product R M L L i j).1 h).1,
      ((pair_mem_product R M L L i j).1 h).2,hij,rfl⟩
  · rintro ⟨i,j,hi,hj,hij,rfl⟩
    exact ⟨(pair_mem_product R M L L i j).2 ⟨hi,hj⟩,i,j,rfl,hij⟩

theorem LabelOrder.edge {L O i j : A} (h : LabelOrder R M L O) :
    ordEdge R M O i j ↔ R i L ∧ R j L ∧ R i j := by
  change R (pair R M i j) O ↔ _
  rw [h]
  constructor
  · rintro ⟨i',j',hi,hj,hij,e⟩
    obtain ⟨rfl,rfl⟩ := pair_inj R M e
    exact ⟨hi,hj,hij⟩
  · rintro ⟨hi,hj,hij⟩
    exact ⟨i,j,hi,hj,hij,rfl⟩

theorem LabelOrder.wf {L O : A} (h : LabelOrder R M L O) :
    SetWF R L (ordEdge R M O) := by
  intro X hX hne
  obtain ⟨i,hi,hm⟩ := membership_setWF R M L X hX hne
  exact ⟨i,hi,fun j hj e => hm j hj ((LabelOrder.edge R M h).1 e).2.2⟩

theorem finite_label_rank_one {D F B n x y : A}
    (hD : CodedOrdinal R D)
    (single : ∀ i x y, ordEdge R M F i x → ordEdge R M F i y → x=y)
    (hx : R x B) (hy : R y B)
    (rx : FiniteLabelRank R M D F B x n) (ry : FiniteLabelRank R M D F B y n) : x=y := by
  obtain ⟨i,L,O,C,G,hi,hL,hO,ig,rx⟩ := rx
  obtain ⟨j,L',O',C',G',hj,hL',hO',ig',ry⟩ := ry
  have eL := ext R M L' L (fun p => (hL' p).trans (hL p).symm)
  subst L'
  have eO := ext R M O' O (fun p => (hO' p).trans (hO p).symm)
  subst O'
  have hiL := (hL i).2 ⟨x,hx,hi⟩
  have hjL := (hL j).2 ⟨y,hy,hj⟩
  obtain ⟨w,hw,hjw⟩ := ig.total j hjL
  have ew := internal_isos_agree R M (LabelOrder.wf R M hO) ig ig' j hjL w n hjw ry
  have ry' : ordEdge R M G j n := ew ▸ hjw
  rcases hD.2 i j hi.1 hj.1 with e|lt|gt
  · exact single j x y (e ▸ hi.2.1) hj.2.1
  · exact (InternalOmega.not_self R M n ((ig.order i j n n rx ry').2
      ((LabelOrder.edge R M hO).2 ⟨hiL,hjL,lt⟩))).elim
  · exact (InternalOmega.not_self R M n ((ig.order j i n n ry' rx).2
      ((LabelOrder.edge R M hO).2 ⟨hjL,hiL,gt⟩))).elim

theorem exists_finite_label_rank {D F B x : A}
    (hD : CodedOrdinal R D)
    (single : ∀ i x y, ordEdge R M F i x → ordEdge R M F i y → x=y)
    (onto : ∀ x, R x B → ∃ i, R i D ∧ ordEdge R M F i x)
    (noω : ¬∃ f, CodedInjection R M (InternalOmega.omega R M) B f)
    (hx : R x B) :
    ∃ n, R n (InternalOmega.omega R M) ∧ FiniteLabelRank R M D F B x n := by
  obtain ⟨L,O,hL,hO⟩ := exists_label_order R M D F B
  have hLD : sub R L D := by
    intro i hi
    obtain ⟨_,_,he⟩ := (hL i).1 hi
    exact he.1
  have lin : OrderLinear R M L O := by
    intro a b ha hb
    rcases hD.2 a b (hLD a ha) (hLD b hb) with e|lt|gt
    · exact .inl e
    · exact .inr (.inl ((LabelOrder.edge R M hO).2 ⟨ha,hb,lt⟩))
    · exact .inr (.inr ((LabelOrder.edge R M hO).2 ⟨hb,ha,gt⟩))
  obtain ⟨C,G,ig⟩ := internal_orderType_exists R M (LabelOrder.wf R M hO) lin
  have oC : CodedOrdinal R C := ⟨ig.target_transitive,internal_orderType_target_linear R M lin ig⟩
  obtain ⟨i,hi⟩ := leastIndex_exists R M hD.2 (onto x hx)
  obtain ⟨n,hn,hin⟩ := ig.total i ((hL i).2 ⟨x,hx,hi⟩)
  refine ⟨n,?_,i,L,O,C,G,hi,hL,hO,ig,hin⟩
  by_contra nω
  let P i y := LeastIndex R M D F y i
  let ψ : Def R (fun p => ∃ i y, p=pair R M i y ∧ P i y) :=
    ⟨2,.ex (.ex ((pairAt 2 1 0).and (leastIndexAt 3 4 0 1))),![D,F],fun p => by
      simp only [P,realize,realize_pairAt_any R M,realize_leastIndexAt R M]; rfl⟩
  obtain ⟨J,hJ,ent⟩ := owned_graph_trace R M L B P ψ
  have hInj := CodedInjection.of_trace R M hJ ent (fun j hj => (hL j).1 hj)
    (fun _ _ _ _ _ _ a b => single _ _ _ a.2.1 b.2.1)
    (fun _ _ _ _ _ _ a b => leastIndex_unique R M a b)
  have ig' : CodedInjection R M L C G := by
    refine ⟨ig.total,ig.entries,ig.single,?_⟩
    intro a b j ha hb
    have haL := (ig.edge_read R M ha).1
    have hbL := (ig.edge_read R M hb).1
    rcases lin a b haL hbL with e|lt|gt
    · exact e
    · exact (InternalOmega.not_self R M j ((ig.order a b j j ha hb).2 lt)).elim
    · exact (InternalOmega.not_self R M j ((ig.order b a j j hb ha).2 gt)).elim
  obtain ⟨K,hK⟩ := coded_inverse_onto_window R M ig' ig.onto
  have subωn : sub R (InternalOmega.omega R M) n :=
    CodedOrdinal.sub_of_not_mem R M (NativeTarski.coded_omega R M) (CodedOrdinal.member R M oC hn) nω
  obtain ⟨f,hf⟩ := coded_inclusion R M (show sub R (InternalOmega.omega R M) C from
    fun a ha => oC.1 a n (subωn _ ha) hn)
  obtain ⟨g,hg⟩ := coded_compose R M hf hK
  exact noω (coded_compose R M hg hInj)

#print axioms exists_finite_label_rank
#print axioms finite_label_rank_one
end KaragilaYuan.SyntacticForcingModel.InternalZF
