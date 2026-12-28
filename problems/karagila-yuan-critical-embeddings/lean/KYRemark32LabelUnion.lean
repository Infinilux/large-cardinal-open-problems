import KYRemark32LabelSelection
import KYRemark32SupportTable

/-! Taking the first occurrence of each row key gives an actual
ground-owned injection of the union into the product of the index
ordinal and a common size bound.  This proves the literal stabilizer
intersection property for all short owned families of labels. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalAtomic.Remark32 (CommonSupportOfLength)
open KYGroundModel.PortableMeasure (NamedChoice)
open KYGroundModel.UltrapowerSentence (boundedAll)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1350000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "E" => InternalSeed.Edge R M

private def labelAppearsAt {n} (F i z : Fin n) : Formula n :=
  .ex ((pairMemAt F.succ i.succ 0).and (.mem z.succ 0))

private theorem realize_labelAppearsAt {n} (F i z : Fin n) (ρ : Fin n → A) :
    realize R (labelAppearsAt F i z) ρ ↔ Appears R M (ρ F) (ρ i) (ρ z) := by
  simp only [labelAppearsAt,realize,Appears,InternalSeed.Edge,realize_pairMemAt_any R M]
  rfl

private def labelEarliestAt {n} (F i z : Fin n) : Formula n :=
  (labelAppearsAt F i z).and (boundedAll i (.not (labelAppearsAt F.succ 0 z.succ)))

private theorem realize_labelEarliestAt {n} (F i z : Fin n) (ρ : Fin n → A) :
    realize R (labelEarliestAt F i z) ρ ↔ Earliest R M (ρ F) (ρ i) (ρ z) := by
  simp only [labelEarliestAt,realize,realize_model_boundedAll R,realize_labelAppearsAt R M,Earliest]
  rfl

private def labelUnionIndexAt {n} (F G Sq z k : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex
    ((labelEarliestAt F.succ.succ.succ.succ 3 z.succ.succ.succ.succ).and
      ((pairMemAt G.succ.succ.succ.succ 3 2).and
        ((pairMemAt 2 z.succ.succ.succ.succ 1).and
          ((pairAt 0 3 1).and (pairMemAt Sq.succ.succ.succ.succ 0 k.succ.succ.succ.succ))))))))

private theorem realize_labelUnionIndexAt {n} (F G Sq z k : Fin n) (ρ : Fin n → A) :
    realize R (labelUnionIndexAt F G Sq z k) ρ ↔
      SliceGraphic R M (ρ F) (ρ G) (ρ Sq) (ρ z) (ρ k) := by
  simp only [labelUnionIndexAt,realize,SliceGraphic,InternalSeed.Edge,
    realize_labelEarliestAt R M,realize_pairMemAt_any R M,realize_pairAt_any R M]
  constructor
  · rintro ⟨i,J,b,c,hI,hG,hJ,hc,hSq⟩
    exact ⟨i,J,b,hI,hG,hJ,hc ▸ hSq⟩
  · rintro ⟨i,J,b,hI,hG,hJ,hSq⟩
    exact ⟨i,J,b,_,hI,hG,hJ,rfl,hSq⟩

theorem union_short_label_injections {μ F I U B G Sq b η : A}
    (hμ : CodedOrdinal R μ) (hF : FunctionCode R M F μ I)
    (hU : HistoryUnion R M F U)
    (hG : FunctionCode R M G μ B) (hChoose : ∀ i J, E G i J → SupportInjection R M F b i J)
    (hSq : CodedInjection R M (product R M μ b) η Sq) :
    ∃ J, CodedInjection R M U η J := by
  let Φ : Def R (fun x => ∃ z k, x=pair R M z k ∧ SliceGraphic R M F G Sq z k) :=
    ⟨3,.ex (.ex ((pairAt 2 1 0).and (labelUnionIndexAt 3 4 5 1 0))),![F,G,Sq],fun x => by
      simp only [realize,realize_pairAt_any R M,realize_labelUnionIndexAt R M]
      rfl⟩
  obtain ⟨J,hJ,hEnt⟩ := owned_graph_trace R M U η _ Φ
  have hiType (z i : A) (h : Earliest R M F i z) : R i μ := by
    obtain ⟨q,e,_⟩ := h.1
    exact (history_edge_typed R M hF e).1
  refine ⟨J,CodedInjection.of_trace R M hJ hEnt ?_ ?_ ?_⟩
  · intro z hz
    obtain ⟨i,hi,hI⟩ := exists_earliest R M hU (fun i q he => (history_edge_typed R M hF he).1) hz
    obtain ⟨J',_,eG⟩ := hG.total i hi
    obtain ⟨m,eF,hInj⟩ := hChoose i J' eG
    obtain ⟨q,eQ,hq⟩ := hI.1
    have hm : R z m := (hF.single _ _ _ eQ eF) ▸ hq
    obtain ⟨d,hd,eJ⟩ := hInj.total z hm
    obtain ⟨v,hv,eSq⟩ := hSq.total _ ((pair_mem_product R M μ _ i d).2 ⟨hi,hd⟩)
    exact ⟨v,hv,i,J',d,hI,eG,eJ,eSq⟩
  · rintro z v v' _ _ _ ⟨i,K,d,hI,eG,eK,eSq⟩ ⟨i',K',d',hI',eG',eK',eSq'⟩
    have e := earliest_unique R M hμ (hiType z i hI) (hiType z i' hI') hI hI'
    subst i'
    have e' := hG.single _ _ _ eG eG'
    subst K'
    obtain ⟨_,_,hInj⟩ := hChoose i K eG
    have ed := hInj.single _ _ _ eK eK'
    exact hSq.single _ _ _ eSq (ed.symm ▸ eSq')
  · rintro z z' v _ _ _ ⟨i,K,d,hI,eG,eK,eSq⟩ ⟨i',K',d',hI',eG',eK',eSq'⟩
    obtain ⟨ei,ed⟩ := pair_inj R M (hSq.one _ _ _ eSq eSq')
    subst i' d'
    have e' := hG.single _ _ _ eG eG'
    subst K'
    obtain ⟨_,_,hInj⟩ := hChoose i K eG
    exact hInj.one _ _ _ eK eK'

/-- The packing premise only concerns actual ordinal products in the
ground; it does not assert any closure of the support family. -/
def ShortOrdinalPacking (lam : A) : Prop :=
  ∀ μ b, R μ lam → R b lam → ∃ η J, R η lam ∧
    CodedInjection R M (product R M μ b) η J

theorem union_is_short_label {B I lam μ F : A}
    (AC : NamedChoice R M) (reg : LiteralRegular R M lam)
    (hμ : R μ lam) (pack : ShortOrdinalPacking R M lam)
    (hI : ∀ m, R m I ↔ ShortRowKeys R M B lam m)
    (hF : FunctionCode R M F μ I) :
    ∃ U, R U I ∧ HistoryUnion R M F U := by
  have hμO := CodedOrdinal.member R M reg.1.1 hμ
  obtain ⟨b,hb,hB⟩ := common_bound_of_short_label_family R M AC reg hμ hF
    (fun m hm => ((hI m).1 hm).2)
  obtain ⟨A₀,G,hG,hGI⟩ := choose_owned_short_label_injections R M AC hB
  obtain ⟨η,Sq,hη,hSq⟩ := pack μ b hμ hb
  obtain ⟨U,hU⟩ := exists_history_union R M F
  obtain ⟨J,hJ⟩ := union_short_label_injections R M hμO hF hU hG hGI hSq
  have hSub : sub R U B := by
    intro z hz
    obtain ⟨i,m,he,hm⟩ := (hU z).1 hz
    exact ((hI m).1 (history_edge_typed R M hF he).2).1 z hm
  exact ⟨U,(hI U).2 ⟨hSub,η,J,hη,hJ⟩,hU⟩

theorem common_support_of_short_labels {B I G Inc lam μ : A}
    (AC : NamedChoice R M) (reg : LiteralRegular R M lam)
    (hμ : R μ lam) (pack : ShortOrdinalPacking R M lam)
    (hI : ∀ m, R m I ↔ ShortRowKeys R M B lam m)
    (inc : OriginalIncidence R M I G Inc) :
    CommonSupportOfLength R M μ G I Inc := by
  intro F hF
  obtain ⟨U,hU,hUnion⟩ := union_is_short_label R M AC reg hμ pack hI hF
  refine ⟨U,hU,fun g hg hUG i m he => ?_⟩
  refine (inc m g).2 ⟨(history_edge_typed R M hF he).2,hg,?_⟩
  intro a x y hx
  exact ((inc U g).1 hUG).2.2 a x y ((hUnion _).2 ⟨i,m,he,hx⟩)

#print axioms union_short_label_injections
#print axioms union_is_short_label
#print axioms common_support_of_short_labels
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
