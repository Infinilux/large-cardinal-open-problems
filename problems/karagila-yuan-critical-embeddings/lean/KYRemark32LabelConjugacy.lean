import KYRemark32LabelSelection

/-! Normality of the actual short row-key stabilizers.  The ground
coordinate permutation injects the support and its image into exactly
the same short ordinal.  The literal conjugacy calculation is the
unchanged one from the finite-key system. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableMove
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1550000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M
local notation "entry" => PortableCohen.tuple R M

theorem short_label_image {B F e Y lam : A}
    (hF : FunctionCode R M F B B)
    (hinj : ∀ x x' y, ordEdge R M F x y → ordEdge R M F x' y → x=x')
    (he : ShortRowKeys R M B lam e) (hY : Image R M F e Y) :
    ShortRowKeys R M B lam Y := by
  let ψ : Def R (fun w => ∃ y x, w=pair R M y x ∧ ordEdge R M F x y) :=
    ⟨1,.ex (.ex ((pairAt 2 1 0).and (pairMemAt 3 0 1))),![F],fun w => by
      simp only [realize,realize_pairAt_any R M,realize_pairMemAt_any R M,ordEdge]
      rfl⟩
  obtain ⟨T,hT,hEnt⟩ := owned_graph_trace R M Y e (fun y x => ordEdge R M F x y) ψ
  have hInv : CodedInjection R M Y e T := CodedInjection.of_trace R M hT hEnt
    (fun y hy => (hY y).1 hy)
    (fun y x x' _ _ _ hx hx' => hinj x x' y hx hx')
    (fun y y' x _ _ _ hy hy' => hF.single x y y' hy hy')
  obtain ⟨δ,J,hδ,hJ⟩ := he.2
  obtain ⟨U,hU⟩ := coded_compose R M hInv hJ
  refine ⟨?_,δ,U,hδ,hU⟩
  intro y hy
  obtain ⟨x,_,h⟩ := (hY y).1 hy
  exact (history_edge_typed R M hF (show InternalSeed.Edge R M F x y from h)).2

theorem owned_key_action_injective {D B g F : A} (keys : RowKeyPool R M D B)
    (rows : ∀ a, R a D → RowPerm R M g z₀ a z₀ a)
    (hF : FunctionCode R M F B B)
    (hRead : ∀ a i j, R a D → R i a → R j a →
      (ordEdge R M F (pair R M a i) (pair R M a j) ↔ RowValue R M g z₀ a z₀ i j)) :
    ∀ x x' y, ordEdge R M F x y → ordEdge R M F x' y → x=x' := by
  intro x x' y hx hx'
  obtain ⟨a,i,ha,hi,rfl⟩ := (keys x).1 (history_edge_typed R M hF hx).1
  obtain ⟨a',i',ha',hi',rfl⟩ := (keys x').1 (history_edge_typed R M hF hx').1
  obtain ⟨j,hj,hij⟩ := (rows a ha).total i hi
  obtain ⟨j',hj',hi'j'⟩ := (rows a' ha').total i' hi'
  have e₁ := hF.single _ _ _ hx ((hRead a i j ha hi hj).2 hij)
  have e₂ := hF.single _ _ _ hx' ((hRead a' i' j' ha' hi' hj').2 hi'j')
  obtain ⟨ea,ej⟩ := pair_inj R M (e₁.symm.trans e₂)
  subst a' j'
  rw [(rows a ha).one j hj i hi i' hi' ⟨hij,hi'j'⟩]

variable {D Cuts : A} (X : OriginalAction R M D Cuts)

theorem OriginalAction.conjugatesShortLabels {B I Inc lam g : A} (keys : RowKeyPool R M D B)
    (hI : ∀ e, R e I ↔ ShortRowKeys R M B lam e)
    (inc : OriginalIncidence R M I X.G Inc)
    (merge : PortableCohen.CompatibleMerge R M X.Q)
    (hg : R g X.G) :
    ConjugatesSupports R M X.Q X.G I Inc X.Act g := by
  let P := X.pool R M
  let S := X.groups
  let T := X.actions
  let cut := X.widths
  have hn₀ : R z₀ (single R M z₀) := (mem_single R M _ _).2 rfl
  have gRows := ((S g).1 hg).2
  have gPerm (a : A) (ha : R a D) : RowPerm R M g z₀ a z₀ a :=
    gRows.permutes a ha z₀ hn₀ a ((X.width a a).2 ⟨ha,rfl⟩)
  obtain ⟨F,hF,hRead⟩ := exists_owned_key_action R M keys gPerm
  intro i hi
  obtain ⟨j,hJ⟩ := exists_admitted_image R M (X:=i) hF
  have hinj := owned_key_action_injective R M keys gPerm hF hRead
  have hj := (hI j).2 (short_label_image R M hF hinj ((hI i).1 hi) hJ)
  refine ⟨j,hj,fun h hh hInc => ?_⟩
  obtain ⟨u,hu,flip,inv⟩ := literal_exists_action_inverse_exact R M P S T cut g hg
  obtain ⟨k,hk,K⟩ := actual_composite R M P S cut merge hg hh
  obtain ⟨f,hf,H⟩ := actual_composite R M P S cut merge hk hu
  have c₁ := literal_condition_compose R M P S T cut hg hh hk K
  have c₂ := literal_condition_compose R M P S T cut hk hu hf H
  have gV := ((P g).1 ((S g).1 hg).1).valid
  have hV := ((P h).1 ((S h).1 hh).1).valid
  have kV := ((P k).1 ((S k).1 hk).1).valid
  have uV := ((P u).1 ((S u).1 hu).1).valid
  have fV := ((P f).1 ((S f).1 hf).1).valid
  have support : FixKeys R M i f := by
    intro a x y hxKey hxy
    obtain ⟨ha,hn,_,L,hL,hx,hy⟩ := entry_key R M fV hxy
    have eqL := ((X.width a L).1 hL).2
    subst L
    let gR := ((S g).1 hg).2.permutes a ha z₀ hn a hL
    let hR := ((S h).1 hh).2.permutes a ha z₀ hn a hL
    let kR := ((S k).1 hk).2.permutes a ha z₀ hn a hL
    let uR := ((S u).1 hu).2.permutes a ha z₀ hn a hL
    obtain ⟨a',n',x',y',eq,hNe⟩ := ((S f).1 hf).2.moved _ hxy
    obtain ⟨ea,en,ex,ey,_⟩ := PortableCohen.tuple_inj R M eq
    subst a'; subst n'; subst x'; subst y'
    obtain ⟨w,hw,hK,hU⟩ := (compose_rowValue R M H cut kV uV kR uR hL hx hy).1 (.inl hxy)
    obtain ⟨v,hv,hG,hH⟩ := (compose_rowValue R M K cut gV hV gR hR hL hx hw).1 hK
    have hvKey : R (pair R M a v) j := (hJ _).2
      ⟨pair R M a x,hxKey,(hRead a x v ha hx hv).2 hG⟩
    have e : v=w := hH.elim
      (fun moved => (((inc j h).1 hInc).2.2 a v w hvKey moved).elim) And.left
    have e₂ := (flipped_rowValue R M cut gV gR hL hw hy flip).1 hU
    exact hNe (gR.one w hw x hx y hy ⟨e ▸ hG,e₂⟩)
  refine ⟨f,k,hf,(inc i f).2 ⟨hi,hf,support⟩,?_,?_⟩
  · intro p q r hp hq hr hF' hG
    obtain ⟨s,hs,hK⟩ := literal_action_total R M P S T cut hk p hp
    obtain ⟨t,ht,hU⟩ := literal_action_total R M P S T cut hu s hs
    have hFt := c₂ p s t hp hs ht hK hU
    have et := literal_action_unique R M T p t q hp ht hq hFt hF'
    have hG' := (inv t s ht hs).2 hU
    have es := literal_action_unique R M T q s r hq hs hr (et ▸ hG') hG
    exact es ▸ hK
  · intro p q r hp hq hr hgP hkP
    obtain ⟨s,hs,hhP⟩ := literal_action_total R M P S T cut hh q hq
    have hK := c₁ p q s hp hq hs hgP hhP
    have e := literal_action_unique R M T p s r hp hs hr hK hkP
    exact e ▸ hhP

#print axioms short_label_image
#print axioms owned_key_action_injective
#print axioms OriginalAction.conjugatesShortLabels
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
