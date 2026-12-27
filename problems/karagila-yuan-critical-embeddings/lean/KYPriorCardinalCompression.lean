import KYPriorDenseCandidates
import KYPriorFunctionCardinality

/-! Internal cardinal compression of the actual prior dense family.
All size, pairing and GCH witnesses are literal graph sets of the
proper prior model; no ambient Cardinal is used. -/
namespace KYGroundModel.PriorDenseCandidates

open Set
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open ActualPriorGroundCollapse PriorEastonTransport PriorGroundUltrapower
open PriorFunctionCardinality (GraphInjective prior_functions_inject_power)
open PriorEastonStages (InternalPower Bij)
open UltrapowerSentence (NormalOn)
open CriticalSentenceParts (GraphFunction)
open WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)

/-- A position code (i,q) is the native κ-pair code of i and the
given native code of q. The composition is made inside the prior
ground with literal Kuratowski pairs. -/
def positionPairF : Formula 3 :=
  .ex <| .ex <| .ex <| .ex <| .ex <| .ex <|
    (pairAt 6 1 0).and ((pairAt 1 5 4).and ((pairMemAt 7 4 3).and
      ((pairAt 2 5 3).and (pairMemAt 8 2 0))))

include M in
theorem realize_positionPairF (p Qcode square i q v : GroundType C)
    (hp : p.val = ZFSet.pair (ZFSet.pair i.val q.val) v.val) :
    realize GroundMem positionPairF (vec3 p Qcode square) ↔
      ∃ n : GroundType C, ZFSet.pair q.val n.val ∈ Qcode.val ∧
        ZFSet.pair (ZFSet.pair i.val n.val) v.val ∈ square.val := by
  simp only [positionPairF,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
  change (∃ a b n w x y : GroundType C, p.val = ZFSet.pair x.val y.val ∧
    x.val = ZFSet.pair a.val b.val ∧ ZFSet.pair b.val n.val ∈ Qcode.val ∧
    w.val = ZFSet.pair a.val n.val ∧ ZFSet.pair w.val y.val ∈ square.val) ↔ _
  constructor
  · rintro ⟨a,b,n,w,x,y,h₁,h₂,h₃,h₄,h₅⟩
    obtain ⟨h₆,h₇⟩ := ZFSet.pair_inj.1 (hp.symm.trans h₁)
    obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 (h₆.trans h₂)
    exact ⟨n,hb.symm ▸ h₃,h₇.symm ▸ (ha.symm ▸ (h₄ ▸ h₅))⟩
  · rintro ⟨n,hn,hn'⟩
    let w : GroundType C := ⟨_,rawPair_ground C M i.property n.property⟩
    let x : GroundType C := ⟨_,rawPair_ground C M i.property q.property⟩
    exact ⟨i,q,n,w,x,v,hp,rfl,hn,rfl,hn'⟩

include M in
set_option maxHeartbeats 900000 in
/-- Combine the actual prior size witness |Q| ≤ κ with a prior
internal κ×κ → κ pairing code. Both inputs are injective graphs
owned by the prior model. -/
theorem prior_product_position_code (K Q sq qcode : GroundType C)
    (hSq : GraphFunction sq.val (ZFSet.prod K.val K.val) K.val)
    (sqInj : GraphInjective sq.val)
    (hQ : GraphFunction qcode.val Q.val K.val) (qInj : GraphInjective qcode.val) :
    ∃ Pos : GroundType C, GraphFunction Pos.val (ZFSet.prod K.val Q.val) K.val ∧ GraphInjective Pos.val := by
  let prod : GroundType C := ⟨ZFSet.prod K.val Q.val,prod_ground C M K.property Q.property⟩
  let bound : GroundType C := ⟨ZFSet.prod prod.val K.val,prod_ground C M prod.property K.property⟩
  obtain ⟨Pos,hPos⟩ := modelSep (n:=2) C M positionPairF (vec2 qcode sq) bound
  have spec (i q v : GroundType C) :
      ZFSet.pair (ZFSet.pair i.val q.val) v.val ∈ Pos.val ↔
        ((i.val ∈ K.val ∧ q.val ∈ Q.val) ∧ v.val ∈ K.val) ∧
        ∃ n : GroundType C, ZFSet.pair q.val n.val ∈ qcode.val ∧
          ZFSet.pair (ZFSet.pair i.val n.val) v.val ∈ sq.val := by
    let a : GroundType C := ⟨_,rawPair_ground C M i.property q.property⟩
    let p : GroundType C := ⟨_,rawPair_ground C M a.property v.property⟩
    refine (hPos p).trans (Iff.and ?_ (realize_positionPairF M p qcode sq i q v rfl))
    change ZFSet.pair (ZFSet.pair i.val q.val) v.val ∈ bound.val ↔ _
    rw [show bound.val = ZFSet.prod (ZFSet.prod K.val Q.val) K.val from rfl,
      ZFSet.pair_mem_prod,ZFSet.pair_mem_prod]
  have entries (z : ZFSet.{u}) (hz : z ∈ Pos.val) :
      z ∈ bound.val := ((hPos ⟨z,C.transitive hz Pos.property⟩).mp hz).1
  refine ⟨Pos,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,hi,q,hq,rfl⟩ := ZFSet.mem_prod.mp hx
    obtain ⟨n,hn,hqn⟩ := hQ.total q hq
    obtain ⟨v,hv,hiv⟩ := hSq.total (ZFSet.pair i n) (ZFSet.pair_mem_prod.mpr ⟨hi,hn⟩)
    let i' : GroundType C := ⟨i,C.transitive hi K.property⟩
    let q' : GroundType C := ⟨q,C.transitive hq Q.property⟩
    let n' : GroundType C := ⟨n,C.transitive hn K.property⟩
    let v' : GroundType C := ⟨v,C.transitive hv K.property⟩
    exact ⟨v,hv,(spec i' q' v').mpr ⟨⟨⟨hi,hq⟩,hv⟩,n',hqn,hiv⟩⟩
  · intro z hz
    exact ZFSet.mem_prod.mp (entries z hz)
  · intro x y z hy hz
    obtain ⟨hx,hyK⟩ := ZFSet.pair_mem_prod.mp (entries _ hy)
    obtain ⟨_,hzK⟩ := ZFSet.pair_mem_prod.mp (entries _ hz)
    obtain ⟨i,hi,q,hq,rfl⟩ := ZFSet.mem_prod.mp hx
    let i' : GroundType C := ⟨i,C.transitive hi K.property⟩
    let q' : GroundType C := ⟨q,C.transitive hq Q.property⟩
    let y' : GroundType C := ⟨y,C.transitive hyK K.property⟩
    let z' : GroundType C := ⟨z,C.transitive hzK K.property⟩
    obtain ⟨_,n,hqn,hin⟩ := (spec i' q' y').mp hy
    obtain ⟨_,m,hqm,him⟩ := (spec i' q' z').mp hz
    have e : n.val = m.val := hQ.single q _ _ hqn hqm
    exact hSq.single _ y z hin (e.symm ▸ him)
  · intro x y z hx hy
    obtain ⟨hxP,hz⟩ := ZFSet.pair_mem_prod.mp (entries _ hx)
    obtain ⟨hyP,_⟩ := ZFSet.pair_mem_prod.mp (entries _ hy)
    obtain ⟨i,hi,q,hq,rfl⟩ := ZFSet.mem_prod.mp hxP
    obtain ⟨j,hj,r,hr,rfl⟩ := ZFSet.mem_prod.mp hyP
    let i' : GroundType C := ⟨i,C.transitive hi K.property⟩
    let j' : GroundType C := ⟨j,C.transitive hj K.property⟩
    let q' : GroundType C := ⟨q,C.transitive hq Q.property⟩
    let r' : GroundType C := ⟨r,C.transitive hr Q.property⟩
    let z' : GroundType C := ⟨z,C.transitive hz K.property⟩
    obtain ⟨_,n,hqn,hin⟩ := (spec i' q' z').mp hx
    obtain ⟨_,m,hrm,hjm⟩ := (spec j' r' z').mp hy
    obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.1 (sqInj _ _ _ hin hjm)
    exact congrArg₂ ZFSet.pair e₁ (qInj _ _ _ hqn (e₂.symm ▸ hrm))

/-- The total inverse with a fixed default outside the image turns a
literal injective graph into a literal opposite-direction surjection. -/
def inverseDefaultPairF : Formula 3 :=
  .ex <| .ex <| (pairAt 2 1 0).and <|
    Axioms.disj (pairMemAt 3 0 1)
      ((Formula.not (.ex (pairMemAt 4 0 2))).and (.eq 0 4))

include M in
theorem realize_inverseDefaultPairF (p Emb default x y : GroundType C)
    (hp : p.val = ZFSet.pair x.val y.val) :
    realize GroundMem inverseDefaultPairF (vec3 p Emb default) ↔
      ZFSet.pair y.val x.val ∈ Emb.val ∨
        ((¬ ∃ z : GroundType C, ZFSet.pair z.val x.val ∈ Emb.val) ∧ y = default) := by
  simp only [inverseDefaultPairF,realize,ground_realize_pairAt C M,
    realize_pairMemAt C M,Axioms.realize_disj]
  change (∃ a b : GroundType C, p.val = ZFSet.pair a.val b.val ∧
    (ZFSet.pair b.val a.val ∈ Emb.val ∨
      ((¬ ∃ z : GroundType C, ZFSet.pair z.val a.val ∈ Emb.val) ∧ b = default))) ↔ _
  constructor
  · rintro ⟨a,b,he,h⟩
    obtain ⟨ea,eb⟩ := ZFSet.pair_inj.1 (hp.symm.trans he)
    exact (show a=x from Subtype.ext ea.symm) ▸ (show b=y from Subtype.ext eb.symm) ▸ h
  · exact fun h => ⟨x,y,hp,h⟩

set_option maxHeartbeats 900000 in
include M in
theorem inverse_default_surjection (A B Emb default : GroundType C)
    (hEmb : GraphFunction Emb.val A.val B.val) (inj : GraphInjective Emb.val)
    (hd : default.val ∈ A.val) :
    ∃ F : GroundType C, GraphFunction F.val B.val A.val ∧
      ∀ y ∈ A.val, ∃ x ∈ B.val, ZFSet.pair x y ∈ F.val := by
  let bound : GroundType C := ⟨ZFSet.prod B.val A.val,prod_ground C M B.property A.property⟩
  obtain ⟨F,hF⟩ := modelSep (n:=2) C M inverseDefaultPairF (vec2 Emb default) bound
  have spec (x y : GroundType C) :
      ZFSet.pair x.val y.val ∈ F.val ↔
        (x.val ∈ B.val ∧ y.val ∈ A.val) ∧
        (ZFSet.pair y.val x.val ∈ Emb.val ∨
          ((¬ ∃ z : GroundType C, ZFSet.pair z.val x.val ∈ Emb.val) ∧ y = default)) := by
    let p : GroundType C := ⟨_,rawPair_ground C M x.property y.property⟩
    exact (hF p).trans (ZFSet.pair_mem_prod.and (realize_inverseDefaultPairF M p Emb default x y rfl))
  refine ⟨F,⟨?_,?_ ,?_⟩,?_⟩
  · intro x hx
    let x' : GroundType C := ⟨x,C.transitive hx B.property⟩
    by_cases h : ∃ y : GroundType C, ZFSet.pair y.val x ∈ Emb.val
    · obtain ⟨y,hy⟩ := h
      obtain ⟨a,ha,b,_,e⟩ := hEmb.entries (ZFSet.pair y.val x) hy
      have hA := (ZFSet.pair_inj.1 e).1.symm ▸ ha
      exact ⟨y.val,hA,(spec x' y).mpr ⟨⟨hx,hA⟩,.inl hy⟩⟩
    · exact ⟨default.val,hd,(spec x' default).mpr ⟨⟨hx,hd⟩,.inr ⟨h,rfl⟩⟩⟩
  · intro p hp
    exact ZFSet.mem_prod.mp ((hF ⟨p,C.transitive hp F.property⟩).mp hp).1
  · intro x y z hy hz
    have c₁ := pair_components_ground C F.property hy
    have c₂ := pair_components_ground C F.property hz
    let x' : GroundType C := ⟨x,c₁.1⟩
    let y' : GroundType C := ⟨y,c₁.2⟩
    let z' : GroundType C := ⟨z,c₂.2⟩
    rcases ((spec x' y').mp hy).2 with h|⟨h,e⟩ <;>
      rcases ((spec x' z').mp hz).2 with h'|⟨h',e'⟩
    · exact inj y z x h h'
    · exact (h' ⟨y',h⟩).elim
    · exact (h ⟨z',h'⟩).elim
    · exact congrArg Subtype.val (e.trans e'.symm)
  · intro y hy
    obtain ⟨x,hx,h⟩ := hEmb.total y hy
    let x' : GroundType C := ⟨x,C.transitive hx B.property⟩
    let y' : GroundType C := ⟨y,C.transitive hy A.property⟩
    exact ⟨x,hx,(spec x' y').mpr ⟨⟨hx,hy⟩,.inl h⟩⟩

include M in
/-- A nonempty value set supplies a literal constant function graph in
the actual native function pool, without ambient function admission. -/
theorem function_pool_nonempty (K B E d : GroundType C) (hd : d.val ∈ B.val)
    (hE : ∀ f : GroundType C, f.val ∈ E.val ↔ GraphFunction f.val K.val B.val) :
    ∃ f : GroundType C, f.val ∈ E.val := by
  let f : GroundType C := ⟨ZFSet.prod K.val {d.val},
    prod_ground C M K.property (singleton_ground C M d.property)⟩
  refine ⟨f,(hE f).mpr ⟨?_,?_ ,?_⟩⟩
  · intro i hi
    exact ⟨d.val,hd,ZFSet.pair_mem_prod.mpr ⟨hi,ZFSet.mem_singleton.mpr rfl⟩⟩
  · intro p hp
    obtain ⟨x,hx,y,hy,e⟩ : ∃ x ∈ K.val, ∃ y ∈ ({d.val} : ZFSet.{u}), p = ZFSet.pair x y :=
      ZFSet.mem_prod.mp hp
    exact ⟨x,hx,y,(ZFSet.mem_singleton.mp hy).symm ▸ hd,e⟩
  · intro x y z hy hz
    exact (ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hy).2).trans
      (ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hz).2).symm

section Actual
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)
local notation "V₁" => liftedGround M AC hΩ hΩK hU

set_option maxHeartbeats 1400000 in
/-- Actual prior internal GCH compression of the native high dense
family, using a literal κ-pairing code and a literal |Q|≤κ witness.
Theta is the prior κ⁺ of the supplied GCH witness; the conclusion is
an actual prior-owned surjective enumeration, not an ambient bound. -/
theorem actual_prior_high_dense_enumeration
    (Q Theta Pow GCH sq qcode : GroundType C) (hK : K.val.IsOrdinal)
    (hPow : InternalPower C K Pow) (gch : Bij C GCH Theta Pow)
    (hSq : GraphFunction sq.val (ZFSet.prod K.val K.val) K.val) (sqInj : GraphInjective sq.val)
    (hQ : GraphFunction qcode.val Q.val K.val) (qInj : GraphInjective qcode.val) :
    let R := actualHighPool M AC hΩ hΩK hU hK Q
    ∃ D : GroundType V₁, ∃ F : GroundType C,
      (∀ d : GroundType V₁, d.val ∈ D.val ↔ DenseSubset R d) ∧
      GraphFunction F.val Theta.val D.val ∧
      ∀ y ∈ D.val, ∃ x ∈ Theta.val, ZFSet.pair x y ∈ F.val := by
  obtain ⟨B,E,G,D,hB,hE,hD,hG,sg⟩ := actual_prior_high_dense_cover M AC hΩ hΩK hU Q hK
  obtain ⟨pos,hPos,injPos⟩ := prior_product_position_code M K Q sq qcode hSq sqInj hQ qInj
  obtain ⟨encode,hEncode,injEncode⟩ := prior_functions_inject_power M K Q B E pos Pow hB hPow hE hPos injPos
  let d : GroundType C := ⟨∅,empty_ground C M⟩
  have hd : d.val ∈ B.val := (hB d).mpr (fun _ hx => (ZFSet.notMem_empty _ hx).elim)
  obtain ⟨default,hDefault⟩ := function_pool_nonempty M K B E d hd hE
  obtain ⟨decode,hDecode,sDecode⟩ := inverse_default_surjection M E Pow encode default hEncode injEncode hDefault
  have sGCH (y : ZFSet.{u}) (hy : y ∈ Pow.val) : ∃ x ∈ Theta.val, ZFSet.pair x y ∈ GCH.val := by
    let y' : GroundType C := ⟨y,C.transitive hy Pow.property⟩
    obtain ⟨x,hx,h⟩ := gch.onto y' hy
    exact ⟨x.val,hx,h⟩
  obtain ⟨cover,hCover,sCover⟩ := compose_surjective_graphs M Theta Pow E GCH decode
    gch.fn hDecode sGCH sDecode
  let D' : GroundType C := ⟨D.val,lifted_ground_subset_prior (M:=M) AC hΩ hΩK hU D.property⟩
  obtain ⟨F,hF,sF⟩ := compose_surjective_graphs M Theta E D' cover G hCover hG sCover sg
  exact ⟨D,F,hD,hF,sF⟩

end Actual

#print axioms prior_product_position_code
#print axioms inverse_default_surjection
#print axioms actual_prior_high_dense_enumeration
end KYGroundModel.PriorDenseCandidates

