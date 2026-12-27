import KYPriorEastonAssembly
import KYPriorEastonAction

set_option maxHeartbeats 600000
set_option Elab.async false

/-! Combining coded local injections through one actual ground-owned
two-tag packing relation. Every function graph below is formed by
bounded Separation and its functionality/injectivity is checked. -/
namespace KYGroundModel.PriorEastonFiniteJoin
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonAssembly (zero one bits)
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonAction (tuple_inj)
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

structure InjectiveGraph (F A B : T) : Prop where
  fn : GraphFunction F.val A.val B.val
  one : ∀ x y z : ZFSet.{u}, ZFSet.pair x z∈F.val → ZFSet.pair y z∈F.val → x=y

def union {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
    (A B : GroundType C) : GroundType C :=
  ⟨A.val ∪ B.val,by
    rw [←ZFSet.sUnion_pair]
    exact sUnion_ground C M (pair_ground C M A.property B.property)⟩

def mergeEntryF : Formula 7 :=
  .ex (.ex (.ex (.ex (.ex
    ((pairAt 5 4 3).and ((pairAt 0 1 2).and ((pairMemAt 6 0 3).and
      (Axioms.disj ((Formula.mem 4 9).and ((Formula.eq 1 10).and (pairMemAt 7 4 2)))
        ((Formula.not (.mem 4 9)).and ((Formula.eq 1 11).and (pairMemAt 8 4 2)))))))))))

def JoinEntry (Pack I J D Zero One x y : T) : Prop :=
  ∃ v b : T, ZFSet.pair (ZFSet.pair b.val v.val) y.val ∈ Pack.val ∧
    (x.val ∈ D.val ∧ b=Zero ∧ ZFSet.pair x.val v.val ∈ I.val ∨
      x.val ∉ D.val ∧ b=One ∧ ZFSet.pair x.val v.val ∈ J.val)

include M in
theorem realize_mergeEntryF (p Pack I J D Zero One x y : T)
    (hp : p.val=ZFSet.pair x.val y.val) :
    realize GroundMem mergeEntryF (extend p ![Pack,I,J,D,Zero,One]) ↔
      JoinEntry C Pack I J D Zero One x y := by
  simp only [mergeEntryF,realize,ground_realize_pairAt C M,realize_pairMemAt C M,Axioms.realize_disj,JoinEntry]
  change (∃ x' y' v b k : T, p.val = ZFSet.pair x'.val y'.val ∧
    k.val = ZFSet.pair b.val v.val ∧ ZFSet.pair k.val y'.val ∈ Pack.val ∧
      (x'.val ∈ D.val ∧ b=Zero ∧ ZFSet.pair x'.val v.val ∈ I.val ∨
        x'.val ∉ D.val ∧ b=One ∧ ZFSet.pair x'.val v.val ∈ J.val)) ↔ _
  constructor
  · rintro ⟨x',y',v,b,k,he,hk,hy,h⟩
    obtain ⟨hx,hy'⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
    have hxe : x'=x := Subtype.ext hx
    have hye : y'=y := Subtype.ext hy'
    subst x'; subst y'
    exact ⟨v,b,hk ▸ hy,h⟩
  · rintro ⟨v,b,hy,h⟩
    exact ⟨x,y,v,b,⟨_,rawPair_ground C M b.property v.property⟩,hp,rfl,hy,h⟩

include M in
theorem local_injection_join (D E I J β₁ β₂ β Γ Pack : T)
    (hβ₁ : β₁.val ⊆ β.val) (hβ₂ : β₂.val ⊆ β.val)
    (hPack : GraphFunction Pack.val (ZFSet.prod (bits C M).val β.val) Γ.val)
    (hPackI : ∀ x y z : ZFSet.{u}, ZFSet.pair x z∈Pack.val → ZFSet.pair y z∈Pack.val → x=y)
    (hI : InjectiveGraph C I D β₁) (hJ : InjectiveGraph C J E β₂) :
    ∃ F : T, InjectiveGraph C F (union C M D E) Γ := by
  let U := union C M D E
  let Zero := zero C M
  let One := one C M
  have hb0 : Zero.val∈(bits C M).val := ZFSet.mem_pair.2 (.inl rfl)
  have hb1 : One.val∈(bits C M).val := ZFSet.mem_pair.2 (.inr rfl)
  let bound : T := ⟨ZFSet.prod U.val Γ.val,prod_ground C M U.property Γ.property⟩
  obtain ⟨F,hF⟩ := modelSep (n:=6) C M mergeEntryF ![Pack,I,J,D,Zero,One] bound
  have edge (x y : T) : ZFSet.pair x.val y.val∈F.val ↔
      x.val∈U.val ∧ y.val∈Γ.val ∧ JoinEntry C Pack I J D Zero One x y := by
    constructor
    · intro h
      let p : T := ⟨_,C.transitive h F.property⟩
      have hh := (hF p).1 h
      have hb : ZFSet.pair x.val y.val ∈ ZFSet.prod U.val Γ.val := hh.1
      exact ⟨(ZFSet.pair_mem_prod.1 hb).1,(ZFSet.pair_mem_prod.1 hb).2,
        (realize_mergeEntryF C (M:=M) p Pack I J D Zero One x y rfl).1 hh.2⟩
    · rintro ⟨hx,hy,h⟩
      have hb : ZFSet.pair x.val y.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨hx,hy⟩
      let p : T := ⟨_,C.transitive hb bound.property⟩
      exact (hF p).2 ⟨hb,(realize_mergeEntryF C (M:=M) p Pack I J D Zero One x y rfl).2 h⟩
  refine ⟨F,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro x hx
    let x' : T := ⟨x,C.transitive hx U.property⟩
    by_cases hxD : x ∈ D.val
    · obtain ⟨v,hv,hp⟩ := hI.fn.total x hxD
      let v' : T := ⟨v,C.transitive hv β₁.property⟩
      obtain ⟨z,hz,he⟩ := hPack.total (ZFSet.pair Zero.val v) (ZFSet.pair_mem_prod.2 ⟨hb0,hβ₁ hv⟩)
      let z' : T := ⟨z,C.transitive hz Γ.property⟩
      exact ⟨z,hz,(edge x' z').2 ⟨hx,hz,v',Zero,he,.inl ⟨hxD,rfl,hp⟩⟩⟩
    · have hxE := (ZFSet.mem_union.1 hx).resolve_left hxD
      obtain ⟨v,hv,hp⟩ := hJ.fn.total x hxE
      let v' : T := ⟨v,C.transitive hv β₂.property⟩
      obtain ⟨z,hz,he⟩ := hPack.total (ZFSet.pair One.val v) (ZFSet.pair_mem_prod.2 ⟨hb1,hβ₂ hv⟩)
      let z' : T := ⟨z,C.transitive hz Γ.property⟩
      exact ⟨z,hz,(edge x' z').2 ⟨hx,hz,v',One,he,.inr ⟨hxD,rfl,hp⟩⟩⟩
  · intro p hp
    exact ZFSet.mem_prod.1 (((hF ⟨p,C.transitive hp F.property⟩).1 hp).1)
  · intro x y z hy hz
    have hyB : ZFSet.pair x y∈ZFSet.prod U.val Γ.val := ((hF ⟨_,C.transitive hy F.property⟩).1 hy).1
    have hzB : ZFSet.pair x z∈ZFSet.prod U.val Γ.val := ((hF ⟨_,C.transitive hz F.property⟩).1 hz).1
    let x' : T := ⟨x,C.transitive (ZFSet.pair_mem_prod.1 hyB).1 U.property⟩
    let y' : T := ⟨y,C.transitive (ZFSet.pair_mem_prod.1 hyB).2 Γ.property⟩
    let z' : T := ⟨z,C.transitive (ZFSet.pair_mem_prod.1 hzB).2 Γ.property⟩
    obtain ⟨_,_,v,b,hby,h₁⟩ := (edge x' y').1 hy
    obtain ⟨_,_,v',b',hbz,h₂⟩ := (edge x' z').1 hz
    rcases h₁ with ⟨hx,rfl,hv⟩|⟨hx,rfl,hv⟩ <;> rcases h₂ with ⟨hx',rfl,hv'⟩|⟨hx',rfl,hv'⟩
    · exact hPack.single _ _ _ hby ((hI.fn.single _ _ _ hv hv').symm ▸ hbz)
    · exact (hx' hx).elim
    · exact (hx hx').elim
    · exact hPack.single _ _ _ hby ((hJ.fn.single _ _ _ hv hv').symm ▸ hbz)
  · intro x y z hx hy
    have hxB : ZFSet.pair x z∈ZFSet.prod U.val Γ.val := ((hF ⟨_,C.transitive hx F.property⟩).1 hx).1
    have hyB : ZFSet.pair y z∈ZFSet.prod U.val Γ.val := ((hF ⟨_,C.transitive hy F.property⟩).1 hy).1
    let x' : T := ⟨x,C.transitive (ZFSet.pair_mem_prod.1 hxB).1 U.property⟩
    let y' : T := ⟨y,C.transitive (ZFSet.pair_mem_prod.1 hyB).1 U.property⟩
    let z' : T := ⟨z,C.transitive (ZFSet.pair_mem_prod.1 hyB).2 Γ.property⟩
    obtain ⟨_,_,v,b,hbz,h₁⟩ := (edge x' z').1 hx
    obtain ⟨_,_,v',b',hbz',h₂⟩ := (edge y' z').1 hy
    obtain ⟨hb,hv⟩ := ZFSet.pair_inj.1 (hPackI _ _ _ hbz hbz')
    have hEm : (∅ : ZFSet.{u}) ∈ One.val := ZFSet.mem_singleton.2 rfl
    have disj : Zero.val ≠ One.val := fun he => ZFSet.notMem_empty _
      (show (∅ : ZFSet.{u}) ∈ Zero.val from he.symm ▸ hEm)
    rcases h₁ with ⟨_,rfl,h₁⟩|⟨_,rfl,h₁⟩ <;> rcases h₂ with ⟨_,rfl,h₂⟩|⟨_,rfl,h₂⟩
    · exact hI.one _ _ _ h₁ (hv.symm ▸ h₂)
    · exact (disj hb).elim
    · exact (disj hb.symm).elim
    · exact hJ.one _ _ _ h₁ (hv.symm ▸ h₂)

#print axioms local_injection_join

theorem extensional_injection {F D β : T} (h : GraphFunction F.val D.val β.val)
    (hO : ∀ x : T, x.val∈D.val → ∀ y : T, y.val∈D.val → ∀ z : T, z.val∈β.val →
      ZFSet.pair x.val z.val∈F.val ∧ ZFSet.pair y.val z.val∈F.val → x=y) :
    InjectiveGraph C F D β := by
  refine ⟨h,?_⟩
  intro x y z hx hy
  obtain ⟨x',hx',z',hz',he⟩ := h.entries _ hx
  obtain ⟨y',hy',z'',hz'',he'⟩ := h.entries _ hy
  obtain ⟨hxEq,hzEq⟩ := ZFSet.pair_inj.1 he
  obtain ⟨hyEq,hzEq'⟩ := ZFSet.pair_inj.1 he'
  have hxD : x∈D.val := hxEq.symm ▸ hx'
  have hyD : y∈D.val := hyEq.symm ▸ hy'
  have hzB : z∈β.val := hzEq.symm ▸ hz'
  exact congrArg Subtype.val (hO ⟨x,C.transitive hxD D.property⟩ hxD
    ⟨y,C.transitive hyD D.property⟩ hyD ⟨z,C.transitive hzB β.property⟩ hzB ⟨hx,hy⟩)

def Compatible (p q : T) : Prop :=
  ∀ a n i d b b' : T, tuple a.val n.val i.val d.val b.val∈p.val →
    tuple a.val n.val i.val d.val b'.val∈q.val → b=b'

include M in
theorem merge_with_local_join {Ω K A L Bit R p q : T}
    (_hΩ : Ω.val=KYFinalRank.ωSet) (hS : KYGroundModel.PriorEastonAssembly.StageData C Ω K A L R)
    (hP : Condition C p A Ω L Bit R) (hQ : Condition C q A Ω L Bit R)
    (hCompat : Compatible C p q)
    (joinSmall : ∀ α D E I J β₁ β₂ : T,
      Ω.val ∈ α.val → PriorEastonStages.Cardinal C α → β₁.val∈α.val → β₂.val∈α.val →
      InjectiveGraph C I D β₁ → InjectiveGraph C J E β₂ →
      ∃ Γ F : T, Γ.val∈α.val ∧ InjectiveGraph C F (union C M D E) Γ) :
    ∃ r : T, Condition C r A Ω L Bit R ∧ r.val=p.val∪q.val := by
  let r := union C M p q
  refine ⟨r,⟨?_,?_,?_,?_⟩,rfl⟩
  · intro z hz
    exact (ZFSet.mem_union.1 hz).elim (hP.valid z) (hQ.valid z)
  · intro a n i d b b' h h'
    rcases ZFSet.mem_union.1 h with h|h <;> rcases ZFSet.mem_union.1 h' with h'|h'
    · exact hP.functional a n i d b b' h h'
    · exact hCompat a n i d b b' h h'
    · exact (hCompat a n i d b' b h' h).symm
    · exact hQ.functional a n i d b b' h h'
  · intro δ hδ
    obtain ⟨β,hβ,hp⟩ := hP.support δ hδ
    obtain ⟨γ,hγ,hq⟩ := hQ.support δ hδ
    have hδo := ((hS.cutoff δ).1 hδ).2.2.1.1
    have up {a b c : T} (ho : c.val.IsOrdinal) (hbc : b.val∈c.val)
        (h : a.val∈b.val ∨ a=b) : a.val∈c.val :=
      h.elim (fun h => ho.isTransitive.mem_trans h hbc) (fun h => h.symm ▸ hbc)
    rcases ZFSet.IsOrdinal.mem_trichotomous (hδo.mem hβ) (hδo.mem hγ) with hb | hb | hb
    · refine ⟨γ,hγ,fun a ha had ⟨t,ht⟩ => ?_⟩
      exact (ZFSet.mem_union.1 ht).elim (fun h => .inl (up (hδo.mem hγ) hb (hp a ha had ⟨t,h⟩)))
        (fun h => hq a ha had ⟨t,h⟩)
    · refine ⟨γ,hγ,fun a ha had ⟨t,ht⟩ => ?_⟩
      have he : β=γ := Subtype.ext hb
      exact (ZFSet.mem_union.1 ht).elim (fun h => he ▸ hp a ha had ⟨t,h⟩)
        (fun h => hq a ha had ⟨t,h⟩)
    · refine ⟨β,hβ,fun a ha had ⟨t,ht⟩ => ?_⟩
      exact (ZFSet.mem_union.1 ht).elim (fun h => hp a ha had ⟨t,h⟩)
        (fun h => .inl (up (hδo.mem hβ) hb (hq a ha had ⟨t,h⟩)))
  · intro a ha
    obtain ⟨α,D,I,β,hβ,hα,hD,hI,hIo⟩ := hP.size a ha
    obtain ⟨α',E,J,γ,hγ,hα',hE,hJ,hJo⟩ := hQ.size a ha
    have hEq : α'=α := Subtype.ext (hS.graph.single _ _ _ hα' hα)
    subst α'
    have hαc := ((hS.successor a α).1 hα).2.2.1
    have haα := ((hS.successor a α).1 hα).2.2.2.1
    have hΩa := ((hS.active a).1 ha).2.1.1
    have hΩα := hαc.1.isTransitive.mem_trans hΩa haα
    obtain ⟨Θ,F,hΘ,hF⟩ := joinSmall α D E I J β γ hΩα hαc hβ hγ
      (extensional_injection C hI hIo) (extensional_injection C hJ hJo)
    refine ⟨α,union C M D E,F,Θ,hΘ,hα,?_,hF.fn,?_⟩
    · intro z
      change z.val ∈ D.val∪E.val ↔ z.val∈p.val∪q.val ∧ _
      rw [ZFSet.mem_union,ZFSet.mem_union,hD,hE]
      exact or_and_right.symm
    · intro x _ y _ z _ h
      exact Subtype.ext (hF.one _ _ _ h.1 h.2)

#print axioms merge_with_local_join

end KYGroundModel.PriorEastonFiniteJoin
