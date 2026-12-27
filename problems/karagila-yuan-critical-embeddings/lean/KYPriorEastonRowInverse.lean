import KYPriorEastonAction

set_option maxHeartbeats 700000
set_option Elab.async false

/-! Exact literal inverse of a sparse row code, formed in the prior ground.
Swapping the input/output coordinates is a definable bijection preserving
stage slices, so the local injection need not choose a new ordinal bound. -/
namespace KYGroundModel.PriorEastonRowInverse
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonRows
open KYGroundModel.PriorEastonAction (tuple_inj legal_of_tuple First)
open KYGroundModel.WBaseClosure (modelSep)
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def Swap (x y : T) : Prop :=
  ∃ a n i j b : T, x.val=tuple a.val n.val i.val j.val b.val ∧
    y.val=tuple a.val n.val j.val i.val b.val

def swapAt {k} (x y : Fin k) : Formula k :=
  .ex (.ex (.ex (.ex (.ex ((tupleAt (up5 x) 4 3 2 1 0).and
    (tupleAt (up5 y) 4 3 1 2 0))))))

include M in
theorem realize_swapAt {k} (x y : Fin k) (η : Fin k → T) :
    realize GroundMem (swapAt x y) η ↔ Swap C (η x) (η y) := by
  simp only [swapAt,Swap,realize,realize_tupleAt (M:=M),up5]
  rfl

theorem swap_symm {x y : T} (h : Swap C x y) : Swap C y x := by
  obtain ⟨a,n,i,j,b,hx,hy⟩ := h
  exact ⟨a,n,j,i,b,hy,hx⟩

theorem swap_functional {x y y' : T} (h : Swap C x y) (h' : Swap C x y') : y=y' := by
  obtain ⟨a,n,i,j,b,hx,hy⟩ := h
  obtain ⟨a',n',i',j',b',hx',hy'⟩ := h'
  obtain ⟨ha,hn,hi,hj,hb⟩ := tuple_inj C (hx.symm.trans hx')
  subst a'; subst n'; subst i'; subst j'; subst b'
  exact Subtype.ext (hy.trans hy'.symm)

def Swapped (g q : T) : Prop :=
  ∀ y : T, y.val∈q.val ↔ ∃ x : T, x.val∈g.val ∧ Swap C x y

include M in
theorem exists_swapped {g A W L Bit R K : T}
    (hK : K.val.IsOrdinal) (hL : GraphFunction L.val A.val K.val)
    (hG : Condition C g A W L Bit R) : ∃ q : T, Swapped C g q := by
  let bound : T := ⟨_,tuple_bound C (M:=M) A W K Bit⟩
  obtain ⟨q,hq⟩ := modelSep (n:=1) C M (boundedEx 1 (swapAt 0 1)) (fun _ => g) bound
  refine ⟨q,fun y => ?_⟩
  have h := hq y
  simp only [realize_boundedEx C,realize_swapAt (M:=M)] at h
  refine h.trans ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,hx,a,n,i,j,b,he,hy⟩ := h
  obtain ⟨ha,hn,hb,α,hα,hi,hj⟩ := legal_of_tuple C hG (he ▸ hx)
  obtain ⟨β,hβ,hβ'⟩ := hL.total a.val ha
  have hαK : α.val∈K.val := (hL.single _ _ _ hβ' hα) ▸ hβ
  change y.val∈ZFSet.prod A.val (ZFSet.prod W.val (ZFSet.prod K.val (ZFSet.prod K.val Bit.val)))
  rw [hy]
  exact ZFSet.pair_mem_prod.2 ⟨ha,ZFSet.pair_mem_prod.2 ⟨hn,
    ZFSet.pair_mem_prod.2 ⟨hK.isTransitive.mem_trans hj hαK,
      ZFSet.pair_mem_prod.2 ⟨hK.isTransitive.mem_trans hi hαK,hb⟩⟩⟩⟩

include M in
theorem swap_tuple {g q a n i j b : T} (hQ : Swapped C g q) :
    tuple a.val n.val i.val j.val b.val∈q.val ↔ tuple a.val n.val j.val i.val b.val∈g.val := by
  let x : T := ⟨_,rawPair_ground C M a.property
    (rawPair_ground C M n.property (rawPair_ground C M j.property
      (rawPair_ground C M i.property b.property)))⟩
  let y : T := ⟨_,rawPair_ground C M a.property
    (rawPair_ground C M n.property (rawPair_ground C M i.property
      (rawPair_ground C M j.property b.property)))⟩
  change y.val∈q.val ↔ x.val∈g.val
  have hxy : Swap C x y := ⟨a,n,j,i,b,rfl,rfl⟩
  constructor
  · intro h
    obtain ⟨x',hx',hxy'⟩ := (hQ y).1 h
    rwa [swap_functional C (swap_symm C hxy') (swap_symm C hxy)] at hx'
  · exact fun hx => (hQ y).2 ⟨x,hx,hxy⟩

include M in
theorem swap_row {g q Zero a n i j α A W L Bit R K : T}
    (hQ : Swapped C g q) (hG : Condition C g A W L Bit R) (hRows : Rows C g A W L Zero)
    (hL : GraphFunction L.val A.val K.val)
    (ha : a.val∈A.val) (hn : n.val∈W.val) (hα : ZFSet.pair a.val α.val∈L.val)
    (hi : i.val∈α.val) (hj : j.val∈α.val) :
    RowValue C q Zero a n i j ↔ RowValue C g Zero a n j i := by
  have hg := hRows.permutation a ha n hn α hα
  have bound (x y : T) (h : tuple a.val n.val x.val y.val Zero.val∈g.val) :
      x.val∈α.val ∧ y.val∈α.val := by
    obtain ⟨_,_,_,β,hβ,hx,hy⟩ := legal_of_tuple C hG h
    have he : β=α := Subtype.ext (hL.single _ _ _ hβ hα)
    exact ⟨he ▸ hx,he ▸ hy⟩
  constructor
  · rintro (h|⟨he,h⟩)
    · exact Or.inl ((swap_tuple C (M:=M) hQ).1 h)
    · subst j
      obtain ⟨t,ht,htv⟩ := hg.onto i hi
      rcases htv with htv|⟨hte,htnone⟩
      · exact (h ⟨t,(swap_tuple C (M:=M) hQ).2 htv⟩).elim
      · subst t
        exact Or.inr ⟨rfl,htnone⟩
  · rintro (h|⟨he,h⟩)
    · exact Or.inl ((swap_tuple C (M:=M) hQ).2 h)
    · subst i
      refine Or.inr ⟨rfl,?_⟩
      rintro ⟨t,ht⟩
      have hm := (swap_tuple C (M:=M) hQ).1 ht
      have htb := (bound t j hm).1
      have he := hg.injective j hj t htb j hj ⟨Or.inl hm,Or.inr ⟨rfl,h⟩⟩
      subst t
      exact h ⟨j,hm⟩

include M in
theorem swap_preserves_first {x y a : T} (h : Swap C x y) :
    First C a x ↔ First C a y := by
  obtain ⟨a',n,i,j,b,hx,hy⟩ := h
  constructor
  · rintro ⟨tail,he⟩
    have ha : a=a' := Subtype.ext ((ZFSet.pair_inj.1 (he.symm.trans hx)).1)
    let t : T := ⟨_,rawPair_ground C M n.property
      (rawPair_ground C M j.property (rawPair_ground C M i.property b.property))⟩
    have hh : y.val = ZFSet.pair a'.val t.val := hy
    exact ⟨t,ha.symm ▸ hh⟩
  · rintro ⟨tail,he⟩
    have ha : a=a' := Subtype.ext ((ZFSet.pair_inj.1 (he.symm.trans hy)).1)
    let t : T := ⟨_,rawPair_ground C M n.property
      (rawPair_ground C M i.property (rawPair_ground C M j.property b.property))⟩
    have hh : x.val = ZFSet.pair a'.val t.val := hx
    exact ⟨t,ha.symm ▸ hh⟩

def transportGraphF : Formula 3 :=
  .ex (.ex ((pairAt 2 1 0).and (boundedEx 4
    ((swapAt 0 2).and (pairMemAt 4 0 1)))))

include M in
theorem realize_transportGraphF (p I D y z : T) (hp : p.val = ZFSet.pair y.val z.val) :
    realize GroundMem transportGraphF (extend p ![I,D]) ↔
      ∃ x : T, x.val ∈ D.val ∧ Swap C x y ∧ ZFSet.pair x.val z.val ∈ I.val := by
  simp only [transportGraphF,realize,ground_realize_pairAt C M,realize_boundedEx C,
    realize_swapAt C (M:=M),realize_pairMemAt C M]
  change (∃ y' z' : T, p.val = ZFSet.pair y'.val z'.val ∧
    ∃ x : T, x.val ∈ D.val ∧ Swap C x y' ∧ ZFSet.pair x.val z'.val ∈ I.val) ↔ _
  constructor
  · rintro ⟨y',z',he,h⟩
    obtain ⟨hy,hz⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
    rwa [show y'=y from Subtype.ext hy, show z'=z from Subtype.ext hz] at h
  · exact fun h => ⟨y,z,hp,h⟩

include M in
/-- Swapping the two rows in each native tuple maps coordinate slices by
a definable bijection. Compose its inverse with the actual witnessing
injection for local size, using one exact ground Separation of the graph. -/
theorem swapped_preserves_size {A W L Bit R p q : T}
    (hP : Condition C p A W L Bit R) (hI : Swapped C p q) : SmallAt C q A L := by
  intro a ha
  obtain ⟨α,D,I,β,hβ,hα,hD,hFn,hInj⟩ := hP.size a ha
  obtain ⟨E,hE⟩ := modelSep (n:=1) C M (.ex (pairAt 1 2 0)) (fun _ => a) q
  have old (x : T) : x.val ∈ D.val ↔ x.val ∈ p.val ∧ First C a x := hD x
  have new (y : T) : y.val ∈ E.val ↔ y.val ∈ q.val ∧ First C a y := by
    have hh := hE y
    simp only [realize,ground_realize_pairAt C M] at hh
    exact hh
  have movedTot (y : T) (hy : y.val ∈ E.val) : ∃ x : T, x.val ∈ D.val ∧ Swap C x y := by
    obtain ⟨hyq,hyFirst⟩ := (new y).1 hy
    obtain ⟨x,hx,hMove⟩ := (hI y).1 hyq
    exact ⟨x,(old x).2 ⟨hx,(swap_preserves_first C (M:=M) hMove).2 hyFirst⟩,hMove⟩
  let bound : T := ⟨ZFSet.prod E.val β.val,prod_ground C M E.property β.property⟩
  obtain ⟨J,hJ⟩ := modelSep (n:=2) C M transportGraphF ![I,D] bound
  have hExact (y z : T) :
      ZFSet.pair y.val z.val ∈ J.val ↔ y.val ∈ E.val ∧ z.val ∈ β.val ∧
        ∃ x : T, x.val ∈ D.val ∧ Swap C x y ∧ ZFSet.pair x.val z.val ∈ I.val := by
    constructor
    · intro h
      let w : T := ⟨_,C.transitive h J.property⟩
      have hh := (hJ w).1 h
      have hp : ZFSet.pair y.val z.val ∈ ZFSet.prod E.val β.val := hh.1
      exact ⟨(ZFSet.pair_mem_prod.1 hp).1,(ZFSet.pair_mem_prod.1 hp).2,
        (realize_transportGraphF C (M:=M) w I D y z rfl).1 hh.2⟩
    · rintro ⟨hy,hz,h⟩
      have hp : ZFSet.pair y.val z.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨hy,hz⟩
      let w : T := ⟨_,C.transitive hp bound.property⟩
      exact (hJ w).2 ⟨hp,(realize_transportGraphF C (M:=M) w I D y z rfl).2 h⟩
  refine ⟨α,E,J,β,hβ,hα,new,⟨?_,?_,?_⟩,?_⟩
  · intro y hy
    let y' : T := ⟨y,C.transitive hy E.property⟩
    obtain ⟨x,hx,hm⟩ := movedTot y' hy
    obtain ⟨z,hz,hxz⟩ := hFn.total x.val hx
    let z' : T := ⟨z,C.transitive hz β.property⟩
    exact ⟨z,hz,(hExact y' z').2 ⟨hy,hz,x,hx,hm,hxz⟩⟩
  · intro p hp
    exact ZFSet.mem_prod.1 (((hJ ⟨p,C.transitive hp J.property⟩).1 hp).1)
  · intro y z z' h₁ h₂
    obtain ⟨hy,zβ⟩ := ZFSet.pair_mem_prod.1 (((hJ ⟨_,C.transitive h₁ J.property⟩).1 h₁).1)
    obtain ⟨_,z'β⟩ := ZFSet.pair_mem_prod.1 (((hJ ⟨_,C.transitive h₂ J.property⟩).1 h₂).1)
    let y' : T := ⟨y,C.transitive hy E.property⟩
    let w₁ : T := ⟨z,C.transitive zβ β.property⟩
    let w₂ : T := ⟨z',C.transitive z'β β.property⟩
    obtain ⟨_,_,x,_,hm,hxw⟩ := (hExact y' w₁).1 h₁
    obtain ⟨_,_,x',_,hm',hx'w⟩ := (hExact y' w₂).1 h₂
    have he := swap_functional C (swap_symm C hm) (swap_symm C hm')
    exact hFn.single _ _ _ hxw (he.symm ▸ hx'w)
  · intro y hy y' hy' z hz hh
    obtain ⟨_,_,x,hx,hm,hxw⟩ := (hExact y z).1 hh.1
    obtain ⟨_,_,x',hx',hm',hx'w⟩ := (hExact y' z).1 hh.2
    have he := hInj x hx x' hx' z hz ⟨hxw,hx'w⟩
    exact swap_functional C hm (he.symm ▸ hm')

include M in
theorem inverse_closed {g Zero A W L K Bit R : T}
    (hK : K.val.IsOrdinal) (hL : GraphFunction L.val A.val K.val)
    (hG : Condition C g A W L Bit R) (hRows : Rows C g A W L Zero) :
    ∃ q : T, Condition C q A W L Bit R ∧ Rows C q A W L Zero ∧ Swapped C g q := by
  obtain ⟨q,hQ⟩ := exists_swapped C (M:=M) hK hL hG
  have valid : Valid C q A W L Bit := by
    intro y hy
    obtain ⟨x,hx,a,n,i,j,b,he,hy'⟩ := (hQ y).1 hy
    obtain ⟨ha,hn,hb,α,hα,hi,hj⟩ := legal_of_tuple C hG (he ▸ hx)
    exact ⟨a,n,j,i,b,hy',ha,hn,hb,α,hα,hj,hi⟩
  have hpartial : Partial C q := by
    intro a n i j b b' hb hb'
    exact hG.functional a n j i b b' ((swap_tuple C (M:=M) hQ).1 hb)
      ((swap_tuple C (M:=M) hQ).1 hb')
  have support : Bounded C q A R := by
    intro δ hδ
    obtain ⟨β,hβ,hbound⟩ := hG.support δ hδ
    refine ⟨β,hβ,fun a ha hδ ⟨tail,ht⟩ => hbound a ha hδ ?_⟩
    let y : T := ⟨_,C.transitive ht q.property⟩
    obtain ⟨x,hx,hxy⟩ := (hQ y).1 ht
    obtain ⟨t,he⟩ := (swap_preserves_first C (M:=M) hxy).2 ⟨tail,rfl⟩
    exact ⟨t,he ▸ hx⟩
  refine ⟨q,⟨valid,hpartial,support,swapped_preserves_size C (M:=M) hG hQ⟩,⟨?_,?_⟩,hQ⟩
  · intro y hy
    obtain ⟨x,hx,a,n,i,j,b,hx',hy'⟩ := (hQ y).1 hy
    obtain ⟨a',n',i',j',hx'',hne⟩ := hRows.moved x hx
    obtain ⟨_,_,hi,hj,hb⟩ := tuple_inj C (hx'.symm.trans hx'')
    subst i'; subst j'; subst b
    exact ⟨a,n,j,i,hy',Ne.symm hne⟩
  · intro a ha n hn α hα
    have hg := hRows.permutation a ha n hn α hα
    have exact (i j : T) (hi : i.val∈α.val) (hj : j.val∈α.val) :=
      swap_row C (M:=M) hQ hG hRows hL ha hn hα hi hj
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      obtain ⟨j,hj,hr⟩ := hg.onto i hi
      exact ⟨j,hj,(exact i j hi hj).2 hr⟩
    · intro j hj
      obtain ⟨i,hi,hr⟩ := hg.total j hj
      exact ⟨i,hi,(exact i j hi hj).2 hr⟩
    · intro i hi j hj j' hj' h
      exact hg.injective i hi j hj j' hj' ⟨(exact i j hi hj).1 h.1,(exact i j' hi hj').1 h.2⟩
    · intro j hj i hi i' hi' h
      exact hg.single j hj i hi i' hi' ⟨(exact i j hi hj).1 h.1,(exact i' j hi' hj).1 h.2⟩

#print axioms inverse_closed

end KYGroundModel.PriorEastonRowInverse
