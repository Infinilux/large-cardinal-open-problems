import KYPriorEastonAssembly
import KYPriorEastonRows

set_option maxHeartbeats 700000
set_option Elab.async false

/-! Literal prior-ground action of a sparse row code on native tuple sets.
The certified relation checks the entire image, not only selected entries. -/
namespace KYGroundModel.PriorEastonAction
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonRows (Rows RowValue realize_rowValueAt rowValueAt)
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

theorem tuple_inj {a n i d b a' n' i' d' b' : T}
    (h : tuple a.val n.val i.val d.val b.val = tuple a'.val n'.val i'.val d'.val b'.val) :
    a = a' ∧ n = n' ∧ i = i' ∧ d = d' ∧ b = b' := by
  obtain ⟨ha,h⟩ := ZFSet.pair_inj.1 h
  obtain ⟨hn,h⟩ := ZFSet.pair_inj.1 h
  obtain ⟨hi,h⟩ := ZFSet.pair_inj.1 h
  obtain ⟨hd,hb⟩ := ZFSet.pair_inj.1 h
  exact ⟨Subtype.ext ha,Subtype.ext hn,Subtype.ext hi,Subtype.ext hd,Subtype.ext hb⟩

theorem legal_of_tuple {p A W L Bit R a n i d b : T}
    (hP : Condition C p A W L Bit R)
    (ht : tuple a.val n.val i.val d.val b.val ∈ p.val) :
    a.val ∈ A.val ∧ n.val ∈ W.val ∧ b.val ∈ Bit.val ∧
      ∃ α : T, ZFSet.pair a.val α.val ∈ L.val ∧ i.val ∈ α.val ∧ d.val ∈ α.val := by
  let z : T := ⟨_,C.transitive ht p.property⟩
  obtain ⟨a',n',i',d',b',he,ha,hn,hb,α,hα,hi,hd⟩ := hP.valid z ht
  obtain ⟨ha',hn',hi',hd',hb'⟩ := tuple_inj C he
  exact ⟨ha'.symm ▸ ha,hn'.symm ▸ hn,hb'.symm ▸ hb,α,
    ha'.symm ▸ hα,hi'.symm ▸ hi,hd'.symm ▸ hd⟩

def Move (g Zero x y : T) : Prop :=
  ∃ a n i j d b : T, x.val = tuple a.val n.val i.val d.val b.val ∧
    y.val = tuple a.val n.val j.val d.val b.val ∧ RowValue C g Zero a n i j

def moveAt {k} (g Zero x y : Fin k) : Formula k :=
  .ex (.ex (.ex (.ex (.ex (.ex ((tupleAt (up6 x) 5 4 3 1 0).and
    ((tupleAt (up6 y) 5 4 2 1 0).and (rowValueAt (up6 g) (up6 Zero) 5 4 3 2))))))))

include M in
theorem realize_moveAt {k} (g Zero x y : Fin k) (η : Fin k → T) :
    realize GroundMem (moveAt g Zero x y) η ↔ Move C (η g) (η Zero) (η x) (η y) := by
  simp only [moveAt,Move,realize,realize_tupleAt (M:=M),realize_rowValueAt (M:=M),up6]
  rfl

def imagePredicateAt {k} (g Zero p y : Fin k) : Formula k :=
  boundedEx p (moveAt g.succ Zero.succ 0 y.succ)

def Image (g Zero p q : T) : Prop :=
  ∀ y : T, y.val ∈ q.val ↔ ∃ x : T, x.val ∈ p.val ∧ Move C g Zero x y

def imageAt {k} (g Zero p q : Fin k) : Formula k :=
  Axioms.all (Axioms.equiv (.mem 0 q.succ) (imagePredicateAt g.succ Zero.succ p.succ 0))

include M in
theorem realize_imageAt {k} (g Zero p q : Fin k) (η : Fin k → T) :
    realize GroundMem (imageAt g Zero p q) η ↔ Image C (η g) (η Zero) (η p) (η q) := by
  simp only [imageAt,imagePredicateAt,Image,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_boundedEx C,realize_moveAt (M:=M)]
  rfl

theorem image_unique {g Zero p q q' : T} (h : Image C g Zero p q) (h' : Image C g Zero p q') :
    q=q' := PriorEastonTransport.exact_set_unique C (fun x => (h x).trans (h' x).symm)

theorem value_in_bound {g Zero A W L Bit R K a n i j α : T}
    (hG : Condition C g A W L Bit R) (hL : GraphFunction L.val A.val K.val)
    (hα : ZFSet.pair a.val α.val ∈ L.val) (hi : i.val ∈ α.val)
    (hr : RowValue C g Zero a n i j) : j.val ∈ α.val := by
  rcases hr with hg|⟨rfl,_⟩
  · obtain ⟨_,_,_,α',hα',_,hj⟩ := legal_of_tuple C hG hg
    have h := hL.single _ _ _ hα' hα
    exact h ▸ hj
  · exact hi

include M in
/-- Actual raw entry image is admitted by one Separation on the literal
ambient tuple bound in the prior model. No postulated action graph. -/
theorem exists_image (A W L Bit R K g Zero p : T)
    (hL : GraphFunction L.val A.val K.val) (hLo : K.val.IsOrdinal)
    (hG : Condition C g A W L Bit R) (hP : Condition C p A W L Bit R) :
    ∃ q : T, Image C g Zero p q := by
  let bound : T :=
    ⟨ZFSet.prod A.val (ZFSet.prod W.val (ZFSet.prod K.val (ZFSet.prod K.val Bit.val))),
      tuple_bound C (M:=M) A W K Bit⟩
  obtain ⟨q,hq⟩ := modelSep (n:=3) C M (imagePredicateAt 1 2 3 0) ![g,Zero,p] bound
  refine ⟨q,fun y => ?_⟩
  have hExact := (hq y).trans (and_congr Iff.rfl
    ((realize_boundedEx C 3 (moveAt 2 3 0 1) (extend y ![g,Zero,p])).trans
      (exists_congr fun x => and_congr_right' (realize_moveAt C (M:=M) 2 3 0 1
        (extend x (extend y ![g,Zero,p]))))))
  refine hExact.trans ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,hx,a,n,i,j,d,b,hx',hy',hr⟩ := h
  obtain ⟨ha,hn,hb,α,hα,hi,hd⟩ := legal_of_tuple C hP (hx' ▸ hx)
  obtain ⟨β,hβ,hβp⟩ := hL.total a.val ha
  have hαK : α.val ∈ K.val := (hL.single _ _ _ hβp hα) ▸ hβ
  have hj := value_in_bound C hG hL hα hi hr
  change y.val ∈ ZFSet.prod A.val (ZFSet.prod W.val (ZFSet.prod K.val (ZFSet.prod K.val Bit.val)))
  rw [hy']
  exact ZFSet.pair_mem_prod.2 ⟨ha,ZFSet.pair_mem_prod.2 ⟨hn,
    ZFSet.pair_mem_prod.2 ⟨hLo.isTransitive.mem_trans hj hαK,
      ZFSet.pair_mem_prod.2 ⟨hLo.isTransitive.mem_trans hd hαK,hb⟩⟩⟩⟩

/-- Native stage-bounded support is preserved, independently of the local
cardinality transport. -/
theorem image_preserves_support {A W L Bit R g Zero p q : T}
    (hI : Image C g Zero p q) (hP : Condition C p A W L Bit R) : Bounded C q A R := by
  intro δ hδ
  obtain ⟨β,hβ,older⟩ := hP.support δ hδ
  refine ⟨β,hβ,fun a ha had hq => ?_⟩
  obtain ⟨tail,ht⟩ := hq
  let y : T := ⟨_,C.transitive ht q.property⟩
  obtain ⟨x,hx,a',n,i,j,d,b,hx',hy',_⟩ := (hI y).1 ht
  obtain ⟨hStage,_⟩ := ZFSet.pair_inj.1 hy'
  have he : a=a' := Subtype.ext hStage
  have htail : ZFSet.pair n.val (ZFSet.pair i.val (ZFSet.pair d.val b.val)) ∈ C.ground :=
    (pair_components_ground C p.property (hx' ▸ hx)).2
  let t : T := ⟨_,htail⟩
  have h : ZFSet.pair a'.val t.val ∈ p.val := by
    change tuple a'.val n.val i.val d.val b.val ∈ p.val
    exact hx' ▸ hx
  exact older a ha had ⟨t,he.symm ▸ h⟩

/-- All transformed code entries still have actual valid local key bounds. -/
theorem image_preserves_valid {A W L Bit R K g Zero p q : T}
    (hL : GraphFunction L.val A.val K.val) (hI : Image C g Zero p q)
    (hG : Condition C g A W L Bit R) (hP : Condition C p A W L Bit R) :
    Valid C q A W L Bit := by
  intro y hy
  obtain ⟨x,hx,a,n,i,j,d,b,hx',hy',hr⟩ := (hI y).1 hy
  obtain ⟨ha,hn,hb,α,hα,hi,hd⟩ := legal_of_tuple C hP (hx' ▸ hx)
  exact ⟨a,n,j,d,b,hy',ha,hn,hb,α,hα,value_in_bound C hG hL hα hi hr,hd⟩

#print axioms exists_image
#print axioms image_preserves_support
#print axioms image_preserves_valid

include M in
theorem move_total {A W L Bit R g Zero p : T}
    (hG : Rows C g A W L Zero) (hP : Condition C p A W L Bit R) :
    ∀ x : T, x.val ∈ p.val → ∃ y : T, Move C g Zero x y := by
  intro x hx
  obtain ⟨a,n,i,d,b,hx',ha,hn,_,α,hα,hi,_⟩ := hP.valid x hx
  obtain ⟨j,_,hr⟩ := (hG.permutation a ha n hn α hα).total i hi
  let db : T := ⟨_,rawPair_ground C M d.property b.property⟩
  let row : T := ⟨_,rawPair_ground C M j.property db.property⟩
  let body : T := ⟨_,rawPair_ground C M n.property row.property⟩
  let y : T := ⟨_,rawPair_ground C M a.property body.property⟩
  exact ⟨y,a,n,i,j,d,b,hx',rfl,hr⟩

theorem move_functional {A W L Bit R K g Zero p : T}
    (hL : GraphFunction L.val A.val K.val)
    (hGV : Condition C g A W L Bit R) (hG : Rows C g A W L Zero)
    (hP : Condition C p A W L Bit R) {x y z : T} (hx : x.val ∈ p.val)
    (hy : Move C g Zero x y) (hz : Move C g Zero x z) : y=z := by
  obtain ⟨a,n,i,j,d,b,hx₁,hy,hr⟩ := hy
  obtain ⟨a',n',i',j',d',b',hx₂,hz,hr'⟩ := hz
  obtain ⟨ha,hn,hi,hd,hb⟩ := tuple_inj C (hx₁.symm.trans hx₂)
  subst a'
  subst n'
  subst i'
  subst d'
  subst b'
  obtain ⟨hA,hN,_,α,hα,hiα,_⟩ := legal_of_tuple C hP (hx₁ ▸ hx)
  have hjα := value_in_bound C hGV hL hα hiα hr
  have hj'α := value_in_bound C hGV hL hα hiα hr'
  have heq := (hG.permutation a hA n hN α hα).single i hiα j hjα j' hj'α ⟨hr,hr'⟩
  exact Subtype.ext (hy.trans (heq.symm ▸ hz.symm))

theorem move_input_eq {A W L Bit R K g Zero p : T}
    (hL : GraphFunction L.val A.val K.val)
    (hGV : Condition C g A W L Bit R) (hG : Rows C g A W L Zero)
    (hP : Condition C p A W L Bit R)
    {a n i i' j d d' b b' : T}
    (hx : tuple a.val n.val i.val d.val b.val ∈ p.val)
    (hx' : tuple a.val n.val i'.val d'.val b'.val ∈ p.val)
    (hr : RowValue C g Zero a n i j) (hr' : RowValue C g Zero a n i' j) : i=i' := by
  obtain ⟨hA,hN,_,α,hα,hiα,_⟩ := legal_of_tuple C hP hx
  obtain ⟨_,_,_,α',hα',hi'α,_⟩ := legal_of_tuple C hP hx'
  have hEq : α'=α := Subtype.ext (hL.single _ _ _ hα' hα)
  exact (hG.permutation a hA n hN α hα).injective j
    (value_in_bound C hGV hL hα hiα hr) i hiα i' (hEq ▸ hi'α) ⟨hr,hr'⟩

theorem move_injective {A W L Bit R K g Zero p : T}
    (hL : GraphFunction L.val A.val K.val)
    (hGV : Condition C g A W L Bit R) (hG : Rows C g A W L Zero)
    (hP : Condition C p A W L Bit R) {x y z : T} (hx : x.val ∈ p.val)
    (hy : y.val ∈ p.val) (hxz : Move C g Zero x z) (hyz : Move C g Zero y z) : x=y := by
  obtain ⟨a,n,i,j,d,b,hx₁,hz₁,hr⟩ := hxz
  obtain ⟨a',n',i',j',d',b',hy₁,hz₂,hr'⟩ := hyz
  obtain ⟨ha,hn,hj,hd,hb⟩ := tuple_inj C (hz₁.symm.trans hz₂)
  subst a'
  subst n'
  subst j'
  subst d'
  subst b'
  have he := move_input_eq C hL hGV hG hP (hx₁ ▸ hx) (hy₁ ▸ hy) hr hr'
  exact Subtype.ext (hx₁.trans (he.symm ▸ hy₁.symm))

theorem image_preserves_partial {A W L Bit R K g Zero p q : T}
    (hL : GraphFunction L.val A.val K.val)
    (hGV : Condition C g A W L Bit R) (hG : Rows C g A W L Zero)
    (hP : Condition C p A W L Bit R) (hI : Image C g Zero p q) : Partial C q := by
  intro a n j d b b' hb hb'
  let y : T := ⟨_,C.transitive hb q.property⟩
  let y' : T := ⟨_,C.transitive hb' q.property⟩
  obtain ⟨x,hx,a₁,n₁,i₁,j₁,d₁,b₁,hx₁,hy₁,hr₁⟩ := (hI y).1 hb
  obtain ⟨x',hx',a₂,n₂,i₂,j₂,d₂,b₂,hx₂,hy₂,hr₂⟩ := (hI y').1 hb'
  obtain ⟨ha₁,hn₁,hj₁,hd₁,hb₁⟩ := tuple_inj C hy₁
  obtain ⟨ha₂,hn₂,hj₂,hd₂,hb₂⟩ := tuple_inj C hy₂
  subst a₁; subst n₁; subst j₁; subst d₁; subst b₁
  subst a₂; subst n₂; subst j₂; subst d₂; subst b₂
  have he := move_input_eq C hL hGV hG hP (hx₁ ▸ hx) (hx₂ ▸ hx') hr₁ hr₂
  exact hP.functional a n i₁ d b b' (hx₁ ▸ hx) (he.symm ▸ (hx₂ ▸ hx'))

def First (a z : T) : Prop :=
  ∃ tail : T, z.val = ZFSet.pair a.val tail.val

include M in
theorem move_preserves_first {g Zero x y a : T} (h : Move C g Zero x y) :
    First C a x ↔ First C a y := by
  obtain ⟨a',n,i,j,d,b,hx,hy,_⟩ := h
  constructor
  · rintro ⟨tail,he⟩
    have ha : a=a' := Subtype.ext ((ZFSet.pair_inj.1 (he.symm.trans hx)).1)
    let t : T := ⟨_,rawPair_ground C M n.property
      (rawPair_ground C M j.property (rawPair_ground C M d.property b.property))⟩
    have hh : y.val = ZFSet.pair a'.val t.val := hy
    exact ⟨t,ha.symm ▸ hh⟩
  · rintro ⟨tail,he⟩
    have ha : a=a' := Subtype.ext ((ZFSet.pair_inj.1 (he.symm.trans hy)).1)
    let t : T := ⟨_,rawPair_ground C M n.property
      (rawPair_ground C M i.property (rawPair_ground C M d.property b.property))⟩
    have hh : x.val = ZFSet.pair a'.val t.val := hx
    exact ⟨t,ha.symm ▸ hh⟩

def transportGraphF : Formula 5 :=
  .ex (.ex ((pairAt 2 1 0).and (boundedEx 6
    ((moveAt 4 5 0 2).and (pairMemAt 6 0 1)))))

include M in
theorem realize_transportGraphF (p g Zero I D y z : T) (hp : p.val = ZFSet.pair y.val z.val) :
    realize GroundMem transportGraphF (extend p ![g,Zero,I,D]) ↔
      ∃ x : T, x.val ∈ D.val ∧ Move C g Zero x y ∧ ZFSet.pair x.val z.val ∈ I.val := by
  simp only [transportGraphF,realize,ground_realize_pairAt C M,realize_boundedEx C,
    realize_moveAt C (M:=M),realize_pairMemAt C M]
  change (∃ y' z' : T, p.val = ZFSet.pair y'.val z'.val ∧
    ∃ x : T, x.val ∈ D.val ∧ Move C g Zero x y' ∧ ZFSet.pair x.val z'.val ∈ I.val) ↔ _
  constructor
  · rintro ⟨y',z',he,h⟩
    obtain ⟨hy,hz⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
    rwa [show y'=y from Subtype.ext hy, show z'=z from Subtype.ext hz] at h
  · exact fun h => ⟨y,z,hp,h⟩

include M in
/-- Moving one input row in each native tuple maps coordinate slices by
a definable bijection. Compose its inverse with the actual witnessing
injection for local size, using one exact ground Separation of the graph. -/
theorem image_preserves_size {A W L Bit R K g Zero p q : T}
    (hL : GraphFunction L.val A.val K.val)
    (hGV : Condition C g A W L Bit R) (hG : Rows C g A W L Zero)
    (hP : Condition C p A W L Bit R) (hI : Image C g Zero p q) : SmallAt C q A L := by
  intro a ha
  obtain ⟨α,D,I,β,hβ,hα,hD,hFn,hInj⟩ := hP.size a ha
  obtain ⟨E,hE⟩ := modelSep (n:=1) C M (.ex (pairAt 1 2 0)) (fun _ => a) q
  have old (x : T) : x.val ∈ D.val ↔ x.val ∈ p.val ∧ First C a x := hD x
  have new (y : T) : y.val ∈ E.val ↔ y.val ∈ q.val ∧ First C a y := by
    have hh := hE y
    simp only [realize,ground_realize_pairAt C M] at hh
    exact hh
  have movedTot (y : T) (hy : y.val ∈ E.val) : ∃ x : T, x.val ∈ D.val ∧ Move C g Zero x y := by
    obtain ⟨hyq,hyFirst⟩ := (new y).1 hy
    obtain ⟨x,hx,hMove⟩ := (hI y).1 hyq
    exact ⟨x,(old x).2 ⟨hx,(move_preserves_first C (M:=M) hMove).2 hyFirst⟩,hMove⟩
  let bound : T := ⟨ZFSet.prod E.val β.val,prod_ground C M E.property β.property⟩
  obtain ⟨J,hJ⟩ := modelSep (n:=4) C M transportGraphF ![g,Zero,I,D] bound
  have hExact (y z : T) :
      ZFSet.pair y.val z.val ∈ J.val ↔ y.val ∈ E.val ∧ z.val ∈ β.val ∧
        ∃ x : T, x.val ∈ D.val ∧ Move C g Zero x y ∧ ZFSet.pair x.val z.val ∈ I.val := by
    constructor
    · intro h
      let w : T := ⟨_,C.transitive h J.property⟩
      have hh := (hJ w).1 h
      have hp : ZFSet.pair y.val z.val ∈ ZFSet.prod E.val β.val := hh.1
      exact ⟨(ZFSet.pair_mem_prod.1 hp).1,(ZFSet.pair_mem_prod.1 hp).2,
        (realize_transportGraphF C (M:=M) w g Zero I D y z rfl).1 hh.2⟩
    · rintro ⟨hy,hz,h⟩
      have hp : ZFSet.pair y.val z.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨hy,hz⟩
      let w : T := ⟨_,C.transitive hp bound.property⟩
      exact (hJ w).2 ⟨hp,(realize_transportGraphF C (M:=M) w g Zero I D y z rfl).2 h⟩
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
    obtain ⟨_,_,x,hx,hm,hxw⟩ := (hExact y' w₁).1 h₁
    obtain ⟨_,_,x',hx',hm',hx'w⟩ := (hExact y' w₂).1 h₂
    have he := move_injective C hL hGV hG hP ((old x).1 hx).1 ((old x').1 hx').1 hm hm'
    exact hFn.single _ _ _ hxw (he.symm ▸ hx'w)
  · intro y hy y' hy' z hz hh
    obtain ⟨_,_,x,hx,hm,hxw⟩ := (hExact y z).1 hh.1
    obtain ⟨_,_,x',hx',hm',hx'w⟩ := (hExact y' z).1 hh.2
    have he := hInj x hx x' hx' z hz ⟨hxw,hx'w⟩
    exact move_functional C hL hGV hG hP ((old x).1 hx).1 hm (he.symm ▸ hm')

include M in
/-- The prior-ground action stays in the actual condition pool: legality,
functional bits, Easton support, and the local cardinal witnesses are all
transported. -/
theorem action_closure {A W L Bit R K g Zero p : T}
    (hL : GraphFunction L.val A.val K.val) (hK : K.val.IsOrdinal)
    (hGV : Condition C g A W L Bit R) (hG : Rows C g A W L Zero)
    (hP : Condition C p A W L Bit R) : ∃! q : T, Condition C q A W L Bit R ∧ Image C g Zero p q := by
  obtain ⟨q,hq⟩ := exists_image C (M:=M) A W L Bit R K g Zero p hL hK hGV hP
  refine ⟨q,⟨⟨image_preserves_valid C hL hq hGV hP,
    image_preserves_partial C hL hGV hG hP hq,image_preserves_support C hq hP,
    image_preserves_size C (M:=M) hL hGV hG hP hq⟩,hq⟩,?_⟩
  exact fun q' hq' => image_unique C hq'.2 hq

#print axioms action_closure

end KYGroundModel.PriorEastonAction
