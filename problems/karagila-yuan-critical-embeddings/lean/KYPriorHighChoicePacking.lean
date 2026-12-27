import KYPriorHighLocalSlices
import KYPriorInternalInjectionArithmetic
import KYPriorGroundWellOrderTransfer

set_option maxHeartbeats 1700000
set_option Elab.async false

/-! Selecting actual ground-coded injections and tagging the union
by the first index containing each element. No external Choice about
ownership of the selected family is used. -/
namespace KYGroundModel.PriorHighFamily

open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering Index choiceGraph)
open KYGroundModel.PriorInternalInjection
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

private def injectionAt {n} (F A B : Fin n) : Formula n :=
  (arrowAt F A B).and (oneToOneAt F A B)

include M in
private theorem realize_injectionAt {n} (F A B : Fin n) (env : Fin n → T) :
    realize GroundMem (injectionAt F A B) env ↔ Injection C (env F) (env A) (env B) := by
  simp only [injectionAt,Injection,realize,realize_arrowAt C M,oneToOneAt,
    realize_boundedAll C,Axioms.realize_imp,realize_pairMemAt C M]
  rfl

private def candidateF : Formula 4 :=
  .ex (.ex ((pairAt 2 1 0).and
    (boundedEx 4 ((pairMemAt 4 2 0).and (injectionAt 1 0 6)))))

include M in
private theorem realize_candidateF (z F B a i I : T) (hz : z.val = ZFSet.pair i.val I.val) :
    realize GroundMem candidateF (extend z ![F,B,a]) ↔
      ∃ D : T, D.val ∈ B.val ∧ ZFSet.pair i.val D.val ∈ F.val ∧ Injection C I D a := by
  simp only [candidateF,realize,ground_realize_pairAt C M,realize_boundedEx C,
    realize_pairMemAt C M,realize_injectionAt C M]
  change (∃ j I' : T, z.val = ZFSet.pair j.val I'.val ∧
    ∃ D : T, D.val ∈ B.val ∧ ZFSet.pair j.val D.val ∈ F.val ∧ Injection C I' D a) ↔ _
  constructor
  · rintro ⟨j,I',he,h⟩
    obtain ⟨hi,hI⟩ := ZFSet.pair_inj.1 (he.symm.trans hz)
    rwa [show j=i from Subtype.ext hi,show I'=I from Subtype.ext hI] at h
  · exact fun h => ⟨i,I,hz,h⟩

def OwnChoice (α F B a S : T) : Prop :=
  (∀ i : T, i.val ∈ α.val → ∃! I : T, ZFSet.pair i.val I.val ∈ S.val) ∧
  (∀ i I D : T, i.val ∈ α.val → D.val ∈ B.val → ZFSet.pair i.val I.val ∈ S.val →
    ZFSet.pair i.val D.val ∈ F.val → Injection C I D a)

include M in
theorem choose_actual_injections (AC : GroundWellOrdering C) {α F B a : T}
    (hF : GraphFunction F.val α.val B.val)
    (h : ∀ i D : T, i.val ∈ α.val → D.val ∈ B.val → ZFSet.pair i.val D.val ∈ F.val →
      ∃ I : T, Injection C I D a) :
    ∃ S : T, OwnChoice C α F B a S := by
  let E : T := ⟨ZFSet.sUnion B.val,sUnion_ground C M B.property⟩
  obtain ⟨v,hv,hV⟩ := internal_power_ground C M (prod_ground C M E.property a.property)
  let V : T := ⟨v,hv⟩
  let bound : T := ⟨ZFSet.prod α.val V.val,prod_ground C M α.property V.property⟩
  obtain ⟨L,hL⟩ := modelSep (n:=3) C M candidateF ![F,B,a] bound
  have hV' (D I : T) (hD : D.val ∈ B.val) (hI : Injection C I D a) : I.val ∈ V.val :=
    (hV I.val).2 ⟨I.property,fun z hz => by
      obtain ⟨x,hx,y,hy,he⟩ := hI.1.entries _ hz
      exact he.symm ▸ ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_sUnion.2 ⟨D.val,hD,hx⟩,hy⟩⟩
  have read (i I : T) (hi : i.val ∈ α.val) :
      ZFSet.pair i.val I.val ∈ L.val ↔
      ∃ D : T, D.val ∈ B.val ∧ ZFSet.pair i.val D.val ∈ F.val ∧ Injection C I D a := by
    constructor
    · intro hL'
      let z : T := ⟨_,C.transitive hL' L.property⟩
      exact (realize_candidateF C M z F B a i I rfl).1 ((hL z).1 hL').2
    · rintro ⟨D,hD,hD',hI⟩
      have hp : ZFSet.pair i.val I.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨hi,hV' D I hD hI⟩
      let z : T := ⟨_,C.transitive hp bound.property⟩
      exact (hL z).2 ⟨hp,(realize_candidateF C M z F B a i I rfl).2 ⟨D,hD,hD',hI⟩⟩
  obtain ⟨S,hS,hSub⟩ := choiceGraph (M:=M) (K:=α) AC L (by
    intro i
    let i' : T := ⟨i.val,C.transitive i.property α.property⟩
    obtain ⟨d,hd,he⟩ := hF.total i.val i.property
    let D : T := ⟨d,C.transitive hd B.property⟩
    obtain ⟨I,hI⟩ := h i' D i.property hd he
    exact ⟨I,(read i' I i.property).2 ⟨D,hd,he,hI⟩⟩)
  refine ⟨S,fun i hi => hS ⟨i.val,hi⟩,fun i I D hi _ hI hD => ?_⟩
  obtain ⟨D',_,hD',hInj⟩ := (read i I hi).1 (hSub ⟨i.val,hi⟩ I hI)
  have he : D'=D := Subtype.ext (hF.single _ _ _ hD' hD)
  exact he ▸ hInj

def Contains (x i F B : T) : Prop :=
  ∃ D : T, D.val ∈ B.val ∧ ZFSet.pair i.val D.val ∈ F.val ∧ x.val ∈ D.val

def FirstContains (x i F B : T) : Prop :=
  Contains C x i F B ∧ ∀ j : T, j.val ∈ i.val → ¬ Contains C x j F B

private def containsAt {n : ℕ} (x i F B : Fin n) : Formula n :=
  boundedEx B ((pairMemAt F.succ i.succ 0).and (.mem x.succ 0))

private def firstContainsAt {n : ℕ} (x i F B : Fin n) : Formula n :=
  (containsAt x i F B).and (boundedAll i (.not (containsAt x.succ 0 F.succ B.succ)))

include M in
private theorem realize_containsAt {n : ℕ} (x i F B : Fin n) (env : Fin n → T) :
    realize GroundMem (containsAt x i F B) env ↔ Contains C (env x) (env i) (env F) (env B) := by
  simp only [containsAt,Contains,realize_boundedEx C,realize,realize_pairMemAt C M]
  rfl

include M in
private theorem realize_firstContainsAt {n : ℕ} (x i F B : Fin n) (env : Fin n → T) :
    realize GroundMem (firstContainsAt x i F B) env ↔ FirstContains C (env x) (env i) (env F) (env B) := by
  simp only [firstContainsAt,FirstContains,realize,realize_boundedAll C,realize_containsAt C M]
  rfl

private theorem first_index {α F B : T} (hα : α.val.IsOrdinal) (x : T)
    (h : UnionRows C α F B x.val) :
    ∃ i : T, i.val ∈ α.val ∧ FirstContains C x i F B := by
  let S : Set T := {i | i.val ∈ α.val ∧ Contains C x i F B}
  obtain ⟨i,D,hi,hD,he,hx⟩ := h
  have hn : S.Nonempty := ⟨i,hi,D,hD,he,hx⟩
  obtain ⟨i,hi,hLeast⟩ := (InvImage.wf (fun z : T => z.val) ZFSet.mem_wf).has_min S hn
  exact ⟨i,hi.1,hi.2,fun j hj hC => hLeast j ⟨hα.isTransitive.mem_trans hj hi.1,hC⟩ hj⟩

private theorem first_index_unique {α F B : T} (hα : α.val.IsOrdinal) {x i j : T}
    (hi : i.val ∈ α.val) (hj : j.val ∈ α.val)
    (hI : FirstContains C x i F B) (hJ : FirstContains C x j F B) : i=j := by
  rcases ZFSet.IsOrdinal.mem_trichotomous (hα.mem hi) (hα.mem hj) with h|h|h
  · exact (hJ.2 i h hI.1).elim
  · exact Subtype.ext h
  · exact (hI.2 j h hJ.1).elim

private def tagF : Formula 4 :=
  .ex (.ex (.ex (.ex (.ex ((pairAt 5 4 3).and ((pairAt 3 2 1).and
    ((firstContainsAt 4 2 6 7).and ((pairMemAt 8 2 0).and (pairMemAt 0 4 1)))))))))

private def Tag (F B S x t : T) : Prop :=
  ∃ i v I : T, t.val = ZFSet.pair i.val v.val ∧ FirstContains C x i F B ∧
    ZFSet.pair i.val I.val ∈ S.val ∧ ZFSet.pair x.val v.val ∈ I.val

include M in
private theorem realize_tagF (z F B S x t : T) (hz : z.val = ZFSet.pair x.val t.val) :
    realize GroundMem tagF (extend z ![F,B,S]) ↔ Tag C F B S x t := by
  simp only [tagF,Tag,realize,ground_realize_pairAt C M,realize_firstContainsAt C M,realize_pairMemAt C M]
  change (∃ x' t' i v I : T, z.val = ZFSet.pair x'.val t'.val ∧
    t'.val = ZFSet.pair i.val v.val ∧ FirstContains C x' i F B ∧
    ZFSet.pair i.val I.val ∈ S.val ∧ ZFSet.pair x'.val v.val ∈ I.val) ↔ Tag C F B S x t
  constructor
  · rintro ⟨x',t',i,v,I,he,ht',hi,hI,hx'⟩
    obtain ⟨hx,ht⟩ := ZFSet.pair_inj.1 (he.symm.trans hz)
    have ex : x'=x := Subtype.ext hx
    exact ⟨i,v,I,ht.symm ▸ ht',ex ▸ hi,hI,hx ▸ hx'⟩
  · rintro ⟨i,v,I,ht,hi,hI,hx⟩
    exact ⟨x,t,i,v,I,hz,ht,hi,hI,hx⟩

include M in
/-- Actual union injection into α × a via the least containing fiber
and the actual family of injections into a already chosen in the ground. -/
theorem union_injection_product {α F B E a S : T}
    (hα : α.val.IsOrdinal) (hF : GraphFunction F.val α.val B.val)
    (hS : OwnChoice C α F B a S)
    (hE : ∀ z, z ∈ E.val ↔ UnionRows C α F B z) :
    ∃ H : T, Injection C H E ⟨ZFSet.prod α.val a.val,prod_ground C M α.property a.property⟩ := by
  let D : T := ⟨ZFSet.prod α.val a.val,prod_ground C M α.property a.property⟩
  have parts (i v t : T) (ht : t.val ∈ D.val) (he : t.val = ZFSet.pair i.val v.val) :
      i.val ∈ α.val ∧ v.val ∈ a.val := ZFSet.pair_mem_prod.1 (he ▸ ht)
  have selEq (i I J : T) (hi : i.val ∈ α.val) (hI : ZFSet.pair i.val I.val ∈ S.val)
      (hJ : ZFSet.pair i.val J.val ∈ S.val) : I=J := by
    obtain ⟨p,_,hp⟩ := hS.1 i hi
    exact (hp I hI).trans (hp J hJ).symm
  obtain ⟨H,hH,_⟩ := injection_of_bounded_formula C M E D tagF ![F,B,S] (Tag C F B S)
    (fun z x t h => realize_tagF C M z F B S x t h) (by
    intro x hx
    obtain ⟨i,hi,hFirst⟩ := first_index C hα x ((hE _).1 hx)
    obtain ⟨D',hD,hD',hx'⟩ := hFirst.1
    obtain ⟨I,hI,_⟩ := hS.1 i hi
    have hi' := hS.2 i I D' hi hD hI hD'
    obtain ⟨v,hv,hxv⟩ := hi'.1.total x.val hx'
    let v' : T := ⟨v,C.transitive hv a.property⟩
    let t : T := ⟨ZFSet.pair i.val v,rawPair_ground C M i.property v'.property⟩
    exact ⟨t,ZFSet.pair_mem_prod.2 ⟨hi,hv⟩,i,v',I,rfl,hFirst,hI,hxv⟩)
    (by
      rintro x _ y z hy hz ⟨i,v,I,hye,hi,hI,hxv⟩ ⟨j,w,J,hze,hj,hJ,hxw⟩
      have hiα := (parts i v y hy hye).1
      have hjα := (parts j w z hz hze).1
      have he := first_index_unique C hα hiα hjα hi hj
      subst j
      have hIJ := selEq i I J hiα hI hJ
      subst J
      obtain ⟨D',hD,hD',_⟩ := hi.1
      have hInj := hS.2 i I D' hiα hD hI hD'
      have ev : v.val=w.val := hInj.1.single _ _ _ hxv hxw
      have ev' : v=w := Subtype.ext ev
      exact Subtype.ext (hye.trans (ev'.symm ▸ hze.symm)))
    (by
      rintro x y _ _ z hz ⟨i,v,I,hz₁,hi,hI,hxv⟩ ⟨j,w,J,hz₂,hj,hJ,hyw⟩
      obtain ⟨ei,ev⟩ := ZFSet.pair_inj.1 (hz₁.symm.trans hz₂)
      have e : i=j := Subtype.ext ei
      have e' : v=w := Subtype.ext ev
      subst j; subst w
      obtain ⟨hiα,hva⟩ := parts i v z hz hz₁
      have hIJ := selEq i I J hiα hI hJ
      subst J
      obtain ⟨D₁,hD₁,hD₁',hx⟩ := hi.1
      obtain ⟨D₂,_,hD₂',hy⟩ := hj.1
      have hEq : D₁=D₂ := Subtype.ext (hF.single _ _ _ hD₁' hD₂')
      have hInj := hS.2 i I D₁ hiα hD₁ hI hD₁'
      exact hInj.2 x hx y (hEq.symm ▸ hy) v hva ⟨hxv,hyw⟩)
  exact ⟨H,hH⟩

private def readPairF : Formula 2 :=
  .ex (.ex ((pairAt 2 1 0).and (pairMemAt 3 1 0)))

include M in
theorem injection_shrink_domain {F A A' B : T}
    (hAA' : A'.val ⊆ A.val) (hF : Injection C F A B) :
    ∃ G : T, Injection C G A' B := by
  obtain ⟨G,hG,_⟩ := injection_of_bounded_formula C M A' B readPairF (extend F emptyEnv)
    (fun x y => ZFSet.pair x.val y.val ∈ F.val) (by
      intro z x y hz
      simp only [readPairF,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
      change (∃ a b : T, z.val = ZFSet.pair a.val b.val ∧ ZFSet.pair a.val b.val ∈ F.val) ↔ _
      constructor
      · rintro ⟨a,b,he,h⟩
        obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 (he.symm.trans hz)
        rwa [ha,hb] at h
      · exact fun h => ⟨x,y,hz,h⟩) (by
      intro x hx
      obtain ⟨y,hy,he⟩ := hF.1.total x.val (hAA' hx)
      exact ⟨⟨y,C.transitive hy B.property⟩,hy,he⟩)
    (fun x _ y z _ _ h₁ h₂ => Subtype.ext (hF.1.single x.val y.val z.val h₁ h₂))
    (fun x y hx hy z hz h₁ h₂ => hF.2 x (hAA' hx) y (hAA' hy) z hz ⟨h₁,h₂⟩)
  exact ⟨G,hG⟩

include M in
/-- The exact high-stage union law follows from a single owned square
injection for the active stage a. Neither regularity of a⁺ nor a prior
global cardinal arithmetic package is postulated. -/
theorem internalSmallUnion_of_square (AC : GroundWellOrdering C) {K α a b : T}
    (hα : α.val.IsOrdinal) (ha : a.val.IsOrdinal) (hαa : α.val ⊆ a.val)
    (hs : SuccCard C K a b)
    (square : ∃ J : T, Injection C J ⟨ZFSet.prod a.val a.val,prod_ground C M a.property a.property⟩ a) :
    InternalSmallUnion C α b := by
  intro F B E hF hFD hE
  obtain ⟨S,hS⟩ := choose_actual_injections C M AC hF (by
    intro i D hi hD hrow
    obtain ⟨β,I,hβ,hI⟩ := hFD i D hi hD hrow
    exact shrink_small_of_successor C M ha hs hβ ⟨I,hI⟩)
  obtain ⟨I,hI⟩ := union_injection_product C M hα hF hS hE
  obtain ⟨J,hJ⟩ := square
  let Pα : T := ⟨ZFSet.prod α.val a.val,prod_ground C M α.property a.property⟩
  obtain ⟨J',hJ'⟩ := injection_shrink_domain C M (A':=Pα) (by
    intro p hp
    obtain ⟨x,hx,y,hy,he⟩ := ZFSet.mem_prod.1 hp
    exact he.symm ▸ ZFSet.pair_mem_prod.2 ⟨hαa hx,hy⟩) hJ
  obtain ⟨G,hG⟩ := injection_compose C M hI hJ'
  exact ⟨a,G,hs.2.2.1,hG⟩

#print axioms choose_actual_injections
#print axioms union_injection_product
#print axioms internalSmallUnion_of_square

end KYGroundModel.PriorHighFamily
