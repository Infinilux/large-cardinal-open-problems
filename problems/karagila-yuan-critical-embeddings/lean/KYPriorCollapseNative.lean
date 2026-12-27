import KYPriorCollapseTransfer
import KYPriorEastonForcingCodes
import KYPriorEastonSupport
import KYGroundAtomicDefinability

set_option maxHeartbeats 800000
set_option Elab.async false

/-! Literal prior-owned preparatory collapse conditions: exactly the
functional subgraphs of S×T admitting an actual prior-owned injection
into K. The ambient size of the transitive prior ground never appears. -/
namespace KYGroundModel.PriorCollapseNative
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (boundedAll boundedEx realize_boundedAll realize_boundedEx)
open KYGroundModel.PriorInternalInjection
open KYGroundModel.CriticalSentenceParts (GraphFunction arrowAt realize_arrowAt)
open KYGroundModel.UltrapowerSentence (oneToOneAt)
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonAssembly (zero one)
open KYGroundModel.PriorEastonForcingCodes
open KYGroundModel.PriorCollapseTransfer (Product PairKey pairKeyAt realize_pairKeyAt)
open KYGroundModel.GroundAtomic (prodMemAt realize_prodMemAt)
open KYGroundModel.WBaseClosure (modelSep)
open KYFinalRank (ωSet natSet mem_ωSet)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C

def Functional (p : T) : Prop :=
  ∀ a x y : T, ZFSet.pair a.val x.val∈p.val → ZFSet.pair a.val y.val∈p.val → x=y

structure IsCollapse (K S B p : T) : Prop where
  sub : p.val⊆ZFSet.prod S.val B.val
  functional : Functional p
  small : ∃ I : T, Injection C I p K

def nativeInjectionAt {n : ℕ} (F A B : Fin n) : Formula n :=
  (arrowAt F A B).and (oneToOneAt F A B)

include M in
theorem realize_nativeInjectionAt {n : ℕ} (F A B : Fin n) (ρ : Fin n → T) :
    realize GroundMem (nativeInjectionAt F A B) ρ ↔ Injection C (ρ F) (ρ A) (ρ B) := by
  simp only [nativeInjectionAt,Injection,realize,realize_arrowAt C M,oneToOneAt,
    realize_boundedAll C,Axioms.realize_imp,realize_pairMemAt C M]
  rfl

def functionalAt {n : ℕ} (p : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.all (Axioms.imp
    ((pairMemAt p.succ.succ.succ 2 1).and (pairMemAt p.succ.succ.succ 2 0)) (.eq 1 0))))

include M in
theorem realize_functionalAt {n : ℕ} (p : Fin n) (ρ : Fin n → T) :
    realize GroundMem (functionalAt p) ρ ↔ Functional (ρ p) := by
  simp only [functionalAt,Functional,Axioms.realize_all,Axioms.realize_imp,
    realize,realize_pairMemAt C M, and_imp]
  rfl

def collapseAt {n : ℕ} (K S B p : Fin n) : Formula n :=
  (boundedAll p (prodMemAt 0 S.succ B.succ)).and
    ((functionalAt p).and (.ex (nativeInjectionAt 0 p.succ K.succ)))

include M in
theorem realize_collapseAt {n : ℕ} (K S B p : Fin n) (ρ : Fin n → T) :
    realize GroundMem (collapseAt K S B p) ρ ↔ IsCollapse (ρ K) (ρ S) (ρ B) (ρ p) := by
  simp only [collapseAt,realize,realize_boundedAll C,realize_prodMemAt C M,
    realize_functionalAt (M:=M),realize_nativeInjectionAt (M:=M)]
  constructor
  · rintro ⟨sub,hfun,hI⟩
    exact ⟨fun a ha => sub ⟨a,C.transitive ha (ρ p).property⟩ ha,hfun,hI⟩
  · exact fun h => ⟨fun a ha => h.sub ha,h.functional,h.small⟩

def ExactPool (K S B Q : T) : Prop := ∀ p : T, p.val∈Q.val ↔ IsCollapse K S B p

include M in
theorem actual_collapse_pool (K S B : T) : ∃ Q : T, ExactPool K S B Q := by
  let D := Product M S B
  obtain ⟨A,hA,hPow⟩ := internal_power_ground C M D.property
  obtain ⟨Q,hQ⟩ := modelSep (n:=3) C M (collapseAt 1 2 3 0) ![K,S,B] ⟨A,hA⟩
  exact ⟨Q,fun p => ((hQ p).trans (and_congr Iff.rfl
    (realize_collapseAt (M:=M) 1 2 3 0 (extend p ![K,S,B])))).trans
    ⟨And.right,fun h => ⟨(hPow p.val).2 ⟨p.property,h.sub⟩,h⟩⟩⟩

def added (p a x : T) : T :=
  ⟨insert (ZFSet.pair a.val x.val) p.val,insert_ground C M (rawPair_ground C M a.property x.property) p.property⟩

def GoesTo (p a x : T) : Prop := ZFSet.pair a.val x.val∈p.val

def Domain (p a : T) : Prop := ∃ x : T, GoesTo p a x

def insertLiftAt {n : ℕ} (I Sq p z o a b : Fin n) : Formula n :=
  Axioms.disj ((Formula.mem a p).and (.ex ((pairMemAt I.succ a.succ 0).and
    (pairKeyAt Sq.succ z.succ 0 b.succ)))) ((Formula.not (.mem a p)).and (pairKeyAt Sq o z b))

def InsertLift (I Sq p z o a b : T) : Prop :=
  (a.val∈p.val ∧ ∃ x : T, ZFSet.pair a.val x.val∈I.val ∧ PairKey Sq z x b) ∨
    (a.val∉p.val ∧ PairKey Sq o z b)

def insertLiftF : Formula 6 :=
  .ex (.ex ((pairAt 2 1 0).and (insertLiftAt 3 4 5 6 7 1 0)))

include M in
theorem realize_insertLiftF (r I Sq p z o a b : T) (hr : r.val=ZFSet.pair a.val b.val) :
    realize GroundMem insertLiftF (extend r ![I,Sq,p,z,o]) ↔ InsertLift I Sq p z o a b := by
  simp only [insertLiftF,insertLiftAt,InsertLift,realize,ground_realize_pairAt C M,
    realize_pairMemAt C M,realize_pairKeyAt (M:=M),Axioms.realize_disj]
  change (∃ a' b' : T, r.val=ZFSet.pair a'.val b'.val ∧ InsertLift I Sq p z o a' b') ↔ _
  constructor
  · rintro ⟨a',b',he,hw⟩
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.1 (he.symm.trans hr)
    rwa [show a'=a from Subtype.ext h₁,show b'=b from Subtype.ext h₂] at hw
  · exact fun h => ⟨a,b,hr,h⟩

include M in
theorem injection_insert {K p I Sq : T} (z o a : T)
    (hz : z.val∈K.val) (ho : o.val∈K.val) (hne : z≠o)
    (hI : Injection C I p K) (hSq : Injection C Sq (Product M K K) K) :
    ∃ J : T, Injection C J ⟨insert a.val p.val,insert_ground C M a.property p.property⟩ K := by
  let D : T := ⟨insert a.val p.val,insert_ground C M a.property p.property⟩
  have pick (x y : T) (hx : x.val∈K.val) (hy : y.val∈K.val) :
      ∃ c : T, c.val∈K.val ∧ PairKey Sq x y c := by
    obtain ⟨c,hc,h⟩ := hSq.1.total _ (ZFSet.pair_mem_prod.2 ⟨hx,hy⟩)
    exact ⟨⟨c,C.transitive hc K.property⟩,hc,h⟩
  have onetype {x y u v c : T} (hx : x.val∈K.val) (hy : y.val∈K.val) (hu : u.val∈K.val) (hv : v.val∈K.val)
      (hc : c.val∈K.val) (h₁ : PairKey Sq x y c) (h₂ : PairKey Sq u v c) : x=u ∧ y=v := by
    let ab : T := ⟨_,rawPair_ground C M x.property y.property⟩
    let cd : T := ⟨_,rawPair_ground C M u.property v.property⟩
    have he := hSq.2 ab (ZFSet.pair_mem_prod.2 ⟨hx,hy⟩) cd (ZFSet.pair_mem_prod.2 ⟨hu,hv⟩) c hc ⟨h₁,h₂⟩
    obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.1 (congrArg Subtype.val he)
    exact ⟨Subtype.ext e₁,Subtype.ext e₂⟩
  have inK {u x : T} (h : ZFSet.pair u.val x.val∈I.val) : x.val∈K.val := by
    obtain ⟨_,_,d,hd,he⟩ := hI.1.entries _ h
    exact (ZFSet.pair_inj.1 he).2.symm ▸ hd
  obtain ⟨J,hJ,_⟩ := injection_of_bounded_formula C M D K insertLiftF ![I,Sq,p,z,o]
    (InsertLift I Sq p z o) (fun r a b h => realize_insertLiftF M r I Sq p z o a b h) (by
      intro x hx
      by_cases hxp : x.val∈p.val
      · obtain ⟨d,hd,hxd⟩ := hI.1.total x.val hxp
        let d' : T := ⟨d,C.transitive hd K.property⟩
        obtain ⟨c,hc,hzc⟩ := pick z d' hz hd
        exact ⟨c,hc,Or.inl ⟨hxp,d',hxd,hzc⟩⟩
      · obtain ⟨c,hc,hzc⟩ := pick o z ho hz
        exact ⟨c,hc,Or.inr ⟨hxp,hzc⟩⟩) (by
      intro u _ b c _ _ h₁ h₂
      rcases h₁ with ⟨hu,x,hx,he⟩|⟨hu,he⟩ <;> rcases h₂ with ⟨hu',y,hy,he'⟩|⟨hu',he'⟩
      · have hxy : x=y := Subtype.ext (hI.1.single _ _ _ hx hy)
        exact Subtype.ext (hSq.1.single _ _ _ he (hxy.symm ▸ he'))
      · exact (hu' hu).elim
      · exact (hu hu').elim
      · exact Subtype.ext (hSq.1.single _ _ _ he he')) (by
      intro u w huD hwD c hc h₁ h₂
      rcases h₁ with ⟨hu,x,hx,he⟩|⟨hu,he⟩ <;> rcases h₂ with ⟨hw,y,hy,he'⟩|⟨hw,he'⟩
      · have hxy := (onetype hz (inK hx) hz (inK hy) hc he he').2
        exact hI.2 u hu w hw x (inK hx) ⟨hx,hxy.symm ▸ hy⟩
      · exact (hne (onetype hz (inK hx) ho hz hc he he').1).elim
      · exact (hne (onetype hz (inK hy) ho hz hc he' he).1).elim
      · have e₁ := (ZFSet.mem_insert_iff.1 huD).resolve_right hu
        have e₂ := (ZFSet.mem_insert_iff.1 hwD).resolve_right hw
        exact Subtype.ext (e₁.trans e₂.symm))
  exact ⟨J,hJ⟩

theorem add_condition {K Ω S B p a x Sq : T}
    (hΩ : Ω.val=ωSet) (hΩK : Ω.val∈K.val) (hK : K.val.IsOrdinal)
    (hSq : Injection C Sq (Product M K K) K)
    (hp : IsCollapse K S B p) (ha : a.val∈S.val) (hx : x.val∈B.val)
    (fresh : ¬ Domain p a) : IsCollapse K S B (added M p a x) := by
  refine ⟨?_,?_,?_⟩
  · intro b hb
    rcases ZFSet.mem_insert_iff.1 hb with rfl|hn
    · exact ZFSet.pair_mem_prod.2 ⟨ha,hx⟩
    · exact hp.sub hn
  · intro u y z hy hz
    rcases ZFSet.mem_insert_iff.1 hy with e₁|hy <;> rcases ZFSet.mem_insert_iff.1 hz with e₂|hz
    · exact Subtype.ext (ZFSet.pair_inj.1 (e₁.trans e₂.symm)).2
    · have eq : u=a := Subtype.ext (ZFSet.pair_inj.1 e₁).1
      exact (fresh ⟨z,eq ▸ hz⟩).elim
    · have eq : u=a := Subtype.ext (ZFSet.pair_inj.1 e₂).1
      exact (fresh ⟨y,eq ▸ hy⟩).elim
    · exact hp.functional u y z hy hz
  · obtain ⟨I,hI⟩ := hp.small
    have hz0 : (zero C M).val=natSet 0 := natSet_zero.symm
    have hz1 : (one C M).val=natSet 1 := by
      rw [show (1 : ℕ)=0+1 from rfl,natSet_succ,natSet_zero]
      ext y
      simp [one]
    have h0 := hK.isTransitive.mem_trans (hΩ.symm ▸ (mem_ωSet _).2 ⟨0,hz0⟩) hΩK
    have h1 := hK.isTransitive.mem_trans (hΩ.symm ▸ (mem_ωSet _).2 ⟨1,hz1⟩) hΩK
    have h01 : zero C M≠one C M := by
      intro e
      have he := congrArg Subtype.val e
      exact (Nat.zero_ne_one (KYFinalRank.natSet_inj (hz0.symm.trans (he.trans hz1))))
    let v : T := ⟨_,rawPair_ground C M a.property x.property⟩
    exact injection_insert M (zero C M) (one C M) v h0 h1 h01 hI hSq

#print axioms actual_collapse_pool
#print axioms add_condition

end KYGroundModel.PriorCollapseNative
