import KYPriorEastonBoundedScope
import KYPriorInternalInjectionArithmetic
import KYPriorHighChoicePacking
import KYPriorNativeSquare

set_option maxHeartbeats 800000
set_option Elab.async false

/-! Genuine graph injections of each bounded tuple stratum into a smaller
ordinal, by finite internal product coding and actual internal power sets. -/
namespace KYGroundModel.PriorEastonSize
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonStages
open KYGroundModel.UltrapowerSentence (boundedEx realize_boundedEx)
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorInternalInjection
open KYGroundModel.PriorHighFamily (injection_shrink_domain)
open KYGroundModel.WBaseClosure (modelSep)
open KYFinalRank (ωSet)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C

def productGround (A B : T) : T := ⟨ZFSet.prod A.val B.val,prod_ground C M A.property B.property⟩

def leftLiftRel (F x y : T) : Prop :=
  ∃ a b d : T, x.val=ZFSet.pair a.val b.val ∧ y.val=ZFSet.pair a.val d.val ∧
    ZFSet.pair b.val d.val∈F.val

def leftLiftF : Formula 2 :=
  .ex (.ex (.ex (.ex (.ex
    ((pairAt 5 4 3).and ((pairAt 4 2 1).and ((pairAt 3 2 0).and (pairMemAt 6 1 0))))))))

include M in
theorem realize_leftLiftF (p F x y : T) (hp : p.val=ZFSet.pair x.val y.val) :
    realize GroundMem leftLiftF (extend p (fun _ => F)) ↔ leftLiftRel F x y := by
  simp only [leftLiftF,leftLiftRel,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
  change (∃ x' y' a b d : T, p.val=ZFSet.pair x'.val y'.val ∧
    x'.val=ZFSet.pair a.val b.val ∧ y'.val=ZFSet.pair a.val d.val ∧ ZFSet.pair b.val d.val∈F.val) ↔ _
  constructor
  · rintro ⟨x',y',a,b,d,he,hx,hy,hF⟩
    obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
    exact ⟨a,b,d,e₁.symm.trans hx,e₂.symm.trans hy,hF⟩
  · rintro ⟨a,b,d,hx,hy,hF⟩
    exact ⟨x,y,a,b,d,hp,hx,hy,hF⟩

theorem injection_product_left (A : T) {B D F : T} (hF : Injection C F B D) :
    ∃ G : T, Injection C G (productGround M A B) (productGround M A D) := by
  have fields {x a b : T} {E : T} (hx : x.val∈(productGround M A E).val)
      (he : x.val=ZFSet.pair a.val b.val) : a.val∈A.val ∧ b.val∈E.val :=
    ZFSet.pair_mem_prod.1 (he ▸ hx)
  obtain ⟨G,hG,_⟩ := injection_of_bounded_formula C M (productGround M A B) (productGround M A D)
    leftLiftF (fun _ => F) (leftLiftRel F) (fun p x y hp => realize_leftLiftF M p F x y hp) (by
      intro x hx
      obtain ⟨a,ha,b,hb,he⟩ := ZFSet.mem_prod.1 hx
      obtain ⟨d,hd,hF'⟩ := hF.1.total b hb
      let a' : T := ⟨a,C.transitive ha A.property⟩
      let b' : T := ⟨b,C.transitive hb B.property⟩
      let d' : T := ⟨d,C.transitive hd D.property⟩
      let y : T := ⟨_,rawPair_ground C M a'.property d'.property⟩
      exact ⟨y,ZFSet.pair_mem_prod.2 ⟨ha,hd⟩,⟨a',b',d',he,rfl,hF'⟩⟩) (by
      rintro x hx y z hy hz ⟨a,b,d,hx₁,hy₁,h₁⟩ ⟨a',b',d',hx₂,hy₂,h₂⟩
      obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.1 (hx₁.symm.trans hx₂)
      have eb : b'=b := Subtype.ext e₂.symm
      have ed : d=d' := Subtype.ext (hF.1.single _ _ _ h₁ (eb ▸ h₂))
      exact Subtype.ext (hy₁.trans ((Subtype.ext e₁ : a=a') ▸ ed ▸ hy₂.symm))) (by
      rintro x y hx hy z hz ⟨a,b,d,hx₁,hz₁,h₁⟩ ⟨a',b',d',hx₂,hz₂,h₂⟩
      obtain ⟨ea,ed⟩ := ZFSet.pair_inj.1 (hz₁.symm.trans hz₂)
      have ed' : d'=d := Subtype.ext ed.symm
      have eb := hF.2 b (fields hx hx₁).2 b' (fields hy hx₂).2 d (fields hz hz₁).2 ⟨h₁,ed' ▸ h₂⟩
      exact Subtype.ext (hx₁.trans ((Subtype.ext ea : a=a') ▸ eb ▸ hx₂.symm)))
  exact ⟨G,hG⟩

def iterProduct (γ : T) : ℕ → T
  | 0 => γ
  | k+1 => productGround M γ (iterProduct γ k)

theorem finite_tuple_injection (γ : T) (sq : T)
    (hsq : Injection C sq (productGround M γ γ) γ) :
    ∀ k : ℕ, ∃ F : T, Injection C F (iterProduct M γ k) γ := by
  intro k
  induction k with
  | zero => exact identity_injection C M γ
  | succ k ih =>
    obtain ⟨I,hI⟩ := ih
    obtain ⟨J,hJ⟩ := injection_product_left M γ hI
    exact injection_compose C M hJ hsq

def imageBitAt {n : ℕ} (F x y : Fin n) : Formula n :=
  boundedEx x (pairMemAt F.succ 0 y.succ)

def ImageBit (F x y : T) : Prop :=
  ∃ z : T, z.val∈x.val ∧ ZFSet.pair z.val y.val∈F.val

def imageExactAt {n : ℕ} (F x y : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 y.succ) (imageBitAt F.succ x.succ 0))

def ImageExact (F x y : T) : Prop :=
  ∀ z : T, z.val∈y.val ↔ ImageBit F x z

include M in
theorem realize_imageBitAt {n : ℕ} (F x y : Fin n) (env : Fin n → T) :
    realize GroundMem (imageBitAt F x y) env ↔ ImageBit (env F) (env x) (env y) := by
  simp only [imageBitAt,ImageBit,realize_boundedEx C,realize_pairMemAt C M]
  rfl

include M in
theorem realize_imageExactAt {n : ℕ} (F x y : Fin n) (env : Fin n → T) :
    realize GroundMem (imageExactAt F x y) env ↔ ImageExact (env F) (env x) (env y) := by
  simp only [imageExactAt,ImageExact,Axioms.realize_all,Axioms.realize_equiv,realize,realize_imageBitAt (M:=M)]
  rfl

def imagePairF : Formula 2 := .ex (.ex ((pairAt 2 1 0).and (imageExactAt 3 1 0)))

include M in
theorem realize_imagePairF (p F x y : T) (hp : p.val=ZFSet.pair x.val y.val) :
    realize GroundMem imagePairF (extend p (fun _ => F)) ↔ ImageExact F x y := by
  simp only [imagePairF,realize,ground_realize_pairAt C M,realize_imageExactAt (M:=M)]
  change (∃ a b : T, p.val=ZFSet.pair a.val b.val ∧ ImageExact F a b) ↔ _
  constructor
  · rintro ⟨a,b,he,h⟩
    obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
    rwa [show a=x from Subtype.ext ha,show b=y from Subtype.ext hb] at h
  · exact fun h => ⟨x,y,hp,h⟩

include M in
theorem injection_into_internal_power {F D E A Pow : T}
    (hI : Injection C F A D) (hP : InternalPower C D Pow)
    (hE : ∀ x : T, x.val∈E.val → x.val⊆A.val) :
    ∃ H : T, Injection C H E Pow := by
  obtain ⟨H,hH,_⟩ := injection_of_bounded_formula C M E Pow imagePairF (fun _ => F)
    (ImageExact F) (fun p x y hp => realize_imagePairF M p F x y hp) (by
      intro x hx
      obtain ⟨Y,hY⟩ := modelSep (n:=2) C M (imageBitAt 1 2 0) ![F,x] D
      have le : Y.val⊆D.val := fun z hz => ((hY ⟨z,C.transitive hz Y.property⟩).1 hz).1
      refine ⟨Y,(hP Y).2 le,fun z => ?_⟩
      have hz := (hY z).trans (and_congr Iff.rfl
        (realize_imageBitAt (M:=M) 1 2 0 (extend z ![F,x])))
      refine hz.trans ⟨And.right,fun hp => ⟨?_,hp⟩⟩
      obtain ⟨a,ha,hpair⟩ := hp
      obtain ⟨u,_,v,hv,he⟩ := hI.1.entries _ hpair
      change z.val∈D.val
      rw [(ZFSet.pair_inj.1 he).2]
      exact hv) (by
      intro x _ y z _ _ hy hz
      exact PriorEastonTransport.exact_set_unique C (fun p => (hy p).trans (hz p).symm)) (by
      intro x y hx hy z _ hzx hzy
      apply PriorEastonTransport.exact_set_unique C
      intro a
      suffices direction : ∀ b c : T, b.val∈E.val → c.val∈E.val → ImageExact F b z →
          ImageExact F c z → a.val∈b.val → a.val∈c.val by
        exact ⟨direction x y hx hy hzx hzy,direction y x hy hx hzy hzx⟩
      intro b c hb hc hzb hzc hab
      obtain ⟨v,hv,hev⟩ := hI.1.total a.val (hE b hb hab)
      let v' : T := ⟨v,C.transitive hv D.property⟩
      obtain ⟨a',ha',hev'⟩ := (hzc v').1 ((hzb v').2 ⟨a,hab,hev⟩)
      have ee := hI.2 a (hE b hb hab) a' (hE c hc ha') v' hv ⟨hev,hev'⟩
      exact ee.symm ▸ ha')
  exact ⟨H,hH⟩

include M in
theorem small_stratum {Ω K γ E : T} (hΩ : Ω.val=ωSet) (hK : Inaccessible C Ω K)
    (hγ : γ.val∈K.val) (hΩγ : Ω.val∈γ.val) (hc : Cardinal C γ)
    (hE : ∀ p : T, p.val∈E.val → p.val⊆tupleScope γ.val) :
    ∃ β H : T, β.val∈K.val ∧ Injection C H E β := by
  obtain ⟨sq,hsq⟩ := PriorOrdinalSquare.infinite_initial_square M Ω hΩ γ hc
    (fun z hz => hc.1.isTransitive.mem_trans hz hΩγ)
  obtain ⟨F,hF⟩ := finite_tuple_injection M γ sq hsq 4
  obtain ⟨Pow,β,G,hPow,hβ,_,hG⟩ := hK.2.2 γ hγ
  obtain ⟨I,hI⟩ := injection_into_internal_power M hF hPow hE
  have hG' : Injection C G Pow β := ⟨hG.fn,hG.one⟩
  obtain ⟨H,hH⟩ := injection_compose C M hI hG'
  exact ⟨β,H,hβ,hH⟩

#print axioms small_stratum

end KYGroundModel.PriorEastonSize
