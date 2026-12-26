import Goldberg.Q52Uniformization
import Goldberg.Q52HighNormalMeasure

/-! Conditional Q5.2 using the small violation of choice principle SVC.
Only an ordinal-product presentation of one collecting set of the required
cofinal witnesses is used. Neither SVC nor this local presentation is being
claimed to follow from bare rank Berkeley. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- An actual product presentation, no choices of representatives. -/
def ProductPresented (X W : M.Domain) : Prop :=
  ∃ η D p, M.IsOrdinal η ∧ M.IsCartesianProduct J D X η ∧
    M.IsSetFunctionFromTo J p D W ∧ M.IsSetSurjectiveOnto J p D W

/-- The small violation of choice hypothesis with a single parameter. -/
def SmallViolationOfChoice (X : M.Domain) : Prop :=
  ∀ W, ProductPresented z X W

section SVCLanguage
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate SVCRowHit / svcRowHit_m[𝒞] (X p γ a i) in M using I :=
  ⟪∃ x ∈ X, ∃ f, ProductValue(x,i,f,p) ∧ cofSeq(f,γ,a)⟫
set_predicate SVCFirstRow / svcFirstRow_m[𝒞] (X p γ a i) in M using I :=
  ⟪SVCRowHit(X,p,γ,a,i) ∧ ∀ j ∈ i, ¬ SVCRowHit(X,p,γ,a,j)⟫
end SVCLanguage

/-- Reduce any product-presented collecting set W to an internal pool P
whose every local fiber is an actual surjective image of X. The first
ordinal component is chosen by a least-ordinal rule. No x or f is chosen
uniformly. A pointwise default within a nonempty fiber merely extends a
partial surjection to a total one for this one fiber. -/
theorem product_presented_cofinal_pool {X W S γ : M.Domain}
    (presentation : ProductPresented z X W)
    (hit : ∀ a, M.mem a S → ∃ f, M.mem f W ∧ M.IsCofinalOrdinalSequence J f γ a) :
    ∃ P, (∀ a, M.mem a S → ∃ f, M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a) ∧
      ∀ a, M.mem a S → ∃ L, (∀ f, M.mem f L ↔ M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a) ∧
        ModelOnto z X L := by
  obtain ⟨η,D,p,ord,prod,fn,onto⟩ := presentation
  have first (a : M.Domain) (as_ : M.mem a S) :
      ∃ i, M.mem i η ∧ SVCFirstRow J X p γ a i := by
    obtain ⟨f,fW,cf⟩ := hit a as_
    obtain ⟨d,dD,df⟩ := onto f fW
    obtain ⟨x,xX,i,iη,hp⟩ := (prod d).mp dD
    obtainₛ A,hA := ⟪i ∈ η | SVCRowHit(X,p,γ,a,i)⟫ using J
    obtain ⟨k,ka,least⟩ := ord.least_eq_l z.1 (fun i ia => ((hA i).mp ia).1)
      ⟨i,(hA i).mpr ⟨iη,x,xX,f,⟨d,hp,df⟩,cf⟩⟩
    have kη := ((hA k).mp ka).1
    exact ⟨k,kη,((hA k).mp ka).2,fun j jk r => by
      rcases least j ((hA j).mpr ⟨ord.transitive k kη j jk,r⟩) with eq | kj
      · exact KP.mem_irrefl_d (ZF.modelsKP z) k (eq ▸ jk)
      · exact KP.mem_irrefl_d (ZF.modelsKP z) k ((ord.mem kη).transitive j jk _ kj)⟩
  obtainₛ h,hf,hr := ⟪a ∈ S ↦ i ∈ η | SVCFirstRow(X,p,γ,a,i)⟫ using J
  case unique =>
    intro a _ i j li lj
    have inside {k} (r : SVCRowHit J X p γ a k) : M.mem k η := by
      obtain ⟨x,_,f,pv,_⟩ := r
      obtain ⟨d,hp,df⟩ := pv
      obtain ⟨x',_,k',k'η,hq⟩ := (prod d).mp (fn.input_mem_of_pairMember df)
      exact ((J).injective hp hq).2.symm ▸ k'η
    rcases ord.compare_eq_l z.1 (inside li.1) (inside lj.1) with eq | lt | gt
    · exact eq
    · exact (lj.2 i lt li.1).elim
    · exact (li.2 j gt lj.1).elim
  case bound =>
    intro a i _ li
    obtain ⟨x,_,f,pv,_⟩ := li.1
    obtain ⟨d,hp,df⟩ := pv
    obtain ⟨x',_,i',i'η,hq⟩ := (prod d).mp (fn.input_mem_of_pairMember df)
    exact ((J).injective hp hq).2.symm ▸ i'η
  obtainₛ P,hP := ⟪f ∈ W | ∃ a ∈ S, cofSeq(f,γ,a) ∧
    ∃ i, rd_entry0_sat_l(a,i,h) ∧ ∃ x ∈ X, ProductValue(x,i,f,p)⟫ using J
  have hitP (a : M.Domain) (ha : M.mem a S) :
      ∃ f, M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a := by
    obtain ⟨i,_,ai⟩ := hf.2.2 a ha
    obtain ⟨x,xX,f,pv,cf⟩ := ((hr a i).mp ai).2.1
    have fW : M.mem f W := by obtain ⟨d,_,df⟩ := pv; exact fn.output_mem_of_pairMember df
    exact ⟨f,(hP f).mpr ⟨fW,a,ha,cf,i,ai,x,xX,pv⟩,cf⟩
  refine ⟨P,hitP,?_⟩
  intro a ha
  obtainₛ L,hL := ⟪f ∈ P | cofSeq(f,γ,a)⟫ using J
  obtain ⟨i,iη,ai⟩ := hf.2.2 a ha
  obtain ⟨f₀,f₀P,cf₀⟩ := hitP a ha
  have f₀L := (hL f₀).mpr ⟨f₀P,cf₀⟩
  obtainₛ g,gf,gr := ⟪x ∈ X ↦ f ∈ L | (f ∈ L ∧ ProductValue(x,i,f,p)) ∨
    (f = f₀ ∧ ¬ ∃ y ∈ L, ProductValue(x,i,y,p))⟫ using J
  · intro x _
    by_cases ex : ∃ y, M.mem y L ∧ ProductValue J x i y p
    · obtain ⟨y,yL,py⟩ := ex
      exact ⟨y,.inl ⟨yL,py⟩⟩
    · exact ⟨f₀,.inr ⟨rfl,ex⟩⟩
  · intro x _ f g hf hg
    rcases hf with ⟨fL,pf⟩ | ⟨rfl,no⟩ <;> rcases hg with ⟨gL,pg⟩ | ⟨rfl,no'⟩
    · exact productValue_unique z fn pf pg
    · exact (no' ⟨f,fL,pf⟩).elim
    · exact (no ⟨g,gL,pg⟩).elim
    · rfl
  · intro x f _ h
    exact h.elim And.left (fun r => r.1.symm ▸ f₀L)
  refine ⟨L,hL,g,gf,?_⟩
  intro f fL
  obtain ⟨fP,cf⟩ := (hL f).mp fL
  obtain ⟨_,a',_,cf',j,a'j,x,xX,pv⟩ := (hP f).mp fP
  have eq : a = a' := by
    obtain ⟨R,rg,un⟩ := cf.isLimit.2.2
    obtain ⟨T,tg,un'⟩ := cf'.isLimit.2.2
    obtain rfl := z.1.eq_of_same_members R T (fun x => (rg x).trans (tg x).symm)
    exact z.1.eq_of_same_members a a' (fun x => (un x).trans (un' x).symm)
  subst a'
  obtain rfl := hf.1.2 a i j ai a'j
  exact ⟨x,xX,(gr x f).mpr ⟨xX,.inl ⟨fL,pv⟩⟩⟩

/-- The *local* product-presentation hypothesis, for a specified normal U
on delta. No SVC throughout the universe, no product presentation of the
whole domain P(Ord), and no simultaneous wellordering is an input. -/
def LocalCofinalProductCover (X δ U : M.Domain) : Prop :=
  ∀ γ S, M.mem γ δ → M.mem S U →
    (∀ a, M.mem a S → M.mem γ a ∧ M.IsCofinality J γ a) →
    ∃ W, ProductPresented z X W ∧
      ∀ a, M.mem a S → ∃ f, M.mem f W ∧ M.IsCofinalOrdinalSequence J f γ a

/-- A single small parameter X suffices for relative-to-this-measure
product presentations. This is the useful local criterion; the full
global SVC assumption is not needed. -/
theorem regulars_large_of_local_product_cover {ω δ U X P κ : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (normal : OrdNormal z δ U) (ultra : Maximal_d (ℳ := M) δ U)
    (uniform : ∀ A b, M.mem A U → M.mem b δ → ∃ a, M.mem a A ∧ M.mem b a)
    (pow : M.IsPowerSetOf P X) (hart : M.IsHartogsNumber J κ P)
    (κδ : M.mem κ δ) (cover : LocalCofinalProductCover z X δ U) :
    ∃ R, M.mem R U ∧ ∀ a, M.mem a R ↔ M.mem a δ ∧ M.IsRegularCardinal J a := by
  apply regulars_large_of_thin_local_pools z hw wδ reg normal ultra uniform
  intro γ S γδ SU cf
  obtain ⟨W,prod,hit⟩ := cover γ S γδ SU cf
  obtain ⟨Q,hitQ,small⟩ := product_presented_cofinal_pool z prod hit
  refine ⟨Q,hitQ,?_⟩
  intro A AU sub
  obtain ⟨a,aA,κa⟩ := uniform A κ AU κδ
  obtain ⟨L,loc,onto⟩ := small a (sub a aA)
  exact ⟨a,L,aA,loc,fun h => no_onto_above_hartogs z pow hart
    (reg.1.1.mem (ultra.1.1 A AU a aA)) κa (modelOnto_comp z onto h)⟩

/-- Relative Mahloness from this concrete local cover. -/
theorem weaklyMahlo_of_local_product_cover {ω δ U X P κ : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (normal : OrdNormal z δ U) (ultra : Maximal_d (ℳ := M) δ U)
    (clubs : ∀ C, Oc_club_d δ C → M.mem C U)
    (pow : M.IsPowerSetOf P X) (hart : M.IsHartogsNumber J κ P)
    (κδ : M.mem κ δ) (cover : LocalCofinalProductCover z X δ U) :
    WeaklyMahlo z ω δ := by
  obtain ⟨R,RU,hr⟩ := regulars_large_of_local_product_cover z hw wδ reg normal ultra
    (uniform_of_contains_clubs z reg ultra.1 ultra.2.1 clubs) pow hart κδ cover
  refine ⟨wδ,reg,fun C cc => ?_⟩
  obtain ⟨A,AU,ar,ac⟩ := ultra.1.2.2.2 R C RU (clubs C cc)
  obtain ⟨a,ha⟩ := ultra.2.1 A AU
  exact ⟨a,ac a ha,((hr a).mp (ar a ha)).2⟩

/-- For each prescribed sufficiently high regular normal measure, global
SVC implies the required *local* presentations. Actual ZF Collection
creates W, not a choice function. Warning: global SVC contradicts the
rank-Berkeley thin-stationary-set theorem (paper argument), so this
specialization must not be counted as a consistent RB case solution. -/
theorem svc_gives_local_cofinal_product_cover {δ U X : M.Domain}
    (svc : SmallViolationOfChoice z X) :
    LocalCofinalProductCover z X δ U := by
  intro γ S _ _ cf
  have ex (a : M.Domain) (ha : M.mem a S) :
      ∃ f, M.IsCofinalOrdinalSequence J f γ a := (cf a ha).2.hasCofinalSequence
  obtainₛ (via [ex]) W,hW := ⟪∀ a ∈ S, ∃ f ∈ W, cofSeq(f,γ,a)⟫ using J
  exact ⟨W,svc W,hW⟩

/-- A fixed small X and local presentations on sufficiently high normal
measures would solve Question 5.2. The hypothesis is narrower than global
SVC, but its derivation from bare rank Berkeley remains open. -/
theorem question52_of_rankBerkeley_local_product {ω lam X : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (cover : ∀ δ U, M.mem lam δ → M.IsRegularCardinal J δ → Maximal_d (ℳ := M) δ U →
      OrdNormal z δ U → LocalCofinalProductCover z X δ U) :
    Question52 z ω lam := by
  obtainₛ P,pow := ⟪𝒫(X)⟫
  obtain ⟨κ,hκ⟩ := ZF.exists_hartogsNumber z J P
  obtain ⟨δ,U,κδ,lδ,reg,ult,norm,clubs⟩ := unbounded_normal_measures_of_rankBerkeley z hw rb hκ.1
  exact ⟨δ,lδ,weaklyMahlo_of_local_product_cover z hw
    (reg.1.1.transitive lam lδ ω rb.2.1) reg norm ult clubs pow hκ κδ
    (cover δ U lδ reg ult norm)⟩

/-- Formal specialization only. Do not present RB + SVC as a genuine
consistent extra-hypothesis case: Goldberg's bound on atoms together
with a small forcing restoring AC rules out this conjunction. -/
theorem question52_of_rankBerkeley_and_svc {ω lam X : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (svc : SmallViolationOfChoice z X) : Question52 z ω lam :=
  question52_of_rankBerkeley_local_product z hw rb
    (fun _ _ _ _ _ _ => svc_gives_local_cofinal_product_cover z svc)

end Goldberg.Internal

#print axioms Goldberg.Internal.product_presented_cofinal_pool
#print axioms Goldberg.Internal.regulars_large_of_local_product_cover
#print axioms Goldberg.Internal.weaklyMahlo_of_local_product_cover
#print axioms Goldberg.Internal.svc_gives_local_cofinal_product_cover
#print axioms Goldberg.Internal.question52_of_rankBerkeley_local_product
#print axioms Goldberg.Internal.question52_of_rankBerkeley_and_svc

