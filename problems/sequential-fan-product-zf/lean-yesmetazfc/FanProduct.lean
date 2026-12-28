import FanCompact

namespace SequentialFan
open YesMetaZFC.SetTheory InnerModel Definitional.Project Descriptive Topology Combinatorics
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include Z

set_predicate ProdOpen_d / prodOpen_m (X Y τ σ Q W) in M using Z,I :=
  ⟪W⊆Q ∧ ∀ p∈W, ∃ x∈X, ∃ y∈Y, kpair_sat_l(p,x,y) ∧
    ∃ U∈τ, ∃ V∈σ, x∈U ∧ y∈V ∧
      ∀ a∈U, ∀ b∈V, ∀ q, kpair_sat_l(q,a,b) → q∈W⟫

structure ProductTopology (X Y τ σ Q T : M.Domain) : Prop where
  points : M.IsCartesianProduct I Q X Y
  opens : ∀ W, M.mem W T ↔ ProdOpen_d X Y τ σ Q W

theorem product_exists (X Y τ σ : M.Domain) :
    ∃ Q T, ProductTopology Z X Y τ σ Q T := by
  obtainₛ Q,hQ := ⟪X × Y⟫ using I
  obtainₛ P,hP := ⟪𝒫(Q)⟫
  obtainₛ T,hT := ⟪W∈P | ProdOpen_d(X,Y,τ,σ,Q,W)⟫ using I
  exact ⟨Q,T,hQ,fun W => (hT W).trans ⟨And.right,fun h => ⟨(hP W).mpr h.1,h⟩⟩⟩

theorem ProductTopology.top {X Y τ σ Q T : M.Domain} (h : ProductTopology Z X Y τ σ Q T)
    (hτ : Top_d X τ) (hσ : Top_d Y σ) : Top_d Q T := by
  refine ⟨fun W hW => ((h.opens W).mp hW).1,?_,?_,?_,?_⟩
  · refine (h.opens Q).mpr ⟨fun _ h => h,fun p hp => ?_⟩
    obtain ⟨x,hx,y,hy,hp⟩ := (h.points p).mp hp
    exact ⟨x,hx,y,hy,hp,X,hτ.2.1,Y,hσ.2.1,hx,hy,fun a ha b hb q hq => (h.points q).mpr ⟨a,ha,b,hb,hq⟩⟩
  · obtainₛ e,he := ⟪∅[M]⟫
    exact ⟨e,he,(h.opens e).mpr ⟨fun p hp => (he p hp).elim,fun p hp => (he p hp).elim⟩⟩
  · intro U V hU hV
    obtainₛ W,hW := ⟪p∈U | p∈V⟫
    refine ⟨W,hW,(h.opens W).mpr ⟨fun p hp => ((h.opens U).mp hU).1 p ((hW p).mp hp).1,?_⟩⟩
    intro p hp
    obtain ⟨x,hx,y,hy,hp',A,hA,B,hB,hxA,hyB,rect⟩ := ((h.opens U).mp hU).2 p ((hW p).mp hp).1
    obtain ⟨x',hx',y',hy',hp'',C,hC,D,hD,hxC,hyD,rect'⟩ := ((h.opens V).mp hV).2 p ((hW p).mp hp).2
    obtain ⟨rfl,rfl⟩ := I.injective hp' hp''
    obtain ⟨E,hE,he⟩ := hτ.2.2.2.1 A C hA hC
    obtain ⟨F,hF,hf⟩ := hσ.2.2.2.1 B D hB hD
    exact ⟨x,hx,y,hy,hp',E,he,F,hf,(hE x).mpr ⟨hxA,hxC⟩,(hF y).mpr ⟨hyB,hyD⟩,
      fun a ha b hb q hq => (hW q).mpr
        ⟨rect a ((hE a).mp ha).1 b ((hF b).mp hb).1 q hq,rect' a ((hE a).mp ha).2 b ((hF b).mp hb).2 q hq⟩⟩
  · intro A hA
    obtainₛ U,hU := ⟪⋃A⟫
    refine ⟨U,hU,(h.opens U).mpr ⟨fun p hp => ?_,?_⟩⟩
    · obtain ⟨V,hV,hpV⟩ := (hU p).mp hp
      exact ((h.opens V).mp (hA V hV)).1 p hpV
    · intro p hp
      obtain ⟨V,hV,hpV⟩ := (hU p).mp hp
      obtain ⟨x,hx,y,hy,hp',C,hC,D,hD,hxC,hyD,rect⟩ := ((h.opens V).mp (hA V hV)).2 p hpV
      exact ⟨x,hx,y,hy,hp',C,hC,D,hD,hxC,hyD,fun a ha b hb q hq => (hU q).mpr ⟨V,hV,rect a ha b hb q hq⟩⟩

theorem ProductTopology.rectangle {X Y τ σ Q T U V : M.Domain}
    (h : ProductTopology Z X Y τ σ Q T) (hτ : Top_d X τ) (hσ : Top_d Y σ)
    (hU : M.mem U τ) (hV : M.mem V σ) :
    ∃ W, M.mem W T ∧ M.IsCartesianProduct I W U V := by
  obtainₛ W,hW := ⟪U × V⟫ using I
  have sub : M.MemberSubset W Q := fun p hp => by
    obtain ⟨x,hx,y,hy,hp⟩ := (hW p).mp hp
    exact (h.points p).mpr ⟨x,hτ.1 U hU x hx,y,hσ.1 V hV y hy,hp⟩
  refine ⟨W,(h.opens W).mpr ⟨sub,fun p hp => ?_⟩,hW⟩
  obtain ⟨x,hx,y,hy,hp⟩ := (hW p).mp hp
  exact ⟨x,hτ.1 U hU x hx,y,hσ.1 V hV y hy,hp,U,hU,V,hV,hx,hy,
    fun a ha b hb q hq => (hW q).mpr ⟨a,ha,b,hb,hq⟩⟩

/-- Uniform tail neighborhood through the apex, with a single internal threshold. -/
theorem Fan.uniform_tail {ω S P X τ m : M.Domain}
    (h : Fan Z ω S P X τ) (hm : M.mem m ω) :
    ∃ U, M.mem U τ ∧ M.mem P U ∧ ∀ p, M.mem p U ↔ p=P ∨
      ∃ i k, M.mem i S ∧ M.mem k ω ∧ M.mem m k ∧ I.Codes p i k := by
  obtainₛ E,hE := ⟪{P}⟫
  obtainₛ U,hU := ⟪p∈X | p∈E ∨ ∃ i∈S, ∃ k∈ω, m∈k ∧ kpair_sat_l(p,i,k)⟫ using I
  have read p : M.mem p U ↔ p=P ∨ ∃ i k, M.mem i S ∧ M.mem k ω ∧ M.mem m k ∧ I.Codes p i k := by
    refine (hU p).trans ⟨fun hp => ?_,fun hp => ?_⟩
    · rcases hp.2 with he|⟨i,hi,k,hk,hmk,hp'⟩
      · exact Or.inl ((hE p).mp he)
      · exact Or.inr ⟨i,k,hi,hk,hmk,hp'⟩
    · rcases hp with rfl | ⟨i,k,hi,hk,hmk,hp⟩
      · exact ⟨h.apex Z,Or.inl ((hE p).mpr rfl)⟩
      · exact ⟨(h.points p).mpr (Or.inr ((h.prod p).mpr ⟨i,hi,k,hk,hp⟩)),Or.inr ⟨i,hi,k,hk,hmk,hp⟩⟩
  exact ⟨U,(h.opens U).mpr ⟨fun p hp => ((hU p).mp hp).1,fun _ i hi =>
      ⟨m,hm,fun k hk hmk p hp => (read p).mpr (Or.inr ⟨i,k,hi,hk,hmk,hp⟩)⟩⟩,
      (read P).mpr (Or.inl rfl),read⟩

/-- A diagonal level is good for an index if every spine in that pair
has its point at this level in the given apex neighborhood. -/
set_predicate GoodAt_d / goodAt_m (ν U n k) in M using I :=
  ⟪∀ b, Formula.satisfies_orderedPairMem_iff(b,n,ν) → ∀ p, kpair_sat_l(p,b,k) → p∈U⟫
set_predicate LeastGood_d / leastGood_m (ω ν U n k) in M using Z,I :=
  ⟪k∈ω ∧ GoodAt_d(ν,U,n,k) ∧ ∀ j∈k, ¬ GoodAt_d(ν,U,n,j)⟫
theorem Fan.diagonal {ω B ν P X τ U : M.Domain} (hw : M.IsOmega ω)
    (hr : Russell_d Z ω B ν) (h : Fan Z ω B P X τ)
    (hU : M.mem U τ) (hp : M.mem P U) :
    ∃ g, M.IsSetFunctionFromTo I g ω ω ∧ ∀ n k, M.PairMember I n k g → GoodAt_d Z ν U n k := by
  have existsGood n (hn : M.mem n ω) : ∃ k, M.mem k ω ∧ GoodAt_d Z ν U n k := by
    obtain ⟨a,b,_,pair⟩ := hr.2.1 n hn
    have ha := (pair a).mpr (Or.inl rfl)
    have hb := (pair b).mpr (Or.inr rfl)
    obtain ⟨m,hm,tail₁⟩ := ((h.opens U).mp hU).2 hp a (hr.1.input_mem_of_pairMember ha)
    obtain ⟨n',hn',tail₂⟩ := ((h.opens U).mp hU).2 hp b (hr.1.input_mem_of_pairMember hb)
    obtain ⟨k,hk,hmk,hnk⟩ := above Z hw hm hn'
    refine ⟨k,hk,fun c hc p hp' => ?_⟩
    rcases (pair c).mp hc with rfl|rfl
    · exact tail₁ k hk hmk p hp'
    · exact tail₂ k hk hnk p hp'
  obtainₛ g,hg,read := ⟪n∈ω ↦ k∈ω | LeastGood_d(ω,ν,U,n,k)⟫ using I
  case total =>
    intro n hn
    obtainₛ D,hD := ⟪k∈ω | GoodAt_d(ν,U,n,k)⟫ using I
    obtain ⟨k,hk,hg⟩ := existsGood n hn
    obtain ⟨m,hm,hmin⟩ := (hw.isOrdinal K).least_eq_l Z.1 (fun j hj => ((hD j).mp hj).1) ⟨k,(hD k).mpr ⟨hk,hg⟩⟩
    refine ⟨m,((hD m).mp hm).1,((hD m).mp hm).2,?_⟩
    intro j hj hgood
    have hjω := (hw.isOrdinal K).transitive m ((hD m).mp hm).1 j hj
    rcases hmin j ((hD j).mpr ⟨hjω,hgood⟩) with e|h
    · exact KP.mem_irrefl_d K m (e ▸ hj)
    · exact KP.mem_irrefl_d K j ((hw.members_areOrdinals K j hjω).transitive m h j hj)
  case unique =>
    intro n _ a b ha hb
    rcases (hw.isOrdinal K).compare_eq_l Z.1 ha.1 hb.1 with e|h|h
    · exact e
    · exact (hb.2.2 a h ha.2.1).elim
    · exact (ha.2.2 b h hb.2.1).elim
  case bound => exact fun _ _ _ h => h.1
  exact ⟨g,hg,fun n k hnk => ((read n k).mp hnk).2.2.1⟩

set_predicate Grid_d / grid_m (ν P R p) in M using I :=
  ⟪∃ x∈P, ∃ y∈R, ∃ b k g n, kpair_sat_l(p,x,y) ∧ kpair_sat_l(x,b,k) ∧ kpair_sat_l(y,g,n) ∧
    Formula.satisfies_orderedPairMem_iff(b,n,ν) ∧ Formula.satisfies_orderedPairMem_iff(n,k,g)⟫

theorem grid_not_closed {ω B ν P X τ H R Y σ Q T A : M.Domain}
    (hw : M.IsOmega ω) (hr : Russell_d Z ω B ν)
    (hX : Fan Z ω B P X τ) (hH : M.IsFunctionSpace I H ω ω)
    (hY : Fan Z ω H R Y σ) (hQ : ProductTopology Z X Y τ σ Q T)
    (hA : ∀ p, M.mem p A ↔ M.mem p Q ∧ Grid_d Z ν P R p) :
    ¬ Tp_closed_d Q T A := by
  rintro ⟨_,U,hU,hu⟩
  obtain ⟨p,hp⟩ := I.total P R
  have hpQ := (hQ.points p).mpr ⟨P,hX.apex Z,R,hY.apex Z,hp⟩
  have hpA : ¬ M.mem p A := by
    intro h
    obtain ⟨_,x,hx,y,hy,b,k,g,n,hxy,hbk,hgn,hbn,hnk⟩ := (hA p).mp h
    obtain ⟨e,_⟩ := I.injective hp hxy
    exact hX.iso_ne Z hx e.symm
  obtain ⟨x,hx,y,hy,hxy,V,hV,W,hW,hxV,hyW,rect⟩ :=
    ((hQ.opens U).mp hU).2 p ((hu p).mpr ⟨hpQ,hpA⟩)
  obtain ⟨rfl,rfl⟩ := I.injective hp hxy
  obtain ⟨g,hg,good⟩ := hX.diagonal Z hw hr hV hxV
  obtain ⟨m,hm,tail⟩ := ((hY.opens W).mp hW).2 hyW g ((hH g).mpr hg)
  obtain ⟨n,hs,hn⟩ := hw.1.2 m hm
  obtain ⟨b,hb,hbn⟩ := Russell.onto Z hr n hn
  obtain ⟨k,hk,hnk⟩ := hg.2.2 n hn
  obtain ⟨x,hx⟩ := I.total b k
  obtain ⟨y,hy⟩ := I.total g n
  obtain ⟨q,hq⟩ := I.total x y
  have hxX := (hX.points x).mpr (Or.inr ((hX.prod x).mpr ⟨b,hb,k,hk,hx⟩))
  have hyY := (hY.points y).mpr (Or.inr ((hY.prod y).mpr ⟨g,(hH g).mpr hg,n,hn,hy⟩))
  have hqQ := (hQ.points q).mpr ⟨x,hxX,y,hyY,hq⟩
  exact ((hu q).mp (rect x (good n k hnk b hbn x hx) y (tail n hn hs.predecessor_mem y hy) q hq)).2
    ((hA q).mpr ⟨hqQ,x,(hX.prod x).mpr ⟨b,hb,k,hk,hx⟩,y,(hY.prod y).mpr ⟨g,(hH g).mpr hg,n,hn,hy⟩,b,k,g,n,hq,hx,hy,hbn,hnk⟩)

end SequentialFan
