import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Topology.Closure
import YesMetaZFC.SetTheory.Combinatorics.Splitting
import YesMetaZFC.SetTheory.FunctionCoordinates

/-! The actual set-valued sequential fan in an arbitrary model of ZF.
The apex is the set of all isolated points, distinct by Foundation. -/
namespace SequentialFan
open YesMetaZFC.SetTheory InnerModel Definitional.Project Descriptive Topology Combinatorics
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include Z

set_predicate FanOpen_d / fanOpen_m (ω S P X U) in M using Z,I :=
  ⟪U ⊆ X ∧ (P∈U → ∀ i∈S, ∃ m∈ω, ∀ k∈ω, m∈k →
      ∀ p, kpair_sat_l(p,i,k) → p∈U)⟫

structure Fan (ω S P X τ : M.Domain) : Prop where
  prod : M.IsCartesianProduct I P S ω
  points : ∀ x, M.mem x X ↔ x=P ∨ M.mem x P
  opens : ∀ U, M.mem U τ ↔ FanOpen_d ω S P X U

theorem above {ω a b : M.Domain} (hw : M.IsOmega ω)
    (ha : M.mem a ω) (hb : M.mem b ω) : ∃ n, M.mem n ω ∧ M.mem a n ∧ M.mem b n := by
  let o := hw.isOrdinal K
  rcases o.compare_eq_l Z.1 ha hb with rfl | h | h
  · obtain ⟨n,hn,hw⟩ := hw.1.2 a ha
    exact ⟨n,hw,hn.predecessor_mem,hn.predecessor_mem⟩
  · obtain ⟨n,hn,hw⟩ := hw.1.2 b hb
    exact ⟨n,hw,(hn a).mpr (Or.inl h),hn.predecessor_mem⟩
  · obtain ⟨n,hn,hw⟩ := hw.1.2 a ha
    exact ⟨n,hw,hn.predecessor_mem,(hn b).mpr (Or.inl h)⟩

theorem fan_exists (ω S : M.Domain) : ∃ P X τ, Fan Z ω S P X τ := by
  obtainₛ P,hP := ⟪S × ω⟫ using I
  obtainₛ X,hX := ⟪P ∪ {P}⟫
  obtainₛ D,hD := ⟪𝒫(X)⟫
  obtainₛ τ,hτ := ⟪U∈D | FanOpen_d(ω,S,P,X,U)⟫ using I
  exact ⟨P,X,τ,⟨hP,fun x => (hX x).trans or_comm,fun U => (hτ U).trans
    ⟨And.right,fun h => ⟨(hD U).mpr h.1,h⟩⟩⟩⟩

theorem Fan.apex {ω S P X τ : M.Domain} (h : Fan Z ω S P X τ) : M.mem P X :=
  (h.points P).mpr (Or.inl rfl)

theorem Fan.iso_ne {ω S P X τ p : M.Domain} (h : Fan Z ω S P X τ)
    (hp : M.mem p P) : p ≠ P := by
  rintro rfl
  exact KP.mem_irrefl_d K p hp

theorem Fan.top {ω S P X τ : M.Domain} (hw : M.IsOmega ω)
    (h : Fan Z ω S P X τ) : Top_d X τ := by
  refine ⟨fun U hU => ((h.opens U).mp hU).1,?_,?_,?_,?_⟩
  · apply (h.opens X).mpr
    refine ⟨fun _ hx => hx,fun _ i hi => ?_⟩
    obtain ⟨e,_,he⟩ := hw.1.1
    exact ⟨e,he,fun k hk _ p hp => (h.points p).mpr (Or.inr ((h.prod p).mpr ⟨i,hi,k,hk,hp⟩))⟩
  · obtainₛ e,he := ⟪∅[M]⟫
    exact ⟨e,he,(h.opens e).mpr ⟨fun x hx => (he x hx).elim,fun hp => (he P hp).elim⟩⟩
  · intro U V hu hv
    obtainₛ W,hW := ⟪x∈U | x∈V⟫
    refine ⟨W,hW,(h.opens W).mpr ⟨fun x hx => ((h.opens U).mp hu).1 x ((hW x).mp hx).1,?_⟩⟩
    intro hp i hi
    obtain ⟨m,hm,hm'⟩ := ((h.opens U).mp hu).2 ((hW P).mp hp).1 i hi
    obtain ⟨n,hn,hn'⟩ := ((h.opens V).mp hv).2 ((hW P).mp hp).2 i hi
    obtain ⟨q,hq,hmq,hnq⟩ := above Z hw hm hn
    exact ⟨q,hq,fun k hk hqk p hp => (hW p).mpr
      ⟨hm' k hk ((hw.members_areOrdinals K k hk).transitive q hqk m hmq) p hp,
       hn' k hk ((hw.members_areOrdinals K k hk).transitive q hqk n hnq) p hp⟩⟩
  · intro A hA
    obtainₛ U,hU := ⟪⋃A⟫
    refine ⟨U,hU,(h.opens U).mpr ⟨fun x hx => ?_,?_⟩⟩
    · obtain ⟨V,hV,hxV⟩ := (hU x).mp hx
      exact ((h.opens V).mp (hA V hV)).1 x hxV
    · intro hp i hi
      obtain ⟨V,hV,hpV⟩ := (hU P).mp hp
      obtain ⟨m,hm,tail⟩ := ((h.opens V).mp (hA V hV)).2 hpV i hi
      exact ⟨m,hm,fun k hk hmk p hp => (hU p).mpr ⟨V,hV,tail k hk hmk p hp⟩⟩

theorem Fan.single_open {ω S P X τ p U : M.Domain} (h : Fan Z ω S P X τ)
    (hp : M.mem p P) (hU : ∀ x, M.mem x U ↔ x=p) : M.mem U τ :=
  (h.opens U).mpr ⟨fun x hx => ((hU x).mp hx).symm ▸ (h.points p).mpr (Or.inr hp),
    fun hP => (h.iso_ne Z hp ((hU P).mp hP).symm).elim⟩

theorem Fan.point_compl_open {ω S P X τ p U : M.Domain} (_hw : M.IsOmega ω)
    (h : Fan Z ω S P X τ) (hp : M.mem p P)
    (hU : ∀ x, M.mem x U ↔ M.mem x X ∧ x≠p) : M.mem U τ := by
  obtain ⟨i,hi,k,hk,hp'⟩ := (h.prod p).mp hp
  refine (h.opens U).mpr ⟨fun x hx => ((hU x).mp hx).1,fun _ j hj =>
    ⟨k,hk,fun n hn hkn q hq => (hU q).mpr ⟨(h.points q).mpr (Or.inr ((h.prod q).mpr ⟨j,hj,n,hn,hq⟩)),?_⟩⟩⟩
  rintro rfl
  exact KP.mem_irrefl_d K k ((I.injective hp' hq).2 ▸ hkn)

set_predicate Hausdorff_d / hausdorff_m (X τ) in M using Z :=
  ⟪∀ x∈X, ∀ y∈X, ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) →
    ∃ U∈τ, ∃ V∈τ, x∈U ∧ y∈V ∧ ∀ z∈U, z∉V⟫

theorem Fan.hausdorff {ω S P X τ : M.Domain} (hw : M.IsOmega ω)
    (h : Fan Z ω S P X τ) : Hausdorff_d X τ := by
  intro x hx y hy ne
  have separate (x y : M.Domain) (hx : M.mem x P) (hy : M.mem y X) (ne : x≠y) :
      ∃ U, M.mem U τ ∧ ∃ V, M.mem V τ ∧ M.mem x U ∧ M.mem y V ∧ ∀ z, M.mem z U → ¬ M.mem z V := by
    obtainₛ U,hU := ⟪{x}⟫
    obtainₛ V,hV₀ := ⟪v∈X | v∉U⟫
    have hV v : M.mem v V ↔ M.mem v X ∧ v≠x := (hV₀ v).trans (and_congr_right (fun _ => not_congr (hU v)))
    exact ⟨U,h.single_open Z hx hU,V,h.point_compl_open Z hw hx hV,(hU x).mpr rfl,
      (hV y).mpr ⟨hy,Ne.symm ne⟩,fun z hz hzV => ((hV z).mp hzV).2 ((hU z).mp hz)⟩
  rcases (h.points x).mp hx with rfl | hx
  · rcases (h.points y).mp hy with rfl|hy
    · exact (ne rfl).elim
    · obtain ⟨V,hV,U,hU,hy,hx,dis⟩ := separate y x hy hx (Ne.symm ne)
      exact ⟨U,hU,V,hV,hx,hy,fun z hz hzV => dis z hzV hz⟩
  · exact separate x y hx hy ne

set_predicate Conv_d / conv_m (ω τ f x) in M using I :=
  ⟪∀ U∈τ, x∈U → ∃ m∈ω, ∀ k∈ω, m∈k →
      ∀ y, Formula.satisfies_orderedPairMem_iff(k,y,f) → y∈U⟫
set_predicate SeqClosed_d / seqClosed_m (ω X τ A) in M using Z,I :=
  ⟪A⊆X ∧ ∀ f, Formula.satisfies_isFunctionFromTo_iff(f,ω,A) →
        ∀ x∈X, Conv_d(ω,τ,f,x) → x∈A⟫
set_predicate Sequential_d / sequential_m (ω X τ) in M using Z,I :=
  ⟪∀ A, SeqClosed_d(ω,X,τ,A) → Tp_closed_d(X,τ,A)⟫

theorem Fan.closure_spine {ω S P X τ A : M.Domain} (hw : M.IsOmega ω)
    (h : Fan Z ω S P X τ) (hA : SeqClosed_d Z ω X τ A)
    (notapex : ¬ M.mem P A) :
    ∀ i, M.mem i S → ∃ m, M.mem m ω ∧ ∀ k, M.mem k ω → M.mem m k →
      ∀ p, I.Codes p i k → ¬ M.mem p A := by
  intro i hi
  obtainₛ D,hD := ⟪k∈ω | ∃ p∈A, kpair_sat_l(p,i,k)⟫ using I
  have sub : M.MemberSubset D ω := fun k hk => ((hD k).mp hk).1
  have fin : Finite_d I ω D := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨e,he,inc⟩ := sp_increasing_enum_l I Z hw sub hn
    obtainₛ f,hf,read := ⟪n∈ω ↦ p∈A | ∃ k, Formula.satisfies_orderedPairMem_iff(n,k,e) ∧ kpair_sat_l(p,i,k)⟫ using I
    case total =>
      intro n hn
      obtain ⟨k,hk,hnk⟩ := he.1.1.2.2 n hn
      obtain ⟨p,hp,hcode⟩ := ((hD k).mp hk).2
      exact ⟨p, k, hnk, hcode⟩
    case unique =>
      intro n hn p q hp hq
      obtain ⟨k,hk,hp⟩ := hp
      obtain ⟨l,hl,hq⟩ := hq
      exact I.unique hp (he.1.1.1.2 n l k hl hk ▸ hq)
    case bound =>
      intro n p hn hp
      obtain ⟨k,hk,hp⟩ := hp
      obtain ⟨q,hq,hq'⟩ := ((hD k).mp (he.1.1.output_mem_of_pairMember hk)).2
      exact I.unique hq' hp ▸ hq
    have cofinal (m : M.Domain) (hm : M.mem m ω) : ∃ n k, M.PairMember I n k e ∧ M.mem m k := by
      apply Classical.byContradiction
      intro no
      obtain ⟨s,hs,hsω⟩ := hw.1.2 m hm
      have b : M.MemberSubset D s := by
        intro k hk
        obtain ⟨n,hn,hnk⟩ := he.2 k hk
        rcases (hw.isOrdinal K).compare_eq_l Z.1 (sub k hk) hm with e|h|h
        · exact e.symm ▸ hs.predecessor_mem
        · exact (hs k).mpr (Or.inl h)
        · exact (no ⟨n,k,hnk,h⟩).elim
      exact hn ((fe_fin_iff_bound_l I Z hw sub).mpr ⟨s,hsω,b⟩)
    have conv : Conv_d Z ω τ f P := by
      intro U hU hp
      obtain ⟨m,hm,tail⟩ := ((h.opens U).mp hU).2 hp i hi
      obtain ⟨n,k,hnk,hmk⟩ := cofinal m hm
      refine ⟨n,he.1.1.input_mem_of_pairMember hnk,fun j hj hnj p hjp => ?_⟩
      obtain ⟨_,l,hjl,hp⟩ := (read j p).mp hjp
      have hl := sub l (he.1.1.output_mem_of_pairMember hjl)
      exact tail l hl ((hw.members_areOrdinals K l hl).transitive k (inc n j k l hnj hnk hjl) m hmk) p hp
    exact notapex (hA.2 f hf P (h.apex Z) conv)
  obtain ⟨m,hm,b⟩ := (fe_fin_iff_bound_l I Z hw sub).mp fin
  exact ⟨m,hm,fun k hk hmk p hp hpA => (KP.mem_irrefl_d K m
    ((hw.members_areOrdinals K m hm).transitive k (b k ((hD k).mpr ⟨hk,p,hpA,hp⟩)) m hmk)).elim⟩

theorem Fan.sequential {ω S P X τ : M.Domain} (hw : M.IsOmega ω)
    (h : Fan Z ω S P X τ) : Sequential_d Z ω X τ := by
  intro A hA
  obtainₛ U,hU := ⟪x∈X | x∉A⟫
  refine ⟨hA.1,U,(h.opens U).mpr ⟨fun x hx => ((hU x).mp hx).1,?_⟩,hU⟩
  intro hP i hi
  obtain ⟨m,hm,tail⟩ := h.closure_spine Z hw hA ((hU P).mp hP).2 i hi
  exact ⟨m,hm,fun k hk hmk p hp => (hU p).mpr
    ⟨(h.points p).mpr (Or.inr ((h.prod p).mpr ⟨i,hi,k,hk,hp⟩)),tail k hk hmk p hp⟩⟩

end SequentialFan
