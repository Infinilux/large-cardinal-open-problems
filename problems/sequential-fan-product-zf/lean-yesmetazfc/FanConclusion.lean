import FanProduct
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

namespace SequentialFan
open YesMetaZFC.SetTheory InnerModel Definitional.Project Descriptive Topology Combinatorics
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include Z

/-- The same diagonal set is sequentially closed. Every model-internal
sequence uses only finitely many pair indices, by the Russell hypothesis. -/
theorem grid_seq_closed {ω B ν P X τ H R Y σ Q T A : M.Domain}
    (hw : M.IsOmega ω) (hr : Russell_d Z ω B ν)
    (hX : Fan Z ω B P X τ) (hH : M.IsFunctionSpace I H ω ω)
    (hY : Fan Z ω H R Y σ) (hQ : ProductTopology Z X Y τ σ Q T)
    (hA : ∀ p, M.mem p A ↔ M.mem p Q ∧ Grid_d Z ν P R p) :
    SeqClosed_d Z ω Q T A := by
  have sub : M.MemberSubset A Q := fun p hp => ((hA p).mp hp).1
  refine ⟨sub,?_⟩
  intro f hf p hp conv
  have fQ : M.IsSetFunctionFromTo I f ω Q := ⟨hf.1,hf.2.1,fun i hi =>
    (hf.2.2 i hi).imp fun q hq => ⟨sub q hq.1,hq.2⟩⟩
  obtain ⟨fx,fy,hfx,hfy,coord⟩ := ZF.function_coords_l I Z fQ (fun p hp => by
    obtain ⟨x,hx,y,hy,hp⟩ := (hQ.points p).mp hp
    exact ⟨x,y,hx,hy,hp⟩)
  have data i (hi : M.mem i ω) :
      ∃ q x y b k g n, M.PairMember I i q f ∧ M.PairMember I i x fx ∧
        M.PairMember I i y fy ∧ I.Codes q x y ∧ M.mem x P ∧ M.mem y R ∧
        M.mem b B ∧ M.mem k ω ∧ M.mem g H ∧ M.mem n ω ∧
        I.Codes x b k ∧ I.Codes y g n ∧ M.PairMember I b n ν ∧ M.PairMember I n k g := by
    obtain ⟨q,hq,hiq⟩ := hf.2.2 i hi
    obtain ⟨_,x,hx,y,hy,b,k,g,n,hqxy,hxbk,hygn,hbn,hnk⟩ := (hA q).mp hq
    obtain ⟨b',hb',k',hk',hx'⟩ := (hX.prod x).mp hx
    obtain ⟨g',hg',n',hn',hy'⟩ := (hY.prod y).mp hy
    obtain ⟨rfl,rfl⟩ := I.injective hxbk hx'
    obtain ⟨rfl,rfl⟩ := I.injective hygn hy'
    exact ⟨q,x,y,b,k,g,n,hiq,(coord i q x y hiq hqxy).1,(coord i q x y hiq hqxy).2,
      hqxy,hx,hy,hb',hk',hg',hn',hxbk,hygn,hbn,hnk⟩
  have fP : M.IsSetFunctionFromTo I fx ω P := ⟨hfx.1,hfx.2.1,fun i hi => by
    obtain ⟨q,x,y,b,k,g,n,hq,hix,hiy,hxy,hx,hy,hb,hk,hg,hn,hxbk,hygn,hbn,hnk⟩ := data i hi
    exact ⟨x,hx,hix⟩⟩
  obtain ⟨fb,fk,hfb,hfk,coordb⟩ := ZF.function_coords_l I Z fP (fun x hx => by
    obtain ⟨b,hb,k,hk,h⟩ := (hX.prod x).mp hx
    exact ⟨b,k,hb,hk,h⟩)
  obtainₛ D,hD := ⟪ranₛ(fb)⟫
  have finD := Russell.partial_range_fin Z hw hr (fun _ h => h) hfb hD
  obtainₛ gν,hgν := ⟪ν ↾ D⟫ using I
  have gνFun := hgν.isSetFunctionFromTo hr.1 (fun b hb => ((hD b).mp hb).elim fun i hib => hfb.output_mem_of_pairMember hib)
  obtainₛ L,hL := ⟪ranₛ(gν)⟫
  have gL : M.IsSetFunctionFromTo I gν D L := ⟨gνFun.1,gνFun.2.1,fun b hb => (gνFun.2.2 b hb).imp
    fun n hn => ⟨(hL n).mpr ⟨b,hn.2⟩,hn.2⟩⟩
  have finL := ZF.finite_image_l I Z hw finD gL (fun n hn => ((hL n).mp hn).imp fun b hbn =>
    ⟨gνFun.input_mem_of_pairMember hbn,hbn⟩)
  have subL : M.MemberSubset L ω := fun n hn => ((hL n).mp hn).elim fun b hbn => gνFun.output_mem_of_pairMember hbn
  obtain ⟨m,hm,bound⟩ := (fe_fin_iff_bound_l I Z hw subL).mp finL
  have bounded i q x y b k n (hi : M.PairMember I i q f) (hx : I.Codes q x y)
      (hxbk : I.Codes x b k) (hbn : M.PairMember I b n ν) : M.mem n m := by
    have hib := (coordb i x b k (coord i q x y hi hx).1 hxbk).1
    have hbD := (hD b).mpr ⟨i,hib⟩
    exact bound n ((hL n).mpr ⟨b,(hgν.2 b n).mpr ⟨hbD,hbn⟩⟩)
  obtain ⟨x,hx,y,hy,hp'⟩ := (hQ.points p).mp hp
  have hit (U V : M.Domain) (hU : M.mem U τ) (hV : M.mem V σ)
      (hxU : M.mem x U) (hyV : M.mem y V) :
      ∃ i q x' y' b k g n, M.PairMember I i q f ∧ M.mem x' U ∧ M.mem y' V ∧
        I.Codes q x' y' ∧ M.mem x' P ∧ M.mem y' R ∧ M.mem b B ∧ M.mem k ω ∧
        M.mem g H ∧ M.mem n ω ∧ I.Codes x' b k ∧ I.Codes y' g n ∧
        M.PairMember I b n ν ∧ M.PairMember I n k g := by
    obtain ⟨W,hW,rect⟩ := hQ.rectangle Z (hX.top Z hw) (hY.top Z hw) hU hV
    obtain ⟨j,hj,tail⟩ := conv W hW ((rect p).mpr ⟨x,hxU,y,hyV,hp'⟩)
    obtain ⟨i,hs,hi⟩ := hw.1.2 j hj
    obtain ⟨q,x',y',b,k,g,n,hiq,hix,hiy,hq',hx',hy',hb,hk,hg,hn,hxbk,hygn,hbn,hnk⟩ := data i hi
    obtain ⟨a,ha,c,hc,hcode⟩ := (rect q).mp (tail i hi hs.predecessor_mem q hiq)
    obtain ⟨rfl,rfl⟩ := I.injective hq' hcode
    exact ⟨i,q,x',y',b,k,g,n,hiq,ha,hc,hq',hx',hy',hb,hk,hg,hn,hxbk,hygn,hbn,hnk⟩
  have hyR : M.mem y R := by
    rcases (hY.points y).mp hy with e|hyR
    · obtain ⟨V,hV,hRV,tail⟩ := hY.uniform_tail Z hm
      obtain ⟨i,q,x',y',b,k,g,n,hiq,hx',hy',hq',hx'P,hy'R,hb,hk,hg,hn,hxbk,hygn,hbn,hnk⟩ :=
        hit X V (hX.top Z hw).2.1 hV hx (e.symm ▸ hRV)
      rcases (tail y').mp hy' with e|⟨g',n',hg',hn',hmn,hcode⟩
      · exact (hY.iso_ne Z hy'R e).elim
      · have en := (I.injective hygn hcode).2
        exact (KP.mem_irrefl_d K m ((hw.members_areOrdinals K m hm).transitive n
          (bounded i q x' y' b k n hiq hq' hxbk hbn) m (en ▸ hmn))).elim
    · exact hyR
  obtain ⟨g,hg,n,hn,hycode⟩ := (hY.prod y).mp hyR
  obtainₛ V,hV := ⟪{y}⟫
  have hV' := hY.single_open Z hyR hV
  rcases (hX.points x).mp hx with e|hxP
  · obtain ⟨k,hk,hnk⟩ := ((hH g).mp hg).2.2 n hn
    obtain ⟨U,hU,hPU,tail⟩ := hX.uniform_tail Z hk
    obtain ⟨i,q,x',y',b',k',g',n',hiq,hx',hy',hq',hx'P,hy'R,hb',hk',hg',hn',hxbk,hygn,hbn,hnk'⟩ :=
      hit U V hU hV' (e.symm ▸ hPU) ((hV y).mpr rfl)
    have ey := (hV y').mp hy'
    obtain ⟨eg,en⟩ := I.injective (ey ▸ hygn) hycode
    have ek := ((hH g).mp hg).1.2 n k' k (eg ▸ en ▸ hnk') hnk
    rcases (tail x').mp hx' with e|⟨b'',k'',hb'',hk'',hkk,hcode⟩
    · exact (hX.iso_ne Z hx'P e).elim
    · have ek' := (I.injective hxbk hcode).2
      have eq : k'' = k := ek'.symm.trans ek
      exact (KP.mem_irrefl_d K k (eq ▸ hkk)).elim
  · obtainₛ U,hU := ⟪{x}⟫
    obtain ⟨i,q,x',y',b,k,g',n',hiq,hx',hy',hq',hx'P,hy'R,hb,hk,hg',hn',hxbk,hygn,hbn,hnk⟩ :=
      hit U V (hX.single_open Z hxP hU) hV' ((hU x).mpr rfl) ((hV y).mpr rfl)
    have eq := I.unique (((hU x').mp hx') ▸ ((hV y').mp hy') ▸ hq') hp'
    exact eq ▸ hf.output_mem_of_pairMember hiq

/-- The actual two spaces and their product, with the source's properties.
All quantification (including sequence functions and open covers) is over
the internal sets of the given ZF model. -/
theorem problem3_20 {ω B ν : M.Domain} (hw : M.IsOmega ω)
    (hr : Russell_d Z ω B ν) :
    ∃ X Y τ σ Q T, Top_d X τ ∧ Top_d Y σ ∧ Top_d Q T ∧
      Hausdorff_d X τ ∧ Hausdorff_d Y σ ∧ ProductTopology Z X Y τ σ Q T ∧
      LocSeqCompact_d Z ω X τ ∧ Sequential_d Z ω X τ ∧ Sequential_d Z ω Y σ ∧
      ¬ Sequential_d Z ω Q T := by
  obtain ⟨H,hH⟩ := ZF.exists_functionSpace Z I ω ω
  obtain ⟨P,X,τ,hX⟩ := fan_exists Z ω B
  obtain ⟨R,Y,σ,hY⟩ := fan_exists Z ω H
  obtain ⟨Q,T,hQ⟩ := product_exists Z X Y τ σ
  obtainₛ A,hA := ⟪p∈Q | Grid_d(ν,P,R,p)⟫ using I
  refine ⟨X,Y,τ,σ,Q,T,hX.top Z hw,hY.top Z hw,hQ.top Z (hX.top Z hw) (hY.top Z hw),
    hX.hausdorff Z hw,hY.hausdorff Z hw,hQ,hX.local_compact Z hw hr,hX.sequential Z hw,
    hY.sequential Z hw,?_⟩
  intro hs
  exact grid_not_closed Z hw hr hX hH hY hQ hA (hs A (grid_seq_closed Z hw hr hX hH hY hQ hA))

#print axioms problem3_20
#print axioms grid_seq_closed
#print axioms grid_not_closed

end SequentialFan
