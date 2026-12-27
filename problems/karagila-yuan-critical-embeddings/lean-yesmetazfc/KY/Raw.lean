import KY.Across

/-! A sequence presented by an internal family of orbits and a single
parameter η. Each value in N is unique. No internal graph in N has those
values. In particular this applies to the very quotient of KY.ultrapower. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
  (Z : M.Models ZF) (WN : N.Models ZF)
  {E : M.Domain → N.Domain → Prop}

def AtImage (E : M.Domain → N.Domain → Prop) (O : M.Domain)
    (η : N.Domain) (n : M.Domain) (x : N.Domain) : Prop :=
  ∃ f, InOrbit O n f ∧ ∃ g, E f g ∧ Rd_entry_d η x g

def Omitted (E : M.Domain → N.Domain → Prop) (ω V O : M.Domain) : Prop :=
  ∃ W V' η, E ω W ∧ E V V' ∧
    (∀ n, M.mem n ω → ∃ x, N.mem x V' ∧ AtImage E O η n x ∧
      ∀ y, AtImage E O η n y → x = y) ∧
    ¬ ∃ w, Fn0_d W V' w ∧ ∀ n, M.mem n ω → ∀ i, E n i →
      ∃ x, AtImage E O η n x ∧ Rd_entry_d i x w

include Z WN in
theorem omitted {ω κ V A C O X : M.Domain} (emb : Map E)
    (ord : M.IsOrdinal κ) (data : OrbitData ω κ X V A C O)
    (ban : ∀ w, Bans A V C ω w)
    (small : ∀ W, E ω W → ∀ i, N.mem i W → ∃ n, M.mem n ω ∧ E n i)
    (seed : ∃ s, (∀ γ, M.mem γ κ → ∀ b, E γ b → N.mem b s) ∧
      ∀ k, E κ k → N.mem s k) :
    Omitted E ω V O := by
  obtain ⟨s,large,sk⟩ := seed
  obtain ⟨k,ek⟩ := emb.total κ
  obtain ⟨W,ew⟩ := emb.total ω
  obtain ⟨V',ev⟩ := emb.total V
  obtain ⟨A',ea⟩ := emb.total A
  obtain ⟨C',ec⟩ := emb.total C
  have high : Above κ A := by
    intro α hα
    obtain ⟨a,ha,aa⟩ := data.cofinal α hα
    exact ⟨a,ha,(ord.mem (data.sub a ha)).transitive α aa⟩
  obtain ⟨η,ha,above⟩ := highAcross emb ek ea high s (sk k ek)
  obtain ⟨B,bv,cb⟩ := (fnAcross Z WN emb ea ev ec data.graph).2.1 η ha
  have unique n (hn : M.mem n ω) x y (hx : AtImage E O η n x)
      (hy : AtImage E O η n y) : x = y := by
    obtain ⟨f,hf,f',ef,fx⟩ := hx
    obtain ⟨g,hg,g',eg,gy⟩ := hy
    obtain ⟨γ,hγ,eq⟩ := data.agree n hn f g hf hg
    obtain ⟨b,eb⟩ := emb.total γ
    have ff := fnAcross Z WN emb ea ev ef (data.selectors n hn f hf).2.1
    have gg := fnAcross Z WN emb ea ev eg (data.selectors n hn g hg).2.1
    have xv := (ff.bound_l fx).2
    have gx := tailAcross Z WN emb ea ev eb ef eg eq η ha
      (above b (large γ hγ b eb)) x xv fx
    exact gg.2.2 η ha x xv y (gg.bound_l gy).2 gx gy
  have good n (hn : M.mem n ω) i (ei : E n i) :
      ∃ b, N.mem b V' ∧ Rd_entry_d i b B ∧ ∃ x, N.mem x V' ∧ AtImage E O η n x ∧ N.mem x b := by
    obtain ⟨f,hf⟩ := data.inhabited n hn
    obtain ⟨g,eg⟩ := emb.total f
    obtain ⟨b,hb,ib,x,xv,gx,xb⟩ :=
      selAcross Z WN emb ea ev ec ei eg (data.selectors n hn f hf).2.2 η ha B bv cb
    exact ⟨b,hb,ib,x,xv,⟨f,hf,g,eg,gx⟩,xb⟩
  refine ⟨W,V',η,ew,ev,?_,?_⟩
  · intro n hn
    obtain ⟨i,ei⟩ := emb.total n
    obtain ⟨_,_,_,x,xv,hx,_⟩ := good n hn i ei
    exact ⟨x,xv,hx,fun y => unique n hn x y hx⟩
  · rintro ⟨w,wf,rep⟩
    apply bansAcross Z WN emb ea ev ec ew ban w η ha B bv cb
    refine ⟨wf,fun i hi => ?_⟩
    obtain ⟨n,hn,ei⟩ := small W ew i hi
    obtain ⟨b,hb,ib,x,xv,hx,xb⟩ := good n hn i ei
    obtain ⟨y,hy,iy⟩ := rep n hn i ei
    exact ⟨b,hb,ib,x,xv,(unique n hn y x hy hx) ▸ iy,xb⟩

local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ U V A C O X : M.Domain}
theorem rawOmitted (up : Ultrapower Z κ U) (ord : M.IsOrdinal κ) (wk : M.mem ω κ)
    (data : OrbitData ω κ X V A C O) (ban : ∀ w, Bans A V C ω w) :
    Omitted (N := nu_structure_l I up.measure.ultra.1 Z)
      (Nu_image_d I up.measure.ultra.1) ω V O := by
  let ul := up.measure.ultra
  have emb : Map (M := M) (N := nu_structure_l I ul.1 Z) (Nu_image_d I ul.1) :=
    ⟨up.elementary.1,fun φ hφ ρ η gr => (up.elementary.2.2 φ hφ ρ η gr).symm⟩
  obtain ⟨s,seed,sk⟩ := up.critical.2
  exact omitted Z up.zf emb ord data ban
    (fun W h i hi => (up.critical.1 ω wk W h i).mp hi)
    ⟨s,fun γ hγ b eb => (seed b).mpr ⟨γ,hγ,eb⟩,fun k ek => (sk k ek).1⟩
end KY
