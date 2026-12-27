import KY.Transfer

/-! Lemma 2. The ambient model satisfies ZF; no well-foundedness or
standardness of its natural numbers is assumed. O and j are actual sets.
Only the individual f in a fibre, never O or its fibres, must be in X. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate InOrbit / orbitCode (O n f) in M :=
  ⟪∃ D, Rd_entry_d(n,D,O) ∧ f ∈ D⟫

set_predicate Eval / evalCode (O j η n x) in M :=
  ⟪∃ f g, InOrbit(O,n,f) ∧ Rd_entry_d(f,g,j) ∧ Rd_entry_d(η,x,g)⟫

structure OrbitData (ω κ X V A C O : M.Domain) : Prop where
  sub : M.MemberSubset A κ
  cofinal : Cof κ A
  low : M.mem V X
  indices : M.mem A X
  family : M.mem C X
  graph : Fn0_d A V C
  noChoice : ∀ w, M.mem w X → Bans A V C ω w
  inhabited : ∀ n, M.mem n ω → ∃ f, InOrbit O n f
  selectors : ∀ n, M.mem n ω → ∀ f, InOrbit O n f →
    M.mem f X ∧ Fn0_d A V f ∧ Selects A V C n f
  agree : ∀ n, M.mem n ω → ∀ f g, InOrbit O n f → InOrbit O n g →
    ∃ γ, M.mem γ κ ∧ Tail A V γ f g

variable {ω κ X P Y Q j k : M.Domain}
  (hw : M.IsOmega ω) (e : Spred_emb_d I ω X P Y Q j)
  (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (crit : Wd_crit_d I X j κ k)
include Z hw e tx ty crit

theorem movesUp : M.mem κ k := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) crit.ordinal crit.ordinal_image with eq | h | h
  · exact (crit.moved eq).elim
  · exact h
  have tr := spred_delta_l I Z hw e tx ty (n := 2)
    (.mem (.bound 0) (.bound 1)) (by trivial) (.mem _ _)
    ⟨Fin.cases k (fun _ => κ),fun _ => κ⟩
    ⟨fun _ => k,fun _ => κ⟩ (Fin.cases (crit.fixed k h) (fun _ => crit.image))
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) k (tr.mp h)).elim

/-- An actual set-coded function in the ambient model, not a metatheoretic
sequence. It has values in the image of V but lies outside the target. -/
theorem missesSequence {V A C O : M.Domain} (data : OrbitData ω κ X V A C O) :
    ∃ V' w, Rd_entry_d V V' j ∧ Fn0_d ω V' w ∧ ¬ M.mem w Y := by
  have hj : M.IsSetFunctionFromTo I j X Y := by
    obtain ⟨_,_,_,_,_,_,h⟩ := e
    exact h.1.1
  have ωκ := ed_critical_omega_l I Z hw e tx ty crit
  have fixω := crit.fixed ω ωκ
  obtain ⟨V',_,jv⟩ := hj.2.2 V data.low
  obtain ⟨A',_,ja⟩ := hj.2.2 A data.indices
  obtain ⟨C',_,jc⟩ := hj.2.2 C data.family
  have high := movesUp Z hw e tx ty crit
  obtain ⟨η,hη,κη⟩ := (cofTransfer Z hw e tx ty crit.image ja).mp data.cofinal κ high
  have ηk := (ed_subset_l I Z hw e tx ty ja crit.image).mp data.sub η hη
  have Cfn := (spred_function_l I Z hw e tx ty ja jv jc).mp data.graph
  obtain ⟨B,bv,cb⟩ := Cfn.2.1 η hη
  have image {n f g} (hn : M.mem n ω) (hf : InOrbit O n f) (jg : Rd_entry_d f g j) :
      Fn0_d A' V' g ∧ Selects A' V' C' n g := by
    have fixed := crit.fixed n (crit.ordinal.transitive ω ωκ n hn)
    obtain ⟨_,hf',s⟩ := data.selectors n hn f hf
    exact ⟨(spred_function_l I Z hw e tx ty ja jv jg).mp hf',
      (selTransfer Z hw e tx ty ja jv jc fixed jg).mp s⟩
  have good n (hn : M.mem n ω) :
      ∃ b, M.mem b V' ∧ Rd_entry_d n b B ∧ ∃ x, M.mem x V' ∧ Eval O j η n x ∧ M.mem x b := by
    obtain ⟨f,hf⟩ := data.inhabited n hn
    obtain ⟨g,_,jg⟩ := hj.2.2 f (data.selectors n hn f hf).1
    obtain ⟨b,hb,nb,x,hx,gx,xb⟩ := (image hn hf jg).2 η hη B bv cb
    exact ⟨b,hb,nb,x,hx,⟨f,g,hf,jg,gx⟩,xb⟩
  have unique n (hn : M.mem n ω) x y (hx : Eval O j η n x) (hy : Eval O j η n y) : x = y := by
    obtain ⟨f,f',hf,jf,fx⟩ := hx
    obtain ⟨g,g',hg,jg,gy⟩ := hy
    obtain ⟨γ,hγ,eq⟩ := data.agree n hn f g hf hg
    have gg := (image hn hg jg).1
    have xv := ((image hn hf jf).1.bound_l fx).2
    have γη := (crit.ordinal_image.mem ηk).transitive κ κη γ hγ
    have gx := (tailTransfer Z hw e tx ty ja jv (crit.fixed γ hγ) jf jg).mp eq η hη γη x xv fx
    exact gg.2.2 η hη x xv y (gg.bound_l gy).2 gx gy
  obtainₛ (point) w, wf, graph := ⟪n ∈ ω ↦ x ∈ V' | Eval(O,j,η,n,x)⟫ using I
  case total =>
    intro n hn
    obtain ⟨_,_,_,x,hx,h,_⟩ := good n hn
    exact ⟨x,h⟩
  case bound =>
    rintro n x hn ⟨f,g,hf,jg,gx⟩
    exact ((image hn hf jg).1.bound_l gx).2
  have fn := fn0_of_function_l (ZF.modelsKP Z) wf
  refine ⟨V',w,jv,fn,fun wy => ?_⟩
  have ban := (bansTransfer Z hw e tx ty ja jv jc fixω).mp data.noChoice w wy η hη B bv cb
  apply ban
  refine ⟨fn,fun n hn => ?_⟩
  obtain ⟨b,hb,nb,x,hx,h,xb⟩ := good n hn
  exact ⟨b,hb,nb,x,hx,(graph n x).mpr ⟨hn,h⟩,xb⟩

end KY
