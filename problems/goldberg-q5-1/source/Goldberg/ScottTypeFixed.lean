import Goldberg.JointExtendibility

/-! Scott type is the fixed parameter for the failure-sequence proof.
The high rank need only reflect the single ScottType definition. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

noncomputable abbrev scottTypeFormula : Formula 1 3 :=
  scottType_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2)

/-- The full image of a set under an actual internal graph is itself
equinumerous to the original. -/
theorem graphFull_equinumerous
    {ω c d V W R T g A A' : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet V)
    (src : Smem_d J c V R) (dst : Smem_d J d W T)
    (map : Smap_d J ω c d V W g) (a : Rd_entry_d A A' g)
    (full : GraphFull (M := M) A A' g) :
    M.Equinumerous J A A' := by
  obtainₛ f,fn,fr := ⟪x ∈ A ↦ y ∈ A' | rd_entry0_sat_l(x,y,g)⟫ using J
  · intro x hx
    obtain ⟨y,_,xy⟩ := map.1.1.2.2 x (tr A (map.1.1.input_mem_of_pairMember a) x hx)
    exact ⟨y,xy⟩
  · intro x _ y y' h h'
    exact map.1.1.1.2 x y y' h h'
  · intro x y hx xy
    exact (map.member_l J z hw src dst xy a).mp hx
  · refine ⟨f,⟨⟨fn,?_⟩,?_⟩⟩
    · intro x y p xp yp
      exact map.1.2 x y p ((fr x p).mp xp).2 ((fr y p).mp yp).2
    · intro y hy
      obtain ⟨x,hx,xy⟩ := full y hy
      exact ⟨x,hx,(fr x y).mpr ⟨hx,xy⟩⟩

/-- The exact family of least-rank representatives is independent of
which equinumerous set was used to define it. -/
theorem scottType_equinumerous
    {A B ρ σ T U : M.Domain} (eq : M.Equinumerous J A B)
    (ta : ScottType J A ρ T) (tb : ScottType J B σ U) :
    ρ = σ ∧ T = U := by
  have er := scottRank_unique J z (scottRank_equinumerous z eq ta.1) tb.1
  obtain ⟨_,V,hV,t⟩ := ta
  obtain ⟨_,W,hW,u⟩ := tb
  subst σ
  obtain rfl := ZF.v_unique_l J z hW hV
  refine ⟨rfl,z.1.eq_of_same_members T U (fun x => ?_)⟩
  rw [t,u]
  exact and_congr_right (fun _ => ⟨fun ea => ea.trans z J eq,fun eb => eb.trans z J (eq.symm z J)⟩)

/-- A fully covered parameter makes its exact Scott family fixed, and
gives full image closure on every single member of that family. -/
theorem scottType_fixed_of_full
    {ω α V c R g A A' ρ T : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (a : Rd_entry_d A A' g) (full : GraphFull (M := M) A A' g)
    (hρ : M.mem ρ V) (hT : M.mem T V) (ta : ScottType J A ρ T)
    (ref : Lr_reflect_d (scottTypeFormula : Formula 1 3) V) :
    Rd_entry_d T T g ∧ ∀ Y, M.mem Y T → ∃ Y', Rd_entry_d Y Y' g ∧ GraphFull (M := M) Y Y' g := by
  have tr := v_transitive_l J hv
  obtain ⟨σ,_,er⟩ := map.1.1.2.2 ρ hρ
  obtain ⟨U,_,et⟩ := map.1.1.2.2 T hT
  have transfer := graph_reflected_transfer z hw tr src map scottTypeFormula (by decide) ref
    (triple M A ρ T) (triple M A' σ U)
    (Fin.cases a (Fin.cases er (Fin.cases et (fun i => Fin.elim0 i))))
  rw [scottType_sat_l J z.1,scottType_sat_l J z.1] at transfer
  have eq := graphFull_equinumerous z hw tr src src map a full
  have tEq := (scottType_equinumerous z eq ta (transfer.mp ta)).2
  refine ⟨tEq.symm ▸ et,?_⟩
  intro Y hY
  obtain ⟨_,W,_,tag⟩ := ta
  have yV := tr T hT Y hY
  obtain ⟨Y',_,edge⟩ := map.1.1.2.2 Y yV
  obtain ⟨f,bijection⟩ := (((tag Y).mp hY).2).symm z J
  have fn := bijection.1.1
  obtain ⟨K,hK,aK,yK⟩ := v_joint_bound_l J hv (map.1.1.input_mem_of_pairMember a) yV
  have hf : M.mem f V := v_relation_mem_l J hv lim hK (fun p hp => by
    obtain ⟨x,y,xy⟩ := fn.1.1 p hp
    have e : M.PairMember J x y f := ⟨p,xy,hp⟩
    exact ⟨x,aK x (fn.input_mem_of_pairMember e),y,yK y (fn.output_mem_of_pairMember e),xy⟩)
  obtain ⟨f',_,fe⟩ := map.1.1.2.2 f hf
  exact ⟨Y',edge,graphFull_of_smap_surjection z tr map
    (graphDelta0_of_smap z hw tr tr src src map) a edge fe
    (fn0_of_function_l (ZF.modelsKP z) fn) bijection.2 full⟩

end Goldberg.Internal

