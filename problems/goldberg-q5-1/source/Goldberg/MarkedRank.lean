import Goldberg.MarkedFixedQuotient
import YesMetaZFC.SetTheory.Ord.AdditionTail

/-! # Marking an arbitrary limit ordinal without a cardinal marker

Take ρ = ν + δ with ν > δ and δ limit. Every smaller a embeds
in a bounded initial part of the tail above ν, witnessed inside Vρ.
If j moved δ up, moving this assertion and taking a = δ would embed
the whole tail in a bounded initial part, as j(ν) is at least ν.
This works with arbitrary ν and requires no internal cardinal arithmetic. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal

universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate TailRoom / tailRoom_m (ν a b f) in M satisfies tailRoom_sat :=
  ⟪KP.ord0_native_sat_l(b) ∧ fn0_sat_l(a,b,f) ∧
    (∀ i ∈ a, ∀ x ∈ b, rd_entry0_sat_l(i,x,f) → ν ⊆ x) ∧
    ∀ i ∈ a, ∀ j ∈ a, ∀ x ∈ b, ∀ y ∈ b,
      i ∈ j → rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(j,y,f) → x ∈ y⟫

theorem tailRoom_bdd {n : Nat} (ν a b f : Term n) : Formula.IsDelta0 (tailRoom_m ν a b f) :=
  .conj (KP.ord0_delta_l ..) (.conj (fn0_delta_l ..)
    (.conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..))))
      (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
        (.imp (.mem ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..))))))))))

/-- Basic height facts for the chosen ordinal sum. -/
theorem marker_limit {ν δ ρ : M.Domain} (on : M.IsOrdinal ν) (ld : M.IsLimitOrdinal δ)
    (sum : M.IsOrdinalAddition J ρ ν δ) : M.mem ν ρ ∧ M.IsLimitOrdinal ρ := by
  have orho := ZF.ordinalAddition_isOrdinal z J on ld.1 sum
  obtain ⟨i,hi⟩ := ld.2.1
  obtain ⟨b,sb,_⟩ := ZF.ordinalAddition_existsUnique z J ν (ld.1.mem hi)
  have br := (ZF.ordinalAddition_mem_iff z J ld.1 sum).mpr (.inr ⟨i,hi,sb⟩)
  have nr : M.mem ν ρ := (ZF.ordinalAddition_left_eq_or_mem z J (ld.1.mem hi) sb).elim
    (fun e => e.symm ▸ br) (orho.transitive b br ν)
  refine ⟨nr,orho,⟨ν,nr⟩,?_⟩
  intro x xr
  rcases (ZF.ordinalAddition_mem_iff z J ld.1 sum).mp xr with xn | ⟨a,ad,sa⟩
  · exact ⟨ν,nr,xn⟩
  obtain ⟨t,td,at'⟩ := ld.2.2 a ad
  obtain ⟨y,sy,_⟩ := ZF.ordinalAddition_existsUnique z J ν (ld.1.mem td)
  exact ⟨y,(ZF.ordinalAddition_mem_iff z J ld.1 sum).mpr (.inr ⟨t,td,sy⟩),
    (ZF.ordinalAddition_values_mem_iff z J on (ld.1.mem ad) (ld.1.mem td) sa sy).mpr at'⟩

/-- Every shorter tail has an increasing graph in Vρ. -/
theorem marker_room {ν δ ρ V : M.Domain} (on : M.IsOrdinal ν) (ld : M.IsLimitOrdinal δ)
    (dn : M.mem δ ν) (sum : M.IsOrdinalAddition J ρ ν δ) (rk : V_d J ρ V)
    (a : M.Domain) (ad : M.mem a δ) :
    ∃ b f, M.mem b V ∧ M.mem f V ∧ TailRoom (M := M) ν a b f := by
  obtain ⟨nr,lim⟩ := marker_limit z on ld sum
  have oa := ld.1.mem ad
  have ar := lim.1.transitive ν nr a (on.transitive δ dn a ad)
  obtain ⟨b,sb,_⟩ := ZF.ordinalAddition_existsUnique z J ν oa
  have ob := ZF.ordinalAddition_isOrdinal z J on oa sb
  have br := (ZF.ordinalAddition_mem_iff z J ld.1 sum).mpr (.inr ⟨a,ad,sb⟩)
  have bv := ZF.v_ordinal_mem_l J z rk br
  obtain ⟨f,idx⟩ := ot_addition_tail_l z J on oa sb
  have ff := idx.inject.1
  obtain ⟨U,uv,au,bu⟩ := v_joint_bound_l J rk (ZF.v_ordinal_mem_l J z rk ar) bv
  have fv := v_relation_mem_l J rk lim uv (F := f) (fun p pf => by
    obtain ⟨x,y,pair⟩ := ff.1.1 p pf
    have xy : M.PairMember J x y f := ⟨p,pair,pf⟩
    exact ⟨x,au x (ff.input_mem_of_pairMember xy),y,bu y (ff.output_mem_of_pairMember xy),pair⟩)
  refine ⟨b,f,bv,fv,(KP.ord0_iff_l (ZF.modelsKP z)).mpr ob,
    fn0_of_function_l (ZF.modelsKP z) ff,?_,fun i _ j _ x _ y _ ij ix jy =>
      (idx.order i j x y ix jy).mp ij⟩
  intro i _ x xb ix t tn
  exact ((idx.range x).mp ⟨i,ix⟩).2.elim (fun e => e ▸ tn)
    (fun nx => (ob.mem xb).transitive ν nx t tn)

/-- No increasing map of δ into a bounded subinterval can start at
or above ν. Use the least violation of the comparison to the true tail. -/
theorem marker_no_room {ν ν' δ ρ b f : M.Domain} (on : M.IsOrdinal ν)
    (ld : M.IsLimitOrdinal δ) (sum : M.IsOrdinalAddition J ρ ν δ)
    (nn' : M.MemberSubset ν ν') (br : M.mem b ρ)
    (room : TailRoom (M := M) ν' δ b f) : False := by
  let kp := ZF.modelsKP z
  have od := ld.1
  have orho := ZF.ordinalAddition_isOrdinal z J on od sum
  have ob := orho.mem br
  have ff := fn0_function_l kp room.2.1
  obtain ⟨h,idx⟩ := ot_addition_tail_l z J on od sum
  have above i (id' : M.mem i δ) y (yb : M.mem y b) (iy : Rd_entry_d i y f) :
      ν = y ∨ M.mem ν y := by
    rcases KP.ordinal_trichotomy_l kp on (ob.mem yb) with e | ny | yn
    · exact .inl e
    · exact .inr ny
    · exact (KP.mem_irrefl_d kp y (room.2.2.1 i id' y yb iy y (nn' y yn))).elim
  obtainₛ D,hd := ⟪i ∈ δ | ∃ x ∈ ρ, ∃ y ∈ b, rd_entry0_sat_l(i,x,h) ∧
    rd_entry0_sat_l(i,y,f) ∧ y ∈ x⟫
  have ne : ∃ i, M.mem i D := by
    obtain ⟨a,ad⟩ := ld.2.1
    obtain ⟨y,yb,ay⟩ := ff.2.2 a ad
    have nb : M.mem ν b := (above a ad y yb ay).elim (fun e => e.symm ▸ yb)
      (ob.transitive y yb ν)
    obtain ⟨i,ib⟩ := (idx.range b).mpr ⟨br,.inr nb⟩
    have id' := idx.inject.1.input_mem_of_pairMember ib
    obtain ⟨t,tb,it⟩ := ff.2.2 i id'
    exact ⟨i,(hd i).mpr ⟨id',b,br,t,tb,ib,it,tb⟩⟩
  obtain ⟨i,di,least⟩ := od.least_eq_l z.1 (fun i hi => ((hd i).mp hi).1) ne
  obtain ⟨id',x,_,y,yb,ix,iy,yx⟩ := (hd i).mp di
  have yr := orho.transitive b br y yb
  obtain ⟨j,jy⟩ := (idx.range y).mpr ⟨yr,above i id' y yb iy⟩
  have jd := idx.inject.1.input_mem_of_pairMember jy
  have ji := (idx.order j i y x jy ix).mpr yx
  obtain ⟨v,vb,jv⟩ := ff.2.2 j jd
  have vy := room.2.2.2 j jd i id' v vb y yb ji jv iy
  have dj := (hd j).mpr ⟨jd,y,yr,v,vb,jy,jv,vy⟩
  exact (least j dj).elim (fun e => KP.mem_irrefl_d kp i (e.symm ▸ ji))
    (fun ij => KP.mem_irrefl_d kp i ((od.mem id').transitive j ji i ij))

/-- In the segment this expresses that every proper initial segment of
δ fits in a bounded part of the tail.  Only b and f are unboundedly
quantified. The remaining matrix is absolute by transitivity. -/
noncomputable def markerFormula : Formula 1 2 :=
  Formula.forallMem (.bound 0) (.existsE (.existsE
    (tailRoom_m (.bound 4) (.bound 2) (.bound 1) (.bound 0))))

include z in
theorem markerFormula_iff {V : M.Domain} (tr : M.TransitiveSet V)
    (nv : Nonempty {x : M.Domain // M.mem x V})
    (σ : Env (rt_model_l V nv) 2) :
    Formula.satisfies σ markerFormula ↔
      ∀ a, M.mem a (σ.bound 0).val → ∃ b f, M.mem b V ∧ M.mem f V ∧
        TailRoom (M := M) (σ.bound 1).val a b f := by
  have read (ξ : Env (rt_model_l V nv) 5) := (rt_model_delta_l tr nv
    (tailRoom_bdd (.bound 4) (.bound 2) (.bound 1) (.bound 0)) ξ).trans
    (tailRoom_sat z.1 ..)
  simp only [markerFormula,Formula.satisfies_forallMem_iff,Formula.satisfies_exists_iff,read]
  constructor
  · intro h a ha
    obtain ⟨b,f,room⟩ := h ⟨a,tr _ (σ.bound 0).property a ha⟩ ha
    exact ⟨b.val,f.val,b.property,f.property,room⟩
  · intro h a ha
    obtain ⟨b,f,bv,fv,room⟩ := h a.val ha
    exact ⟨⟨b,bv⟩,⟨f,fv⟩,room⟩

/-- Every elementary self-map of the marked segment fixes δ. -/
theorem smap_fixed_marker {ω ν δ ρ V c R g : M.Domain}
    (hw : M.IsOmega ω) (on : M.IsOrdinal ν) (ld : M.IsLimitOrdinal δ)
    (dn : M.mem δ ν) (sum : M.IsOrdinalAddition J ρ ν δ) (rk : V_d J ρ V)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g) : Rd_entry_d δ δ g := by
  let kp := ZF.modelsKP z
  obtain ⟨nr,_⟩ := marker_limit z on ld sum
  have tr := v_transitive_l J rk
  have nV := ZF.v_ordinal_mem_l J z rk nr
  have dV := tr ν nV δ dn
  obtain ⟨ν',n'V,en⟩ := map.1.1.2.2 ν nV
  obtain ⟨δ',d'V,ed⟩ := map.1.1.2.2 δ dV
  let nv : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨δ,dV⟩⟩
  let σ : Env (rt_model_l V nv) 2 :=
    ⟨Fin.cases ⟨δ,dV⟩ (fun _ => ⟨ν,nV⟩),fun _ => ⟨δ,dV⟩⟩
  let τ : Env (rt_model_l V nv) 2 :=
    ⟨Fin.cases ⟨δ',d'V⟩ (fun _ => ⟨ν',n'V⟩),fun _ => ⟨δ',d'V⟩⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have move := spred_source_l J z hw ⟨c,R,c,R,src.empty_pred_l J he,src.empty_pred_l J he,map⟩
    nv nv markerFormula (by decide) σ τ (Fin.cases ed (fun _ => en))
  have moved := (markerFormula_iff z tr nv τ).mp
    (move.mp ((markerFormula_iff z tr nv σ).mpr (marker_room z on ld dn sum rk)))
  have od' := map.ordinal_l z hw tr tr src src ed ld.1
  rcases KP.ordinal_trichotomy_l kp ld.1 od' with same | up | down
  · exact same.symm ▸ ed
  · obtain ⟨b,f,bv,_,room⟩ := moved δ up
    have br := ZF.v_ordinal_height_l z rk ((KP.ord0_iff_l kp).mp room.1) bv
    exact (marker_no_room z on ld sum (map.ordinal_le_l z hw tr tr src src en on) br room).elim
  · exact (KP.mem_irrefl_d kp δ' (map.ordinal_le_l z hw tr tr src src ed ld.1 δ' down)).elim

end Goldberg.Internal
