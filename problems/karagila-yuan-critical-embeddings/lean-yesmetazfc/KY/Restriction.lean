import KY.Blocks
import KY.Quotient
import YesMetaZFC.Model.SetTheory.Embedding.TransitiveRestriction

/-! A pure membership presentation of the lifting input. The quantifier
over D only asks for arbitrarily high restrictions agreeing on P(κ). -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ J X V Y j k : M.Domain}

def Pure (ω X Y j : M.Domain) : Prop :=
  ∃ b R d S, Smem_d I b X R ∧ Smem_d I d Y S ∧ Smap_d I ω b d X Y j

def Lift (ω κ J : M.Domain) : Prop :=
  ∀ D : M.Domain, ∃ δ X Y j k, V_d I δ X ∧ M.IsLimitOrdinal δ ∧ M.mem D X ∧
    Pure Z ω X Y j ∧ M.TransitiveSet Y ∧ Wd_crit_d I X j κ k ∧
    ∀ A, M.MemberSubset A κ → ∀ B, Rd_entry_d A B j ↔ Rd_entry_d A B J

theorem asPredicate (p : Pure Z ω X Y j) : ∃ z, Spred_emb_d I ω X z Y z j := by
  obtain ⟨b,R,d,S,m,n,e⟩ := p
  obtain ⟨z,hz⟩ := KP.exists_empty (ZF.modelsKP Z)
  exact ⟨z,b,R,d,S,m.empty_pred_l I hz,n.empty_pred_l I hz,e⟩

theorem asRestrictions (lift : Lift Z ω κ J) : Restrictions Z ω κ J := by
  intro D
  obtain ⟨δ,B,T,π,l,rank,lim,db,p,ty,crit,coh⟩ := lift D
  obtain ⟨z,hz⟩ := asPredicate Z p
  exact ⟨δ,B,T,z,z,π,l,rank,lim,db,hz,ty,crit,coh⟩

include Z
theorem codeMem (ne : ∃ x, M.mem x X) : ∃ b R, Smem_d I b X R := by
  obtain ⟨z,hz⟩ := KP.exists_empty (ZF.modelsKP Z)
  obtain ⟨b,R,h⟩ := spred_exists_l I Z ne (A := z) (fun x hx => (hz x hx).elim)
  exact ⟨b,R,h.1,fun x y => (h.2.2 x y).trans (and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun a => a.resolve_right (fun p => hz x p.2),Or.inl⟩)⟩

theorem transPower (rank : V_d I κ V) (power : M.IsPowerSetOf X V) : M.TransitiveSet X := by
  intro x hx y hy
  exact (power y).mpr (v_transitive_l I rank y ((power x).mp hx y hy))

/-- A non-vacuity statement: restrict the lifted map to the actual
successor rank. The library restriction theorem uses external well-foundedness
to decode internally coded formulas. -/
theorem rankCritical (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (lift : Lift Z ω κ J) (rank : V_d I κ V) (power : M.IsPowerSetOf X V) :
    ∃ Y j k, Pure Z ω X Y j ∧ M.TransitiveSet Y ∧ Wd_crit_d I X j κ k := by
  obtain ⟨δ,B,T,π,l,level,_,xb,⟨b,R,u,S,src,dst,map⟩,tt,hc,_⟩ := lift X
  obtain ⟨Y,_,xy⟩ := map.1.1.2.2 X xb
  have tb := v_transitive_l I level
  have tx := transPower Z rank power
  have tr := smap_delta_l I Z hw tb tt src dst map (n := 1) (Formula.isTransitive .newest)
    (by simp -implicitDefEqProofs) (Formula.isTransitive_delta0 _)
    ⟨fun _ => X,fun _ => X⟩ ⟨fun _ => Y,fun _ => Y⟩ (fun _ => xy)
  simp only [Formula.satisfies_isTransitive_iff] at tr
  have ty : M.TransitiveSet Y := tr.mp tx
  have kx := (power κ).mpr (ZF.v_ordinal_subset_l I Z rank)
  have ly := (map.member_l I Z hw src dst hc.image xy).mp kx
  obtain ⟨c,R₀,m⟩ := codeMem Z (X := X) ⟨κ,kx⟩
  obtain ⟨d,S₀,n⟩ := codeMem Z (X := Y) ⟨l,ly⟩
  obtain ⟨j,hj,gr⟩ := Smap_d.transitive_restrict_l Z wf hw tb tt src dst map xy tx ty m n
  exact ⟨Y,j,l,⟨c,R₀,d,S₀,m,n,hj⟩,ty,hc.ordinal,kx,hc.ordinal_image,
    (gr κ l).mpr ⟨kx,hc.image⟩,hc.moved,fun a ha =>
      (gr a a).mpr ⟨tx κ kx a ha,hc.fixed a ha⟩⟩

end KY
