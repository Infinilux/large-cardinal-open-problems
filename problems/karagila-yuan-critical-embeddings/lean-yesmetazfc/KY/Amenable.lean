import KY.Restriction
import YesMetaZFC.Model.SetTheory.LevyReflection.Decode
import YesMetaZFC.Model.SetTheory.LevyReflection.Closure

/-! From an amenable bounded-elementary class operation on a well-founded
ambient model to all the internal rank embeddings used in the paper.
The decompilation argument uses YesMetaZFC's TransitiveRestriction.lean
(fdf328e5, Apache-2.0), adapted to an external operation and its set graph. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

def BoundedMap (π : M.Domain → M.Domain) : Prop :=
  ∀ {n} (φ : Formula 1 n), φ.FreeClosed → φ.IsDelta0 → ∀ ρ : Env M n,
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (M := M) (N := M) π ρ) φ

def Amenable (π : M.Domain → M.Domain) : Prop :=
  ∀ X : M.Domain, ∃ j, M.IsSetFunctionFromTo I j X (π X) ∧
    ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ π x = y

variable {π : M.Domain → M.Domain} (pres : BoundedMap (M := M) π)
  {ω κ X : M.Domain}
include pres

theorem BoundedMap.trans (tx : M.TransitiveSet X) : M.TransitiveSet (π X) := by
  have tr := pres (n := 1) (Formula.isTransitive .newest)
    (by simp -implicitDefEqProofs) (Formula.isTransitive_delta0 _) ⟨fun _ => X,fun _ => X⟩
  simp only [Formula.satisfies_isTransitive_iff] at tr
  exact tr.mp tx

theorem BoundedMap.mem (x y : M.Domain) : M.mem x y ↔ M.mem (π x) (π y) :=
  by
    have h := pres (n := 2) (.mem (.bound 0) (.bound 1)) (by trivial) (.mem _ _)
      ⟨Fin.cases x (fun _ => y),fun _ => x⟩
    exact h

include Z
theorem BoundedMap.inj : Function.Injective π := by
  intro x y
  have tr := pres (n := 2) (Formula.extensionalEq (.bound 0) (.bound 1))
    (by simp) (.atom _ _ _) ⟨Fin.cases x (fun _ => y),fun _ => x⟩
  simp only [Formula.satisfies_extensionalEq_iff_eq Z.1] at tr
  exact tr.mpr

theorem BoundedMap.ordinal (o : M.IsOrdinal κ) : M.IsOrdinal (π κ) := by
  have tr := pres (n := 1) (KP.ord0_m .newest)
    (by simp -implicitDefEqProofs) (KP.ord0_delta_l _) ⟨fun _ => κ,fun _ => κ⟩
  simp only [KP.ord0_sat_l (ZF.modelsKP Z)] at tr
  exact tr.mp o

variable (amen : Amenable Z π) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
include amen wf hw

theorem internalRestriction (tx : M.TransitiveSet X) (ne : ∃ a, M.mem a X) :
    ∃ j, Pure Z ω X (π X) j ∧ ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ π x = y := by
  have ty := pres.trans tx
  obtain ⟨j,fn,gr⟩ := amen X
  obtain ⟨c,R,src⟩ := codeMem Z ne
  obtain ⟨a,ax⟩ := ne
  obtain ⟨d,S,dst⟩ := codeMem Z (X := π X) ⟨π a,(pres.mem _ _).mp ax⟩
  have inj : M.IsSetInjectionFromTo I j X (π X) := by
    refine ⟨fn,fun x y z xz yz => ?_⟩
    exact pres.inj Z (((gr x z).mp xz).2.trans ((gr y z).mp yz).2.symm)
  obtain ⟨C,codes⟩ := scode_exists_l I Z hw
  let Y := π X
  obtainₛ E, space := ⟪ω ⟶ X⟫ using I
  obtainₛ D, space' := ⟪ω ⟶ Y⟫ using I
  refine ⟨j,⟨c,R,d,S,src,dst,inj,C,codes,?_⟩,gr⟩
  intro a h k ha hh hk assign
  obtain ⟨n,F,r,code,program,hr⟩ := (codes a).mp ha
  have form : Sformula_d I ω a n F r := ⟨code,program,hr⟩
  rw [satisfies_decode_l I Z.1 src.1 form space, satisfies_decode_l I Z.1 dst.1 form space']
  obtain ⟨m,v,φ,_,vw,closed,decode⟩ := sfm_decompile_l Z wf hw program hr
  have vals i : ∃ x : {x // M.mem x X}, Rd_entry_d (v i) x.val h := by
    obtain ⟨x,hx,edge⟩ := hh.2.2 (v i) (vw i)
    exact ⟨⟨x,hx⟩,edge⟩
  obtain ⟨x,hx⟩ := Classical.axiomOfChoice vals
  let y (i : Fin m) : {t // M.mem t Y} :=
    ⟨π (x i).val,(pres.mem _ _).mp (x i).property⟩
  have hy i : Rd_entry_d (v i) (y i).val k :=
    assign (v i) (vw i) _ _ (hx i) ((gr _ _).mpr ⟨(x i).property,rfl⟩)
  let α : Env (smdl_structure_l I (R := R) src.1.2.1) m := ⟨x,fun _ => ⟨_,ax⟩⟩
  let β : Env (smdl_structure_l I (R := S) dst.1.2.1) m := ⟨y,fun _ => ⟨_,(pres.mem _ _).mp ax⟩⟩
  let ρ : Env M (m+1) := ⟨Fin.cases X (fun i => (x i).val),fun _ => X⟩
  let η := image_env_l (M := M) (N := M) π ρ
  let e : Fin m → Term (m+1) := fun i => .bound i.succ
  have tr := pres (lr_rel_m φ .newest e)
    (lr_rel_closed_l φ closed _ _ rfl (fun _ => rfl)) (lr_rel_delta_l ..) ρ
  have left := lr_rel_decode_l I src.1 src.2 tx φ closed α ρ .newest e rfl (fun _ => rfl)
  have right := lr_rel_decode_l I dst.1 dst.2 ty φ closed β η .newest e rfl (fun _ => rfl)
  exact (decode X R E c h src.1 (rf_ext_mem_l I Z.1 tx src) space ((space h).mpr hh) α hx).trans
    (left.symm.trans (tr.trans (right.trans
      (decode Y S D d k dst.1 (rf_ext_mem_l I Z.1 ty dst) space' ((space' k).mpr hk) β hy).symm)))

theorem makeLift (ord : M.IsOrdinal κ) (moved : κ ≠ π κ)
    (fixed : ∀ x, M.mem x κ → π x = x) : ∃ J, Lift Z ω κ J := by
  obtainₛ P, hp := ⟪𝒫(κ)⟫
  obtain ⟨J,_,read⟩ := amen P
  refine ⟨J,fun D => ?_⟩
  obtainₛ B, hb := ⟪{D,P}⟫
  obtain ⟨δ,V,rank,lim,bv,_⟩ := ZF.lr_closed_layer_l I Z hw [] B
  have tv := v_transitive_l I rank
  have pv := tv B bv P ((hb P).mpr (.inr rfl))
  have kv := tv P pv κ ((hp κ).mpr (fun _ h => h))
  obtain ⟨j,pure,graph⟩ := internalRestriction Z pres amen wf hw tv ⟨κ,kv⟩
  refine ⟨δ,V,π V,j,π κ,rank,lim,tv B bv D ((hb D).mpr (.inl rfl)),pure,pres.trans tv,
    ⟨ord,kv,pres.ordinal Z ord,(graph κ _).mpr ⟨kv,rfl⟩,moved,
    fun x hx => (graph x x).mpr ⟨tv κ kv x hx,fixed x hx⟩⟩,fun A sub b => ?_⟩
  rw [graph,read]
  have ap := (hp A).mpr sub
  exact ⟨fun h => ⟨ap,h.2⟩,fun h => ⟨tv P pv A ap,h.2⟩⟩

end KY
