import KY.Orbit
import KY.Los
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerRank

/-! Internal well-foundedness, tested on all nonempty sets of graphs in M.
No assumption about external well-foundedness of a possibly nonstandard M. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Local restrictions of the lift. Only coherence on subsets of κ is used.
This is an input, not a construction of the symmetric lift. -/
def Restrictions (ω κ J : M.Domain) : Prop :=
  ∀ D : M.Domain, ∃ δ X Y P Q j k,
    V_d I δ X ∧ M.IsLimitOrdinal δ ∧ M.mem D X ∧
    Spred_emb_d I ω X P Y Q j ∧ M.TransitiveSet Y ∧ Wd_crit_d I X j κ k ∧
    ∀ A, M.MemberSubset A κ → ∀ B, Rd_entry_d A B j ↔ Rd_entry_d A B J

/-- Membership modulo U on underlying graphs. -/
def Below (U g f : M.Domain) : Prop :=
  ∃ A, M.mem A U ∧ ∀ i, M.mem i A →
    ∃ x y, Rd_entry_d i x g ∧ Rd_entry_d i y f ∧ M.mem x y

def InternalWF (κ U : M.Domain) : Prop :=
  ∀ D, (∃ f, M.mem f D) →
    (∀ f, M.mem f D → M.IsSetFunction I f ∧ M.IsDomainOf I κ f) →
      ∃ f, M.mem f D ∧ ∀ g, M.mem g D → ¬ Below U g f

set_predicate Pointwise / pointCode (A R f g) in M :=
  ⟪∀ i ∈ A, ∃ x ∈ R, ∃ y ∈ R, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,y,g) ∧ x ∈ y⟫

theorem pointDelta {n} (A R f g : Term n) : (pointCode A R f g).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.mem _ _)))))

variable {ω κ J U : M.Domain} (hw : M.IsOmega ω) (lift : Restrictions Z ω κ J)

include Z hw lift

theorem derive : ∃ U, Ed_filter_d I J κ κ U ∧ Nm_measure_d κ U ∧ M.mem ω κ ∧ M.IsOrdinal κ := by
  obtain ⟨δ,X,Y,P,Q,j,k,rank,lim,_,e,ty,crit,coh⟩ := lift κ
  have tx := v_transitive_l I rank
  have high := movesUp Z hw e tx ty crit
  obtainₛ S, hs := ⟪𝒫(κ)⟫
  obtain ⟨U,defU,ul,np,cc,norm⟩ :=
    ed_critical_normal_measure_l I Z hw rank lim e ty crit high hs
  refine ⟨U,?_,⟨ul,np,cc,norm⟩,ed_critical_omega_l I Z hw e tx ty crit,crit.ordinal⟩
  intro A
  refine (defU A).trans (and_congr_right fun sub => ?_)
  exact exists_congr fun B => and_congr (coh A sub B) Iff.rfl

/-- Take a minimum of the internal set of seed evaluations j(f)(κ). -/
theorem wellFounded (measure : Ed_filter_d I J κ κ U) : InternalWF Z κ U := by
  intro D ne reps
  obtainₛ E, he := ⟪⋃D⟫
  obtainₛ F, hf := ⟪⋃E⟫
  obtainₛ R, hr := ⟪⋃F⟫
  have bound f (fd : M.mem f D) : Fn0_d κ R f := by
    obtain ⟨func,dom⟩ := reps f fd
    apply fn0_of_function_l (ZF.modelsKP Z)
    refine ⟨func,dom,fun i hi => ?_⟩
    obtain ⟨x,ix⟩ := (dom i).mp hi
    have ix' : Rd_entry_d i x E := by
      obtain ⟨p,hp,pf⟩ := ix
      exact ⟨p,hp,(he p).mpr ⟨f,fd,pf⟩⟩
    exact ⟨x,(rd_entry_bound_l hf hr ix').2,ix⟩
  obtainₛ H, hh := ⟪{D,R}⟫
  obtain ⟨δ,X,Y,P,Q,j,k,rank,_,hx,e,ty,crit,coh⟩ := lift H
  have tx := v_transitive_l I rank
  have high := movesUp Z hw e tx ty crit
  have hj : M.IsSetFunctionFromTo I j X Y := by
    obtain ⟨_,_,_,_,_,_,h⟩ := e
    exact h.1.1
  have dx := tx H hx D ((hh D).mpr (.inl rfl))
  obtain ⟨R',_,jr⟩ := hj.2.2 R (tx H hx R ((hh R).mpr (.inr rfl)))
  have image f (fd : M.mem f D) f' (jf : Rd_entry_d f f' j) :=
    (spred_function_l I Z hw e tx ty crit.image jr jf).mp (bound f fd)
  obtainₛ T, ht := ⟪x ∈ R' | ∃ f ∈ D, ∃ g, Rd_entry_d(f,g,j) ∧ Rd_entry_d(κ,x,g)⟫
  have seed f (fd : M.mem f D) :
      ∃ g x, Rd_entry_d f g j ∧ Rd_entry_d κ x g ∧ M.mem x T := by
    obtain ⟨g,_,jg⟩ := hj.2.2 f (tx D dx f fd)
    obtain ⟨x,xr,kx⟩ := (image f fd g jg).2.1 κ high
    exact ⟨g,x,jg,kx,(ht x).mpr ⟨xr,f,fd,g,jg,kx⟩⟩
  obtain ⟨d,hd⟩ := ne
  obtain ⟨_,x,_,_,xt⟩ := seed d hd
  obtain ⟨y,yt,minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) (set := T) ⟨x,xt⟩
  obtain ⟨yr,f,fd,f',jf,fy⟩ := (ht y).mp yt
  refine ⟨f,fd,fun g gd below => ?_⟩
  obtain ⟨g',z,jg,gz,zt⟩ := seed g gd
  obtain ⟨A,au,point⟩ := below
  obtain ⟨sub,A',ja,ka⟩ := (measure A).mp au
  have ja' := (coh A sub A').mpr ja
  let φ : Formula 1 4 := pointCode (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have tr := spred_delta_l I Z hw e tx ty (n := 4) φ
    (by simp -implicitDefEqProofs [φ]) (pointDelta ..)
    ⟨Fin.cases A (Fin.cases R (Fin.cases g (fun _ => f))),fun _ => κ⟩
    ⟨Fin.cases A' (Fin.cases R' (Fin.cases g' (fun _ => f'))),fun _ => κ⟩
    (Fin.cases ja' (Fin.cases jr (Fin.cases jg (fun _ => jf))))
  simp only [φ, pointCode_sat_l Z.1] at tr
  have pw : Pointwise A R g f := by
    intro i hi
    obtain ⟨a,b,ga,fb,ab⟩ := point i hi
    exact ⟨a,((bound g gd).bound_l ga).2,b,((bound f fd).bound_l fb).2,ga,fb,ab⟩
  obtain ⟨a,ar,b,br,ga,fb,ab⟩ := tr.mp pw κ ka
  have gi := image g gd g' jg
  have fi := image f fd f' jf
  have az := gi.2.2 κ high a ar z (gi.bound_l gz).2 ga gz
  have by' := fi.2.2 κ high b br y yr fb fy
  exact minimal z zt (az ▸ by' ▸ ab)
end KY
