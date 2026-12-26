import Goldberg.MahloReduction
import YesMetaZFC.SetTheory.Filter.Pushforward

/-! Normalizing ordinal measures, without any choice of representatives
inside the ZF structure. Research route for Goldberg Question 5.2. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section Fibers
set_predicate FiberCompl / fiberCompl_m (δ h b E) in M :=
  ⟪∀ x, x ∈ E ↔ x ∈ δ ∧ ¬ rd_entry0_sat_l(x,b,h)⟫
end Fibers

/-- Every function bounded modulo a δ-complete ultrafilter is constant
on an internal large set. The complement fibers are uniquely definable,
so the completeness sequence requires no model-level choice. -/
theorem bounded_mod_constant {δ U b A f : M.Domain}
    (ultra : Maximal_d (ℳ := M) δ U) (complete : OrdComplete z δ U)
    (fb : M.IsSetFunctionFromTo J f δ δ) (bδ : M.mem b δ) (AU : M.mem A U)
    (bound : ∀ x y, M.mem x A → M.PairMember J x y f → M.mem y b) :
    ∃ y B, M.mem y b ∧ M.mem B U ∧ ∀ x, M.mem x B → M.PairMember J x y f := by
  apply Classical.byContradiction
  intro no
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  have existsE {y : M.Domain} (yb : M.mem y b) : ∃ E, M.mem E U ∧ FiberCompl δ f y E := by
    obtainₛ F,hF := ⟪x ∈ δ | rd_entry0_sat_l(x,y,f)⟫ using J
    obtainₛ E,hE := ⟪x ∈ δ | x ∉ F⟫
    rcases maximal_decides_d (ZF.modelsKP z) hP ultra (fun x hx => ((hF x).mp hx).1) hE with FU | EU
    · exact (no ⟨y,F,yb,FU,fun x hx => ((hF x).mp hx).2⟩).elim
    · exact ⟨E,EU,fun x => (hE x).trans ⟨fun ⟨xd,h⟩ => ⟨xd,fun xy => h ((hF x).mpr ⟨xd,xy⟩)⟩,
        fun ⟨xd,h⟩ => ⟨xd,fun xf => h ((hF x).mp xf).2⟩⟩⟩
  obtainₛ g,gg,hg := ⟪y ∈ b ↦ E ∈ U | FiberCompl(δ,f,y,E) ∧ E ∈ U⟫ using J
  · intro y hy
    obtain ⟨E,EU,hE⟩ := existsE hy
    exact ⟨E,hE,EU⟩
  · intro y _ E E' h h'
    exact z.1.eq_of_same_members E E' (fun x => (h.1 x).trans (h'.1 x).symm)
  obtain ⟨X,XU,all⟩ := complete b g bδ gg
  obtain ⟨Y,YU,yx,ya⟩ := ultra.1.2.2.2 X A XU AU
  obtain ⟨x,xY⟩ := ultra.2.1 Y YU
  obtain ⟨y,_,xy⟩ := fb.2.2 x (ultra.1.1 Y YU x xY)
  have yb := bound x y (ya x xY) xy
  obtain ⟨E,_,yE⟩ := gg.2.2 y yb
  exact (((((hg y E).mp yE).2.1 x).mp (all y E yb yE x (yx x xY))).2 xy)

section Seed
set_predicate UnboundedMod / unboundedMod_m (δ U f) in M :=
  ⟪∀ b ∈ δ, ∃ A ∈ U, ∀ x ∈ A, ∃ y, rd_entry0_sat_l(x,y,f) ∧ b ∈ y⟫
set_predicate BelowMod / belowMod_m (U g f) in M :=
  ⟪∃ A ∈ U, ∀ x ∈ A, ∃ y w, rd_entry0_sat_l(x,y,g) ∧ rd_entry0_sat_l(x,w,f) ∧ y ∈ w⟫
set_predicate ExtendedComp / extendedComp_m (A f g x y) in M :=
  ⟪(x ∈ A ∧ ∃ w, rd_entry0_sat_l(x,w,f) ∧ rd_entry0_sat_l(w,y,g)) ∨ (x ∉ A ∧ x = y)⟫
end Seed

/-- Failure of unboundedness modulo an ultrafilter produces an actual
strict bound on one of its large sets. -/
theorem not_unboundedMod_bounded {δ U f : M.Domain}
    (reg : M.IsRegularCardinal J δ) (ultra : Maximal_d (ℳ := M) δ U)
    (ff : M.IsSetFunctionFromTo J f δ δ) (nu : ¬ UnboundedMod δ U f) :
    ∃ A b, M.mem A U ∧ M.mem b δ ∧ ∀ x y,
      M.mem x A → M.PairMember J x y f → M.mem y b := by
  have hb : ∃ b, M.mem b δ ∧ ¬ (∃ A, M.mem A U ∧ ∀ x, M.mem x A →
      ∃ y, M.PairMember J x y f ∧ M.mem b y) := by
    apply Classical.byContradiction
    intro hn
    apply nu
    exact fun b bδ => Classical.byContradiction (fun h => hn ⟨b,bδ,h⟩)
  obtain ⟨b,bδ,no⟩ := hb
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  obtainₛ S,hS := ⟪x ∈ δ | ∃ y, rd_entry0_sat_l(x,y,f) ∧ b ∈ y⟫ using J
  obtainₛ A,hA := ⟪x ∈ δ | x ∉ S⟫
  rcases maximal_decides_d (ZF.modelsKP z) hP ultra (fun x hx => ((hS x).mp hx).1) hA with SU | AU
  · exact (no ⟨S,SU,fun x hx => ((hS x).mp hx).2⟩).elim
  · obtain ⟨c,cδ,bc⟩ := reg.isLimitOrdinal.2.2 b bδ
    refine ⟨A,c,AU,cδ,fun x y xa xy => ?_⟩
    rcases reg.1.1.compare_eq_l z.1 (ff.output_mem_of_pairMember xy) bδ with eq | yb | by'
    · exact eq.symm ▸ bc
    · exact (reg.1.1.mem cδ).transitive b bc y yb
    · exact (((hA x).mp xa).2 ((hS x).mpr ⟨ff.input_mem_of_pairMember xy,y,xy,by'⟩)).elim

/-- Transform a least unbounded seed into a genuine uniform normal measure.
The least-seed hypothesis is isolated; it follows from the *internal*
well-foundedness of the ordinal reduced product, not mere absence of an
external descending sequence. -/
theorem normal_measure_from_minimal_seed {δ U f : M.Domain}
    (reg : M.IsRegularCardinal J δ) (ultra : Maximal_d (ℳ := M) δ U)
    (complete : OrdComplete z δ U) (ff : M.IsSetFunctionFromTo J f δ δ)
    (unbd : UnboundedMod δ U f)
    (min : ∀ g, M.IsSetFunctionFromTo J g δ δ → BelowMod U g f → ¬ UnboundedMod δ U g) :
    ∃ V, Maximal_d (ℳ := M) δ V ∧ OrdNormal z δ V ∧
      (∀ C, Oc_club_d δ C → M.mem C V) := by
  obtain ⟨V,push,vu⟩ := fi_push_ultra_l J z ff ultra
  have uniform : ∀ X b, M.mem X V → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a := by
    intro X b XV bδ
    obtain ⟨_,A,AU,ar⟩ := (push X).mp XV
    obtain ⟨B,BU,br⟩ := unbd b bδ
    obtain ⟨Y,YU,ya,yb⟩ := ultra.1.2.2.2 A B AU BU
    obtain ⟨x,hx⟩ := ultra.2.1 Y YU
    obtain ⟨a,ax,xa⟩ := (ar x).mp (ya x hx)
    obtain ⟨c,xc,bc⟩ := br x (yb x hx)
    exact ⟨a,ax,(ff.1.2 x a c xa xc).symm ▸ bc⟩
  have norm : OrdNormal z δ V := by
    intro S g SV gg regressive
    obtain ⟨_,A,AU,ar⟩ := (push S).mp SV
    have subA : M.MemberSubset A δ := ultra.1.1 A AU
    obtainₛ h,hh,hr := ⟪x ∈ δ ↦ y ∈ δ | ExtendedComp(A,f,g,x,y)⟫ using J
    · intro x xd
      rcases Classical.em (M.mem x A) with xa | nx
      · obtain ⟨w,ws,xw⟩ := (ar x).mp xa
        obtain ⟨y,_,wy⟩ := gg.2.2 w ws
        exact ⟨y,.inl ⟨xa,w,xw,wy⟩⟩
      · exact ⟨x,.inr ⟨nx,fun _ => Iff.rfl⟩⟩
    · intro x _ y v hy hv
      rcases hy with ⟨xa,w,xw,wy⟩ | ⟨nx,eq⟩
      · rcases hv with ⟨_,t,xt,tv⟩ | ⟨nx,_⟩
        · obtain rfl := ff.1.2 x w t xw xt
          exact gg.1.2 w y v wy tv
        · exact (nx xa).elim
      · rcases hv with ⟨xa,_,_,_⟩ | ⟨_,eq'⟩
        · exact (nx xa).elim
        · exact (z.1.eq_of_same_members x y eq).symm.trans (z.1.eq_of_same_members x v eq')
    · intro x y xd hy
      rcases hy with ⟨_,_,_,wy⟩ | ⟨_,eq⟩
      · exact gg.output_mem_of_pairMember wy
      · exact (z.1.eq_of_same_members x y eq) ▸ xd
    have lt : BelowMod U h f := by
      refine ⟨A,AU,fun x xa => ?_⟩
      obtain ⟨w,ws,xw⟩ := (ar x).mp xa
      obtain ⟨y,_,wy⟩ := gg.2.2 w ws
      exact ⟨y,w,(hr x y).mpr ⟨subA x xa,.inl ⟨xa,w,xw,wy⟩⟩,xw,regressive w y ws wy⟩
    obtain ⟨B,b,BU,bδ,bd⟩ := not_unboundedMod_bounded z reg ultra hh (min h hh lt)
    obtain ⟨k,K,kb,KU,kread⟩ := bounded_mod_constant z ultra complete hh bδ BU bd
    have kδ := reg.1.1.transitive b bδ k kb
    obtainₛ E,hE := ⟪w ∈ S | rd_entry0_sat_l(w,k,g)⟫ using J
    obtain ⟨L,lpre⟩ := fe_pull_exists_l J z ff E
    have LU : M.mem L U := by
      obtain ⟨Y,YU,ya,yk⟩ := ultra.1.2.2.2 A K AU KU
      refine ultra.1.2.2.1 Y L YU (fun x hx => ?_)
        (fun x hx => ((lpre x).mp hx).elim fun _ hw => ff.input_mem_of_pairMember hw.2)
      obtain ⟨w,ws,xw⟩ := (ar x).mp (ya x hx)
      obtain ⟨v,_,wv⟩ := gg.2.2 w ws
      have xv := (hr x v).mpr ⟨subA x (ya x hx),.inl ⟨ya x hx,w,xw,wv⟩⟩
      have eq := hh.1.2 x k v (kread x (yk x hx)) xv
      exact (lpre x).mpr ⟨w,(hE w).mpr ⟨ws,eq.symm ▸ wv⟩,xw⟩
    exact ⟨k,E,kδ,(push E).mpr ⟨fun x hx => vu.1.1 S SV x ((hE x).mp hx).1,L,LU,lpre⟩,
      fun x hx => (hE x).mp hx⟩
  exact ⟨V,vu,norm,normal_uniform_ultra_contains_clubs z reg vu norm uniform⟩

/-- Internal well-foundedness on the whole reduced product of functions
δ→δ: every nonempty actual subset of such functions has a minimal element
modulo U. This is stronger than merely no externally supplied ω-chain. -/
def OrdReducedWellFounded (δ U : M.Domain) : Prop :=
  ∀ S, (∀ f, M.mem f S → M.IsSetFunctionFromTo J f δ δ) →
    (∃ f, M.mem f S) → ∃ f, M.mem f S ∧ ∀ g, M.mem g S → ¬ BelowMod U g f

/-- The normalization only uses the existence of an actual minimal seed
in the set of unbounded functions. Derive it by internal separation and
well-foundedness. The starting ultra is uniform and δ-complete. -/
theorem wellfounded_ultra_normalizes {δ U : M.Domain}
    (reg : M.IsRegularCardinal J δ) (ultra : Maximal_d (ℳ := M) δ U)
    (complete : OrdComplete z δ U) (wf : OrdReducedWellFounded z δ U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a) :
    ∃ V, Maximal_d (ℳ := M) δ V ∧ OrdNormal z δ V ∧
      (∀ C, Oc_club_d δ C → M.mem C V) := by
  obtain ⟨F,space⟩ := ZF.exists_functionSpace z J δ δ
  obtainₛ S,hS := ⟪f ∈ F | UnboundedMod(δ,U,f)⟫
  obtainₛ d,dd,dr := ⟪x ∈ δ ↦ y ∈ δ | x = y⟫ using J
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  have dub : UnboundedMod δ U d := by
    intro b bδ
    obtainₛ T,hT := ⟪x ∈ δ | b ∈ x⟫
    obtainₛ A,hA := ⟪x ∈ δ | x ∉ T⟫
    have TU : M.mem T U := by
      rcases maximal_decides_d (ZF.modelsKP z) hP ultra (fun x hx => ((hT x).mp hx).1) hA with TU | AU
      · exact TU
      · obtain ⟨x,xa,bx⟩ := uniform A b AU bδ
        exact (((hA x).mp xa).2 ((hT x).mpr ⟨((hA x).mp xa).1,bx⟩)).elim
    exact ⟨T,TU,fun x hx => ⟨x,(dr x x).mpr ⟨((hT x).mp hx).1,rfl⟩,((hT x).mp hx).2⟩⟩
  obtain ⟨f,fs,min⟩ := wf S (fun f fs => (space f).mp ((hS f).mp fs).1)
    ⟨d,(hS d).mpr ⟨(space d).mpr dd,dub⟩⟩
  obtain ⟨fF,fu⟩ := (hS f).mp fs
  exact normal_measure_from_minimal_seed z reg ultra complete ((space f).mp fF) fu
    (fun g gg lt gu => min g ((hS g).mpr ⟨(space g).mpr gg,gu⟩) lt)

/-- No internal large set is contained in a singleton. This formulation is
literal nonprincipality for a maximal proper filter. -/
def Nonprincipal (δ U : M.Domain) : Prop :=
  ∀ A b, M.mem A U → M.mem b δ → (∀ x, M.mem x A → x = b) → False

theorem complete_nonprincipal_uniform {δ U : M.Domain}
    (lim : M.IsLimitOrdinal δ) (ultra : Maximal_d (ℳ := M) δ U)
    (complete : OrdComplete z δ U) (free : Nonprincipal δ U) :
    ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a := by
  intro X b XU bδ
  apply Classical.byContradiction
  intro no
  obtain ⟨c,cδ,bc⟩ := lim.2.2 b bδ
  obtainₛ f,ff,hf := ⟪x ∈ δ ↦ y ∈ δ | x = y⟫ using J
  have bound : ∀ x y, M.mem x X → M.PairMember J x y f → M.mem y c := by
    intro x y xX xy
    have eq := ((hf x y).mp xy).2
    rcases lim.1.compare_eq_l z.1 (ultra.1.1 X XU x xX) bδ with e | xb | bx
    · exact (eq ▸ e).symm ▸ bc
    · exact eq ▸ (lim.1.mem cδ).transitive b bc x xb
    · exact (no ⟨x,xX,bx⟩).elim
  obtain ⟨v,A,vc,AU,read⟩ := bounded_mod_constant z ultra complete ff cδ XU bound
  exact free A v AU (lim.1.transitive c cδ v vc) (fun x hx => ((hf x v).mp (read x hx)).2)

include z in
/-- A uniform ultrafilter contains each final segment. -/
theorem tail_large_of_uniform {δ U b T : M.Domain}
    (ultra : Maximal_d (ℳ := M) δ U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (bδ : M.mem b δ) (tail : ∀ a, M.mem a T ↔ M.mem a δ ∧ M.mem b a) : M.mem T U := by
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  obtainₛ A,hA := ⟪a ∈ δ | a ∉ T⟫
  rcases maximal_decides_d (ZF.modelsKP z) hP ultra (fun x hx => ((tail x).mp hx).1) hA with TU | AU
  · exact TU
  · obtain ⟨x,xa,bx⟩ := uniform A b AU bδ
    exact (((hA x).mp xa).2 ((tail x).mpr ⟨((hA x).mp xa).1,bx⟩)).elim

section TailTable
set_predicate ValueTail / valueTail_m (δ f i A) in M :=
  ⟪∃ b, rd_entry0_sat_l(i,b,f) ∧ ∀ a, a ∈ A ↔ a ∈ δ ∧ b ∈ a⟫
end TailTable

/-- An infinite cardinal with a nonprincipal δ-complete ultrafilter is
regular in bare ZF. The family of tails is defined from one actual
cofinal sequence; no family of cofinal sequences is chosen. -/
theorem complete_nonprincipal_regular {ω δ U : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal J ω δ)
    (ultra : Maximal_d (ℳ := M) δ U) (complete : OrdComplete z δ U)
    (free : Nonprincipal δ U) : M.IsRegularCardinal J δ := by
  have lim := ZF.infiniteCardinal_isLimitOrdinal z J hw (ZF.omega_cardinal_l J z hw) inf
  have uniform := complete_nonprincipal_uniform z lim ultra complete free
  obtain ⟨γ,cf⟩ := ZF.cofinality_exists_l J z lim
  obtain ⟨d,dd⟩ := lim.hasCofinalOrdinalSequence_self z J
  rcases cf.minimal ⟨d,dd⟩ with eq | short
  · exact eq ▸ cf
  · obtain ⟨f,ff⟩ := cf.hasCofinalSequence
    have fn : M.IsSetFunctionFromTo J f γ δ := by
      refine ⟨ff.isIncreasing.1.1.2.1,ff.isIncreasing.1.1.2.2,?_⟩
      intro i hi
      obtain ⟨v,iv⟩ := (ff.isIncreasing.1.1.2.2 i).mp hi
      exact ⟨v,ff.value_mem hi iv,iv⟩
    have existsA {i : M.Domain} (hi : M.mem i γ) : ∃ A, M.mem A U ∧ ValueTail δ f i A := by
      obtain ⟨b,bδ,ib⟩ := fn.2.2 i hi
      obtainₛ T,hT := ⟪a ∈ δ | b ∈ a⟫
      exact ⟨T,tail_large_of_uniform z ultra uniform bδ hT,b,ib,hT⟩
    obtainₛ g,gg,hg := ⟪i ∈ γ ↦ A ∈ U | ValueTail(δ,f,i,A) ∧ A ∈ U⟫ using J
    · intro i hi
      obtain ⟨A,AU,hA⟩ := existsA hi
      exact ⟨A,hA,AU⟩
    · intro i _ A B h h'
      obtain ⟨v,iv,ar⟩ := h.1
      obtain ⟨w,iw,br⟩ := h'.1
      obtain rfl := fn.1.2 i v w iv iw
      exact z.1.eq_of_same_members A B (fun a => (ar a).trans (br a).symm)
    obtain ⟨X,XU,all⟩ := complete γ g short gg
    obtain ⟨a,xa⟩ := ultra.2.1 X XU
    have aδ := ultra.1.1 X XU a xa
    obtain ⟨R,rr,ru⟩ := ff.isLimit.2.2
    obtain ⟨v,vr,av⟩ := (ru a).mp aδ
    obtain ⟨i,iv⟩ := (rr v).mp vr
    have iγ := fn.input_mem_of_pairMember iv
    obtain ⟨A,_,iA⟩ := gg.2.2 i iγ
    obtain ⟨w,iw,ar⟩ := ((hg i A).mp iA).2.1
    obtain rfl := fn.1.2 i v w iv iw
    have va := ((ar a).mp (all i A iγ iA a xa)).2
    exact (KP.mem_irrefl_d (ZF.modelsKP z) a ((lim.1.mem aδ).transitive v va a av)).elim

/-- A well-founded measurable cardinal in ZF admits a normal measure
containing the ordinary club filter. This is the literature route from
Goldberg 3.13 and the well-founded filter theorem to the Q5.2 reduction. -/
theorem wellfounded_measurable_normal_measure {ω δ U : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal J ω δ)
    (ultra : Maximal_d (ℳ := M) δ U) (complete : OrdComplete z δ U)
    (free : Nonprincipal δ U) (wf : OrdReducedWellFounded z δ U) :
    M.IsRegularCardinal J δ ∧ ∃ V, Maximal_d (ℳ := M) δ V ∧ OrdNormal z δ V ∧
      (∀ C, Oc_club_d δ C → M.mem C V) := by
  have reg := complete_nonprincipal_regular z hw inf ultra complete free
  exact ⟨reg,wellfounded_ultra_normalizes z reg ultra complete wf
    (complete_nonprincipal_uniform z reg.isLimitOrdinal ultra complete free)⟩

end Goldberg.Internal
#print axioms Goldberg.Internal.bounded_mod_constant

#print axioms Goldberg.Internal.normal_measure_from_minimal_seed

#print axioms Goldberg.Internal.wellfounded_ultra_normalizes

#print axioms Goldberg.Internal.complete_nonprincipal_uniform
#print axioms Goldberg.Internal.complete_nonprincipal_regular
#print axioms Goldberg.Internal.wellfounded_measurable_normal_measure
