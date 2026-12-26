import Goldberg.ScottUniform

/-! A native restriction principle under finite-formula reflection.
The formula-code space is internal (including nonstandard codes), so we
never decompile object formulas using external well-foundedness. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Native finite formula reflection turns an internal elementary
self-embedding of the reflecting layer into preservation of that
specific ambient formula on all of its parameter images. -/
theorem graph_reflected_transfer
    {ω c V R g : M.Domain} (hw : M.IsOmega ω) (tr : M.TransitiveSet V)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    {n : Nat} (φ : Formula 1 n) (hc : φ.FreeClosed) (ref : Lr_reflect_d φ V)
    (ρ η : Env M n) (edges : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) g) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  obtain ⟨x,hx⟩ := src.1.2.1
  let ρ' : Env (smdl_structure_l J (R := R) src.1.2.1) n :=
    ⟨fun i => ⟨ρ.bound i,map.1.1.input_mem_of_pairMember (edges i)⟩,fun _ => ⟨x,hx⟩⟩
  let η' : Env (smdl_structure_l J (R := R) src.1.2.1) n :=
    ⟨fun i => ⟨η.bound i,map.1.1.output_mem_of_pairMember (edges i)⟩,fun _ => ⟨x,hx⟩⟩
  have left := lr_model_l J src.1 src.2 tr φ hc ref ρ ρ' (fun _ => rfl)
  have right := lr_model_l J src.1 src.2 tr φ hc ref η η' (fun _ => rfl)
  exact left.trans ((smap_source_l J z hw src.1 src.1 map φ hc ρ' η' edges).trans right.symm)

/-- The full internal formula-code space lies in a limit rank which
contains ω: its uniform bound is the explicitly constructed powerset
of a finite product over ω, paired with the root index. -/
theorem formula_codes_inside_limit
    {ω α V : M.Domain} (hw : M.IsOmega ω) (hv : V_d J α V)
    (lim : M.IsLimitOrdinal α) (ωV : M.mem ω V) :
    ∃ C, M.mem C V ∧ Scode_d J ω C := by
  obtainₛ P,hP := ⟪ω × ω⟫ using J
  obtainₛ Q,hQ := ⟪ω × P⟫ using J
  obtainₛ D,hD := ⟪ω × Q⟫ using J
  obtainₛ U,hU := ⟪𝒫(D)⟫
  obtainₛ A,hA := ⟪U × ω⟫ using J
  have pV := ZF.v_product_mem_l J z hv lim ωV ωV hP
  have qV := ZF.v_product_mem_l J z hv lim ωV pV hQ
  have dV := ZF.v_product_mem_l J z hv lim ωV qV hD
  have uV := v_power_mem_l J hv lim dV hU
  have aV := ZF.v_product_mem_l J z hv lim uV ωV hA
  obtain ⟨C,hC⟩ := scode_exists_l J z hw
  have sub : M.MemberSubset C A := by
    intro a ha
    obtain ⟨n,F,k,hcode,hF,hk⟩ := (hC a).mp ha
    have row r (hr : M.mem r n) := hw.transitive (ZF.modelsKP z) n hF.1 r hr
    refine (hA a).mpr ⟨F,(hU F).mpr ?_,k,row k hk,hcode⟩
    intro t ht
    obtain ⟨r,c,hpair⟩ := hF.2.1.2.1.1 t ht
    have edge : M.PairMember J r c F := ⟨t,hpair,ht⟩
    have hr := row r ((hF.2.1.2.2 r).mpr ⟨c,edge⟩)
    exact (hD t).mpr ⟨r,hr,c,sfm_node_kp_l J (ZF.modelsKP z) hw hP hQ hr (hF.2.2 r c edge),hpair⟩
  exact ⟨C,v_subset_mem_l J hv aV sub,hC⟩

/-- If the critical point is a limit ordinal above ω, every internal
formula code is fixed by the high rank self-embedding. -/
theorem formula_codes_fixed
    {ω α V c R g k k' : M.Domain} (hw : M.IsOmega ω)
    (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (crit : Rd_entry_d k k' g) (klim : M.IsLimitOrdinal k)
    (ωk : M.mem ω k) (fixed : ∀ x, M.mem x k → Rd_entry_d x x g) :
    ∃ C, Scode_d J ω C ∧ ∀ a, M.mem a C → Rd_entry_d a a g := by
  have kα := ZF.v_ordinal_height_l z hv klim.1 (map.1.1.input_mem_of_pairMember crit)
  obtain ⟨K,hK⟩ := ZF.v_exists_l J z klim.1
  obtain ⟨B,F,hB,hF,cert,_⟩ := vr_source_l z hv lim kα hK
  have kV := ZF.v_mem_l J z hK hv kα
  have rel : Vr_d V k K := ⟨B,F,hB,hF,fun t _ => cert t⟩
  have tr := v_transitive_l J hv
  have fix := map.rank_fixed_l z hw tr tr src src crit fixed kV rel kV rel
  obtain ⟨C,hC,codes⟩ := formula_codes_inside_limit z hw hK klim (ZF.v_ordinal_mem_l J z hK ωk)
  exact ⟨C,codes,fun a ha => fix a (v_transitive_l J hK C hC a ha)⟩

/-- Restrict an actual arbitrary-model elementary graph to its named
inner layer, under reflection of the single uniform satisfaction formula.
Every object-level formula code, not merely standard ones, is covered.
No external well-foundedness hypothesis occurs. -/
theorem restrict_of_reflected_satisfaction
    {ω α V c R g X Y c₀ d₀ C : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (w : Rd_entry_d ω ω g) (xy : Rd_entry_d X Y g)
    (cd : Rd_entry_d c₀ d₀ g) (codes : Scode_d J ω C)
    (fixed : ∀ a, M.mem a C → Rd_entry_d a a g)
    (ref : Lr_reflect_d (satisfies_m (𝒞 := kpair_convention_l) (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)) V) :
    ∃ j, Smap_d J ω c₀ d₀ X Y j ∧
      ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ Rd_entry_d x y g := by
  have tr := v_transitive_l J hv
  obtainₛ j,fn,jread := ⟪x ∈ X ↦ y ∈ Y | rd_entry0_sat_l(x,y,g)⟫ using J
  · intro x hx
    obtain ⟨y,_,edge⟩ := map.1.1.2.2 x (tr X (map.1.1.input_mem_of_pairMember xy) x hx)
    exact ⟨y,edge⟩
  · intro x _ y y' h h'
    exact map.1.1.1.2 x y y' h h'
  · intro x y hx edge
    exact (map.member_l J z hw src src edge xy).mp hx
  · have inj : M.IsSetInjectionFromTo J j X Y :=
      ⟨fn,fun x y a xa ya => map.1.2 x y a ((jread x a).mp xa).2 ((jread y a).mp ya).2⟩
    refine ⟨j,⟨inj,C,codes,?_⟩,jread⟩
    intro a f h ha ff hh matchAssign
    obtain ⟨U,hU,wU,xU⟩ := v_joint_bound_l J hv (map.1.1.input_mem_of_pairMember w)
      (map.1.1.input_mem_of_pairMember xy)
    have fV : M.mem f V := v_relation_mem_l J hv lim hU (fun t ht => by
      obtain ⟨n,x,pair⟩ := ff.1.1 t ht
      have edge : M.PairMember J n x f := ⟨t,pair,ht⟩
      exact ⟨n,wU n (ff.input_mem_of_pairMember edge),x,xU x (ff.output_mem_of_pairMember edge),pair⟩)
    obtain ⟨f',_,fe⟩ := map.1.1.2.2 f fV
    have fn' := fn0_function_l (ZF.modelsKP z)
      ((map.function_l z hw tr tr src src w xy fe).mp (fn0_of_function_l (ZF.modelsKP z) ff))
    have nfix := map.natural_l z hw tr tr src src (map.1.1.input_mem_of_pairMember w)
    have eq : f' = h := fn'.1.1.eq_of_pairMember_iff z.1 hh.1.1 (fun n y => by
      constructor
      · intro ny
        obtain ⟨x,hx,nx⟩ := ff.2.2 n (fn'.input_mem_of_pairMember ny)
        obtain ⟨v,_,xv⟩ := map.1.1.2.2 x (tr X (map.1.1.input_mem_of_pairMember xy) x hx)
        have nv := (map.entry_l z hw tr tr src src (nfix n (ff.input_mem_of_pairMember nx)) xv fe).mp nx
        have nh := matchAssign n (ff.input_mem_of_pairMember nx) x v nx ((jread x v).mpr ⟨hx,xv⟩)
        exact (fn'.1.2 n v y nv ny) ▸ nh
      · intro ny
        obtain ⟨x,hx,nx⟩ := ff.2.2 n (hh.input_mem_of_pairMember ny)
        obtain ⟨v,_,xv⟩ := map.1.1.2.2 x (tr X (map.1.1.input_mem_of_pairMember xy) x hx)
        have nv := (map.entry_l z hw tr tr src src (nfix n (ff.input_mem_of_pairMember nx)) xv fe).mp nx
        have nh := matchAssign n (ff.input_mem_of_pairMember nx) x v nx ((jread x v).mpr ⟨hx,xv⟩)
        exact (hh.1.2 n v y nh ny) ▸ nv)
    have feh : Rd_entry_d f h g := eq ▸ fe
    have transfer := graph_reflected_transfer z hw tr src map _ (by decide) ref
      (quadruple M ω c₀ a f) (quadruple M ω d₀ a h)
      (Fin.cases w (Fin.cases cd (Fin.cases (fixed a ha) (Fin.cases feh (fun i => Fin.elim0 i)))))
    rw [satisfies_sat_l J z.1, satisfies_sat_l J z.1] at transfer
    exact transfer

end Goldberg.Internal

