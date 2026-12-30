import UnboundedHammingProfiles

/-! Reconstruct the full graph as its disjoint components with
independent infinite alphabets and finite-support vectors. -/
namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u
variable {V : Type u} (H : SimpleGraph V) (h : UnboundedLayout H) (o : V)

abbrev ubLocalFrame : VariableFrame.{0,u,u} :=
  ⟨⟨Unit,UnboundedDirections H h o,fun _ => Set.univ⟩,UnboundedClass H h o⟩

def ubLocalVertex (x : Rooted H o) : VarVertex (ubLocalFrame H h o) :=
  ⟨(),ubCoord H h o x,Finset.univ.image (ubEnumDir H h o x),
    fun q => by simp [ubCoord_notNone_iff,ubHasProfile_iff_enum],
    by simp [ubLocalFrame]⟩

theorem ubLocal_support_card (x : Rooted H o) :
    (ubLocalVertex H h o x).support.card=radius H x := by
  change (Finset.univ.image (ubEnumDir H h o x)).card=_
  rw [Finset.card_image_of_injective _ (ubEnumDir_injective H h o x),Finset.card_univ,Fintype.card_fin]

theorem ubCoord_dir_iff (x y : Rooted H o) (q : UnboundedDirections H h o) :
    ubCoord H h o x q=ubCoord H h o y q ↔
      ∀ a : UnboundedClass H h o q,
        Profile H (radius H x) o x.val a.1.1 ↔ Profile H (radius H y) o y.val a.1.1 := by
  constructor
  · intro he a
    rw [← ubCoord_some_iff,← ubCoord_some_iff,he]
  · intro he
    cases hx : ubCoord H h o x q with
    | none =>
      cases hy : ubCoord H h o y q with
      | none => rfl
      | some a =>
        have hya := (ubCoord_some_iff H h o y q a).mp hy
        have hxa := (ubCoord_some_iff H h o x q a).mpr ((he a).mpr hya)
        rw [hx] at hxa
        cases hxa
    | some a =>
      exact ((ubCoord_some_iff H h o y q a).mpr ((he a).mp ((ubCoord_some_iff H h o x q a).mp hx))).symm

theorem ubLocal_injective : Injective (ubLocalVertex H h o) := by
  intro x y he
  have hr : radius H x=radius H y := by
    rw [← ubLocal_support_card H h o x,← ubLocal_support_card H h o y,he]
  have hc : ubCoord H h o x=ubCoord H h o y :=
    congrArg (fun z : VarVertex (ubLocalFrame H h o) => z.coord) he
  apply Subtype.ext
  apply h.profile_identifies o x.val y.val (radius H x) (radius_spec H x) (hr.symm ▸ radius_spec H y)
  intro a
  by_cases ha : H.Adj o a
  · let q := ubDirection H h o ⟨a,ha⟩
    have hq := (ubCoord_dir_iff H h o x y q).mp (congrFun hc q) ⟨⟨a,ha⟩,rfl⟩
    simpa [hr] using hq
  · exact iff_of_false (fun h => ha h.adj) (fun h => ha h.adj)

/-- Realization of arbitrary finitely supported local vectors. -/
theorem ubLocal_surjective : Surjective (ubLocalVertex H h o) := by
  intro f
  let S := f.support
  let r := S.card
  let e : Fin r ≃ ↑S := Fintype.equivOfCardEq (by simp [r])
  have hn (i : Fin r) : f.coord (e i).val≠none := (f.mem_support _).mp (e i).2
  let b (i : Fin r) : UnboundedClass H h o (e i).val :=
    (f.coord (e i).val).get (Option.isSome_iff_ne_none.mpr (hn i))
  have hb (i : Fin r) : some (b i)=f.coord (e i).val := Option.some_get _
  let p (i : Fin r) : V := (b i).1.1
  have ht : Transversal H o p :=
    ⟨fun i => (b i).1.2,fun i j hij hdir => hij (e.injective (Subtype.ext
      ((b i).2.symm.trans (((ubDirection_eq_iff H h o).mpr hdir).trans (b j).2))))⟩
  obtain ⟨v,hv,hprof⟩ := h.transversal_realized o r p ht
  let x : Rooted H o := ⟨v,graphClose_reachable H r hv.1⟩
  have hr : radius H x=r := graphDistEq_unique H (radius_spec H x) hv
  refine ⟨x,VarVertex.ext' (Subsingleton.elim _ _) ?_⟩
  funext q
  change ubCoord H h o x q=f.coord q
  by_cases hq : q∈S
  · obtain ⟨i,hi⟩ := e.surjective ⟨q,hq⟩
    have hpa : Profile H (radius H x) o x.val (b i).1.1 := by
      rw [hr]
      exact (hprof _).mpr ⟨i,rfl⟩
    have heq : ubCoord H h o x (e i).val=f.coord (e i).val :=
      ((ubCoord_some_iff H h o x (e i).val (b i)).mpr hpa).trans (hb i)
    have hqi : (e i).val=q := congrArg Subtype.val hi
    exact hqi ▸ heq
  · have hzero : f.coord q=none := by
      by_contra hn
      exact hq ((f.mem_support _).mpr hn)
    rw [hzero]
    by_contra hc
    obtain ⟨a,ha⟩ := (ubCoord_notNone_iff H h o x q).mp hc
    have hap : Profile H r o v a.1.1 := hr ▸ ha
    obtain ⟨i,hi⟩ := (hprof _).mp hap
    have heq : (b i).1=a.1 := Subtype.ext hi
    have hed : (e i).val=q := (b i).2.symm.trans ((congrArg (ubDirection H h o) heq).trans a.2)
    exact hq (hed ▸ (e i).2)

def ubRootedEquiv : Rooted H o ≃ VarVertex (ubLocalFrame H h o) :=
  Equiv.ofBijective _ ⟨ubLocal_injective H h o,ubLocal_surjective H h o⟩

theorem ubCoord_adj (x y : Rooted H o) :
    H.Adj x.val y.val ↔ ∃ q : UnboundedDirections H h o,
      ubCoord H h o x q≠ubCoord H h o y q ∧
        ∀ q'≠q, ubCoord H h o x q'=ubCoord H h o y q' := by
  rw [h.profile_adj o x.val y.val (radius H x) (radius H y) (radius_spec H x) (radius_spec H y)]
  constructor
  · rintro ⟨a,ha,hout,b,hb,hdir,hdiff⟩
    let q := ubDirection H h o ⟨a,ha⟩
    refine ⟨q,?_,fun q' hn => ?_⟩
    · intro he
      let c : UnboundedClass H h o q := ⟨⟨b,hb⟩,(ubDirection_eq_iff H h o).mpr hdir⟩
      exact hdiff ((ubCoord_dir_iff H h o x y q).mp he c)
    · apply (ubCoord_dir_iff H h o x y q').mpr
      intro c
      exact hout c.1.1 c.1.2
        (fun hdir => hn (c.2.symm.trans ((ubDirection_eq_iff H h o).mpr hdir)))
  · rintro ⟨q,hne,hrest⟩
    obtain ⟨a,ha⟩ := Quotient.exists_rep q
    have ha' : ubDirection H h o a=q := ha
    refine ⟨a.1,a.2,?_,?_⟩
    · intro b hb hn
      let q' := ubDirection H h o ⟨b,hb⟩
      have hne' : q'≠q := fun he => hn ((ubDirection_eq_iff H h o).mp (he.trans ha'.symm))
      exact (ubCoord_dir_iff H h o x y q').mp (hrest _ hne') ⟨⟨b,hb⟩,rfl⟩
    · by_contra! hno
      apply hne
      apply (ubCoord_dir_iff H h o x y q).mpr
      intro b
      exact hno b.1.1 b.1.2 ((ubDirection_eq_iff H h o).mp (b.2.trans ha'.symm))

theorem ubLocal_adj (x y : Rooted H o) :
    H.Adj x.val y.val ↔ (varHamming (ubLocalFrame H h o)).Adj
      (ubLocalVertex H h o x) (ubLocalVertex H h o y) := by
  rw [ubCoord_adj H h o]
  change (∃ q : UnboundedDirections H h o, ubCoord H h o x q≠ubCoord H h o y q ∧
    ∀ q'≠q,ubCoord H h o x q'=ubCoord H h o y q') ↔
    ()=() ∧ (varUnequal (ubLocalVertex H h o x) (ubLocalVertex H h o y)).card=1
  constructor
  · rintro ⟨q,hq,hrest⟩
    refine ⟨rfl,Finset.card_eq_one.mpr ⟨q,?_⟩⟩
    ext q'
    rw [mem_varUnequal,Finset.mem_singleton]
    exact ⟨fun hn => by_contra (fun he => hn (hrest _ he)),fun he => he.symm ▸ hq⟩
  · rintro ⟨_,hc⟩
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hc
    have hmem : q∈varUnequal (ubLocalVertex H h o x) (ubLocalVertex H h o y) := by rw [hq]; simp
    refine ⟨q,mem_varUnequal.mp hmem,fun q' hn => ?_⟩
    by_contra he
    have hh := (mem_varUnequal (x:=ubLocalVertex H h o x) (y:=ubLocalVertex H h o y)).mpr he
    rw [hq,Finset.mem_singleton] at hh
    exact hn hh

/-- Independent reconstructed alphabets and directions for all
graph components, in a common disjoint direction reservoir. -/
abbrev ubGlobalFrame : VariableFrame.{u,u,u} where
  dirs := ⟨H.ConnectedComponent,
    Σ c : H.ConnectedComponent, UnboundedDirections H h (componentRoot H c),
    fun c => Set.range (Sigma.mk c)⟩
  alphabet := fun p => UnboundedClass H h (componentRoot H p.1) p.2

theorem ubGlobalFrame_dirs : ∀ c, ((ubGlobalFrame H h).dirs.allowed c).Infinite := by
  intro c
  let _ : Infinite (UnboundedDirections H h (componentRoot H c)) :=
    ubDirections_infinite H h (componentRoot H c)
  exact Set.infinite_range_of_injective (Function.Embedding.sigmaMk c).injective

theorem ubGlobalFrame_alphabets : ∀ i, Infinite ((ubGlobalFrame H h).alphabet i) :=
  fun i => ubClass_infinite H h (componentRoot H i.1) i.2

def ubEmbedCoord (c : H.ConnectedComponent) (v : VarVertex (ubLocalFrame H h (componentRoot H c)))
    (p : (ubGlobalFrame H h).dirs.D) : Option ((ubGlobalFrame H h).alphabet p) := by
  rcases p with ⟨c',q⟩
  by_cases he : c'=c
  · subst c'
    exact v.coord q
  · exact none

theorem ubEmbedCoord_same (c : H.ConnectedComponent) (v : VarVertex (ubLocalFrame H h (componentRoot H c)))
    (q : UnboundedDirections H h (componentRoot H c)) :
    ubEmbedCoord H h c v ⟨c,q⟩=v.coord q := by simp [ubEmbedCoord]

theorem ubEmbedCoord_other (c c' : H.ConnectedComponent) (v : VarVertex (ubLocalFrame H h (componentRoot H c)))
    (q : UnboundedDirections H h (componentRoot H c')) (hne : c'≠c) :
    ubEmbedCoord H h c v ⟨c',q⟩=none := by simp [ubEmbedCoord,hne]

def ubEmbedVertex (c : H.ConnectedComponent) (v : VarVertex (ubLocalFrame H h (componentRoot H c))) :
    VarVertex (ubGlobalFrame H h) :=
  let e := Function.Embedding.sigmaMk (β:=fun c => UnboundedDirections H h (componentRoot H c)) c
  ⟨c,ubEmbedCoord H h c v,v.support.map e,fun p => by
    rcases p with ⟨c',q⟩
    by_cases he : c'=c
    · subst c'
      rw [ubEmbedCoord_same,← v.mem_support]
      exact Finset.mem_map' e
    · rw [ubEmbedCoord_other _ _ _ _ _ _ he]
      refine iff_of_false ?_ (not_not.mpr rfl)
      intro hp
      obtain ⟨z,_,hz⟩ := Finset.mem_map.mp hp
      exact he (congrArg Sigma.fst hz).symm,
    fun p hp => by
      obtain ⟨z,_,hz⟩ := Finset.mem_map.mp hp
      exact ⟨z,hz⟩⟩

def ubExtractLocal (x : VarVertex (ubGlobalFrame H h)) :
    VarVertex (ubLocalFrame H h (componentRoot H x.comp)) :=
  let e := Function.Embedding.sigmaMk (β:=fun c => UnboundedDirections H h (componentRoot H c)) x.comp
  ⟨(),fun q => x.coord (e q),
    x.support.preimage e e.injective.injOn,
    fun q => by rw [Finset.mem_preimage,x.mem_support]; rfl,
    by simp [ubLocalFrame]⟩

def ubSigmaEquiv :
    (Σ c : H.ConnectedComponent, VarVertex (ubLocalFrame H h (componentRoot H c))) ≃
      VarVertex (ubGlobalFrame H h) where
  toFun v := ubEmbedVertex H h v.1 v.2
  invFun x := ⟨x.comp,ubExtractLocal H h x⟩
  left_inv := by
    rintro ⟨c,v⟩
    change (⟨c,ubExtractLocal H h (ubEmbedVertex H h c v)⟩ : Σ c : H.ConnectedComponent, VarVertex (ubLocalFrame H h (componentRoot H c))) = ⟨c,v⟩
    apply congrArg (Sigma.mk c)
    refine VarVertex.ext' (F:=ubLocalFrame H h (componentRoot H c)) (Subsingleton.elim _ _) ?_
    funext q
    exact ubEmbedCoord_same H h c v q
  right_inv x := by
    refine VarVertex.ext' rfl ?_
    funext p
    rcases p with ⟨c',q⟩
    by_cases he : c'=x.comp
    · subst c'
      exact ubEmbedCoord_same H h _ _ q
    · rw [show (ubEmbedVertex H h x.comp (ubExtractLocal H h x)).coord ⟨c',q⟩=none from
          ubEmbedCoord_other H h x.comp c' _ q he]
      by_contra hn
      have hv := x.valid _ ((x.mem_support _).mpr (Ne.symm hn))
      obtain ⟨z,hz⟩ := hv
      exact he (congrArg Sigma.fst hz).symm

theorem ubEmbed_distance (c : H.ConnectedComponent)
    (x y : VarVertex (ubLocalFrame H h (componentRoot H c))) :
    varDist (ubEmbedVertex H h c x) (ubEmbedVertex H h c y)=varDist x y := by
  let e := Function.Embedding.sigmaMk (β:=fun c => UnboundedDirections H h (componentRoot H c)) c
  have hs : varUnequal (ubEmbedVertex H h c x) (ubEmbedVertex H h c y)=(varUnequal x y).map e := by
    ext p
    rcases p with ⟨c',q⟩
    by_cases he : c'=c
    · subst c'
      change ⟨c,q⟩∈varUnequal (ubEmbedVertex H h c x) (ubEmbedVertex H h c y) ↔
        e q∈(varUnequal x y).map e
      rw [Finset.mem_map',mem_varUnequal,mem_varUnequal]
      change ubEmbedCoord H h c x ⟨c,q⟩ ≠ ubEmbedCoord H h c y ⟨c,q⟩ ↔ _
      rw [ubEmbedCoord_same,ubEmbedCoord_same]
    · rw [mem_varUnequal]
      have hx := ubEmbedCoord_other H h c c' x q he
      have hy := ubEmbedCoord_other H h c c' y q he
      change ubEmbedCoord H h c x ⟨c',q⟩≠ubEmbedCoord H h c y ⟨c',q⟩ ↔ _
      rw [hx,hy]
      exact iff_of_false (fun h => h rfl) (fun hm => by
        obtain ⟨z,_,hz⟩ := Finset.mem_map.mp hm
        exact he (congrArg Sigma.fst hz).symm)
  rw [varDist,varDist,hs,Finset.card_map]

def ubReconstructionEquiv : V ≃ VarVertex (ubGlobalFrame H h) :=
  (componentSigmaEquiv H).trans ((Equiv.sigmaCongrRight (fun c =>
    (componentRootedEquiv H c).trans (ubRootedEquiv H h (componentRoot H c)))).trans
    (ubSigmaEquiv H h))

theorem ub_sigma_component_adj (c c' : H.ConnectedComponent) (x : ↑c.supp) (y : ↑c'.supp) :
    H.Adj x.val y.val ↔ (varHamming (ubGlobalFrame H h)).Adj
      (ubEmbedVertex H h c (ubLocalVertex H h (componentRoot H c) ((componentRootedEquiv H c) x)))
      (ubEmbedVertex H h c' (ubLocalVertex H h (componentRoot H c') ((componentRootedEquiv H c') y))) := by
  by_cases he : c=c'
  · subst c'
    change H.Adj x.val y.val ↔ c=c ∧ varDist _ _=1
    rw [ubEmbed_distance]
    have hh := ubLocal_adj H h (componentRoot H c) ((componentRootedEquiv H c) x) ((componentRootedEquiv H c) y)
    exact ⟨fun ha => ⟨rfl,(hh.mp ha).2⟩,fun ha => hh.mpr ⟨rfl,ha.2⟩⟩
  · exact ⟨fun hxy => False.elim (he (x.2.symm.trans
          ((SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).trans y.2))),
      fun hxy => False.elim (he hxy.1)⟩

theorem ubReconstruction_adj (x y : V) :
    H.Adj x y ↔ (varHamming (ubGlobalFrame H h)).Adj
      (ubReconstructionEquiv H h x) (ubReconstructionEquiv H h y) := by
  have happ (z : V) : ubReconstructionEquiv H h z=
      ubEmbedVertex H h (H.connectedComponentMk z)
        (ubLocalVertex H h _ ((componentRootedEquiv H (H.connectedComponentMk z)) ⟨z,rfl⟩)) := rfl
  rw [happ x,happ y]
  exact ub_sigma_component_adj H h (H.connectedComponentMk x) (H.connectedComponentMk y) ⟨x,rfl⟩ ⟨y,rfl⟩

/-- Arbitrary-model classification: precisely the nonempty disjoint
unions of finitary Hamming products with infinite directions and
independently infinite alphabets. -/
theorem unbounded_model_classification (M : Type u) [S : Language.graph.Structure M] :
    M ⊨ unboundedLimitTheory ↔
      ∃ F : VariableFrame.{u,u,u}, Nonempty F.dirs.C ∧
        (∀ c, (F.dirs.allowed c).Infinite) ∧ (∀ i, Infinite (F.alphabet i)) ∧
          Nonempty (@Language.Equiv Language.graph M (VarVertex F) S (varHamming F).structure) := by
  constructor
  · intro hM
    let _ : M ⊨ unboundedLimitTheory := hM
    let J := varHamming unboundedFrame
    let _ : Language.graph.Structure (VarVertex unboundedFrame) := J.structure
    have hm : Nonempty M := (model_nonemptyTheory_iff Language.graph).mp
      ⟨fun φ hφ => hM.realize_of_mem φ ((model_nonempty Language.graph (M:=VarVertex unboundedFrame)).realize_of_mem φ hφ)⟩
    let _ : Nonempty M := hm
    have hg : M ⊨ Theory.simpleGraph :=
      ⟨fun φ hφ => hM.realize_of_mem φ ((@simpleGraph_model _ J).realize_of_mem φ hφ)⟩
    let _ : M ⊨ Theory.simpleGraph := hg
    let H := simpleGraphOfStructure M
    have hHS : H.structure=S := structure_simpleGraphOfStructure
    let h := unbounded_layout_of_model M H hHS
    refine ⟨ubGlobalFrame H h,Nonempty.map H.connectedComponentMk hm,
      ubGlobalFrame_dirs H h,ubGlobalFrame_alphabets H h,?_⟩
    rw [← hHS]
    exact ⟨graphFOEquiv H _ (ubReconstructionEquiv H h) (ubReconstruction_adj H h)⟩
  · rintro ⟨F,hF,hD,hA,⟨e⟩⟩
    let _ : Nonempty F.dirs.C := hF
    let _ : Language.graph.Structure (VarVertex F) := (varHamming F).structure
    have hT := unbounded_frame_theory F hD hA
    refine ⟨fun φ hφ => ?_⟩
    have hp : φ∈@completeTheory Language.graph _ (varHamming F).structure := hT.symm ▸ hφ
    exact (StrongHomClass.realize_sentence e φ).mpr hp

#print axioms unbounded_model_classification
end
end HammingLimit
