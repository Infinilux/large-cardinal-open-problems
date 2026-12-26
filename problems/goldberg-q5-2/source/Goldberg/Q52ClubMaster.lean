import Goldberg.Q52ClosureJump
import Goldberg.Q52AtomicReflection

/-! Ordinary club-master construction for a given actual increasing
ordinal graph. All graphs and clubs in each statement are in the same
ZF model; no forcing lift, genericity or preservation theorem is assumed.
The exact image/preimage descriptions also identify the relevant ground
objects when a club is supplied in a forcing extension. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Strict preservation of the ordinal order for a genuine internal graph. -/
def MasterStrictMap (f α β : M.Domain) : Prop :=
  M.IsSetFunctionFromTo J f α β ∧
  ∀ i k u v, M.mem i k → M.PairMember J i u f → M.PairMember J k v f → M.mem u v

/-- Such an ordinal map cannot move an ordinal down. -/
theorem master_map_not_down {f α β i u : M.Domain}
    (oa : M.IsOrdinal α) (_ob : M.IsOrdinal β) (fn : MasterStrictMap z f α β)
    (iu : M.PairMember J i u f) : ¬ M.mem u i := by
  intro ui
  obtainₛ B,hB := ⟪i ∈ α | ∃ v ∈ i, rd_entry0_sat_l(i,v,f)⟫
  obtain ⟨x,xB,least⟩ := oa.least_eq_l z.1 (fun t ht => ((hB t).mp ht).1)
    ⟨i,(hB i).mpr ⟨fn.1.input_mem_of_pairMember iu,u,ui,iu⟩⟩
  have xα := ((hB x).mp xB).1
  obtain ⟨y,yx,xy⟩ := ((hB x).mp xB).2
  have yα := oa.transitive x xα y yx
  obtain ⟨v,_,yv⟩ := fn.1.2.2 y yα
  have vy := fn.2 y x v y yx yv xy
  rcases least y ((hB y).mpr ⟨yα,v,vy,yv⟩) with eq | lt
  · exact KP.mem_irrefl_d (ZF.modelsKP z) x (eq ▸ yx)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) x ((oa.mem xα).transitive y yx x lt)

/-- Reverse comparison for values of the strictly increasing graph. -/
private theorem master_map_reflect_lt {f α β i k u v : M.Domain}
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β) (fn : MasterStrictMap z f α β)
    (iu : M.PairMember J i u f) (kv : M.PairMember J k v f) (uv : M.mem u v) : M.mem i k := by
  rcases oa.compare_eq_l z.1 (fn.1.input_mem_of_pairMember iu) (fn.1.input_mem_of_pairMember kv) with eq | lt | gt
  · subst k
    exact (KP.mem_irrefl_d (ZF.modelsKP z) u ((fn.1.1.2 i u v iu kv).symm ▸ uv)).elim
  · exact lt
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) v ((ob.mem (fn.1.output_mem_of_pairMember kv)).transitive u uv v
      (fn.2 k i v u gt kv iu))).elim

/-- Any strict map with unbounded range between limit ordinals is an
actual cofinal sequence in the original model. -/
private theorem master_cofinal_graph {f α β : M.Domain}
    (oa : M.IsOrdinal α) (lb : M.IsLimitOrdinal β)
    (fn : MasterStrictMap z f α β)
    (unbd : ∀ b, M.mem b β → ∃ i u, M.mem i α ∧ M.PairMember J i u f ∧ M.mem b u) :
    M.IsCofinalOrdinalSequence J f α β := by
  obtainₛ R,hR := ⟪ranₛ(f)⟫ via fn.1
  have val : M.IsOrdinalValuedSequence J f α := ⟨⟨oa,fn.1.1,fn.1.2.1⟩,
    fun _ _ u iu => lb.1.mem (fn.1.output_mem_of_pairMember iu)⟩
  refine ⟨lb,⟨val,fun i _ k _ ik u v iu kv => fn.2 i k u v ik iu kv⟩,
    ⟨lb.1,val,R,hR,?_⟩,fun i _ u iu => fn.1.output_mem_of_pairMember iu⟩
  intro b
  constructor
  · intro bb
    obtain ⟨i,u,_,iu,bu⟩ := unbd b bb
    exact ⟨u,(hR u).mpr ⟨i,iu⟩,bu⟩
  · rintro ⟨u,uR,bu⟩
    obtain ⟨i,iu⟩ := (hR u).mp uR
    exact lb.1.transitive u (fn.1.output_mem_of_pairMember iu) b bu

/-- The supremum of an actual cofinal strict map has exactly the
cofinality of its source limit ordinal. No selection of sequences per
source point is involved. -/
theorem master_graph_same_cofinality {f α β γ : M.Domain}
    (la : M.IsLimitOrdinal α) (lb : M.IsLimitOrdinal β)
    (fn : MasterStrictMap z f α β)
    (unbd : ∀ b, M.mem b β → ∃ i u, M.mem i α ∧ M.PairMember J i u f ∧ M.mem b u)
    (cf : M.IsCofinality J γ α) : M.IsCofinality J γ β := by
  have c := master_cofinal_graph z la.1 lb fn unbd
  have nc : M.IsCofinalNondecreasingOrdinalSequence J f α β :=
    ⟨c.1,⟨c.2.1.1,fun i hi k hk ik u v iu kv => .inr (c.2.1.2 i hi k hk ik u v iu kv)⟩,c.2.2⟩
  obtain ⟨μ,hμ⟩ := ZF.cofinality_exists_l J z lb
  exact (nc.cofinality_eq_lengthCofinality z J cf hμ).symm ▸ hμ

/-- Suprema of the entire range. This uses only the actual map, not an
embedding or a lifting hypothesis. -/
theorem master_range_sup {f δ Δ : M.Domain}
    (reg : M.IsRegularCardinal J δ) (reg' : M.IsRegularCardinal J Δ)
    (δΔ : M.mem δ Δ) (fn : MasterStrictMap z f δ Δ) :
    ∃ θ, M.mem θ Δ ∧ M.IsCofinality J δ θ ∧ (δ = θ ∨ M.mem δ θ) ∧
      (∀ t, M.mem t θ ↔ ∃ i u, M.mem i δ ∧ M.PairMember J i u f ∧ M.mem t u) ∧
      (∀ i u, M.PairMember J i u f → M.mem u θ) := by
  obtainₛ R,hR := ⟪ranₛ(f)⟫ via fn.1
  obtainₛ θ,hθ := ⟪⋃R⟫
  have oθ := Structure.IsOrdinal.of_union (ZF.modelsKP z) hθ (fun u hu => by
    obtain ⟨i,iu⟩ := (hR u).mp hu
    exact reg'.1.1.mem (fn.1.output_mem_of_pairMember iu))
  have cut (t : M.Domain) : M.mem t θ ↔ ∃ i u, M.mem i δ ∧ M.PairMember J i u f ∧ M.mem t u := by
    constructor
    · intro ht
      obtain ⟨u,uR,tu⟩ := (hθ t).mp ht
      obtain ⟨i,iu⟩ := (hR u).mp uR
      exact ⟨i,u,fn.1.input_mem_of_pairMember iu,iu,tu⟩
    · rintro ⟨i,u,_,iu,tu⟩
      exact (hθ t).mpr ⟨u,(hR u).mpr ⟨i,iu⟩,tu⟩
  have below i u (iu : M.PairMember J i u f) : M.mem u θ := by
    obtain ⟨k,kδ,ik⟩ := reg.isLimitOrdinal.2.2 i (fn.1.input_mem_of_pairMember iu)
    obtain ⟨v,_,kv⟩ := fn.1.2.2 k kδ
    exact (cut u).mpr ⟨k,v,kδ,kv,fn.2 i k u v ik iu kv⟩
  obtain ⟨b,bΔ,bound⟩ := ZF.ord_range_bound_l J z reg' δΔ
    (ZF.exists_inclusionInjection z J (fun _ h => h)) fn.1
  have θΔ := ordinal_down_l (ZF.modelsKP z) oθ reg'.1.1 (fun t ht => by
    obtain ⟨i,u,_,iu,tu⟩ := (cut t).mp ht
    exact (reg'.1.1.mem bΔ).transitive u (bound.output_mem_of_pairMember iu) t tu) bΔ
  have sub : M.MemberSubset δ θ := by
    intro i iδ
    obtain ⟨k,kδ,ik⟩ := reg.isLimitOrdinal.2.2 i iδ
    obtain ⟨u,uΔ,ku⟩ := fn.1.2.2 k kδ
    have iu : M.mem i u := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (reg.1.1.mem kδ) (reg'.1.1.mem uΔ) with eq | lt | gt
      · exact eq ▸ ik
      · exact (reg'.1.1.mem uΔ).transitive k lt i ik
      · exact (master_map_not_down z reg.1.1 reg'.1.1 fn ku gt).elim
    exact (cut i).mpr ⟨k,u,kδ,ku,iu⟩
  have lθ : M.IsLimitOrdinal θ :=
    ⟨oθ,reg.isLimitOrdinal.2.1.imp (fun i hi => sub i hi),fun b hb => by
      obtain ⟨i,u,_,iu,bu⟩ := (cut b).mp hb
      exact ⟨u,below i u iu,bu⟩⟩
  have gθ : MasterStrictMap z f δ θ := ⟨⟨fn.1.1,fn.1.2.1,fun i hi => by
    obtain ⟨v,_,iv⟩ := fn.1.2.2 i hi
    exact ⟨v,below i v iv,iv⟩⟩,fn.2⟩
  have cf := master_graph_same_cofinality z reg.isLimitOrdinal lθ gθ (fun b hb => (cut b).mp hb) reg
  have le : δ = θ ∨ M.mem δ θ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) reg.1.1 oθ with eq | lt | gt
    · exact .inl eq
    · exact .inr lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) θ (sub θ gt)).elim
  exact ⟨θ,θΔ,cf,le,cut,below⟩

/-- Given an accumulation point below the supremum, recover the unique
initial segment of the source whose images lie strictly below it. The
initial segment is a source limit point in the original club. -/
theorem master_image_accumulation_prefix {f δ Δ θ C R β : M.Domain}
    (reg : M.IsRegularCardinal J δ) (od : M.IsOrdinal Δ) (θΔ : M.mem θ Δ)
    (fn : MasterStrictMap z f δ Δ)
    (cut : ∀ t, M.mem t θ ↔ ∃ i u, M.mem i δ ∧ M.PairMember J i u f ∧ M.mem t u)
    (club : Oc_club_d δ C)
    (image : ∀ v, M.mem v R ↔ ∃ i, M.mem i C ∧ M.PairMember J i v f)
    (βθ : M.mem β θ) (acc : Oc_acc_d R β) :
    ∃ a g, M.mem a δ ∧ M.mem a C ∧ M.IsLimitOrdinal a ∧
      (∀ i, M.mem i a ↔ M.mem i δ ∧ ∃ u, M.mem u β ∧ M.PairMember J i u f) ∧
      M.MemberSubset a β ∧
      M.IsCofinalOrdinalSequence J g a β ∧
      (∀ i u, M.PairMember J i u g ↔ M.mem i a ∧ M.PairMember J i u f) ∧
      (∀ γ, M.IsCofinality J γ a → M.IsCofinality J γ β) := by
  have ob := (od.mem θΔ).mem βθ
  have lb := acc.limit_l ob
  obtainₛ a,ha := ⟪i ∈ δ | ∃ u ∈ β, rd_entry0_sat_l(i,u,f)⟫
  have tr : M.TransitiveSet a := by
    intro i ia k ki
    obtain ⟨iδ,u,uβ,iu⟩ := (ha i).mp ia
    have kδ := reg.1.1.transitive i iδ k ki
    obtain ⟨v,_,kv⟩ := fn.1.2.2 k kδ
    exact (ha k).mpr ⟨kδ,v,ob.transitive u uβ v (fn.2 k i v u ki kv iu),kv⟩
  have oa := KP.ordinal_of_transitive_l (ZF.modelsKP z) tr (fun i ia => reg.1.1.mem ((ha i).mp ia).1)
  obtain ⟨k,u,kδ,ku,βu⟩ := (cut β).mp βθ
  have kna : ¬ M.mem k a := by
    intro ka
    obtain ⟨_,v,vβ,kv⟩ := (ha k).mp ka
    exact KP.mem_irrefl_d (ZF.modelsKP z) β (ob.transitive v vβ β
      ((fn.1.1.2 k u v ku kv) ▸ βu))
  have aδ : M.mem a δ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oa reg.1.1 with eq | lt | gt
    · exact (kna (eq.symm ▸ kδ)).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) δ ((ha δ).mp gt).1).elim
  have aacc : Oc_acc_d C a := by
    refine ⟨?_,?_⟩
    · obtain ⟨v,vβ,vR⟩ := acc.1
      obtain ⟨i,iC,iv⟩ := (image v).mp vR
      exact ⟨i,(ha i).mpr ⟨club.1.1 i iC,v,vβ,iv⟩,iC⟩
    · intro i ia
      obtain ⟨_,u,uβ,iu⟩ := (ha i).mp ia
      obtain ⟨v,vβ,uv,vR⟩ := acc.2 u uβ
      obtain ⟨k,kC,kv⟩ := (image v).mp vR
      exact ⟨k,(ha k).mpr ⟨club.1.1 k kC,v,vβ,kv⟩,
        master_map_reflect_lt z reg.1.1 od fn iu kv uv,kC⟩
  have la := aacc.limit_l oa
  have ac := club.1.2 a aδ aacc
  have sub : M.MemberSubset a β := by
    intro i ia
    obtain ⟨iδ,u,uβ,iu⟩ := (ha i).mp ia
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (reg.1.1.mem iδ) (ob.mem uβ) with eq | lt | gt
    · exact eq.symm ▸ uβ
    · exact ob.transitive u uβ i lt
    · exact (master_map_not_down z reg.1.1 od fn iu gt).elim
  obtainₛ g,gf,gr := ⟪i ∈ a ↦ u ∈ β | rd_entry0_sat_l(i,u,f)⟫
  · intro i ia
    obtain ⟨_,u,_,iu⟩ := (ha i).mp ia
    exact ⟨u,iu⟩
  · intro i _ u v iu iv
    exact fn.1.1.2 i u v iu iv
  · intro i u ia iu
    obtain ⟨_,v,vβ,iv⟩ := (ha i).mp ia
    exact (fn.1.1.2 i v u iv iu) ▸ vβ
  have strict : MasterStrictMap z g a β := ⟨gf,fun i k u v ik iu kv =>
    fn.2 i k u v ik ((gr i u).mp iu).2 ((gr k v).mp kv).2⟩
  have unbd (u : M.Domain) (uβ : M.mem u β) :
      ∃ i v, M.mem i a ∧ M.PairMember J i v g ∧ M.mem u v := by
    obtain ⟨v,vβ,uv,vR⟩ := acc.2 u uβ
    obtain ⟨i,iC,iv⟩ := (image v).mp vR
    have ia := (ha i).mpr ⟨club.1.1 i iC,v,vβ,iv⟩
    exact ⟨i,v,ia,(gr i v).mpr ⟨ia,iv⟩,uv⟩
  exact ⟨a,g,aδ,ac,la,ha,sub,master_cofinal_graph z oa lb strict unbd,gr,
    fun γ cf => master_graph_same_cofinality z la lb strict unbd cf⟩

/-- A source-short cofinality stays short at the supremum of its strict
image. In particular the newly added ordinary limit points are nonregular
even though the actual C-image need not be closed. -/
theorem master_image_accumulation_singular {f δ Δ θ C R β : M.Domain}
    (reg : M.IsRegularCardinal J δ) (od : M.IsOrdinal Δ) (θΔ : M.mem θ Δ)
    (fn : MasterStrictMap z f δ Δ)
    (cut : ∀ t, M.mem t θ ↔ ∃ i u, M.mem i δ ∧ M.PairMember J i u f ∧ M.mem t u)
    (club : Oc_club_d δ C)
    (bad : ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a)
    (image : ∀ v, M.mem v R ↔ ∃ i, M.mem i C ∧ M.PairMember J i v f)
    (βθ : M.mem β θ) (acc : Oc_acc_d R β) :
    ∃ a γ, M.mem a C ∧ M.mem γ a ∧ M.mem γ β ∧
      M.IsCofinality J γ a ∧ M.IsCofinality J γ β := by
  obtain ⟨a,g,aδ,ac,la,_,sub,_,_,same⟩ :=
    master_image_accumulation_prefix z reg od θΔ fn cut club image βθ acc
  obtain ⟨γ,cf⟩ := ZF.cofinality_exists_l J z la
  have γa : M.mem γ a := by
    rcases cf.minimal (la.hasCofinalOrdinalSequence_self z J) with eq | lt
    · exact (bad a ac (eq ▸ cf)).elim
    · exact lt
  exact ⟨a,γ,ac,γa,sub γ γa,cf,same γ cf⟩

/-- An actual closed bounded master condition for an image of a club on
nonregulars. The target ordinal theta is the supremum of the entire
image graph, not j(delta) itself. Exactly one possible obstacle remains:
if theta = delta then this top point is regular, and EVERY ordinary
closed superset of the image contains it. -/
theorem master_closed_nonregular_image {f δ Δ C : M.Domain}
    (reg : M.IsRegularCardinal J δ) (reg' : M.IsRegularCardinal J Δ)
    (δΔ : M.mem δ Δ) (fn : MasterStrictMap z f δ Δ)
    (club : Oc_club_d δ C)
    (bad : ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a)
    (badImage : ∀ a v, M.mem a C → M.PairMember J a v f → ¬ M.IsRegularCardinal J v) :
    ∃ θ R H, M.mem θ Δ ∧ M.IsCofinality J δ θ ∧ (δ = θ ∨ M.mem δ θ) ∧
      (∀ t, M.mem t θ ↔ ∃ i u, M.mem i δ ∧ M.PairMember J i u f ∧ M.mem t u) ∧
      (∀ v, M.mem v R ↔ ∃ i, M.mem i C ∧ M.PairMember J i v f) ∧
      (∀ a, M.mem a H ↔ a = θ ∨ M.mem a R ∨ (M.mem a θ ∧ Oc_acc_d R a)) ∧
      Oc_closed_d Δ H ∧ M.mem θ H ∧
      (∀ a, M.mem a H → a = θ ∨ M.mem a θ) ∧
      (∀ a, M.mem a H → M.mem a θ → ¬ M.IsRegularCardinal J a) ∧
      ((∀ a, M.mem a H → ¬ M.IsRegularCardinal J a) ↔ M.mem δ θ) ∧
      (∀ H', Oc_closed_d Δ H' → M.MemberSubset R H' → M.mem θ H') := by
  obtain ⟨θ,θΔ,cfθ,le,cut,below⟩ := master_range_sup z reg reg' δΔ fn
  have oθ := reg'.1.1.mem θΔ
  obtainₛ R,hR := ⟪v ∈ Δ | ∃ i ∈ C, rd_entry0_sat_l(i,v,f)⟫
  have image v : M.mem v R ↔ ∃ i, M.mem i C ∧ M.PairMember J i v f := by
    refine (hR v).trans ⟨And.right,?_⟩
    rintro ⟨i,ic,iv⟩
    exact ⟨fn.1.output_mem_of_pairMember iv,i,ic,iv⟩
  have rθ : M.MemberSubset R θ := fun v vr => by
    obtain ⟨i,_,iv⟩ := (image v).mp vr
    exact below i v iv
  obtainₛ H,hH := ⟪a ∈ Δ | a = θ ∨ a ∈ R ∨ (a ∈ θ ∧ Oc_acc_d(R,a))⟫
  have hθ a : M.mem a H ↔ a = θ ∨ M.mem a R ∨ (M.mem a θ ∧ Oc_acc_d R a) := by
    refine (hH a).trans ⟨And.right,?_⟩
    intro h
    have aΔ : M.mem a Δ := h.elim (fun e => e.symm ▸ θΔ) (fun r => r.elim
      (fun ar => reg'.1.1.transitive θ θΔ a (rθ a ar))
      (fun ht => reg'.1.1.transitive θ θΔ a ht.1))
    exact ⟨aΔ,h⟩
  have top := (hθ θ).mpr (.inl rfl)
  have hbound a (ah : M.mem a H) : a = θ ∨ M.mem a θ :=
    ((hθ a).mp ah).elim Or.inl (fun h => .inr (h.elim (rθ a) And.left))
  have closed : Oc_closed_d Δ H := by
    refine ⟨fun a ah => ((hH a).mp ah).1,?_⟩
    intro a aΔ acc
    rcases reg'.1.1.compare_eq_l z.1 aΔ θΔ with eq | lt | gt
    · exact eq.symm ▸ top
    · have accR : Oc_acc_d R a := by
        refine ⟨?_,?_⟩
        · obtain ⟨x,xa,xH⟩ := acc.1
          rcases (hθ x).mp xH with eq | r | ⟨_,xr⟩
          · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP z) θ
              (oθ.transitive a lt θ (eq ▸ xa)))
          · exact ⟨x,xa,r⟩
          · obtain ⟨r,rx,rR⟩ := xr.1
            exact ⟨r,(oθ.mem lt).transitive x xa r rx,rR⟩
        · intro b ba
          obtain ⟨x,xa,bx,xH⟩ := acc.2 b ba
          rcases (hθ x).mp xH with eq | r | ⟨_,xr⟩
          · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP z) θ
              (oθ.transitive a lt θ (eq ▸ xa)))
          · exact ⟨x,xa,bx,r⟩
          · obtain ⟨r,rx,br,rR⟩ := xr.2 b bx
            exact ⟨r,(oθ.mem lt).transitive x xa r rx,br,rR⟩
      exact (hθ a).mpr (.inr (.inr ⟨lt,accR⟩))
    · obtain ⟨x,_,θx,xH⟩ := acc.2 θ gt
      rcases hbound x xH with eq | lt
      · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP z) θ (eq ▸ θx))
      · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP z) θ (oθ.transitive x lt θ θx))
  have badBelow a (ah : M.mem a H) (at_ : M.mem a θ) : ¬ M.IsRegularCardinal J a := by
    intro ra
    rcases (hθ a).mp ah with eq | ar | ⟨_,acc⟩
    · exact KP.mem_irrefl_d (ZF.modelsKP z) θ (eq ▸ at_)
    · obtain ⟨i,ic,iv⟩ := (image a).mp ar
      exact badImage i a ic iv ra
    · obtain ⟨b,k,_,_,ka,_,cf⟩ :=
        master_image_accumulation_singular z reg reg'.1.1 θΔ fn cut club bad image at_ acc
      exact KP.mem_irrefl_d (ZF.modelsKP z) a ((cf.eq ra) ▸ ka)
  have accθ : Oc_acc_d R θ := by
    have ub (b : M.Domain) (bθ : M.mem b θ) : ∃ v, M.mem v θ ∧ M.mem b v ∧ M.mem v R := by
      obtain ⟨i,u,iδ,iu,bu⟩ := (cut b).mp bθ
      obtain ⟨k,kC,ik⟩ := club.2 i iδ
      obtain ⟨v,vΔ,kv⟩ := fn.1.2.2 k (club.1.1 k kC)
      exact ⟨v,below k v kv,(reg'.1.1.mem vΔ).transitive u (fn.2 i k u v ik iu kv) b bu,
        (image v).mpr ⟨k,kC,kv⟩⟩
    obtain ⟨b,bθ⟩ := (cfθ.hasCofinalSequence.elim fun _ h => h.isLimitOrdinal).2.1
    obtain ⟨v,vθ,_,vr⟩ := ub b bθ
    exact ⟨⟨v,vθ,vr⟩,ub⟩
  refine ⟨θ,R,H,θΔ,cfθ,le,cut,image,hθ,closed,top,hbound,badBelow,?_,?_⟩
  · refine ⟨fun badH => ?_,fun δθ a ah => ?_⟩
    · rcases le with eq | lt
      · exact (badH θ top (eq ▸ reg)).elim
      · exact lt
    · rcases hbound a ah with eq | lt
      · subst a
        intro r
        exact KP.mem_irrefl_d (ZF.modelsKP z) θ ((cfθ.eq r) ▸ δθ)
      · exact badBelow a ah lt
  · intro H' hc sub
    exact hc.2 θ θΔ ⟨accθ.1.elim fun v hv => ⟨v,hv.1,sub v hv.2⟩,
      fun b bθ => (accθ.2 b bθ).elim fun v h => ⟨v,h.1,h.2.1,sub v h.2.2⟩⟩

/-- Ground-use form of the closure calculation. Suppose the club was
added by forcing, but the original strict ordinal graph f belongs
to the ground. The source a and target beta are ordinals, and
`below` and `unbd` talk only about entries in that ground graph
and those ordinals. These are bounded conditions, unlike saying that
the extension's closed set belongs to the ground. Thus the original
ZF model can perform this argument with its own cofinality witness
for a, producing a short cofinal witness for beta IN THAT MODEL. No
club or extension object is an argument of this theorem. -/
theorem master_short_prefix_ground {f δ Δ a β γ : M.Domain}
    (od : M.IsOrdinal δ) (ob : M.IsOrdinal β) (oΔ : M.IsOrdinal Δ)
    (fn : MasterStrictMap z f δ Δ) (aδ : M.mem a δ)
    (cf : M.IsCofinality J γ a) (γa : M.mem γ a)
    (below : ∀ i u, M.mem i a → M.PairMember J i u f → M.mem u β)
    (unbd : ∀ b, M.mem b β → ∃ i u, M.mem i a ∧ M.PairMember J i u f ∧ M.mem b u) :
    M.mem γ β ∧ M.IsCofinality J γ β ∧ ¬ M.IsRegularCardinal J β := by
  obtain ⟨h,hc⟩ := cf.hasCofinalSequence
  have la := hc.isLimitOrdinal
  obtain ⟨i,ia⟩ := la.2.1
  obtain ⟨u,_,iu⟩ := fn.1.2.2 i (od.transitive a aδ i ia)
  have lb : M.IsLimitOrdinal β :=
    ⟨ob,⟨u,below i u ia iu⟩,fun b hb => by
      obtain ⟨k,v,ka,kv,bv⟩ := unbd b hb
      exact ⟨v,below k v ka kv,bv⟩⟩
  obtainₛ g,gf,gr := ⟪i ∈ a ↦ u ∈ β | rd_entry0_sat_l(i,u,f)⟫
  · intro i ia
    obtain ⟨u,_,iu⟩ := fn.1.2.2 i (od.transitive a aδ i ia)
    exact ⟨u,iu⟩
  · intro i _ u v iu iv
    exact fn.1.1.2 i u v iu iv
  · exact fun i u ia iu => below i u ia iu
  have strict : MasterStrictMap z g a β := ⟨gf,fun i k u v ik iu kv =>
    fn.2 i k u v ik ((gr i u).mp iu).2 ((gr k v).mp kv).2⟩
  have cfb := master_graph_same_cofinality z la lb strict (fun b hb => by
    obtain ⟨i,u,ia,iu,bu⟩ := unbd b hb
    exact ⟨i,u,ia,(gr i u).mpr ⟨ia,iu⟩,bu⟩) cf
  have γβ : M.mem γ β := by
    obtain ⟨u,_,γu⟩ := fn.1.2.2 γ (od.transitive a aδ γ γa)
    have uβ := below γ u γa γu
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (la.1.mem γa) (ob.mem uβ) with eq | lt | gt
    · exact eq.symm ▸ uβ
    · exact ob.transitive u uβ γ lt
    · exact (master_map_not_down z od oΔ fn γu gt).elim
  exact ⟨γβ,cfb,fun r => KP.mem_irrefl_d (ZF.modelsKP z) β ((cfb.eq r) ▸ γβ)⟩


end Goldberg.Internal

#print axioms Goldberg.Internal.master_map_not_down
#print axioms Goldberg.Internal.master_graph_same_cofinality
#print axioms Goldberg.Internal.master_range_sup
#print axioms Goldberg.Internal.master_image_accumulation_prefix
#print axioms Goldberg.Internal.master_image_accumulation_singular
#print axioms Goldberg.Internal.master_closed_nonregular_image

#print axioms Goldberg.Internal.master_short_prefix_ground

