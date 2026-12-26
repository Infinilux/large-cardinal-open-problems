import Goldberg.ClosedImage
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/- An object-language certificate for the closure condition in the
downward reflection argument. The source and target bounds are explicit. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate GraphFull / graphFull_m (A D g) in M satisfies graphFull_sat :=
  ⟪∀ d ∈ D, ∃ a ∈ A, rd_entry0_sat_l(a,d,g)⟫

set_predicate GraphCloses / graphCloses_m (V W B g) in M satisfies graphCloses_sat :=
  ⟪∀ A ∈ V, ∀ f ∈ V, fn0_sat_l(B,A,f) ∧ Onto0(B,A,f) →
    ∃ D ∈ W, rd_entry0_sat_l(A,D,g) ∧ GraphFull(A,D,g)⟫

theorem graphFull_bdd {n : Nat} (A D g : Term n) :
    Formula.IsDelta0 (graphFull_m A D g) :=
  .forallMem _ (.existsMem _ (rd_entry0_delta_l ..))

theorem graphCloses_bdd {n : Nat} (V W B g : Term n) :
    Formula.IsDelta0 (graphCloses_m V W B g) :=
  .forallMem _ (.forallMem _ (.imp (.conj (fn0_delta_l ..) (onto0_bdd ..))
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (graphFull_bdd ..)))))

/-- The actual set graph of j restricted to V, with no requirement on
    its values outside V. -/
def RealizesGraph (z : M.Models ZF) (j : M.Domain → M.Domain) (V g : M.Domain) : Prop :=
  ∀ a, M.mem a V → ∀ b,
    M.PairMember (kp_pair_l (ZF.modelsKP z)) a b g ↔ j a = b

/-- The bounded formula neither weakens nor strengthens the closure
    used in the small-injection argument. -/
theorem graphCloses_iff (z : M.Models ZF) {j : M.Domain → M.Domain}
    {V W B g : M.Domain} (tr : M.TransitiveSet V)
    (eq : RealizesGraph z j V g)
    (maps : ∀ a, M.mem a V → M.mem (j a) W) :
    GraphCloses (M := M) V W B g ↔ ClosedOnSurjectiveImages z j V B := by
  constructor
  · intro h A f ha hf fn onto
    obtain ⟨D,_,entry,full⟩ := h A ha f hf ⟨fn0_of_function_l (ZF.modelsKP z) fn,onto⟩
    have gD : j A = D := (eq A ha D).mp entry
    intro y hy
    obtain ⟨a,haa,e⟩ := full y (gD ▸ hy)
    exact ⟨a,haa,(eq a (tr A ha a haa) y).mp e⟩
  · intro h A ha f hf input
    have full := h A f ha hf (fn0_function_l (ZF.modelsKP z) input.1) input.2
    refine ⟨j A,maps A ha,(eq A ha _).mpr rfl,?_⟩
    intro y hy
    obtain ⟨a,haa,e⟩ := full y hy
    exact ⟨a,haa,(eq a (tr A ha a haa) y).mpr e⟩

section WitnessFormula
open YesMetaZFC.SetTheory.Internal
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- A single set-theoretic formula for the downward witness. The embedding
uses the object's full formula-code semantics, not an external function
on the domain. The single parameter p can itself be a coded tuple. -/
set_predicate DownRank / downRank_m[𝒞] (ω θ W B γ p) in M using I :=
  ⟪∃ α ∈ θ, Formula.satisfies_isLimitOrdinal_iff(α) ∧
    ∃ V g c R d S, v_sat_l(α,V) ∧ smem_sat_l(c,V,R) ∧ smem_sat_l(d,W,S) ∧
      smap_sat_l(ω,c,d,V,W,g) ∧ rd_entry0_sat_l(γ,γ,g) ∧
      (∃ a ∈ V, rd_entry0_sat_l(a,p,g)) ∧ GraphCloses(V,W,B,g)⟫

end WitnessFormula

section InternalGraph
open YesMetaZFC.SetTheory.Internal
variable (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- A bounded-truth certificate phrased on entries of the actual graph.
Keeping this separate avoids using the upstream compiler's metatheoretic
choice during the closure argument. -/
def GraphDelta0 (g : M.Domain) : Prop :=
  ∀ {n : Nat} (φ : Formula 1 n), φ.IsDelta0 → φ.FreeClosed →
    ∀ ρ η : Env M n, (∀ i, Rd_entry_d (ρ.bound i) (η.bound i) g) →
      (Formula.satisfies ρ φ ↔ Formula.satisfies η φ)

/-- The earlier transitive-segment elementarity result supplies the
bounded graph certificate, with no selection of graph values in Lean. -/
theorem graphDelta0_of_segments {X Y g : M.Domain}
    {xn : Nonempty {a : M.Domain // M.mem a X}}
    {yn : Nonempty {a : M.Domain // M.mem a Y}}
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (j : M.Domain → M.Domain) (map : ∀ a, M.mem a X → M.mem (j a) Y)
    (elem : SegmentElementary (s := xn) (t := yn) j map)
    (gfn : Fn0_d X Y g) (reads : RealizesGraph z j X g) :
    GraphDelta0 g := by
  intro n φ bounded closed ρ η edges
  obtain ⟨⟨a,ha⟩⟩ := xn
  let ρ₀ : Env M n := ⟨ρ.bound,fun _ => a⟩
  have bnd (i : Fin n) : M.mem (ρ.bound i) X := (gfn.bound_l (edges i)).1
  have tr := bounded_of_segments tx ty j map elem φ bounded ρ₀ bnd (fun _ => ha)
  apply (Formula.closed_env_l φ closed (ρ := ρ) (η := ρ₀) rfl).trans
  apply tr.trans
  apply Formula.closed_env_l φ closed
  exact funext (fun i => (reads (ρ.bound i) (bnd i) (η.bound i)).mp (edges i))

/-- Transport the closure certificate to the four named images. -/
theorem graphCloses_map (g : M.Domain) (bounded : GraphDelta0 g)
    {V W B r V' W' B' r' : M.Domain}
    (v : Rd_entry_d V V' g) (w : Rd_entry_d W W' g)
    (b : Rd_entry_d B B' g) (e : Rd_entry_d r r' g)
    (hE : Extensional M) :
    GraphCloses (M := M) V W B r ↔ GraphCloses (M := M) V' W' B' r' := by
  have hh := bounded (graphCloses_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (graphCloses_bdd ..) (by decide) (quadruple M V W B r) (quadruple M V' W' B' r')
    (Fin.cases v (Fin.cases w (Fin.cases b (Fin.cases e (fun i => Fin.elim0 i)))))
  rw [graphCloses_sat hE,graphCloses_sat hE] at hh
  exact hh

/-- A first-order internal elementary graph carries pointwise coverage
along an actual internal surjection. No external choice function for
the values of that graph is needed. -/
theorem graphFull_of_smap_surjection {ω c d X Y g A B f A' B' f' : M.Domain}
    (tx : M.TransitiveSet X)
    (map : Smap_d J ω c d X Y g) (bounded : GraphDelta0 g)
    (a : Rd_entry_d A A' g) (b : Rd_entry_d B B' g) (e : Rd_entry_d f f' g)
    (fn : Fn0_d A B f) (onto : Onto0 (M := M) A B f)
    (full : GraphFull (M := M) A A' g) : GraphFull (M := M) B B' g := by
  have hf := bounded (fn0_m (.bound 0) (.bound 1) (.bound 2)) (fn0_delta_l ..)
    (by decide) (triple M A B f) (triple M A' B' f')
    (Fin.cases a (Fin.cases b (Fin.cases e (fun i => Fin.elim0 i))))
  rw [fn0_sat_l z.1,fn0_sat_l z.1] at hf
  have hfn := hf.mp fn
  have t := bounded (onto0_m (.bound 0) (.bound 1) (.bound 2)) (onto0_bdd ..)
    (by decide) (triple M A B f) (triple M A' B' f')
    (Fin.cases a (Fin.cases b (Fin.cases e (fun i => Fin.elim0 i))))
  rw [onto0_sat z.1,onto0_sat z.1] at t
  intro y hy'
  obtain ⟨u,hu,uy⟩ := t.mp onto y hy'
  obtain ⟨x,hx',xu⟩ := full u hu
  obtain ⟨v,hv,xv⟩ := fn.2.1 x hx'
  have vX := tx B (map.1.1.input_mem_of_pairMember b) v hv
  obtain ⟨w,hw',vw⟩ := map.1.1.2.2 v vX
  have edge := bounded (rd_entry0_m (.bound 0) (.bound 1) (.bound 2))
    (rd_entry0_delta_l ..) (by decide) (triple M x v f) (triple M u w f')
    (Fin.cases xu (Fin.cases vw (Fin.cases e (fun i => Fin.elim0 i))))
  rw [rd_entry0_sat_l z.1,rd_entry0_sat_l z.1] at edge
  have uw := edge.mp xv
  have h := (fn0_function_l (ZF.modelsKP z) hfn).1.2 u w y uw uy
  exact ⟨v,hv,h ▸ vw⟩

/-- The entire first-order closure certificate now follows from fullness
on just the one base parameter. -/
theorem graphCloses_of_full_base {ω c d X Y g B B' : M.Domain}
    (tx : M.TransitiveSet X)
    (map : Smap_d J ω c d X Y g) (bounded : GraphDelta0 g)
    (b : Rd_entry_d B B' g) (full : GraphFull (M := M) B B' g) :
    GraphCloses (M := M) X Y B g := by
  intro A hA f hf input
  obtain ⟨D,hD,a⟩ := map.1.1.2.2 A hA
  obtain ⟨f',_,e⟩ := map.1.1.2.2 f hf
  exact ⟨D,hD,a,graphFull_of_smap_surjection z tx map bounded b a e input.1 input.2 full⟩

/-- Double the covered image using the actual restriction graph and its
image. This is the graph-only version of the critical reflection move. -/
theorem graphFull_double {ω c d X Y g B B' B'' f f' : M.Domain}
    (tx : M.TransitiveSet X)
    (map : Smap_d J ω c d X Y g) (bounded : GraphDelta0 g)
    (b : Rd_entry_d B B' g) (b' : Rd_entry_d B' B'' g) (e : Rd_entry_d f f' g)
    (fn : Fn0_d B B' f)
    (restrict : ∀ a v, M.mem a B → Rd_entry_d a v g → Rd_entry_d a v f)
    (full : GraphFull (M := M) B B' g) : GraphFull (M := M) B' B'' g := by
  apply graphFull_of_smap_surjection z tx map bounded b b' e fn _ full
  intro v hv
  obtain ⟨a,ha,av⟩ := full v hv
  exact ⟨a,ha,restrict a v ha av⟩

/-- The closure certificate survives passage to a smaller transitive
source segment and to the codomain of its restricted internal graph.
The restriction need not be onto that codomain. -/
theorem graphCloses_restrict (z : M.Models ZF) {X Y B g V W r : M.Domain}
    (sub : M.MemberSubset V X) (tr : M.TransitiveSet V)
    (restrict : ∀ a d, Rd_entry_d a d r ↔ M.mem a V ∧ Rd_entry_d a d g)
    (gfn : Fn0_d X Y g) (rfn : Fn0_d V W r)
    (hc : GraphCloses (M := M) X Y B g) :
    GraphCloses (M := M) V W B r := by
  intro A hA f hf data
  obtain ⟨D,_,ad,full⟩ := hc A (sub A hA) f (sub f hf) data
  obtain ⟨E,hE,ae⟩ := rfn.2.1 A hA
  have eq := (fn0_function_l (ZF.modelsKP z) gfn).1.2 A E D
    ((restrict A E).mp ae).2 ad
  subst E
  refine ⟨D,hE,ae,?_⟩
  intro d hd
  obtain ⟨a,ha,edge⟩ := full d hd
  exact ⟨a,ha,(restrict a d).mpr ⟨tr A hA a ha,edge⟩⟩

/-- Assemble the actual downward-witness assertion when the candidate
restriction and its elementarity certificate have been found. The
closure is proved from the larger graph and the single full-image base. -/
theorem downRank_of_restriction
    {ω c d X Y g α θ V W B B' γ p r c₀ d₀ R₀ S₀ : M.Domain}
    (tx : M.TransitiveSet X)
    (map : Smap_d J ω c d X Y g) (bounded : GraphDelta0 g)
    (b : Rd_entry_d B B' g) (full : GraphFull (M := M) B B' g)
    (ha : M.mem α θ) (limit : M.IsLimitOrdinal α) (hv : V_d J α V)
    (small : M.MemberSubset V X) (tv : M.TransitiveSet V)
    (src : Smem_d J c₀ V R₀) (dst : Smem_d J d₀ W S₀)
    (rmap : Smap_d J ω c₀ d₀ V W r)
    (restrict : ∀ a e, Rd_entry_d a e r ↔ M.mem a V ∧ Rd_entry_d a e g)
    (fixed : Rd_entry_d γ γ r) (hasP : ∃ a, M.mem a V ∧ Rd_entry_d a p r) :
    DownRank J ω θ W B γ p := by
  have hc := graphCloses_of_full_base z tx map bounded b full
  have hr := graphCloses_restrict z small tv restrict
    (fn0_of_function_l (ZF.modelsKP z) map.1.1)
    (fn0_of_function_l (ZF.modelsKP z) rmap.1.1) hc
  exact ⟨α,ha,limit,V,r,c₀,R₀,d₀,S₀,hv,src,dst,rmap,fixed,hasP,hr⟩

end InternalGraph

end Goldberg.Internal
