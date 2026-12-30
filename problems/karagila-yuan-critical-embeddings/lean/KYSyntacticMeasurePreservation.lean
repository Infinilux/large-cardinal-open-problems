import KYSyntacticSubsetFamilyPreservation

/-! Preserve the same complete measure in a first-order end extension
with no new subsets and no new incidence codes of short families. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel ZFSyntax
open KYGroundModel.PortableMeasure
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (e : EndExtension R S) (M : WModelOfZF R) (N : WModelOfZF S)

theorem EndExtension.trace_map {K a : A} {p : A → Prop} {q : B → Prop}
    (hp : IsTrace R K a p)
    (hq : ∀ i, R i K → (p i ↔ q (e.map i))) :
    IsTrace S (e.map K) (e.map a) q := by
  intro i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := e.lift_member a i hi
    obtain ⟨hK,hP⟩ := (hp j).1 hj
    exact ⟨(e.mem_iff _ _).2 hK,(hq _ hK).1 hP⟩
  · rintro ⟨hi,hP⟩
    obtain ⟨j,hj,rfl⟩ := e.lift_member K i hi
    exact (e.mem_iff _ _).2 ((hp j).2 ⟨hj,(hq _ hj).2 hP⟩)

theorem EndExtension.completeMeasure_of_noNewRectangles {K U : A}
    (hK : NoNewSubsetsAt R S e K)
    (rect : ∀ a, R a K → NoNewSubsetsAt R S e (product R M a K))
    (measure : CompleteMeasure R M K U) :
    CompleteMeasure S N (e.map K) (e.map U) := by
  refine ⟨⟨(e.mem_iff _ _).2 measure.proper.1,?_⟩,?_,?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨s,hs₀,rfl⟩ := e.lift_member U s hs
    obtain ⟨hsub,i,hi⟩ := measure.proper.2 s hs₀
    exact ⟨(e.sub_iff R S _ _).2 hsub,e.map i,(e.mem_iff _ _).2 hi⟩
  · intro s hs t ht
    obtain ⟨s,hs₀,rfl⟩ := e.lift_member U s hs
    obtain ⟨t,rfl⟩ := hK t ht.1
    exact (e.mem_iff _ _).2 (measure.upward s hs₀ t
      ⟨(e.sub_iff R S _ _).1 ht.1,(e.sub_iff R S _ _).1 ht.2⟩)
  · intro s hs t ht
    obtain ⟨s,hs₀,rfl⟩ := e.lift_member U s hs
    obtain ⟨t,ht₀,rfl⟩ := e.lift_member U t ht
    obtain ⟨b,hb,htr⟩ := measure.inter s hs₀ t ht₀
    exact ⟨e.map b,(e.mem_iff _ _).2 hb,e.trace_map R S htr (fun _ _ =>
      and_congr (e.mem_iff _ _).symm (e.mem_iff _ _).symm)⟩
  · intro s hs
    obtain ⟨s,rfl⟩ := hK s hs
    rcases measure.ultra s ((e.sub_iff R S _ _).1 hs) with hs | ⟨b,hb,htr⟩
    · exact .inl ((e.mem_iff _ _).2 hs)
    · exact .inr ⟨e.map b,(e.mem_iff _ _).2 hb,e.trace_map R S htr (fun _ _ =>
        not_congr (e.mem_iff _ _).symm)⟩
  · intro j hj
    obtain ⟨j,hj₀,rfl⟩ := e.lift_member K j hj
    obtain ⟨b,hb,htr⟩ := measure.nonprincipal j hj₀
    exact ⟨e.map b,(e.mem_iff _ _).2 hb,e.trace_map R S htr
      (fun i _ => ⟨fun h eq => h (e.map.injective eq),fun h eq => h (congrArg e.map eq)⟩)⟩
  · intro a ha F hF
    obtain ⟨a,ha₀,rfl⟩ := e.lift_member K a ha
    classical
    let k (x : B) := if hx : S x (e.map a) then (hF.total x hx).choose else e.map K
    have k_value (x : B) (hx : S x (e.map a)) :
        S (k x) (e.map U) ∧ edge S N F x (k x) := by
      simpa only [k, hx, ↓reduceDIte] using (hF.total x hx).choose_spec
    have k_exact (x y : B) (hx : S x (e.map a)) :
        S (pair S N x y) F ↔ y = k x :=
      ⟨fun h => hF.single x y (k x) h (k_value x hx).2,fun h => h.symm ▸ (k_value x hx).2⟩
    have k_sub (x : B) (hx : S x (e.map a)) : sub S (k x) (e.map K) := by
      obtain ⟨s,hs,eq⟩ := e.lift_member U (k x) (k_value x hx).1
      exact eq ▸ (e.sub_iff R S _ _).2 (measure.proper.2 s hs).1
    obtain ⟨f,g,hg,hsub,hrow,heval⟩ :=
      e.recover_subset_family R S M N k (rect a ha₀) k_sub k_exact
    have gu (x : A) (hx : R x a) : R (g x) U :=
      (e.mem_iff _ _).1 ((heval x hx).symm ▸ (k_value _ ((e.mem_iff _ _).2 hx)).1)
    have hgu : Graph R M f a U := by
      refine ⟨fun x hx => ?_,fun z hz => ?_,hg.single⟩
      · exact ⟨g x,gu x hx,(hrow _ _ hx ((mem_power R M _ _).2 (hsub x hx))).2 rfl⟩
      · obtain ⟨x,y,hx,hy,hp⟩ := hg.entries z hz
        have hed : edge R M f x y := by
          change R (pair R M x y) f
          exact hp ▸ hz
        exact ⟨x,y,hx,((hrow x y hx hy).1 hed).symm ▸ gu x hx,hp⟩
    obtain ⟨b,hb,htr⟩ := measure.complete a ha₀ f hgu
    refine ⟨e.map b,(e.mem_iff _ _).2 hb,e.trace_map R S htr (fun i _ => ?_)⟩
    constructor
    · intro h j hj t hFt
      obtain ⟨j,hj₀,rfl⟩ := e.lift_member a j hj
      have hT : t = e.map (g j) :=
        ((k_exact _ _ ((e.mem_iff _ _).2 hj₀)).1 hFt).trans (heval j hj₀).symm
      have hG := (hrow j (g j) hj₀ ((mem_power R M _ _).2 (hsub j hj₀))).2 rfl
      exact hT.symm ▸ (e.mem_iff _ _).2 (h j hj₀ (g j) hG)
    · intro h j hj t hft
      have ht := (edge_read R M hg hft).2
      have he := (hrow j t hj ht).1 hft
      have hT : e.map t = k (e.map j) := (congrArg e.map he).trans (heval j hj)
      exact (e.mem_iff _ _).1 (h (e.map j) ((e.mem_iff _ _).2 hj) (e.map t)
        ((k_exact _ _ ((e.mem_iff _ _).2 hj)).2 hT))

/-- Reflection of an actual coded function graph with old source and
range, without assuming the models are externally well-founded. -/
theorem EndExtension.graph_reflect {d a f : A}
    (h : Graph S N (e.map f) (e.map d) (e.map a)) :
    Graph R M f d a := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := h.total (e.map x) ((e.mem_iff _ _).2 hx)
    obtain ⟨y₀,hy₀,rfl⟩ := e.lift_member a y hy
    exact ⟨y₀,hy₀,(e.edge_iff R S M N f x y₀).1 hxy⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,hz'⟩ := h.entries (e.map z) ((e.mem_iff _ _).2 hz)
    obtain ⟨x₀,hx₀,rfl⟩ := e.lift_member d x hx
    obtain ⟨y₀,hy₀,rfl⟩ := e.lift_member a y hy
    exact ⟨x₀,y₀,hx₀,hy₀,e.map.injective
      (hz'.trans (e.pair_map R S M N x₀ y₀).symm)⟩
  · intro x y z hy hz
    exact e.map.injective (h.single (e.map x) (e.map y) (e.map z)
      ((e.edge_iff R S M N f x y).2 hy) ((e.edge_iff R S M N f x z).2 hz))

theorem EndExtension.pressesDown_of_noNewSquare {K U : A}
    (hSq : NoNewSubsetsAt R S e (product R M K K))
    (normal : PressesDown R M K U) :
    PressesDown S N (e.map K) (e.map U) := by
  intro F hF s hs hReg
  have hSmall : sub S F (e.map (product R M K K)) := by
    intro z hz
    rw [e.product_map R S M N]
    exact (mem_product S N _ _ _).2 (hF.entries z hz)
  obtain ⟨f,rfl⟩ := hSq F hSmall
  obtain ⟨s₀,hs₀,rfl⟩ := e.lift_member U s hs
  have hOld := e.graph_reflect R S M N hF
  have hOldReg (x : A) (hx : R x s₀) (y : A) (hy : edge R M f x y) : R y x :=
    (e.mem_iff _ _).1 (hReg (e.map x) ((e.mem_iff _ _).2 hx) (e.map y)
      ((e.edge_iff R S M N f x y).2 hy))
  obtain ⟨y,hy,b,hb,ht⟩ := normal f hOld s₀ hs₀ hOldReg
  exact ⟨e.map y,(e.mem_iff _ _).2 hy,e.map b,(e.mem_iff _ _).2 hb,
    e.trace_map R S ht (fun i _ => (e.edge_iff R S M N f i y).symm)⟩

/-- The same normal complete measure survives once the ordinary
end extension proves no new subsets of κ and its square. -/
theorem EndExtension.normalMeasure_of_noNewSquare {K U : A}
    (hK : NoNewSubsetsAt R S e K)
    (hSq : NoNewSubsetsAt R S e (product R M K K))
    (hTrans : ∀ x y, R x y → R y K → R x K)
    (hMeasure : CompleteMeasure R M K U) (hNormal : PressesDown R M K U) :
    CompleteMeasure S N (e.map K) (e.map U) ∧ PressesDown S N (e.map K) (e.map U) := by
  refine ⟨e.completeMeasure_of_noNewRectangles R S M N hK ?_ hMeasure,
    e.pressesDown_of_noNewSquare R S M N hSq hNormal⟩
  intro a ha b hb
  apply hSq b
  intro x hx
  rw [e.product_map R S M N]
  have hsmall := hb x hx
  rw [e.product_map R S M N] at hsmall
  obtain ⟨u,v,hu,hv,hx⟩ := (mem_product S N _ _ _).1 hsmall
  obtain ⟨u₀,hu₀,rfl⟩ := e.lift_member a u hu
  exact (mem_product S N _ _ _).2 ⟨e.map u₀,v,
    (e.mem_iff _ _).2 (hTrans _ _ hu₀ ha),hv,hx⟩

#print axioms EndExtension.completeMeasure_of_noNewRectangles
#print axioms EndExtension.normalMeasure_of_noNewSquare
end KaragilaYuan.SyntacticForcingModel.InternalZF
