import KYSyntacticEndExtension
import KYPortableMeasureSyntax

/-! Recover an entire extension-owned family of subsets from its old
incidence graph, even in externally ill-founded set-theoretic models. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (Graph edge)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (e : EndExtension R S) (M : WModelOfZF R) (N : WModelOfZF S)

theorem EndExtension.power_map {a : A} (h : NoNewSubsetsAt R S e a) :
    e.map (power R M a) = power S N (e.map a) := by
  apply ext S N
  intro z
  rw [mem_power S N]
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩ := e.lift_member _ _ hz
    exact (e.sub_iff R S _ _).2 ((mem_power R M _ _).1 hw)
  · intro hz
    obtain ⟨w,rfl⟩ := h z hz
    exact (e.mem_iff _ _).2 ((mem_power R M _ _).2 ((e.sub_iff R S _ _).1 hz))

private def incidenceF : Formula 2 :=
  .ex (.ex (.ex (.and (pairAt 3 2 1)
    (.and (pairMemAt 4 2 0) (.mem 1 0)))))

private theorem realize_incidenceF (z f : B) :
    realize S incidenceF (extend z (extend f Axioms.emptyEnv)) ↔
      ∃ x t y, z = pair S N x t ∧ S (pair S N x y) f ∧ S t y := by
  simp only [incidenceF,realize,realize_pairAt_any S N,realize_pairMemAt_any S N]
  rfl

private def graphF : Formula 3 :=
  .ex (.ex (.and (pairAt 2 1 0)
    (Axioms.all (Axioms.imp (.mem 0 4)
      (Axioms.equiv (.mem 0 1) (pairMemAt 5 2 0))))))

private theorem realize_graphF (z a inc : A) :
    realize R graphF (extend z (extend a (extend inc Axioms.emptyEnv))) ↔
      ∃ x y, z = pair R M x y ∧ ∀ t, R t a → (R t y ↔ R (pair R M x t) inc) := by
  simp only [graphF,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,
    Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv]
  rfl

/-- If no subset of the old rectangle is new, an extension-owned indexed
family of subsets of the old bound is determined by one ground-owned graph.
The original extension graph is no longer needed to evaluate any row. -/
theorem EndExtension.recover_subset_family {d a : A} {F : B} (k : B → B)
    (hold : NoNewSubsetsAt R S e (product R M d a))
    (hcod : ∀ x, S x (e.map d) → sub S (k x) (e.map a))
    (hF : ∀ x y, S x (e.map d) → (S (pair S N x y) F ↔ y = k x)) :
    ∃ f : A, ∃ g : A → A,
      Graph R M f d (power R M a) ∧
      (∀ x, R x d → sub R (g x) a) ∧
      (∀ x y, R x d → R y (power R M a) →
        (R (pair R M x y) f ↔ y = g x)) ∧
      (∀ x, R x d → e.map (g x) = k (e.map x)) := by
  let p : Def S (fun z => ∃ x t y, z = pair S N x t ∧
      S (pair S N x y) F ∧ S t y) :=
    ⟨1,incidenceF,extend F Axioms.emptyEnv,fun z => realize_incidenceF S N z F⟩
  let incS := sep S N (product S N (e.map d) (e.map a)) p
  have hSub : sub S incS (product S N (e.map d) (e.map a)) :=
    fun z hz => ((mem_sep S N _ p _).1 hz).1
  obtain ⟨inc,hInc⟩ := hold incS (by simpa only [e.product_map R S M N] using hSub)
  have inc_exact (x t : A) (hx : R x d) (ht : R t a) :
      R (pair R M x t) inc ↔ S (e.map t) (k (e.map x)) := by
    rw [← e.edge_iff R S M N, hInc, mem_sep S N]
    constructor
    · rintro ⟨_,x',t',y,he,hy,hty⟩
      obtain ⟨rfl,rfl⟩ := pair_inj S N he
      exact ((hF _ _ ((e.mem_iff _ _).2 hx)).1 hy) ▸ hty
    · intro h
      refine ⟨(pair_mem_product S N _ _ _ _).2 ⟨(e.mem_iff _ _).2 hx,
        (e.mem_iff _ _).2 ht⟩, e.map x,e.map t,k (e.map x),rfl,?_,h⟩
      exact (hF _ _ ((e.mem_iff _ _).2 hx)).2 rfl
  let rowPred (x : A) : Def R (fun t => R (pair R M x t) inc) :=
    ⟨2,pairMemAt 2 1 0,extend x (extend inc Axioms.emptyEnv),
      fun t => realize_pairMemAt_any R M 2 1 0 _⟩
  let g (x : A) := sep R M a (rowPred x)
  have gSub (x : A) : sub R (g x) a := fun z hz =>
    ((mem_sep R M _ (rowPred x) _).1 hz).1
  let q : Def R (fun z => ∃ x y, z = pair R M x y ∧
      ∀ t, R t a → (R t y ↔ R (pair R M x t) inc)) :=
    ⟨2,graphF,extend a (extend inc Axioms.emptyEnv),
      fun z => realize_graphF R M z a inc⟩
  let f := sep R M (product R M d (power R M a)) q
  have exactRow (x y : A) (hx : R x d) (hy : R y (power R M a)) :
      R (pair R M x y) f ↔ y = g x := by
    change R (pair R M x y) (sep R M _ q) ↔ y = g x
    rw [mem_sep R M]
    constructor
    · rintro ⟨_,x',y',he,hh⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M he
      apply ext R M
      intro t
      rw [mem_sep R M]
      exact ⟨fun ht => ⟨(mem_power R M _ _).1 hy _ ht,
        (hh _ ((mem_power R M _ _).1 hy _ ht)).1 ht⟩,
        fun ⟨hta,ht⟩ => (hh _ hta).2 ht⟩
    · rintro rfl
      refine ⟨(pair_mem_product R M _ _ _ _).2 ⟨hx,hy⟩,x,g x,rfl,?_⟩
      intro t ht
      rw [mem_sep R M]
      exact ⟨And.right,fun h => ⟨ht,h⟩⟩
  have graph : Graph R M f d (power R M a) := by
    have entries (z : A) (hz : R z f) :
        ∃ x y, R x d ∧ R y (power R M a) ∧ z = pair R M x y :=
      (mem_product R M _ _ z).1 ((mem_sep R M _ q z).1 hz).1
    refine ⟨fun x hx => ?_, entries, fun x y z hy hz => ?_⟩
    · have hy := (mem_power R M _ _).2 (gSub x)
      exact ⟨g x, hy, (exactRow x (g x) hx hy).2 rfl⟩
    · have hy' := (pair_mem_product R M _ _ _ _).1 ((mem_sep R M _ q _).1 hy).1
      have hz' := (pair_mem_product R M _ _ _ _).1 ((mem_sep R M _ q _).1 hz).1
      exact ((exactRow x y hy'.1 hy'.2).1 hy).trans ((exactRow x z hz'.1 hz'.2).1 hz).symm
  refine ⟨f,g,graph,fun x _ => gSub x,exactRow,?_⟩
  intro x hx
  apply ext S N
  intro t
  constructor
  · intro ht
    obtain ⟨z,hz,rfl⟩ := e.lift_member _ _ ht
    obtain ⟨ha,hh⟩ := (mem_sep R M _ (rowPred x) _).1 hz
    exact (inc_exact x z hx ha).1 hh
  · intro ht
    obtain ⟨z,hz,rfl⟩ := e.lift_member _ _ (hcod _ ((e.mem_iff _ _).2 hx) _ ht)
    exact (e.mem_iff _ _).2 ((mem_sep R M _ (rowPred x) _).2
      ⟨hz,(inc_exact x z hx hz).2 ht⟩)

#print axioms EndExtension.power_map
#print axioms EndExtension.recover_subset_family
end KaragilaYuan.SyntacticForcingModel.InternalZF
