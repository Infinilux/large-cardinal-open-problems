import KYSyntacticEndExtension
import KYSyntacticOrdinalIso

/-! Transport a model-owned representation of an internal order along an end
embedding. The transported graph is composed inside the extension by Separation.
This does not assert that a ground model has already supplied an order type. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (e : EndExtension R S) (M : WModelOfZF R) (N : WModelOfZF S)

theorem EndExtension.transitive_map {a : A}
    (h : ∀ x y, R x y → R y a → R x a) :
    ∀ x y, S x y → S y (e.map a) → S x (e.map a) := by
  intro x y hxy hy
  obtain ⟨b,hba,rfl⟩ := e.lift_member a y hy
  obtain ⟨c,hcb,rfl⟩ := e.lift_member b x hxy
  exact (e.mem_iff _ _).2 (h _ _ hcb hba)

private def compareGraphF : Formula 3 :=
  .ex (.ex (.ex (.and (pairAt 3 2 1)
    (.and (pairMemAt 4 0 2) (pairMemAt 5 0 1)))))

private theorem realize_compareGraphF (z f g : B) :
    realize S compareGraphF (extend z (extend f (extend g Axioms.emptyEnv))) ↔
      ∃ x y w, z = pair S N x y ∧ S (pair S N w x) f ∧
        S (pair S N w y) g := by
  simp only [compareGraphF,realize,realize_pairAt_any S N,realize_pairMemAt_any S N]
  rfl

/-- Two coded maps in the extension, one definable from the old ordinal type
and one given in the extension, cannot give different ordinal types for the
same old relation. No external well-order of the ordinals is assumed. -/
theorem EndExtension.ordinal_type_agrees
    {d a rel f : A} {b F : B} (g : A → A) (h : B → B)
    (ha : ∀ x y, R x y → R y a → R x a)
    (hb : ∀ x y, S x y → S y b → S x b)
    (hg : ∀ x, R x d → R (g x) a)
    (hginj : ∀ x y, R x d → R y d → g x = g y → x = y)
    (hgonto : ∀ y, R y a → ∃ x, R x d ∧ g x = y)
    (hgf : ∀ x y, R x d → (R (pair R M x y) f ↔ y = g x))
    (hgc : ∀ x y, R (pair R M x y) f → R x d)
    (hh : ∀ x, S x (e.map d) → S (h x) b)
    (hhonto : ∀ y, S y b → ∃ x, S x (e.map d) ∧ h x = y)
    (hhF : ∀ x y, S x (e.map d) → (S (pair S N x y) F ↔ y = h x))
    (hr : ∀ x y, R x d → R y d →
      (R (g x) (g y) ↔ R (pair R M x y) rel) ∧
      (S (h (e.map x)) (h (e.map y)) ↔ R (pair R M x y) rel)) :
    e.map a = b := by
  let p : Def S (fun z => ∃ x y w, z = pair S N x y ∧
      S (pair S N w x) (e.map f) ∧ S (pair S N w y) F) :=
    ⟨2,compareGraphF,extend (e.map f) (extend F Axioms.emptyEnv),
      fun z => realize_compareGraphF S N z _ _⟩
  let w := sep S N (product S N (e.map a) b) p
  have hrep (y : B) (hy : S y (e.map a)) :
      ∃ x, R x d ∧ e.map (g x) = y := by
    obtain ⟨z,hz,rfl⟩ := e.lift_member a y hy
    obtain ⟨x,hx,he⟩ := hgonto z hz
    exact ⟨x,hx,congrArg e.map he⟩
  let pick (y : B) : A := if hy : S y (e.map a) then (hrep y hy).choose else a
  have pick_spec (y : B) (hy : S y (e.map a)) :
      R (pick y) d ∧ e.map (g (pick y)) = y := by
    change R (if h' : S y (e.map a) then (hrep y h').choose else a) d ∧
      e.map (g (if h' : S y (e.map a) then (hrep y h').choose else a)) = y
    simp only [hy, ↓reduceDIte]
    exact (hrep y hy).choose_spec
  let k (y : B) := h (e.map (pick y))
  have kcod (x : B) (hx : S x (e.map a)) : S (k x) b :=
    hh _ ((e.mem_iff _ _).2 (pick_spec x hx).1)
  have hgraph (x y : B) (hx : S x (e.map a)) :
      S (pair S N x y) w ↔ y = k x := by
    have ⟨hq,hxq⟩ := pick_spec x hx
    change S (pair S N x y) (sep S N (product S N (e.map a) b) p) ↔ y = k x
    rw [mem_sep S N]
    constructor
    · rintro ⟨_,x',y',z,he,hz,hzy⟩
      obtain ⟨rfl,rfl⟩ := pair_inj S N he
      have hOldPair : S (pair S N z x) (e.map f) := hz
      obtain ⟨old,hold,holdEq⟩ := e.lift_member f _ hOldPair
      obtain ⟨x₀,hx₀,hex⟩ := e.lift_member a x hx
      have hOldData : ∃ u, e.map u = z := by
        -- The first component of an old Kuratowski pair is old by endness.
        have hSingle : S (single S N z) (e.map old) := by
          rw [holdEq]
          exact (mem_upair S N _ _ _).2 (Or.inl rfl)
        obtain ⟨s,_,hs⟩ := e.lift_member old _ hSingle
        have hzs : S z (e.map s) := hs.symm ▸ (mem_single S N z z).2 rfl
        obtain ⟨u,_,hu⟩ := e.lift_member s z hzs
        exact ⟨u,hu⟩
      obtain ⟨u,rfl⟩ := hOldData
      have hz' : S (pair S N (e.map u) (e.map x₀)) (e.map f) := hex.symm ▸ hz
      have hf₀ := (e.edge_iff R S M N f u x₀).1 hz'
      have hu := hgc _ _ hf₀
      have hg₀ := (hgf _ _ hu).1 hf₀
      have huq : u = pick x := hginj _ _ hu hq
        (hg₀.symm.trans (e.map.injective (hxq.trans hex.symm)).symm)
      exact ((hhF _ _ ((e.mem_iff _ _).2 hu)).1 hzy).trans (congrArg (fun t => h (e.map t)) huq)
    · rintro rfl
      have hpOld : S (pair S N (e.map (pick x)) x) (e.map f) := by
        exact (congrArg (fun t => S (pair S N (e.map (pick x)) t) (e.map f)) hxq).mp
          ((e.edge_iff R S M N f _ _).2 ((hgf _ _ hq).2 rfl))
      exact ⟨(pair_mem_product S N _ _ _ _).2 ⟨hx,kcod x hx⟩,
        x,k x,e.map (pick x),rfl,hpOld,(hhF _ _ ((e.mem_iff _ _).2 hq)).2 rfl⟩
  have konto (y : B) (hy : S y b) : ∃ x, S x (e.map a) ∧ k x = y := by
    obtain ⟨z,hz,he⟩ := hhonto y hy
    obtain ⟨z,hzd,rfl⟩ := e.lift_member d z hz
    let x := e.map (g z)
    have hx : S x (e.map a) := (e.mem_iff _ _).2 (hg z hzd)
    have hpick : pick x = z := hginj _ _ (pick_spec x hx).1 hzd
      (e.map.injective (pick_spec x hx).2)
    exact ⟨x,hx,(congrArg (fun t => h (e.map t)) hpick).trans he⟩
  have korder (x y : B) (hx : S x (e.map a)) (hy : S y (e.map a)) :
      S (k x) (k y) ↔ S x y := by
    obtain ⟨hx₀,hxe⟩ := pick_spec x hx
    obtain ⟨hy₀,hye⟩ := pick_spec y hy
    obtain ⟨lr,hr⟩ := hr _ _ hx₀ hy₀
    exact hr.trans (lr.symm.trans ((e.mem_iff _ _).symm.trans
      (Iff.of_eq (congrArg₂ S hxe hye))))
  exact (ordinal_iso_unique S N k (e.transitive_map R S ha) hb
    kcod konto hgraph korder).2

#print axioms EndExtension.ordinal_type_agrees
end KaragilaYuan.SyntacticForcingModel.InternalZF
