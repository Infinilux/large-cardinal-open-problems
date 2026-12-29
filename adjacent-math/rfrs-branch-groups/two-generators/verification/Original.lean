import Mathlib

-- fg/BIWB7/Basic.lean


/-! # Shared foundation (internal model)
Automorphisms act on the space `X d` of rays. A vertex is named by a ray `v` through it and its level `n`:
its subtree has the rays `y` with `Pref n v y`. No dependent types in the vertex. -/

namespace BIWB7

/-- Rays. -/
abbrev X (d : ℕ → ℕ) : Type := (i : ℕ) → Fin (d i)

variable {d : ℕ → ℕ}

/-- `x` and `y` agree on the first `n` coordinates, i.e. pass through the same vertex of level `n`. -/
def Pref (n : ℕ) (x y : X d) : Prop := ∀ i < n, x i = y i

namespace Pref
theorem refl (n : ℕ) (x : X d) : Pref n x x := fun _ _ => rfl
theorem symm {n : ℕ} {x y : X d} (h : Pref n x y) : Pref n y x := fun i hi => (h i hi).symm
theorem trans {n : ℕ} {x y z : X d} (h : Pref n x y) (h' : Pref n y z) : Pref n x z :=
  fun i hi => (h i hi).trans (h' i hi)
theorem mono {m n : ℕ} (hmn : m ≤ n) {x y : X d} (h : Pref n x y) : Pref m x y :=
  fun i hi => h i (hi.trans_le hmn)
theorem eq {x y : X d} (h : ∀ n, Pref n x y) : x = y := funext fun i => h (i + 1) i i.lt_succ_self
end Pref

/-- Tree automorphisms as bijections of rays preserving "same vertex of level `n`" for all `n`. -/
def A (d : ℕ → ℕ) : Subgroup (Equiv.Perm (X d)) where
  carrier := {g | ∀ n x y, Pref n (g x) (g y) ↔ Pref n x y}
  one_mem' := fun _ _ _ => Iff.rfl
  mul_mem' := fun {f g} hf hg n x y => by
    simp only [Equiv.Perm.mul_apply]; rw [hf, hg]
  inv_mem' := fun {f} hf n x y => by
    have := hf n (f⁻¹ x) (f⁻¹ y); simpa using this.symm

/-- Write `g x` for the action of `g : A d` on a ray. -/
instance : CoeFun (A d) (fun _ => X d → X d) := ⟨fun g => g.1⟩

@[ext] theorem A.ext {g h : A d} (H : ∀ x, g x = h x) : g = h := Subtype.ext (Equiv.ext H)
@[simp] theorem one_app (x : X d) : (1 : A d) x = x := rfl
@[simp] theorem mul_app (g h : A d) (x : X d) : (g * h) x = g (h x) := rfl
@[simp] theorem inv_app_self (g : A d) (x : X d) : g⁻¹ (g x) = x := g.1.symm_apply_apply x
@[simp] theorem app_inv_self (g : A d) (x : X d) : g (g⁻¹ x) = x := g.1.apply_symm_apply x
theorem inv_app_eq {g : A d} {x y : X d} : g⁻¹ x = y ↔ x = g y :=
  ⟨fun h => by rw [← h, app_inv_self], fun h => by rw [h, inv_app_self]⟩
theorem app_inj (g : A d) {x y : X d} : g x = g y ↔ x = y := g.1.injective.eq_iff
theorem app_pref (g : A d) {n : ℕ} {x y : X d} : Pref n (g x) (g y) ↔ Pref n x y := g.2 n x y

/-- `g` fixes the subtree at (`v`, `n`) pointwise. -/
def Fixes (g : A d) (n : ℕ) (v : X d) : Prop := ∀ x, Pref n v x → g x = x

/-- `g` is trivial outside the subtree at (`v`, `n`). -/
def Supp (g : A d) (n : ℕ) (v : X d) : Prop := ∀ x, ¬ Pref n v x → g x = x

/-- `g` fixes the vertex (`v`, `n`). -/
def Stab (g : A d) (n : ℕ) (v : X d) : Prop := Pref n v (g v)

/-- `a` and `b` act in the same way on the first `m` levels. -/
def AgreeTo (m : ℕ) (a b : A d) : Prop := ∀ x, Pref m (a x) (b x)

/-- The automorphisms supported on the subtree at (`v`, `n`); a copy of `Aut T_v`. -/
def H (n : ℕ) (v : X d) : Subgroup (A d) where
  carrier := {g | Supp g n v}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {f g} hf hg x hx => by rw [mul_app, hg x hx, hf x hx]
  inv_mem' := fun {f} hf x hx => by rw [inv_app_eq, hf x hx]

/-- `P` (inside `Aut T_v`) is topologically free: only `1` fixes a subtree below (`v`, `n`). -/
def TF (P : Subgroup (A d)) (n : ℕ) (v : X d) : Prop :=
  ∀ p ∈ P, ∀ m z, n ≤ m → Pref n v z → Fixes p m z → p = 1

/-- Evaluation of a word of `P * ⟨x⟩` at `x = a`. -/
noncomputable def evalAt (P : Subgroup (A d)) (a : A d) :
    Monoid.Coprod P (Multiplicative ℤ) →* A d :=
  Monoid.Coprod.lift P.subtype (zpowersHom (A d) a)

/-- Positive cone of a (bi-)order on the subgroup `U`. -/
structure IsCone {G : Type*} [Group G] (U : Subgroup G) (C : Set G) : Prop where
  sub : C ⊆ U
  mul : ∀ x ∈ C, ∀ y ∈ C, x * y ∈ C
  conj : ∀ u ∈ U, ∀ x ∈ C, u * x * u⁻¹ ∈ C
  one : (1 : G) ∉ C
  tri : ∀ u ∈ U, u ∈ C ∨ u = 1 ∨ u⁻¹ ∈ C

/-- Relative cone: `x J < y J ↔ x⁻¹ y ∈ Q` is a `U`-invariant total order on `U / J`. -/
structure IsRelCone {G : Type*} [Group G] (U J : Subgroup G) (Q : Set G) : Prop where
  sub : Q ⊆ U
  mul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q
  left : ∀ j ∈ J, ∀ x ∈ Q, j * x ∈ Q
  right : ∀ j ∈ J, ∀ x ∈ Q, x * j ∈ Q
  disj : ∀ x ∈ Q, x ∉ J
  tri : ∀ u ∈ U, u ∈ Q ∨ u ∈ J ∨ u⁻¹ ∈ Q

/-- The elements of `U` that fix the subtree at (`v`, `n`): the group `J_n`. -/
def fixer (U : Subgroup (A d)) (n : ℕ) (v : X d) : Subgroup (A d) where
  carrier := {g | g ∈ U ∧ Fixes g n v}
  one_mem' := ⟨U.one_mem, fun _ _ => rfl⟩
  mul_mem' := fun {f g} hf hg => ⟨U.mul_mem hf.1 hg.1, fun x hx => by
    rw [mul_app, hg.2 x hx, hf.2 x hx]⟩
  inv_mem' := fun {f} hf => ⟨U.inv_mem hf.1, fun x hx => by rw [inv_app_eq, hf.2 x hx]⟩

/-- One stage of the induction: `U = U_{n-1}` at the vertex (`v`, `n`). -/
structure Stage (v : X d) (n : ℕ) (U : Subgroup (A d)) (C Q : Set (A d)) : Prop where
  countable : Countable U
  trans : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x)
  tf : ∀ u ∈ U, Stab u n v → ∀ m z, n ≤ m → Pref n v z → Fixes u m z → Fixes u n v
  cone : IsCone U C
  rel : IsRelCone U (fixer U n v) Q

end BIWB7

-- fg/BIWB7/Defs.lean


/-! # Statement: rooted trees, their automorphisms, weakly branch and biorderable groups.
Definitions follow section 2.2 of arXiv:2612.40770v1. -/

namespace BIWB7

/-- The spherically homogeneous rooted tree in which every vertex of level `n` has `d n` children:
a vertex of level `n` is the list of the `n` choices leading to it from the root. -/
abbrev Vertex (d : ℕ → ℕ) : Type := Σ n : ℕ, ((i : Fin n) → Fin (d i))

/-- The level (distance to the root). -/
def Vertex.level {d : ℕ → ℕ} (v : Vertex d) : ℕ := v.1

/-- The parent of a vertex (the root is its own parent). -/
def Vertex.parent {d : ℕ → ℕ} : Vertex d → Vertex d
  | ⟨0, u⟩ => ⟨0, u⟩
  | ⟨n + 1, u⟩ => ⟨n, fun i => u i.castSucc⟩

/-- `w` lies in the subtree `T_v`: some iterated parent of `w` is `v`. -/
def Vertex.InSubtree {d : ℕ → ℕ} (v w : Vertex d) : Prop :=
  ∃ k : ℕ, Vertex.parent^[k] w = v

/-- `Aut T`: the bijections of the vertex set that commute with `parent`.
(They fix the root and preserve levels: the root is the only fixed point of `parent`.) -/
def AutT (d : ℕ → ℕ) : Subgroup (Equiv.Perm (Vertex d)) where
  carrier := {f | ∀ v, f v.parent = (f v).parent}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro f g hf hg v
    simp only [Equiv.Perm.mul_apply]
    rw [hg v, hf (g v)]
  inv_mem' := by
    intro f hf v
    apply f.injective
    rw [hf]
    simp

/-- `G` acts transitively on every level. -/
def LevelTransitive {d : ℕ → ℕ} (G : Subgroup (AutT d)) : Prop :=
  ∀ v w : Vertex d, v.level = w.level → ∃ g ∈ G, (g : Equiv.Perm (Vertex d)) v = w

/-- Rigid vertex stabiliser: the elements of `G` that fix every vertex outside `T_v`. -/
def rist {d : ℕ → ℕ} (G : Subgroup (AutT d)) (v : Vertex d) : Subgroup (AutT d) where
  carrier := {g | g ∈ G ∧ ∀ w, ¬ v.InSubtree w → (g : Equiv.Perm (Vertex d)) w = w}
  one_mem' := ⟨G.one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨G.mul_mem hf hg, fun w hw => ?_⟩
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
    rw [hg' w hw, hf' w hw]
  inv_mem' := by
    rintro f ⟨hf, hf'⟩
    refine ⟨G.inv_mem hf, fun w hw => ?_⟩
    rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq, hf' w hw]

/-- Rigid level stabiliser: the (internal direct) product of the `rist G v`, `v` of level `n`. -/
def ristLevel {d : ℕ → ℕ} (G : Subgroup (AutT d)) (n : ℕ) : Subgroup (AutT d) :=
  ⨆ v : {v : Vertex d // v.level = n}, rist G v.1

/-- Weakly branch: level-transitive with all rigid level stabilisers non-trivial. -/
def WeaklyBranch {d : ℕ → ℕ} (G : Subgroup (AutT d)) : Prop :=
  LevelTransitive G ∧ ∀ n, ristLevel G n ≠ ⊥

/-- Biorderable: there is a total order invariant under left and right multiplication. -/
def Biorderable (G : Type*) [Group G] : Prop :=
  ∃ _ : LinearOrder G, ∀ a b c : G, a < b → c * a < c * b ∧ a * c < b * c

/-- The theorem to prove. -/
def MainStatement : Prop :=
  ∀ d : ℕ → ℕ, (∀ n, 2 ≤ d n) →
    ∃ G : Subgroup (AutT d), Countable G ∧ Biorderable G ∧ WeaklyBranch G

end BIWB7

-- fg/BIWB7/Interfaces.lean



/-! Lemma statements handed out to the workers (as `Prop`s, so nothing here is assumed). -/
namespace BIWB7

/-- Lemma 1 (genericity). -/
def Lemma1 : Prop := ∀ (d : ℕ → ℕ), (∀ n, 2 ≤ d n) → ∀ (n : ℕ) (v : X d) (P : Subgroup (A d)),
  Countable P → P ≤ H n v → TF P n v →
  ∃ a ∈ H n v, (∀ x, Pref n v x → ((a x) n).val = ((x n).val + 1) % d n) ∧
    ∀ w : Monoid.Coprod P (Multiplicative ℤ), w ≠ 1 →
      ∀ m z, n ≤ m → Pref n v z → ¬ Fixes (evalAt P a w) m z

/-- Density half of Lemma 1: `a` can be changed below level `M` so that `w(a)` moves a ray of `T_z`. -/
def Density : Prop := ∀ (d : ℕ → ℕ), (∀ n, 2 ≤ d n) → ∀ (n : ℕ) (v : X d) (P : Subgroup (A d)),
  Countable P → P ≤ H n v → TF P n v →
  ∀ w : Monoid.Coprod P (Multiplicative ℤ), w ≠ 1 → ∀ m z, n ≤ m → Pref n v z →
  ∀ a ∈ H n v, ∀ M, ∃ a' ∈ H n v, AgreeTo M a a' ∧ ¬ Fixes (evalAt P a' w) m z

/-- In `P * ⟨x⟩` the conjugates `p x p⁻¹` are a free basis of a complement of `P`. -/
def FreeConj : Prop := ∀ (P : Type) [Group P] (w : FreeGroup P) (p : P),
  FreeGroup.lift (fun q : P => (Monoid.Coprod.inl q * Monoid.Coprod.inr (Multiplicative.ofAdd 1) *
      (Monoid.Coprod.inl q)⁻¹ : Monoid.Coprod P (Multiplicative ℤ))) w * Monoid.Coprod.inl p = 1 →
    w = 1 ∧ p = 1

/-- Coloured product of free groups: the `v`-component only uses letters of colour `v`. -/
def Col {Ω V : Type} (c : Ω → V) : Subgroup (V → FreeGroup Ω) where
  carrier := {f | ∀ v, f v ∈ Subgroup.closure (FreeGroup.of '' (c ⁻¹' {v}))}
  one_mem' := fun _ => Subgroup.one_mem _
  mul_mem' := fun hf hg v => Subgroup.mul_mem _ (hf v) (hg v)
  inv_mem' := fun hf v => Subgroup.inv_mem _ (hf v)

/-- Lemma 4 (Magnus order), with invariance under all colour-compatible order automorphisms. -/
def Lemma4 : Prop := ∀ (Ω V : Type) [LinearOrder Ω] [Finite V] (c : Ω → V),
  ∃ C : Set (V → FreeGroup Ω), IsCone (Col c) C ∧
    ∀ (s : Ω ≃o Ω) (t : Equiv.Perm V), (∀ ω, c (s ω) = t (c ω)) →
      ∀ f ∈ C, (fun v => FreeGroup.map s (f (t.symm v))) ∈ C

/-- The induction step (`U_{n-1}` to `U_n`). -/
def StepStatement : Prop := ∀ (d : ℕ → ℕ), (∀ n, 2 ≤ d n) → ∀ (v : X d) (n : ℕ)
  (U : Subgroup (A d)) (C Q : Set (A d)), Stage v n U C Q →
  ∃ (U' : Subgroup (A d)) (C' Q' : Set (A d)), Stage v (n + 1) U' C' Q' ∧ U ≤ U' ∧
    (∀ u ∈ U, u ∈ C' ↔ u ∈ C) ∧ ∃ a ∈ U', a ≠ 1 ∧ Supp a n v

end BIWB7

-- fg/BIWB7/Density.lean


/-! Density half of Lemma 1: the ray-by-ray construction. -/
namespace BIWB7
namespace Dens

variable {d : ℕ → ℕ}

/-! ### Topology of the space of rays -/

theorem isOpen_cyl (k : ℕ) (x : X d) : IsOpen {y : X d | Pref k x y} := by
  have : {y : X d | Pref k x y} = ⋂ i ∈ Finset.range k, {y : X d | x i = y i} := by
    ext y; simp [Pref]
  rw [this]
  refine isOpen_biInter_finset fun i _ => ?_
  exact (isOpen_discrete {t : Fin (d i) | x i = t}).preimage (continuous_apply i)

theorem exists_cyl {U : Set (X d)} (hU : IsOpen U) {x : X d} (hx : x ∈ U) :
    ∃ k, ∀ y, Pref k x y → y ∈ U := by
  obtain ⟨I, u, hu, hs⟩ := isOpen_pi_iff.1 hU x hx
  refine ⟨I.sup id + 1, fun y hy => hs ?_⟩
  intro i hi
  have : i ≤ I.sup id := Finset.le_sup (f := id) hi
  rw [← hy i (by omega)]
  exact (hu i hi).2

theorem isOpen_of_cyl {U : Set (X d)} (h : ∀ x ∈ U, ∃ k, ∀ y, Pref k x y → y ∈ U) : IsOpen U := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨k, hk⟩ := h x hx
  exact ⟨_, fun y hy => hk y hy, isOpen_cyl k x, Pref.refl k x⟩

/-- Every subtree has a second ray. -/
theorem exists_ne (hd : ∀ n, 2 ≤ d n) (k : ℕ) (x : X d) : ∃ y, Pref k x y ∧ y ≠ x := by
  classical
  have : Nontrivial (Fin (d k)) := Fin.nontrivial_iff_two_le.2 (hd k)
  obtain ⟨t, ht⟩ := _root_.exists_ne (x k)
  refine ⟨Function.update x k t, fun i hi => ?_, fun h => ht ?_⟩
  · rw [Function.update_of_ne (by omega)]
  · have := congrFun h k
    simpa using this

theorem free_ray (hd : ∀ n, 2 ≤ d n) {n : ℕ} {v : X d} {P : Subgroup (A d)} (hP : Countable P)
    (hT : TF P n v) {S : Set (X d)} (hS : S.Countable) {k : ℕ} {z : X d} (hk : n ≤ k)
    (hz : Pref n v z) : ∃ x, Pref k z x ∧ x ∉ S ∧ ∀ p ∈ P, p x = x → p = 1 := by
  have h1 : ∀ᶠ x in residual (X d), ∀ p : P, p ≠ 1 → Pref n v x → (p : A d) x ≠ x := by
    rw [eventually_countable_forall]
    intro p
    by_cases hp : p = 1
    · exact Filter.Eventually.of_forall fun x h => absurd hp h
    have hO : IsOpen {x : X d | Pref n v x → (p : A d) x ≠ x} := by
      refine isOpen_of_cyl fun x hx => ?_
      by_cases hvx : Pref n v x
      · have hne : ∃ i, (p : A d) x i ≠ x i := by
          by_contra hcon
          push Not at hcon
          exact hx hvx (funext hcon)
        obtain ⟨i, hi⟩ := hne
        refine ⟨i + 1, fun y hy _ hf => hi ?_⟩
        have h2 := (app_pref (p : A d)).2 hy i (by omega)
        rw [h2, hy i (by omega), hf]
      · exact ⟨n, fun y hy hvy => absurd (hvy.trans hy.symm) hvx⟩
    have hD : Dense {x : X d | Pref n v x → (p : A d) x ≠ x} := by
      rw [dense_iff_inter_open]
      rintro U hU ⟨x, hx⟩
      by_cases hvx : Pref n v x
      · obtain ⟨j, hj⟩ := exists_cyl hU hx
        by_contra hcon
        refine hp (Subtype.ext (hT p p.2 (max n j) x (le_max_left _ _) hvx fun y hy => ?_))
        by_contra hy'
        exact hcon ⟨y, hj y (hy.mono (le_max_right _ _)), fun _ => hy'⟩
      · exact ⟨x, hx, fun h => absurd h hvx⟩
    exact Filter.mem_of_superset (residual_of_dense_open hO hD) fun x hx _ => hx
  have h2 : ∀ᶠ x in residual (X d), ∀ s ∈ S, x ≠ s := by
    rw [eventually_countable_ball hS]
    intro s _
    have hO : IsOpen {x : X d | x ≠ s} := isOpen_ne
    refine residual_of_dense_open hO ?_
    rw [dense_iff_inter_open]
    rintro U hU ⟨x, hx⟩
    by_cases hxs : x = s
    · obtain ⟨j, hj⟩ := exists_cyl hU hx
      obtain ⟨y, hy, hyx⟩ := exists_ne hd j x
      exact ⟨y, hj y hy, fun h => hyx (h.trans hxs.symm)⟩
    · exact ⟨x, hx, hxs⟩
  obtain ⟨x, hx, hx1, hx2⟩ := (dense_of_mem_residual (h1.and h2)).inter_open_nonempty _
    (isOpen_cyl k z) ⟨z, Pref.refl k z⟩
  refine ⟨x, hx, fun h => hx2 x h rfl, fun p hp hpx => ?_⟩
  by_contra hne
  exact hx1 ⟨p, hp⟩ (fun h => hne (congrArg Subtype.val h)) (hz.trans (hx.mono hk)) hpx

/-! ### Moving a ray inside a subtree -/

open Classical in
noncomputable def swp (k : ℕ) (x y z : X d) : X d :=
  if Pref k x z then fun i => Equiv.swap (x i) (y i) (z i) else z

theorem swp_in {k : ℕ} {x y z : X d} (h : Pref k x z) (i : ℕ) :
    swp k x y z i = Equiv.swap (x i) (y i) (z i) := by simp [swp, h]
theorem swp_out {k : ℕ} {x y z : X d} (h : ¬ Pref k x z) : swp k x y z = z := by simp [swp, h]

theorem swp_pref {k : ℕ} {x y : X d} (h : Pref k x y) (z : X d) : Pref k z (swp k x y z) := by
  intro i hi
  by_cases hz : Pref k x z
  · rw [swp_in hz, ← h i hi]; simp
  · rw [swp_out hz]

theorem swp_swp {k : ℕ} {x y : X d} (h : Pref k x y) (z : X d) :
    swp k x y (swp k x y z) = z := by
  by_cases hz : Pref k x z
  · funext i
    rw [swp_in (hz.trans (swp_pref h z)), swp_in hz]; simp
  · rw [swp_out hz, swp_out hz]

theorem swp_mono {k : ℕ} {x y : X d} (h : Pref k x y) {m : ℕ} {z z' : X d} (hz : Pref m z z') :
    Pref m (swp k x y z) (swp k x y z') := by
  rcases le_total m k with hm | hm
  · exact (((swp_pref h z).mono hm).symm.trans hz).trans ((swp_pref h z').mono hm)
  · by_cases h1 : Pref k x z
    · intro i hi
      rw [swp_in h1, swp_in (h1.trans (hz.mono hm)), hz i hi]
    · rw [swp_out h1, swp_out fun h2 => h1 (h2.trans (hz.mono hm).symm)]
      exact hz

theorem exists_move {k : ℕ} {x y : X d} (h : Pref k x y) :
    ∃ g : A d, g x = y ∧ Supp g k x ∧ ∀ z, Pref k z (g z) := by
  refine ⟨⟨⟨swp k x y, swp k x y, swp_swp h, swp_swp h⟩, fun m z z' => ⟨fun hz => ?_, swp_mono h⟩⟩,
    ?_, fun z hz => swp_out hz, swp_pref h⟩
  · have := swp_mono h hz
    simpa [swp_swp h] using this
  · funext i
    exact (swp_in (Pref.refl k x) i).trans (by simp)

theorem exists_level (ξ : X d) (E : Finset (X d)) (h : ξ ∉ E) (N : ℕ) :
    ∃ k, N ≤ k ∧ ∀ e ∈ E, ¬ Pref k ξ e := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨N, le_rfl, by simp⟩
  | insert e E he ih =>
    simp only [Finset.mem_insert, not_or] at h
    obtain ⟨k, hk, hE⟩ := ih h.2
    have : ∃ j, ¬ Pref j ξ e := by
      by_contra hcon
      push Not at hcon
      exact h.1 (Pref.eq hcon)
    obtain ⟨j, hj⟩ := this
    refine ⟨max k j, hk.trans (le_max_left _ _), ?_⟩
    intro e' he'
    rcases Finset.mem_insert.1 he' with rfl | he'
    · exact fun hh => hj (hh.mono (le_max_right _ _))
    · exact fun hh => hE e' he' (hh.mono (le_max_left _ _))

/-! ### Reduced words -/

variable {P : Subgroup (A d)}

/-- Letters: an element of `P`, or `x` (`true`), or `x⁻¹` (`false`). -/
abbrev Letter (P : Subgroup (A d)) : Type := P ⊕ Bool

noncomputable def xgen (P : Subgroup (A d)) : Monoid.Coprod P (Multiplicative ℤ) :=
  Monoid.Coprod.inr (Multiplicative.ofAdd 1)

noncomputable def toW : Letter P → Monoid.Coprod P (Multiplicative ℤ)
  | .inl p => Monoid.Coprod.inl p
  | .inr true => xgen P
  | .inr false => (xgen P)⁻¹

/-- `s` may be written to the left of `t`. -/
def Adj : Letter P → List (Letter P) → Prop
  | .inl _, .inl _ :: _ => False
  | .inl p, _ => p ≠ 1
  | .inr b, .inr c :: _ => b = c
  | .inr _, _ => True

def Red : List (Letter P) → Prop
  | [] => True
  | s :: t => Adj s t ∧ Red t

noncomputable def val (l : List (Letter P)) : Monoid.Coprod P (Multiplicative ℤ) := (l.map toW).prod

theorem val_nil : val ([] : List (Letter P)) = 1 := rfl
theorem val_cons (s : Letter P) (t : List (Letter P)) : val (s :: t) = toW s * val t := by
  simp [val]

theorem red_inl (p : P) (w : Monoid.Coprod P (Multiplicative ℤ)) (h : ∃ l, Red l ∧ val l = w) :
    ∃ l, Red l ∧ val l = Monoid.Coprod.inl p * w := by
  obtain ⟨l, hl, rfl⟩ := h
  by_cases hp : p = 1
  · exact ⟨l, hl, by simp [hp]⟩
  match l, hl with
  | [], hl => exact ⟨[.inl p], ⟨hp, trivial⟩, by simp [val_cons, val_nil, toW]⟩
  | .inr b :: t, hl => exact ⟨.inl p :: .inr b :: t, ⟨hp, hl⟩, by rw [val_cons]; rfl⟩
  | .inl q :: t, hl =>
    by_cases hpq : p * q = 1
    · exact ⟨t, hl.2, by rw [val_cons, ← mul_assoc]; simp [toW, ← map_mul, hpq]⟩
    · refine ⟨.inl (p * q) :: t, ⟨?_, hl.2⟩, by simp [val_cons, toW, mul_assoc]⟩
      match t, hl with
      | [], _ => exact hpq
      | .inr _ :: _, _ => exact hpq
      | .inl _ :: _, hl => exact hl.1.elim

theorem red_inr (b : Bool) (w : Monoid.Coprod P (Multiplicative ℤ)) (h : ∃ l, Red l ∧ val l = w) :
    ∃ l, Red l ∧ val l = toW (.inr b) * w := by
  obtain ⟨l, hl, rfl⟩ := h
  match l, hl with
  | [], hl => exact ⟨[.inr b], ⟨trivial, trivial⟩, by rw [val_cons]⟩
  | .inl q :: t, hl => exact ⟨.inr b :: .inl q :: t, ⟨trivial, hl⟩, by rw [val_cons]⟩
  | .inr c :: t, hl =>
    by_cases hbc : b = c
    · exact ⟨.inr b :: .inr c :: t, ⟨hbc, hl⟩, by rw [val_cons]⟩
    · refine ⟨t, hl.2, ?_⟩
      rw [val_cons]
      cases b <;> cases c <;> simp_all [toW]

theorem exists_red (w : Monoid.Coprod P (Multiplicative ℤ)) : ∃ l, Red l ∧ val l = w := by
  induction w using Monoid.Coprod.induction_on' with
  | one => exact ⟨[], trivial, rfl⟩
  | inl_mul p w ih => exact red_inl p w ih
  | inr_mul k w ih =>
    have key : ∀ k : ℤ, ∃ l, Red l ∧ val l = xgen P ^ k * w := by
      intro k
      induction k using Int.induction_on with
      | zero => simpa using ih
      | succ i hi =>
        have := red_inr true _ hi
        rwa [← mul_assoc, show toW (.inr true) = xgen P from rfl, ← zpow_one_add, add_comm] at this
      | pred i hi =>
        have := red_inr false _ hi
        rwa [← mul_assoc, show toW (.inr false) = (xgen P)⁻¹ from rfl, ← zpow_neg_one,
          ← zpow_add, add_comm, ← sub_eq_add_neg] at this
    have h := key (Multiplicative.toAdd k)
    have e : xgen P ^ (Multiplicative.toAdd k) = Monoid.Coprod.inr k := by
      rw [xgen, ← map_zpow]; congr 1
      rw [← ofAdd_zsmul]; simp
    rwa [e] at h

theorem ev_inl (a : A d) (p : P) : evalAt P a (toW (.inl p)) = p := by simp [evalAt, toW]
theorem ev_x (a : A d) : evalAt P a (toW (.inr true)) = a := by simp [evalAt, toW, xgen]
theorem ev_x' (a : A d) : evalAt P a (toW (.inr false)) = a⁻¹ := by simp [evalAt, toW, xgen]

/-! ### The induction along a reduced word -/

/-- After reading `l` from the ray `o`: `ξ` is the current ray, `W` the earlier ones,
`E` the sources on which `a` is pinned. -/
structure Inv (P : Subgroup (A d)) (n : ℕ) (v o : X d) (l : List (Letter P)) (a : A d) (ξ : X d)
    (W E : Finset (X d)) : Prop where
  pin : ∀ a' : A d, (∀ e ∈ E, a' e = a e) → evalAt P a' (val l) o = ξ
  sub : Pref n v ξ
  new : ξ ∉ W
  free : (∀ p t, l ≠ .inl p :: t) → ∀ p ∈ P, (p ξ = ξ → p = 1) ∧ p ξ ∉ W
  src : ∀ e ∈ E, (e = ξ ∨ e ∈ W) ∧ (a e = ξ ∨ a e ∈ W)
  srcξ : ξ ∈ E → ∃ t, l = .inr false :: t
  tgtξ : ∀ e ∈ E, a e = ξ → ∃ t, l = .inr true :: t
  start : l ≠ [] → o ∈ W

theorem agree_trans {M : ℕ} {a b c : A d} (h : AgreeTo M a b) (h' : AgreeTo M b c) :
    AgreeTo M a c := fun x => (h x).trans (h' x)

theorem main (hd : ∀ n, 2 ≤ d n) {n : ℕ} {v : X d} (hP : Countable P) (hPH : P ≤ H n v)
    (hT : TF P n v) {o : X d} (ho : Pref n v o) (hof : ∀ p ∈ P, p o = o → p = 1)
    {a₀ : A d} (ha₀ : a₀ ∈ H n v) (M : ℕ) (l : List (Letter P)) (hl : Red l) :
    ∃ a ∈ H n v, AgreeTo M a₀ a ∧ ∃ ξ W E, Inv P n v o l a ξ W E := by
  classical
  induction l with
  | nil =>
    refine ⟨a₀, ha₀, fun x => Pref.refl _ _, o, ∅, ∅, ?_⟩
    exact
      { pin := fun a' _ => by simp [val_nil]
        sub := ho
        new := by simp
        free := fun _ p hp => ⟨hof p hp, by simp⟩
        src := by simp
        srcξ := by simp
        tgtξ := by simp
        start := fun h => absurd rfl h }
  | cons s t ih =>
    obtain ⟨a, haH, haM, ξ, W, E, I⟩ := ih hl.2
    have hcnt : {y : X d | ∃ p : P, (p : A d) y ∈ insert ξ W}.Countable := by
      rw [Set.ofPred_exists]
      refine Set.countable_iUnion fun p => ?_
      exact ((insert ξ W).countable_toSet).preimage (p : A d).1.injective
    have hstart : o ∈ insert ξ W := by
      by_cases ht : t = []
      · subst ht
        have := I.pin a fun _ _ => rfl
        simp [val_nil] at this
        simp [this]
      · exact Finset.mem_insert_of_mem (I.start ht)
    have hE : ∀ e ∈ E, e ∈ insert ξ W ∧ a e ∈ insert ξ W := fun e he => by
      simpa using I.src e he
    match s, hl with
    | .inl p, hl =>
      have hnp : (∀ q t', t ≠ .inl q :: t') := by
        rintro q t' rfl; exact hl.1
      have hp1 : p ≠ 1 := by
        match t, hl with
        | [], hl => exact hl.1
        | .inr _ :: _, hl => exact hl.1
        | .inl _ :: _, hl => exact hl.1.elim
      have hf := I.free hnp p p.2
      have hnew : (p : A d) ξ ∉ insert ξ W := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => hp1 (Subtype.ext (hf.1 h)), hf.2⟩
      refine ⟨a, haH, haM, (p : A d) ξ, insert ξ W, E, ?_⟩
      exact
        { pin := fun a' h => by rw [val_cons, map_mul, mul_app, I.pin a' h, ev_inl]
          sub := by
            by_contra hcon
            have h1 := hPH p.2 _ hcon
            rw [app_inj] at h1
            rw [h1] at hcon
            exact hcon I.sub
          new := hnew
          free := fun h => absurd rfl (h p t)
          src := fun e he => ⟨.inr (hE e he).1, .inr (hE e he).2⟩
          srcξ := fun h => absurd (hE _ h).1 hnew
          tgtξ := fun e he h => absurd (h ▸ (hE e he).2) hnew
          start := fun _ => hstart }
    | .inr true, hl =>
      have hξE : ξ ∉ E := fun h => by
        obtain ⟨t', rfl⟩ := I.srcξ h
        exact Bool.noConfusion hl.1
      obtain ⟨k, hk, hkE⟩ := exists_level ξ E hξE (max n M)
      have hsub : Pref n v (a ξ) := by
        by_contra hcon
        have h1 := haH _ hcon
        rw [app_inj] at h1
        rw [h1] at hcon
        exact hcon I.sub
      obtain ⟨η, hη, hηS, hηf⟩ := free_ray hd hP hT hcnt ((le_max_left _ _).trans hk) hsub
      obtain ⟨h, hh, hs, hpr⟩ := exists_move hη
      have hηS' : ∀ p ∈ P, p η ∉ insert ξ W := fun p hp hc => hηS ⟨⟨p, hp⟩, hc⟩
      have hnew : η ∉ insert ξ W := hηS' 1 P.one_mem
      have hold : ∀ e ∈ E, (h * a) e = a e := fun e he =>
        hs _ fun hc => hkE e he ((app_pref a).1 hc)
      have hξ : (h * a) ξ = η := hh
      refine ⟨h * a, (H n v).mul_mem (fun x hx => hs x fun hc => hx ?_) haH,
        agree_trans haM fun x => (hpr (a x)).mono ((le_max_right _ _).trans hk),
        η, insert ξ W, insert ξ E, ?_⟩
      · exact hsub.trans (hc.mono ((le_max_left _ _).trans hk))
      exact
        { pin := fun a' h' => by
            rw [val_cons, map_mul, mul_app, I.pin a' fun e he => ?_, ev_x,
              h' ξ (Finset.mem_insert_self _ _), hξ]
            rw [h' e (Finset.mem_insert_of_mem he), hold e he]
          sub := hsub.trans (hη.mono ((le_max_left _ _).trans hk))
          new := hnew
          free := fun _ p hp => ⟨hηf p hp, hηS' p hp⟩
          src := fun e he => by
            rcases Finset.mem_insert.1 he with rfl | he
            · exact ⟨.inr (Finset.mem_insert_self _ _), .inl hξ⟩
            · rw [hold e he]; exact ⟨.inr (hE e he).1, .inr (hE e he).2⟩
          srcξ := fun hc => by
            rcases Finset.mem_insert.1 hc with hc | hc
            · exact absurd (hc ▸ Finset.mem_insert_self _ _) hnew
            · exact absurd (hE _ hc).1 hnew
          tgtξ := fun _ _ _ => ⟨t, rfl⟩
          start := fun _ => hstart }
    | .inr false, hl =>
      have hξE : a⁻¹ ξ ∉ E := fun h => by
        obtain ⟨t', rfl⟩ := I.tgtξ _ h (app_inv_self a ξ)
        exact Bool.noConfusion hl.1
      obtain ⟨k, hk, hkE⟩ := exists_level (a⁻¹ ξ) E hξE (max n M)
      have hsub : Pref n v (a⁻¹ ξ) := by
        by_contra hcon
        have h1 := haH _ hcon
        rw [app_inv_self] at h1
        rw [← h1] at hcon
        exact hcon I.sub
      obtain ⟨η, hη, hηS, hηf⟩ := free_ray hd hP hT hcnt ((le_max_left _ _).trans hk) hsub
      obtain ⟨h, hh, hs, hpr⟩ := exists_move hη.symm
      have hηS' : ∀ p ∈ P, p η ∉ insert ξ W := fun p hp hc => hηS ⟨⟨p, hp⟩, hc⟩
      have hnew : η ∉ insert ξ W := hηS' 1 P.one_mem
      have hold : ∀ e ∈ E, (a * h) e = a e := fun e he => by
        rw [mul_app, hs e fun hc => hkE e he (hη.trans hc)]
      have hξ : (a * h) η = ξ := by rw [mul_app, hh, app_inv_self]
      refine ⟨a * h, (H n v).mul_mem haH (fun x hx => hs x fun hc => hx ?_),
        agree_trans haM fun x => (app_pref a).2 ((hpr x).mono ((le_max_right _ _).trans hk)),
        η, insert ξ W, insert η E, ?_⟩
      · exact hsub.trans ((hη.trans hc).mono ((le_max_left _ _).trans hk))
      exact
        { pin := fun a' h' => by
            rw [val_cons, map_mul, mul_app, I.pin a' fun e he => ?_, ev_x', inv_app_eq,
              h' η (Finset.mem_insert_self _ _), hξ]
            rw [h' e (Finset.mem_insert_of_mem he), hold e he]
          sub := hsub.trans (hη.mono ((le_max_left _ _).trans hk))
          new := hnew
          free := fun _ p hp => ⟨hηf p hp, hηS' p hp⟩
          src := fun e he => by
            rcases Finset.mem_insert.1 he with rfl | he
            · rw [hξ]; exact ⟨.inl rfl, .inr (Finset.mem_insert_self _ _)⟩
            · rw [hold e he]; exact ⟨.inr (hE e he).1, .inr (hE e he).2⟩
          srcξ := fun _ => ⟨t, rfl⟩
          tgtξ := fun e he hc => by
            rcases Finset.mem_insert.1 he with rfl | he
            · rw [hξ] at hc
              exact absurd (hc ▸ Finset.mem_insert_self _ _) hnew
            · rw [hold e he] at hc
              exact absurd (hc ▸ (hE e he).2) hnew
          start := fun _ => hstart }

end Dens

theorem density : Density := by
  intro d hd n v P hP hPH hT w hw m z hm hz a ha M
  obtain ⟨l, hl, rfl⟩ := Dens.exists_red w
  obtain ⟨o, ho, -, hof⟩ := Dens.free_ray hd hP hT Set.countable_empty hm hz
  obtain ⟨a', ha', hM, ξ, W, E, I⟩ :=
    Dens.main hd hP hPH hT (hz.trans (ho.mono hm)) hof ha M l hl
  refine ⟨a', ha', hM, fun hF => I.new ?_⟩
  have h1 := I.pin a' fun _ _ => rfl
  rw [hF o ho] at h1
  exact h1 ▸ I.start fun h => hw (by rw [h]; rfl)

end BIWB7

#print axioms BIWB7.density

-- fg/BIWB7/Magnus.lean


/-! # Lemma 4: the Magnus order on a coloured product of free groups -/
namespace BIWB7
open Classical

/-- Power series in non-commuting variables, as coefficient functions on words. -/
def Ser (Ω : Type) : Type := List Ω → ℤ

namespace Ser
variable {Ω : Type}

/-- Product of series (sum over all splittings of the word, by recursion on the word). -/
def conv : (List Ω → ℤ) → (List Ω → ℤ) → List Ω → ℤ
  | φ, ψ, [] => φ [] * ψ []
  | φ, ψ, a :: t => φ [] * ψ (a :: t) + conv (fun l => φ (a :: l)) ψ t

/-- The series `1`. -/
def e : List Ω → ℤ
  | [] => 1
  | _ :: _ => 0

theorem conv_zero (ψ : List Ω → ℤ) (l) : conv (fun _ => 0) ψ l = 0 := by
  induction l with
  | nil => simp [conv]
  | cons a t ih => simp [conv, ih]

theorem conv_add (φ φ' ψ : List Ω → ℤ) (l) :
    conv (fun x => φ x + φ' x) ψ l = conv φ ψ l + conv φ' ψ l := by
  induction l generalizing φ φ' with
  | nil => simp [conv, add_mul]
  | cons a t ih => simp only [conv, ih]; ring

theorem conv_smul (k : ℤ) (φ ψ : List Ω → ℤ) (l) :
    conv (fun x => k * φ x) ψ l = k * conv φ ψ l := by
  induction l generalizing φ with
  | nil => simp [conv, mul_assoc]
  | cons a t ih => simp only [conv, ih]; ring

theorem conv_assoc (φ ψ χ : List Ω → ℤ) (l) : conv (conv φ ψ) χ l = conv φ (conv ψ χ) l := by
  induction l generalizing φ with
  | nil => simp [conv, mul_assoc]
  | cons a t ih =>
    have h : (fun l => conv φ ψ (a :: l)) =
        fun x => φ [] * ψ (a :: x) + conv (fun l => φ (a :: l)) ψ x := rfl
    rw [conv, h, conv_add, conv_smul, ih]
    simp only [conv]; ring

theorem e_conv (φ : List Ω → ℤ) (l) : conv e φ l = φ l := by
  cases l with
  | nil => simp [conv, e]
  | cons a t =>
    have h : (fun l => e (a :: l)) = fun _ : List Ω => (0 : ℤ) := rfl
    simp [conv, conv_zero, e]

theorem conv_e (φ : List Ω → ℤ) (l) : conv φ e l = φ l := by
  induction l generalizing φ with
  | nil => simp [conv, e]
  | cons a t ih => simp [conv, ih, e]

instance : Monoid (Ser Ω) where
  mul := conv
  one := e
  mul_assoc a b c := funext (conv_assoc a b c)
  one_mul a := funext (e_conv a)
  mul_one a := funext (conv_e a)

theorem mul_nil (φ ψ : Ser Ω) : (φ * ψ) [] = φ [] * ψ [] := rfl
theorem mul_cons (φ ψ : Ser Ω) (a t) :
    (φ * ψ) (a :: t) = φ [] * ψ (a :: t) + conv (fun l => φ (a :: l)) ψ t := rfl
theorem one_nil : (1 : Ser Ω) [] = 1 := rfl
theorem one_cons (a : Ω) (t) : (1 : Ser Ω) (a :: t) = 0 := rfl

/-- `1 + X_ω`. -/
noncomputable def x (ω : Ω) : List Ω → ℤ
  | [] => 1
  | a :: t => if a = ω then e t else 0

/-- `(1 + X_ω)⁻¹`. -/
noncomputable def y (ω : Ω) : List Ω → ℤ
  | [] => 1
  | a :: t => if a = ω then - y ω t else 0

theorem x_mul_cons (ω a : Ω) (φ : List Ω → ℤ) (t) :
    conv (x ω) φ (a :: t) = φ (a :: t) + if a = ω then φ t else 0 := by
  rw [conv]
  by_cases h : a = ω
  · have : (fun l => x ω (a :: l)) = e := by funext l; simp [x, h]
    rw [this, e_conv]; simp [x, h]
  · have : (fun l => x ω (a :: l)) = fun _ => 0 := by funext l; simp [x, h]
    rw [this, conv_zero]; simp [x, h]

theorem x_mul_y (ω : Ω) (l) : conv (x ω) (y ω) l = e l := by
  cases l with
  | nil => simp [conv, x, y, e]
  | cons a t => rw [x_mul_cons]; by_cases h : a = ω <;> simp [y, e, h]

theorem y_mul_x (ω : Ω) (l) : conv (y ω) (x ω) l = e l := by
  induction l with
  | nil => simp [conv, x, y, e]
  | cons a t ih =>
    rw [conv]
    by_cases h : a = ω
    · have h1 : (fun l => y ω (a :: l)) = fun l => (-1) * y ω l := by funext l; simp [y, h]
      rw [h1, conv_smul, ih]; simp [x, y, h, e]
    · have h1 : (fun l => y ω (a :: l)) = fun _ => 0 := by funext l; simp [y, h]
      rw [h1, conv_zero]; simp [x, h, e]

/-- The Magnus map. -/
noncomputable def mu : FreeGroup Ω →* Ser Ω :=
  (Units.coeHom (Ser Ω)).comp (FreeGroup.lift fun ω => ⟨x ω, y ω, funext (x_mul_y ω), funext (y_mul_x ω)⟩)

theorem mu_of (ω : Ω) : mu (FreeGroup.of ω) = x ω := by simp [mu]; rfl

theorem mu_of_mul (ω a : Ω) (g : FreeGroup Ω) (t) :
    mu (FreeGroup.of ω * g) (a :: t) = mu g (a :: t) + if a = ω then mu g t else 0 := by
  rw [map_mul, mu_of]; exact x_mul_cons ω a (mu g) t

theorem mu_nil (f : FreeGroup Ω) : mu f [] = 1 := by
  let ev : Ser Ω →* ℤ := ⟨⟨fun φ => φ [], rfl⟩, fun _ _ => rfl⟩
  have : ev.comp mu = 1 := by
    ext ω
    change mu (FreeGroup.of ω) [] = 1
    rw [mu_of]; rfl
  exact DFunLike.congr_fun this f

/-! ### Restriction of the alphabet -/

theorem conv_res (S : Set Ω) (φ ψ : List Ω → ℤ) (l) :
    (if ∀ a ∈ l, a ∈ S then conv φ ψ l else 0) =
      conv (fun l => if ∀ a ∈ l, a ∈ S then φ l else 0)
        (fun l => if ∀ a ∈ l, a ∈ S then ψ l else 0) l := by
  induction l generalizing φ with
  | nil => simp [conv]
  | cons a t ih =>
    by_cases ha : a ∈ S
    · have := ih (fun l => φ (a :: l))
      simp only [conv, List.mem_cons, forall_eq_or_imp, ha, true_and]
      rw [← this]
      by_cases ht : ∀ b ∈ t, b ∈ S
      · simp only [ite_eq_left ht]; simp
      · simp only [ite_eq_right ht]; simp
    · simp [conv, ha, conv_zero]

/-- Forget all words with a letter outside `S`. -/
noncomputable def res (S : Set Ω) : Ser Ω →* Ser Ω where
  toFun φ := fun l => if ∀ a ∈ l, a ∈ S then φ l else 0
  map_one' := by
    funext l; cases l with
    | nil => simp
    | cons a t => simp [one_cons]
  map_mul' φ ψ := funext (conv_res S φ ψ)

theorem supp_of_mem {S : Set Ω} {f : FreeGroup Ω}
    (hf : f ∈ Subgroup.closure (FreeGroup.of '' S)) {l : List Ω} (hl : mu f l ≠ 0) :
    ∀ a ∈ l, a ∈ S := by
  have key : Subgroup.closure (FreeGroup.of '' S) ≤ ((res S).comp mu).eqLocus mu := by
    rw [Subgroup.closure_le]
    rintro _ ⟨ω, hω, rfl⟩
    change res S (mu (FreeGroup.of ω)) = mu (FreeGroup.of ω)
    rw [mu_of]
    funext l
    change (if ∀ a ∈ l, a ∈ S then x ω l else 0) = x ω l
    split_ifs with h
    · rfl
    · match l with
      | [] => simp at h
      | [a] =>
        have : a ≠ ω := by rintro rfl; simp [hω] at h
        simp [x, this]
      | a :: b :: t => simp [x, e]
  have h : res S (mu f) = mu f := key hf
  by_contra hn
  apply hl
  rw [← h]
  exact ite_eq_right hn

theorem exists_finite (f : FreeGroup Ω) :
    ∃ S : Set Ω, S.Finite ∧ f ∈ Subgroup.closure (FreeGroup.of '' S) := by
  induction f using FreeGroup.induction_on with
  | one => exact ⟨∅, Set.finite_empty, Subgroup.one_mem _⟩
  | of ω => exact ⟨{ω}, Set.finite_singleton _, Subgroup.subset_closure ⟨ω, rfl, rfl⟩⟩
  | inv_of ω h => obtain ⟨S, h1, h2⟩ := h; exact ⟨S, h1, Subgroup.inv_mem _ h2⟩
  | mul a b ha hb =>
    obtain ⟨S, h1, h2⟩ := ha
    obtain ⟨T, h3, h4⟩ := hb
    exact ⟨S ∪ T, h1.union h3, Subgroup.mul_mem _
      (Subgroup.closure_mono (Set.image_mono Set.subset_union_left) h2)
      (Subgroup.closure_mono (Set.image_mono Set.subset_union_right) h4)⟩

theorem finite_words {S : Set Ω} (hS : S.Finite) (n : ℕ) :
    {l : List Ω | l.length = n ∧ ∀ a ∈ l, a ∈ S}.Finite := by
  have : Finite S := hS
  refine ((List.finite_length_eq S n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨h1, h2⟩
  exact ⟨l.attach.map fun a => ⟨a.1, h2 a.1 a.2⟩, by simpa using h1, by simp [Function.comp_def]⟩

/-! ### Relabelling -/

theorem conv_map (s : Ω → Ω) (φ ψ : List Ω → ℤ) (l : List Ω) :
    conv φ ψ (l.map s) = conv (fun l => φ (l.map s)) (fun l => ψ (l.map s)) l := by
  induction l generalizing φ with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, conv, List.map_nil]; rw [ih]

theorem mu_map (s : Ω → Ω) (hs : Function.Injective s) (f : FreeGroup Ω) (l : List Ω) :
    mu (FreeGroup.map s f) (l.map s) = mu f l := by
  let E : Ser Ω →* Ser Ω :=
    { toFun := fun φ l => φ (l.map s)
      map_one' := by funext l; cases l <;> rfl
      map_mul' := fun φ ψ => funext (conv_map s φ ψ) }
  have : (E.comp mu).comp (FreeGroup.map s) = mu := by
    ext ω
    change (fun l => mu (FreeGroup.map s (FreeGroup.of ω)) (l.map s)) = mu (FreeGroup.of ω)
    rw [FreeGroup.map.of, mu_of, mu_of]
    funext l
    match l with
    | [] => rfl
    | [a] => simp [x, hs.eq_iff]
    | a :: b :: t => simp [x, e]
  exact congrFun (DFunLike.congr_fun this f) l

/-! ### Leading terms -/

theorem conv_lead (φ ψ : List Ω → ℤ) (l) (h : ∀ m : List Ω, m.length < l.length → φ m = 0) :
    conv φ ψ l = φ l * ψ [] := by
  induction l generalizing φ with
  | nil => rfl
  | cons a t ih =>
    rw [conv, ih _ fun m hm => h _ (by simpa using hm), h [] (by simp)]; simp

theorem conv_tail (φ ψ : List Ω → ℤ) (l) (h0 : ψ [] = 1)
    (h : ∀ m : List Ω, m ≠ [] → m.length ≤ l.length → ψ m = 0) : conv φ ψ l = φ l := by
  induction l generalizing φ with
  | nil => simp [conv, h0]
  | cons a t ih =>
    rw [conv, ih _ fun m h1 h2 => h m h1 (by simp; omega), h _ (by simp) le_rfl]; simp

theorem conv_add_left (φ ψ : List Ω → ℤ) (a : Ω) (t) (h1 : φ [] = 1) (h2 : ψ [] = 1)
    (h : ∀ m : List Ω, m ≠ [] → m.length < (a :: t).length → φ m = 0) :
    conv φ ψ (a :: t) = φ (a :: t) + ψ (a :: t) := by
  rw [conv, conv_lead _ _ _ fun m hm => h (a :: m) (by simp) (by simpa using hm), h1, h2]; ring

theorem conv_add_right (φ ψ : List Ω → ℤ) (a : Ω) (t) (h1 : φ [] = 1) (h2 : ψ [] = 1)
    (h : ∀ m : List Ω, m ≠ [] → m.length < (a :: t).length → ψ m = 0) :
    conv φ ψ (a :: t) = φ (a :: t) + ψ (a :: t) := by
  rw [conv, conv_tail _ _ _ h2 fun m h1 h2 => h m h1 (by simp; omega), h1]; ring

theorem mu_mul_left (f g : FreeGroup Ω) (l) (hl : l ≠ [])
    (h : ∀ m : List Ω, m ≠ [] → m.length < l.length → mu f m = 0) :
    mu (f * g) l = mu f l + mu g l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    rw [map_mul]; exact conv_add_left _ _ a t (mu_nil f) (mu_nil g) h

theorem mu_mul_right (f g : FreeGroup Ω) (l) (hl : l ≠ [])
    (h : ∀ m : List Ω, m ≠ [] → m.length < l.length → mu g m = 0) :
    mu (f * g) l = mu f l + mu g l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    rw [map_mul]; exact conv_add_right _ _ a t (mu_nil f) (mu_nil g) h

theorem mu_conj (h g : FreeGroup Ω) (n : ℕ)
    (hg : ∀ m : List Ω, m ≠ [] → m.length < n → mu g m = 0) :
    ∀ (k : ℕ) (l : List Ω), l.length = k → l ≠ [] → k ≤ n → mu (h * g * h⁻¹) l = mu g l := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l hk hl hn
    have h1 := mu_mul_right h g l hl fun m h1 h2 => hg m h1 (by omega)
    have h2 := mu_mul_left (h * g * h⁻¹) h l hl fun m h1 h2 => by
      rw [ih m.length (by omega) m rfl h1 (by omega), hg m h1 (by omega)]
    rw [inv_mul_cancel_right] at h2
    linarith

theorem mu_inv (f : FreeGroup Ω) (l) (hl : l ≠ [])
    (h : ∀ m : List Ω, m ≠ [] → m.length < l.length → mu f m = 0) : mu f⁻¹ l = - mu f l := by
  have := mu_mul_left f f⁻¹ l hl h
  rw [mul_inv_cancel, map_one] at this
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rw [one_cons] at this; linarith

/-! ### Injectivity -/

/-- Sign of a letter. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

theorem letter_ne (ω : Ω) (b : Bool) (φ : FreeGroup Ω) (l : List Ω) (h : l.head? ≠ some ω) :
    mu (FreeGroup.mk [(ω, b)] * φ) l = mu φ l := by
  have hx : ∀ g : FreeGroup Ω, mu (FreeGroup.of ω * g) l = mu g l := fun g => by
    cases l with
    | nil => rw [mu_nil, mu_nil]
    | cons a t =>
      have : a ≠ ω := by simpa using h
      rw [mu_of_mul]; simp [this]
  cases b with
  | true => exact hx φ
  | false =>
    have h2 : FreeGroup.mk [(ω, false)] = (FreeGroup.of ω)⁻¹ := rfl
    rw [h2, ← hx, mul_inv_cancel_left]

theorem letter_eq (ω : Ω) (b : Bool) (φ : FreeGroup Ω) (l : List Ω) (h : l.head? ≠ some ω) :
    mu (FreeGroup.mk [(ω, b)] * φ) (ω :: l) = mu φ (ω :: l) + sg b * mu φ l := by
  have hx : ∀ g : FreeGroup Ω, mu (FreeGroup.of ω * g) (ω :: l) = mu g (ω :: l) + mu g l :=
    fun g => by rw [mu_of_mul]; simp
  cases b with
  | true => simp only [sg, ite_true, one_mul]; exact hx φ
  | false =>
    have h2 : FreeGroup.mk [(ω, false)] = (FreeGroup.of ω)⁻¹ := rfl
    have h3 := letter_ne ω false φ l h
    have h4 := hx ((FreeGroup.of ω)⁻¹ * φ)
    rw [mul_inv_cancel_left] at h4
    rw [h2] at h3 ⊢
    have h5 : sg false = -1 := rfl
    rw [h5]; linarith

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> rfl

/-- The coefficient of the word of syllables of a reduced word is non-zero. -/
theorem reduced_coef (L : List (Ω × Bool)) : ∀ (ω : Ω) (b : Bool),
    FreeGroup.IsReduced ((ω, b) :: L) → ∃ l : List Ω, l.head? ≠ some ω ∧
      (ω :: l).IsChain (· ≠ ·) ∧
      0 < sg b * mu (FreeGroup.mk ((ω, b) :: L)) l * mu (FreeGroup.mk ((ω, b) :: L)) (ω :: l) ∧
      ∀ m : List Ω, m.IsChain (· ≠ ·) →
        (l.length + 1 < m.length ∨ m.length = l.length + 1 ∧ m.head? ≠ some ω) →
        mu (FreeGroup.mk ((ω, b) :: L)) m = 0 := by
  induction L with
  | nil =>
    intro ω b _
    have e1 : FreeGroup.mk [(ω, b)] = FreeGroup.mk [(ω, b)] * 1 := (mul_one _).symm
    refine ⟨[], by simp, by simp, ?_, ?_⟩
    · rw [e1, letter_eq _ _ _ _ (by simp), mu_nil, mu_nil, map_one, one_cons]
      have := sg_sq b
      nlinarith
    · intro m hm h
      rw [e1]
      match m with
      | [] => simp at h
      | a :: t =>
        by_cases ha : a = ω
        · subst ha
          have ht : t.head? ≠ some a := by
            cases t with
            | nil => simp
            | cons c t => simp at hm ⊢; exact fun h => hm.1 h.symm
          rw [letter_eq _ _ _ _ ht, map_one, one_cons]
          match t with
          | [] => simp at h
          | c :: t => simp [one_cons]
        · rw [letter_ne _ _ _ _ (by simpa using ha), map_one, one_cons]
  | cons p L ih =>
    obtain ⟨ω', b'⟩ := p
    intro ω b hr
    have hr' : (ω = ω' → b = b') ∧ FreeGroup.IsReduced ((ω', b') :: L) := by
      simpa [FreeGroup.IsReduced] using hr
    obtain ⟨l, h1, h2, h3, h4⟩ := ih ω' b' hr'.2
    have e1 : FreeGroup.mk ((ω, b) :: (ω', b') :: L) =
        FreeGroup.mk [(ω, b)] * FreeGroup.mk ((ω', b') :: L) := by simp [FreeGroup.mul_mk]
    rw [e1]
    set g := FreeGroup.mk ((ω', b') :: L) with hg
    have hchain : ∀ (t : List Ω), (ω :: t).IsChain (· ≠ ·) →
        t.head? ≠ some ω ∧ t.IsChain (· ≠ ·) := by
      intro t ht
      cases t with
      | nil => simp
      | cons c t => simp at ht ⊢; exact ⟨fun h => ht.1 h.symm, ht.2⟩
    by_cases hω : ω = ω'
    · have hb := hr'.1 hω
      subst hω; subst hb
      refine ⟨l, h1, h2, ?_, ?_⟩
      · rw [letter_eq _ _ _ _ h1, letter_ne _ _ _ _ h1]
        have := sg_sq b
        have h5 : sg b * mu g l * (mu g (ω :: l) + sg b * mu g l) =
          sg b * mu g l * mu g (ω :: l) + (sg b * sg b) * (mu g l)^2 := by ring
        rw [h5, this]; positivity
      · intro m hm h
        by_cases hh : m.head? = some ω
        · obtain ⟨t, rfl⟩ : ∃ t, m = ω :: t := by
            cases m with
            | nil => simp at hh
            | cons c t => simp at hh; exact ⟨t, by rw [hh]⟩
          obtain ⟨h6, h7⟩ := hchain t hm
          have h8 : l.length + 1 < (ω :: t).length := by
            rcases h with h | h
            · exact h
            · exact absurd hh h.2
          rw [letter_eq _ _ _ _ h6, h4 _ hm (Or.inl h8), h4 t h7 ?_]
          · simp
          · simp at h8
            by_cases h9 : l.length + 1 < t.length
            · exact Or.inl h9
            · exact Or.inr ⟨by omega, h6⟩
        · rw [letter_ne _ _ _ _ hh]; exact h4 m hm h
    · have h0 : (ω' :: l).head? ≠ some ω := by simpa using fun h : ω' = ω => hω h.symm
      have hc : (ω :: ω' :: l).IsChain (· ≠ ·) := by
        rw [List.isChain_cons_cons]; exact ⟨hω, h2⟩
      refine ⟨ω' :: l, h0, hc, ?_, ?_⟩
      · rw [letter_eq _ _ _ _ h0, letter_ne _ _ _ _ h0, h4 _ hc (Or.inl (by simp))]
        have h5 : mu g (ω' :: l) ≠ 0 := by intro h; rw [h] at h3; simp at h3
        have h6 : sg b * mu g (ω' :: l) * (0 + sg b * mu g (ω' :: l)) =
          (sg b * sg b) * (mu g (ω' :: l))^2 := by ring
        rw [h6, sg_sq]; positivity
      · intro m hm h
        simp only [List.length_cons] at h
        by_cases hh : m.head? = some ω
        · obtain ⟨t, rfl⟩ : ∃ t, m = ω :: t := by
            cases m with
            | nil => simp at hh
            | cons c t => simp at hh; exact ⟨t, by rw [hh]⟩
          obtain ⟨h6, h7⟩ := hchain t hm
          have h8 : l.length + 1 + 1 < (ω :: t).length := by
            rcases h with h | h
            · exact h
            · exact absurd hh h.2
          simp at h8
          rw [letter_eq _ _ _ _ h6, h4 _ hm (Or.inl (by simp; omega)), h4 t h7 (Or.inl (by omega))]
          simp
        · rw [letter_ne _ _ _ _ hh]; exact h4 m hm (Or.inl (by omega))

theorem exists_coef (f : FreeGroup Ω) (hf : f ≠ 1) : ∃ l : List Ω, l ≠ [] ∧ mu f l ≠ 0 := by
  have h1 : FreeGroup.mk f.toWord = f := FreeGroup.mk_toWord
  have h2 : FreeGroup.IsReduced f.toWord := FreeGroup.isReduced_toWord
  match hw : f.toWord with
  | [] => exact absurd (FreeGroup.toWord_eq_nil_iff.1 hw) hf
  | (ω, b) :: L =>
    rw [hw] at h1 h2
    obtain ⟨l, -, -, h, -⟩ := reduced_coef L ω b h2
    rw [h1] at h
    exact ⟨ω :: l, by simp, fun h0 => by rw [h0] at h; simp at h⟩

end Ser

/-! ### The cone -/
open Ser
variable {Ω V : Type}

/-- Coefficient of a word in the component given by the colour of its first letter. -/
noncomputable def cf (c : Ω → V) (f : V → FreeGroup Ω) : List Ω → ℤ
  | [] => 0
  | a :: t => mu (f (c a)) (a :: t)

/-- `l` comes before `m`: shorter, or of equal length and lexicographically larger. -/
def Bef [LinearOrder Ω] (l m : List Ω) : Prop :=
  l.length < m.length ∨ l.length = m.length ∧ m < l

/-- The first non-zero coefficient of `f` is at `l`. -/
def Van [LinearOrder Ω] (c : Ω → V) (f : V → FreeGroup Ω) (l : List Ω) : Prop :=
  ∀ m, Bef m l → cf c f m = 0

/-- The positive cone. -/
def cone [LinearOrder Ω] (c : Ω → V) : Set (V → FreeGroup Ω) :=
  {f | f ∈ Col c ∧ ∃ l, 0 < cf c f l ∧ Van c f l}

theorem cf_col {c : Ω → V} {f : V → FreeGroup Ω} (hf : f ∈ Col c) {n : ℕ}
    (h : ∀ m : List Ω, m.length < n → cf c f m = 0) (v : V) (m : List Ω) (hm : m ≠ [])
    (hn : m.length < n) : mu (f v) m = 0 := by
  by_contra h0
  cases m with
  | nil => exact hm rfl
  | cons a t =>
    have : c a = v := supp_of_mem (hf v) h0 a (by simp)
    have h1 := h _ hn
    rw [cf, this] at h1
    exact h0 h1

theorem cf_mul {c : Ω → V} {f g : V → FreeGroup Ω} (hf : f ∈ Col c) (l : List Ω)
    (h : ∀ m : List Ω, m.length < l.length → cf c f m = 0) :
    cf c (f * g) l = cf c f l + cf c g l := by
  cases l with
  | nil => simp [cf]
  | cons a t => exact mu_mul_left _ _ _ (by simp) fun m h1 h2 => cf_col hf h _ m h1 h2

theorem cf_inv {c : Ω → V} {f : V → FreeGroup Ω} (hf : f ∈ Col c) (l : List Ω)
    (h : ∀ m : List Ω, m.length < l.length → cf c f m = 0) : cf c f⁻¹ l = - cf c f l := by
  cases l with
  | nil => simp [cf]
  | cons a t => exact mu_inv _ _ (by simp) fun m h1 h2 => cf_col hf h _ m h1 h2

theorem cf_conj {c : Ω → V} {f : V → FreeGroup Ω} (hf : f ∈ Col c) (u : V → FreeGroup Ω)
    {n : ℕ} (h : ∀ m : List Ω, m.length < n → cf c f m = 0) (l : List Ω) (hl : l.length ≤ n) :
    cf c (u * f * u⁻¹) l = cf c f l := by
  cases l with
  | nil => simp [cf]
  | cons a t => exact mu_conj _ _ n (fun m h1 h2 => cf_col hf h _ m h1 h2) _ _ rfl (by simp) hl

section
variable [LinearOrder Ω]

theorem Bef.trans {l m k : List Ω} (h : Bef l m) (h' : Bef m k) : Bef l k := by
  rcases h with h | ⟨h, h1⟩ <;> rcases h' with h' | ⟨h', h2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, h2.trans h1⟩

theorem Bef.le {l m : List Ω} (h : Bef l m) : l.length ≤ m.length := by
  rcases h with h | h <;> omega

theorem bef_tri (l m : List Ω) : Bef l m ∨ l = m ∨ Bef m l := by
  unfold Bef
  rcases lt_trichotomy l.length m.length with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy l m with h' | h' | h'
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
    · exact Or.inr (Or.inl h')
    · exact Or.inl (Or.inr ⟨h, h'⟩)
  · exact Or.inr (Or.inr (Or.inl h))

theorem mul_aux {c : Ω → V} {f g : V → FreeGroup Ω} (hf : f ∈ Col c) (hg : g ∈ Col c)
    {l : List Ω} (h1 : Van c f l) (h2 : Van c g l) (h : 0 < cf c f l + cf c g l) :
    f * g ∈ cone c := by
  refine ⟨Subgroup.mul_mem _ hf hg, l, ?_, fun m hm => ?_⟩
  · rwa [cf_mul hf l fun m hm => h1 m (Or.inl hm)]
  · rw [cf_mul hf m fun k hk => h1 k (Or.inl (lt_of_lt_of_le hk hm.le)), h1 m hm, h2 m hm,
      add_zero]

theorem exists_first [Finite V] {c : Ω → V} {f : V → FreeGroup Ω} (hf : f ∈ Col c) (h : f ≠ 1) :
    ∃ l, cf c f l ≠ 0 ∧ Van c f l := by
  have h1 : ∃ n, ∃ l : List Ω, l.length = n ∧ cf c f l ≠ 0 := by
    obtain ⟨v, hv⟩ := Function.ne_iff.1 h
    obtain ⟨l, hl, h0⟩ := exists_coef (f v) hv
    by_contra hn
    push Not at hn
    exact h0 (cf_col hf (n := l.length + 1) (fun m _ => hn _ m rfl) v l hl (by omega))
  obtain ⟨l0, hl0, hc0⟩ := Nat.find_spec h1
  have hmin : ∀ m : List Ω, m.length < Nat.find h1 → cf c f m = 0 := fun m hm => by
    by_contra h0
    exact Nat.find_min h1 hm ⟨m, rfl, h0⟩
  choose S hS hS' using fun v => exists_finite (f v)
  have hfin : {l : List Ω | l.length = Nat.find h1 ∧ cf c f l ≠ 0}.Finite := by
    refine (finite_words (Set.finite_iUnion hS) (Nat.find h1)).subset ?_
    rintro l ⟨h2, h3⟩
    refine ⟨h2, fun a ha => ?_⟩
    cases l with
    | nil => simp at ha
    | cons b t => exact Set.mem_iUnion.2 ⟨c b, supp_of_mem (hS' (c b)) h3 a ha⟩
  obtain ⟨l, ⟨h2, h3⟩, h4⟩ := Set.exists_max_image _ id hfin ⟨l0, hl0, hc0⟩
  refine ⟨l, h3, fun m hm => ?_⟩
  rcases hm with hm | ⟨hm, hlt⟩
  · exact hmin m (by omega)
  · by_contra h0
    exact absurd (h4 m ⟨by omega, h0⟩) (not_le.2 hlt)

theorem isCone_cone [Finite V] (c : Ω → V) : IsCone (Col c) (cone c) where
  sub := fun _ h => h.1
  mul := by
    rintro f ⟨hf, l, h1, h2⟩ g ⟨hg, m, h3, h4⟩
    rcases bef_tri l m with h | h | h
    · exact mul_aux hf hg h2 (fun k hk => h4 k (hk.trans h)) (by rw [h4 l h]; simpa using h1)
    · subst h; exact mul_aux hf hg h2 h4 (add_pos h1 h3)
    · exact mul_aux hf hg (fun k hk => h2 k (hk.trans h)) h4 (by rw [h2 m h]; simpa using h3)
  conj := by
    rintro u hu f ⟨hf, l, h1, h2⟩
    have h3 := fun m hm => cf_conj hf u (n := l.length) (fun m hm => h2 m (Or.inl hm)) m hm
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hu hf) (Subgroup.inv_mem _ hu), l, ?_, ?_⟩
    · rwa [h3 l le_rfl]
    · intro m hm; rw [h3 m hm.le]; exact h2 m hm
  one := by
    rintro ⟨-, l, h, -⟩
    cases l with
    | nil => simp [cf] at h
    | cons a t => simp [cf, one_cons] at h
  tri := by
    intro f hf
    by_cases h : f = 1
    · exact Or.inr (Or.inl h)
    obtain ⟨l, h1, h2⟩ := exists_first hf h
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · refine Or.inr (Or.inr ⟨Subgroup.inv_mem _ hf, l, ?_, fun m hm => ?_⟩)
      · rw [cf_inv hf l fun m hm => h2 m (Or.inl hm)]; linarith
      · rw [cf_inv hf m fun k hk => h2 k (Or.inl (lt_of_lt_of_le hk hm.le)), h2 m hm, neg_zero]
    · exact Or.inl ⟨hf, l, h3, h2⟩

end

/-- Lemma 4 (Magnus order). -/
theorem lemma4 : Lemma4 := by
  intro Ω V _ _ c
  refine ⟨cone c, isCone_cone c, ?_⟩
  rintro s t hst f ⟨hf, l, h1, h2⟩
  have key : ∀ m : List Ω, cf c (fun v => FreeGroup.map s (f (t.symm v))) (m.map s) = cf c f m := by
    intro m
    cases m with
    | nil => rfl
    | cons a m =>
      change mu (FreeGroup.map s (f (t.symm (c (s a))))) ((a :: m).map s) = _
      rw [mu_map _ s.injective, hst, Equiv.symm_apply_apply]; rfl
  refine ⟨fun v => ?_, l.map s, by rwa [key], fun m hm => ?_⟩
  · have h3 := Subgroup.mem_map_of_mem (FreeGroup.map s) (hf (t.symm v))
    rw [MonoidHom.map_closure] at h3
    refine Subgroup.closure_mono ?_ h3
    rintro _ ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
    refine ⟨s ω, ?_, by simp⟩
    have : c ω = t.symm v := hω
    simp [hst, this]
  · have h4 : m = (m.map s.symm).map s := by simp [Function.comp_def]
    rw [h4, key]
    apply h2
    rcases hm with hm | ⟨hm, h5⟩
    · exact Or.inl (by simpa using hm)
    · refine Or.inr ⟨by simpa using hm, ?_⟩
      have := List.map_lt (f := s.symm) (fun _ _ h => s.symm.strictMono h) h5
      simpa [Function.comp_def] using this

#print axioms lemma4

end BIWB7

-- fg/BIWB7/FreeConj.lean


/-! In `P * ⟨x⟩` the conjugates `p x p⁻¹` are free and meet `P` trivially. -/
namespace BIWB7

theorem freeConj : FreeConj := by
  intro P _ w p h
  let φ : P →* MulAut (FreeGroup P) :=
    { toFun := fun q => FreeGroup.freeGroupCongr (Equiv.mulLeft q)
      map_one' := by
        apply MulEquiv.toMonoidHom_injective
        apply FreeGroup.ext_hom
        intro a
        simp
      map_mul' := fun q r => by
        apply MulEquiv.toMonoidHom_injective
        apply FreeGroup.ext_hom
        intro a
        simp [mul_assoc] }
  have hφ : ∀ q : P, φ q (FreeGroup.of 1) = FreeGroup.of q := fun q => by
    simp [φ]
  let Φ : Monoid.Coprod P (Multiplicative ℤ) →* FreeGroup P ⋊[φ] P :=
    Monoid.Coprod.lift SemidirectProduct.inr
      (zpowersHom _ (SemidirectProduct.inl (FreeGroup.of 1)))
  have hΦ : Φ.comp (FreeGroup.lift (fun q : P => (Monoid.Coprod.inl q *
        Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) *
        (Monoid.Coprod.inl q)⁻¹ : Monoid.Coprod P (Multiplicative ℤ))))
      = SemidirectProduct.inl := by
    apply FreeGroup.ext_hom
    intro q
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, ← hφ q, SemidirectProduct.inl_aut]
    simp [Φ]
  have h1 := congrArg Φ h
  rw [map_mul, map_one Φ, ← MonoidHom.comp_apply, hΦ] at h1
  have h2 : Φ (Monoid.Coprod.inl p) = SemidirectProduct.inr p := by simp [Φ]
  rw [h2] at h1
  constructor
  · have := congrArg SemidirectProduct.left h1
    simpa using this
  · have := congrArg SemidirectProduct.right h1
    simpa using this

end BIWB7

#print axioms BIWB7.freeConj

-- fg/BIWB7/Lemma1.lean


/-! Lemma 1 from its density half: build `a` as a limit of successive approximations. -/
namespace BIWB7

variable {d : ℕ → ℕ}

theorem agree_refl (m : ℕ) (a : A d) : AgreeTo m a a := fun _ => Pref.refl _ _

theorem agree_mono {m n : ℕ} (h : m ≤ n) {a b : A d} (hab : AgreeTo n a b) : AgreeTo m a b :=
  fun x => (hab x).mono h

theorem agree_trans {m : ℕ} {a b c : A d} (h : AgreeTo m a b) (h' : AgreeTo m b c) :
    AgreeTo m a c := fun x => (h x).trans (h' x)

theorem agree_mul {m : ℕ} {a b c e : A d} (h : AgreeTo m a b) (h' : AgreeTo m c e) :
    AgreeTo m (a * c) (b * e) := fun x => by
  simp only [mul_app]
  exact (h (c x)).trans ((app_pref b).2 (h' x))

theorem agree_inv {m : ℕ} {a b : A d} (h : AgreeTo m a b) : AgreeTo m a⁻¹ b⁻¹ := fun x => by
  have h1 := h (a⁻¹ x)
  rw [app_inv_self] at h1
  apply (app_pref b).1
  rw [app_inv_self]
  exact h1.symm

theorem agree_eval {m : ℕ} {a b : A d} (h : AgreeTo m a b) (P : Subgroup (A d))
    (w : Monoid.Coprod P (Multiplicative ℤ)) : AgreeTo m (evalAt P a w) (evalAt P b w) := by
  induction w using Monoid.Coprod.induction_on with
  | inl p => simp only [evalAt, Monoid.Coprod.lift_apply_inl]; exact agree_refl _ _
  | inr k =>
    simp only [evalAt, Monoid.Coprod.lift_apply_inr, zpowersHom_apply]
    have hn : ∀ j : ℕ, AgreeTo m (a ^ j) (b ^ j) := by
      intro j
      induction j with
      | zero => simpa using agree_refl m (1 : A d)
      | succ j ih => rw [pow_succ, pow_succ]; exact agree_mul ih h
    obtain ⟨j, hj | hj⟩ := Int.eq_nat_or_neg k.toAdd
    · rw [hj, zpow_natCast, zpow_natCast]; exact hn j
    · rw [hj, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]; exact agree_inv (hn j)
  | mul u v hu hv => rw [map_mul, map_mul]; exact agree_mul hu hv

theorem open_not_fixes {P : Subgroup (A d)} {a : A d} {w : Monoid.Coprod P (Multiplicative ℤ)}
    {m : ℕ} {z : X d} (h : ¬ Fixes (evalAt P a w) m z) :
    ∃ M, ∀ b, AgreeTo M a b → ¬ Fixes (evalAt P b w) m z := by
  simp only [Fixes, not_forall] at h
  obtain ⟨x, hx, hne⟩ := h
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  refine ⟨k + 1, fun b hab hf => hk ?_⟩
  have := agree_eval hab P w x k k.lt_succ_self
  rwa [hf x hx] at this

theorem limit (s : ℕ → A d) (L : ℕ → ℕ) (hL : Monotone L) (hk : ∀ k, k ≤ L k)
    (hs : ∀ k, AgreeTo (L k) (s k) (s (k + 1))) :
    ∃ b : A d, ∀ k, AgreeTo (L k) (s k) b := by
  have hchain : ∀ k j, k ≤ j → AgreeTo (L k) (s k) (s j) := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact agree_refl _ _
    | succ j hkj ih => exact agree_trans ih (agree_mono (hL hkj) (hs j))
  have hlt : ∀ i, i < L (i + 1) := fun i => lt_of_lt_of_le i.lt_succ_self (hk _)
  have hstab : ∀ (t : ℕ → A d), (∀ k j, k ≤ j → AgreeTo (L k) (t k) (t j)) →
      ∀ k x, Pref (L k) (t k x) (fun i => t (i + 1) x i) := by
    intro t ht k x i hi
    have h1 := ht k (max k (i + 1)) (le_max_left _ _) x i hi
    have h2 := ht (i + 1) (max k (i + 1)) (le_max_right _ _) x i (hlt i)
    exact h1.trans h2.symm
  let f : X d → X d := fun x i => s (i + 1) x i
  let g : X d → X d := fun x i => (s (i + 1))⁻¹ x i
  have hf : ∀ k x, Pref (L k) (s k x) (f x) := hstab s hchain
  have hg : ∀ k x, Pref (L k) ((s k)⁻¹ x) (g x) :=
    hstab (fun k => (s k)⁻¹) (fun k j h => agree_inv (hchain k j h))
  have fg : ∀ x, f (g x) = x := by
    intro x
    funext i
    have h1 := (app_pref (s (i + 1))).2 (hg (i + 1) x)
    rw [app_inv_self] at h1
    exact (h1 i (hlt i)).symm
  have gf : ∀ x, g (f x) = x := by
    intro x
    funext i
    have h1 := (app_pref (s (i + 1))⁻¹).2 (hf (i + 1) x)
    rw [inv_app_self] at h1
    exact (h1 i (hlt i)).symm
  have hmem : (⟨f, g, gf, fg⟩ : Equiv.Perm (X d)) ∈ A d := by
    intro n x y
    have hx := (hf n x).mono (hk n)
    have hy := (hf n y).mono (hk n)
    change Pref n (f x) (f y) ↔ Pref n x y
    refine Iff.trans ?_ (app_pref (s n))
    exact ⟨fun h => hx.trans (h.trans hy.symm), fun h => hx.symm.trans (h.trans hy)⟩
  exact ⟨⟨_, hmem⟩, fun k x => hf k x⟩

/-- Some element of `H n v` adds `1` to coordinate `n` on the rays through (`v`, `n`). -/
theorem exists_start (hd : ∀ n, 2 ≤ d n) (n : ℕ) (v : X d) :
    ∃ a ∈ H n v, ∀ x, Pref n v x → ((a x) n).val = ((x n).val + 1) % d n := by
  classical
  have he : ∃ e : Equiv.Perm (Fin (d n)), ∀ i, (e i).val = (i + 1) % d n := by
    have : ∀ m, 2 ≤ m → ∃ e : Equiv.Perm (Fin m), ∀ i, (e i).val = (i + 1) % m := by
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      refine ⟨finRotate (k + 1), fun i => ?_⟩
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    exact this _ (hd n)
  obtain ⟨e, he⟩ := he
  let F : Equiv.Perm (Fin (d n)) → X d → X d := fun σ x =>
    if Pref n v x then Function.update x n (σ (x n)) else x
  have hlow : ∀ σ x, Pref n x (F σ x) := by
    intro σ x i hi
    simp only [F]
    split
    · rw [Function.update_of_ne (Nat.ne_of_lt hi)]
    · rfl
  have hiff : ∀ σ x, Pref n v (F σ x) ↔ Pref n v x := fun σ x =>
    ⟨fun h => h.trans (hlow σ x).symm, fun h => h.trans (hlow σ x)⟩
  have hin : ∀ σ x, Pref n v x → F σ x = Function.update x n (σ (x n)) := fun σ x h => if_pos h
  have hout : ∀ σ x, ¬ Pref n v x → F σ x = x := fun σ x h => if_neg h
  have hinv : ∀ σ τ : Equiv.Perm (Fin (d n)), (∀ i, τ (σ i) = i) → ∀ x, F τ (F σ x) = x := by
    intro σ τ h x
    by_cases hx : Pref n v x
    · rw [hin τ _ ((hiff σ x).2 hx), hin σ x hx]
      simp [h]
    · rw [hout σ x hx, hout τ x hx]
  let p : Equiv.Perm (X d) :=
    ⟨F e, F e.symm, hinv e e.symm e.symm_apply_apply, hinv e.symm e e.apply_symm_apply⟩
  have hmono : ∀ σ m x y, Pref m x y → Pref m (F σ x) (F σ y) := by
    intro σ m x y h i hi
    by_cases hin' : i < n
    · rw [← hlow σ x i hin', ← hlow σ y i hin']; exact h i hi
    have hxy : Pref n x y := h.mono (by omega)
    by_cases hx : Pref n v x
    · rw [hin σ x hx, hin σ y (hx.trans hxy)]
      by_cases hin2 : i = n
      · subst hin2; simp [h i hi]
      · have : i ≠ n := hin2
        rw [Function.update_of_ne this, Function.update_of_ne this]; exact h i hi
    · rw [hout σ x hx, hout σ y (fun hy => hx (hy.trans hxy.symm))]; exact h i hi
  have hmem : p ∈ A d := by
    intro m x y
    change Pref m (F e x) (F e y) ↔ Pref m x y
    refine ⟨fun h => ?_, hmono e m x y⟩
    have := hmono e.symm m _ _ h
    rwa [hinv e e.symm e.symm_apply_apply, hinv e e.symm e.symm_apply_apply] at this
  refine ⟨⟨p, hmem⟩, fun x hx => hout e x hx, fun x hx => ?_⟩
  change (F e x n).val = _
  rw [hin e x hx, Function.update_self, he]

theorem lemma1_of_density : Density → Lemma1 := by
  intro hD d hd n v P hP hPH hTF
  classical
  obtain ⟨a₀, ha₀, hadd⟩ := exists_start hd n v
  have : Countable (Monoid.Coprod P (Multiplicative ℤ)) := by
    have : Countable (FreeMonoid (P ⊕ Multiplicative ℤ)) :=
      inferInstanceAs (Countable (List (P ⊕ Multiplicative ℤ)))
    exact Function.Surjective.countable
      (f := (Monoid.Coprod.mk : FreeMonoid (P ⊕ Multiplicative ℤ) →* _))
      Monoid.Coprod.mk_surjective
  let T := Monoid.Coprod P (Multiplicative ℤ) × (Σ m : ℕ, ((i : Fin m) → Fin (d i)))
  have : Nonempty T := ⟨(1, ⟨0, fun i => i.elim0⟩)⟩
  obtain ⟨task, htask⟩ := exists_surjective_nat T
  let ray : (Σ m : ℕ, ((i : Fin m) → Fin (d i))) → X d := fun s i =>
    if h : i < s.1 then s.2 ⟨i, h⟩ else v i
  have step : ∀ (k : ℕ) (q : A d × ℕ), q.1 ∈ H n v → ∃ q' : A d × ℕ, q'.1 ∈ H n v ∧
      q.2 < q'.2 ∧ AgreeTo q.2 q.1 q'.1 ∧
      ((task k).1 ≠ 1 → n ≤ (task k).2.1 → Pref n v (ray (task k).2) →
        ∀ b, AgreeTo q'.2 q'.1 b →
          ¬ Fixes (evalAt P b (task k).1) (task k).2.1 (ray (task k).2)) := by
    intro k q hq
    by_cases hc : (task k).1 ≠ 1 ∧ n ≤ (task k).2.1 ∧ Pref n v (ray (task k).2)
    · obtain ⟨a', ha', hag, hnf⟩ :=
        hD d hd n v P hP hPH hTF _ hc.1 _ _ hc.2.1 hc.2.2 q.1 hq q.2
      obtain ⟨M, hM⟩ := open_not_fixes hnf
      exact ⟨(a', max q.2 M + 1), ha', Nat.lt_succ_of_le (le_max_left _ _), hag,
        fun _ _ _ b hb => hM b (agree_mono ((le_max_right q.2 M).trans (Nat.le_succ _)) hb)⟩
    · exact ⟨(q.1, q.2 + 1), hq, Nat.lt_succ_self _, agree_refl _ _,
        fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
  choose next hnext using step
  let seq : ℕ → {q : A d × ℕ // q.1 ∈ H n v} := fun k =>
    Nat.rec ⟨(a₀, n + 1), ha₀⟩ (fun k q => ⟨next k q.1 q.2, (hnext k q.1 q.2).1⟩) k
  let s : ℕ → A d := fun k => (seq k).1.1
  let L : ℕ → ℕ := fun k => (seq k).1.2
  have hLlt : ∀ k, L k < L (k + 1) := fun k => (hnext k (seq k).1 (seq k).2).2.1
  have hag : ∀ k, AgreeTo (L k) (s k) (s (k + 1)) := fun k => (hnext k (seq k).1 (seq k).2).2.2.1
  have hL : StrictMono L := strictMono_nat_of_lt_succ hLlt
  obtain ⟨b, hb⟩ := limit s L hL.monotone (fun k => hL.id_le k) hag
  refine ⟨b, ?_, ?_, ?_⟩
  · intro x hx
    funext i
    have h1 : s (i + 1) ∈ H n v := (seq (i + 1)).2
    have h2 := hb (i + 1) x i (lt_of_lt_of_le i.lt_succ_self (hL.id_le _))
    rw [← h2, h1 x hx]
  · intro x hx
    have h1 : Pref (n + 1) (a₀ x) (b x) := hb 0 x
    rw [← h1 n n.lt_succ_self]
    exact hadd x hx
  · intro w hw m z hm hz hfix
    obtain ⟨k, hk⟩ := htask (w, ⟨m, fun i => z i⟩)
    have hray : Pref m z (ray ⟨m, fun i => z i⟩) := by
      intro i hi
      simp [ray, hi]
    have h := (hnext k (seq k).1 (seq k).2).2.2.2
    rw [hk] at h
    exact h hw hm (hz.trans (hray.mono hm)) b (hb (k + 1))
      (fun x hx => hfix x (hray.trans hx))

end BIWB7

#print axioms BIWB7.lemma1_of_density

-- fg/BIWB7/StepA.lean


/-! # Induction step, part A: the coset space, its order, and the evaluation map `E` -/
namespace BIWB7
open Classical

variable {d : ℕ → ℕ}

/-- Vertices of level `n`. -/
abbrev Lv (d : ℕ → ℕ) (n : ℕ) : Type := (i : Fin n) → Fin (d i)

/-- The vertex of level `n` on the ray `x`. -/
def res (n : ℕ) (x : X d) : Lv d n := fun i => x i

/-- Some ray through a vertex. -/
noncomputable def ext (v : X d) {n : ℕ} (w : Lv d n) : X d :=
  fun i => if h : i < n then w ⟨i, h⟩ else v i

theorem res_eq {n : ℕ} {x y : X d} : res n x = res n y ↔ Pref n x y :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.2⟩

@[simp] theorem res_ext (v : X d) {n : ℕ} (w : Lv d n) : res n (ext v w) = w := by
  funext i; simp [res, ext]

/-- Action of an automorphism on level `n`. -/
noncomputable def tl (v : X d) (n : ℕ) (g : A d) : Equiv.Perm (Lv d n) where
  toFun w := res n (g (ext v w))
  invFun w := res n (g⁻¹ (ext v w))
  left_inv w := by
    have h : Pref n (ext v (res n (g (ext v w)))) (g (ext v w)) := res_eq.1 (res_ext _ _)
    have h2 := (app_pref g⁻¹).2 h
    rw [inv_app_self] at h2
    exact (res_eq.2 h2).trans (res_ext _ _)
  right_inv w := by
    have h : Pref n (ext v (res n (g⁻¹ (ext v w)))) (g⁻¹ (ext v w)) := res_eq.1 (res_ext _ _)
    have h2 := (app_pref g).2 h
    rw [app_inv_self] at h2
    exact (res_eq.2 h2).trans (res_ext _ _)

theorem tl_res (v : X d) (n : ℕ) (g : A d) (x : X d) : tl v n g (res n x) = res n (g x) :=
  res_eq.2 ((app_pref g).2 (res_eq.1 (res_ext _ _)))

theorem tl_symm_res (v : X d) (n : ℕ) (g : A d) (x : X d) :
    (tl v n g).symm (res n x) = res n (g⁻¹ x) := by
  rw [Equiv.symm_apply_eq, tl_res, app_inv_self]

theorem fix_comm {n : ℕ} {v : X d} {a g : A d} (ha : a ∈ H n v) (hg : Fixes g n v) :
    g * a = a * g := by
  ext1 z
  rw [mul_app, mul_app]
  by_cases hz : Pref n v z
  · rw [hg z hz]
    apply hg
    by_contra hc
    have h1 := ha _ hc
    rw [app_inj] at h1
    rw [h1] at hc; exact hc hz
  · have : ¬ Pref n v (g z) := by
      intro h2
      have h3 := hg _ h2
      rw [app_inj] at h3
      rw [h3] at h2; exact hz h2
    rw [ha z hz, ha _ this]

/-- The coset space `U / J`. -/
abbrev Om (U : Subgroup (A d)) (n : ℕ) (v : X d) : Type := ↥U ⧸ (fixer U n v).subgroupOf U

section order
variable {U : Subgroup (A d)} {n : ℕ} {v : X d}

theorem om_eq {x y : U} : (QuotientGroup.mk x : Om U n v) = QuotientGroup.mk y ↔
    ((x : A d)⁻¹ * y) ∈ fixer U n v := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]; rfl

def omLt (Q : Set (A d)) (a b : Om U n v) : Prop :=
  ∃ x y : U, QuotientGroup.mk x = a ∧ QuotientGroup.mk y = b ∧ ((x : A d)⁻¹ * y) ∈ Q

theorem omLt_mk {Q : Set (A d)} (hQ : IsRelCone U (fixer U n v) Q) {x y : U} :
    omLt Q (QuotientGroup.mk x : Om U n v) (QuotientGroup.mk y) ↔ ((x : A d)⁻¹ * y) ∈ Q := by
  constructor
  · rintro ⟨x', y', hx, hy, h⟩
    have hx := om_eq.1 hx.symm
    have hy := om_eq.1 hy
    have := hQ.right _ hy _ (hQ.left _ hx _ h)
    convert this using 1; group
  · exact fun h => ⟨x, y, rfl, rfl, h⟩

theorem omLt_sto {Q : Set (A d)} (hQ : IsRelCone U (fixer U n v) Q) :
    IsStrictTotalOrder (Om U n v) (omLt Q) where
  trichotomous a b := by
    induction a using QuotientGroup.induction_on with | _ x
    induction b using QuotientGroup.induction_on with | _ y
    rw [omLt_mk hQ, omLt_mk hQ, om_eq]
    intro h1 h2
    rcases hQ.tri _ (U.mul_mem (U.inv_mem x.2) y.2) with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd (by simpa using h) h2
  irrefl a := by
    induction a using QuotientGroup.induction_on with | _ x
    rw [omLt_mk hQ]; intro h
    exact hQ.disj _ h (by simp)
  trans a b c := by
    induction a using QuotientGroup.induction_on with | _ x
    induction b using QuotientGroup.induction_on with | _ y
    induction c using QuotientGroup.induction_on with | _ z
    rw [omLt_mk hQ, omLt_mk hQ, omLt_mk hQ]; intro h1 h2
    have := hQ.mul _ h1 _ h2
    convert this using 1; group

/-- The order on `U / J` given by the relative cone. -/
noncomputable abbrev omOrder {Q : Set (A d)} (hQ : IsRelCone U (fixer U n v) Q) :
    LinearOrder (Om U n v) :=
  haveI := omLt_sto hQ
  linearOrderOfSTO (omLt Q)

/-- Left translation on `U / J`. -/
def sl (u : U) : Equiv.Perm (Om U n v) := MulAction.toPerm u

theorem sl_mk (u x : U) : sl u (QuotientGroup.mk x : Om U n v) = QuotientGroup.mk (u * x) := rfl

theorem sl_lt {Q : Set (A d)} (hQ : IsRelCone U (fixer U n v) Q) (u : U) (a b : Om U n v) :
    omLt Q (sl u a) (sl u b) ↔ omLt Q a b := by
  induction a using QuotientGroup.induction_on with | _ x
  induction b using QuotientGroup.induction_on with | _ y
  rw [sl_mk, sl_mk, omLt_mk hQ, omLt_mk hQ]
  have : ((u * x : U) : A d)⁻¹ * ((u * y : U) : A d) = (x : A d)⁻¹ * y := by
    push_cast; group
  rw [this]

/-- The vertex `u v` of level `n` belonging to the coset `u J`. -/
def col : Om U n v → Lv d n := Quotient.lift (fun u : U => res n ((u : A d) v)) (by
  intro x y h
  have h : (QuotientGroup.mk x : Om U n v) = QuotientGroup.mk y := Quotient.sound h
  have h := (om_eq.1 h).2 v (Pref.refl _ _)
  rw [mul_app, inv_app_eq] at h
  exact congrArg _ h.symm)

theorem col_mk (u : U) : col (QuotientGroup.mk u : Om U n v) = res n ((u : A d) v) := rfl

theorem col_sl (u : U) (a : Om U n v) : col (sl u a) = tl v n (u : A d) (col a) := by
  induction a using QuotientGroup.induction_on with | _ x
  rw [sl_mk, col_mk, col_mk, tl_res]; rfl

/-- The conjugates `b_ω = u a u⁻¹`, `ω = u J`. -/
def bb (a : A d) (ha : a ∈ H n v) : Om U n v → A d :=
  Quotient.lift (fun u : U => (u : A d) * a * (u : A d)⁻¹) (by
    intro x y h
    have h : (QuotientGroup.mk x : Om U n v) = QuotientGroup.mk y := Quotient.sound h
    have h := (om_eq.1 h).2
    have hc : ((x : A d)⁻¹ * y) * a = a * ((x : A d)⁻¹ * y) := by
      exact fix_comm ha h
    calc (x : A d) * a * (x : A d)⁻¹
        = x * (a * ((x : A d)⁻¹ * y)) * (y : A d)⁻¹ := by group
      _ = x * (((x : A d)⁻¹ * y) * a) * (y : A d)⁻¹ := by rw [hc]
      _ = y * a * (y : A d)⁻¹ := by group)

theorem bb_mk (a : A d) (ha : a ∈ H n v) (u : U) :
    bb a ha (QuotientGroup.mk u : Om U n v) = (u : A d) * a * (u : A d)⁻¹ := rfl

/-- Evaluation of words in the `b_ω`. -/
def ev (a : A d) (ha : a ∈ H n v) : FreeGroup (Om U n v) →* A d := FreeGroup.lift (bb a ha)

theorem ev_sl (a : A d) (ha : a ∈ H n v) (u : U) (w : FreeGroup (Om U n v)) :
    ev a ha (FreeGroup.map (sl u) w) = u * ev a ha w * (u : A d)⁻¹ := by
  have : (ev a ha).comp (FreeGroup.map (sl u)) =
      ((MulAut.conj (u : A d)).toMonoidHom).comp (ev (U := U) a ha) := by
    ext1 ω
    induction ω using QuotientGroup.induction_on with | _ x
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, ev, FreeGroup.lift_apply_of, sl_mk, bb_mk,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    push_cast; group
  exact DFunLike.congr_fun this w

theorem H_pref {a : A d} (ha : a ∈ H n v) (x : X d) : Pref n (a x) x := by
  by_cases hx : Pref n v x
  · by_cases h : Pref n v (a x)
    · exact h.symm.trans hx
    · have := ha _ h
      rw [app_inj] at this
      rw [this]; exact Pref.refl _ _
  · rw [ha x hx]; exact Pref.refl _ _

theorem ev_pref (a : A d) (ha : a ∈ H n v) (w : FreeGroup (Om U n v)) (x : X d) :
    Pref n (ev a ha w x) x := by
  induction w using FreeGroup.induction_on generalizing x with
  | one => rw [map_one]; exact Pref.refl _ _
  | of ω =>
    induction ω using QuotientGroup.induction_on with | _ u
    rw [ev, FreeGroup.lift_apply_of, bb_mk, mul_app, mul_app]
    have := (app_pref (u : A d)).2 (H_pref ha ((u : A d)⁻¹ x))
    rwa [app_inv_self] at this
  | inv_of ω h =>
    rw [map_inv]
    have := h ((ev a ha (FreeGroup.of ω))⁻¹ x)
    rw [app_inv_self] at this
    exact this.symm
  | mul w w' h h' =>
    rw [map_mul, mul_app]; exact (h _).trans (h' _)

theorem ev_res (a : A d) (ha : a ∈ H n v) (w : FreeGroup (Om U n v)) (x : X d) :
    res n (ev a ha w x) = res n x := res_eq.2 (ev_pref a ha w x)

/-- The word `f w` acts on the subtree of the vertex `w`, simultaneously for all `w` of level `n`. -/
def EE (a : A d) (ha : a ∈ H n v) : (Lv d n → FreeGroup (Om U n v)) →* A d where
  toFun f := ⟨⟨fun x => ev a ha (f (res n x)) x, fun x => ev a ha (f (res n x))⁻¹ x,
      fun x => by simp only [ev_res]; rw [← mul_app, ← map_mul]; simp,
      fun x => by simp only [ev_res]; rw [← mul_app, ← map_mul]; simp⟩, by
    intro k x y
    change Pref k (ev a ha (f (res n x)) x) (ev a ha (f (res n y)) y) ↔ Pref k x y
    rcases le_total k n with hk | hk
    · have h1 := (ev_pref a ha (f (res n x)) x).mono hk
      have h2 := (ev_pref a ha (f (res n y)) y).mono hk
      exact ⟨fun h => h1.symm.trans (h.trans h2), fun h => h1.trans (h.trans h2.symm)⟩
    · constructor
      · intro h
        have h1 := ev_pref a ha (f (res n x)) x
        have h2 := ev_pref a ha (f (res n y)) y
        have h3 : res n x = res n y := res_eq.2 (h1.symm.trans ((h.mono hk).trans h2))
        rw [h3] at h
        exact (app_pref _).1 h
      · intro h
        rw [res_eq.2 (h.mono hk)]
        exact (app_pref _).2 h⟩
  map_one' := by ext1 x; change ev (U := U) a ha 1 x = x; rw [map_one]; rfl
  map_mul' f g := by
    ext1 x
    change ev a ha (f (res n x) * g (res n x)) x =
      ev a ha (f (res n (ev a ha (g (res n x)) x))) (ev a ha (g (res n x)) x)
    rw [ev_res, map_mul]; rfl

theorem EE_app (a : A d) (ha : a ∈ H n v) (f : Lv d n → FreeGroup (Om U n v)) (x : X d) :
    EE a ha f x = ev a ha (f (res n x)) x := rfl

theorem EE_res (a : A d) (ha : a ∈ H n v) (f : Lv d n → FreeGroup (Om U n v)) (x : X d) :
    Pref n (EE a ha f x) x := ev_pref _ _ _ _

/-- Conjugation by `u ∈ U` on families of words. -/
noncomputable def tw (u : U) (f : Lv d n → FreeGroup (Om U n v)) : Lv d n → FreeGroup (Om U n v) :=
  fun w => FreeGroup.map (sl u) (f ((tl v n (u : A d)).symm w))

theorem EE_tw (a : A d) (ha : a ∈ H n v) (u : U) (f : Lv d n → FreeGroup (Om U n v)) :
    EE a ha (tw u f) = u * EE a ha f * (u : A d)⁻¹ := by
  ext1 x
  rw [EE_app, tw, ev_sl, tl_symm_res]; rfl

theorem tw_mul (u : U) (f g : Lv d n → FreeGroup (Om U n v)) : tw u (f * g) = tw u f * tw u g := by
  funext w; simp [tw]

theorem tw_mem (u : U) {f : Lv d n → FreeGroup (Om U n v)} (hf : f ∈ Col (col (U := U) (n := n) (v := v))) :
    tw u f ∈ Col (col (U := U) (n := n) (v := v)) := by
  intro w
  have h := hf ((tl v n (u : A d)).symm w)
  have h2 := Subgroup.mem_map_of_mem (FreeGroup.map (sl u)) h
  rw [MonoidHom.map_closure] at h2
  refine Subgroup.closure_mono ?_ h2
  rintro _ ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
  refine ⟨sl u ω, ?_, by simp⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
  rw [col_sl, hω, Equiv.apply_symm_apply]

end order
end BIWB7

-- fg/BIWB7/StepB.lean


/-! # Induction step, part B: joint freeness on the subtree (Lemma 2 (b), (d), (e), key fact) -/
namespace BIWB7
open Classical

variable {d : ℕ → ℕ}

theorem stab_pref {g : A d} {n : ℕ} {v x : X d} (hg : Stab g n v) (hx : Pref n v x) :
    Pref n v (g x) := hg.trans ((app_pref g).2 hx)

/-- The automorphisms fixing the vertex (`v`, `n`). -/
def Stb (n : ℕ) (v : X d) : Subgroup (A d) where
  carrier := {g | Stab g n v}
  one_mem' := Pref.refl _ _
  mul_mem' := fun {f g} hf hg => (stab_pref (show Stab f n v from hf) hg : Pref n v (f (g v)))
  inv_mem' := fun {f} hf => by
    have h := (app_pref f⁻¹).2 hf
    rw [inv_app_self] at h; exact h.symm

theorem rho_aux {n : ℕ} {v : X d} {g : A d} (hg : Stab g n v) (k : ℕ) (x y : X d) :
    Pref k (if Pref n v x then g x else x) (if Pref n v y then g y else y) ↔ Pref k x y := by
  have mixed : ∀ x y : X d, Pref n v x → ¬ Pref n v y → (Pref k (g x) y ↔ Pref k x y) := by
    intro x y hx hy
    rcases le_total k n with hk | hk
    · have : Pref k (g x) x := ((stab_pref hg hx).symm.trans hx).mono hk
      exact ⟨fun h => this.symm.trans h, fun h => this.trans h⟩
    · exact ⟨fun h => absurd ((stab_pref hg hx).trans (h.mono hk)) hy,
        fun h => absurd (hx.trans (h.mono hk)) hy⟩
  split_ifs with hx hy hy
  · exact app_pref g
  · exact mixed x y hx hy
  · constructor
    · exact fun h => ((mixed y x hy hx).1 h.symm).symm
    · exact fun h => ((mixed y x hy hx).2 h.symm).symm
  · exact Iff.rfl

/-- Restriction to the subtree, extended by the identity. -/
noncomputable def rho (n : ℕ) (v : X d) : Stb n v →* A d where
  toFun g := ⟨⟨fun x => if Pref n v x then (g : A d) x else x,
      fun x => if Pref n v x then (g : A d)⁻¹ x else x,
      fun x => by
        by_cases hx : Pref n v x
        · simp [hx, stab_pref g.2 hx]
        · simp [hx],
      fun x => by
        by_cases hx : Pref n v x
        · have := stab_pref ((Stb n v).inv_mem g.2) hx
          change (if Pref n v (if Pref n v x then (g : A d)⁻¹ x else x) then
            (g : A d) (if Pref n v x then (g : A d)⁻¹ x else x) else
            (if Pref n v x then (g : A d)⁻¹ x else x)) = x
          rw [if_pos hx, if_pos this, app_inv_self]
        · simp [hx]⟩, rho_aux g.2⟩
  map_one' := by ext1 x; change (if _ then _ else _) = _; simp
  map_mul' f g := by
    ext1 x
    change (if _ then _ else _) = (if Pref n v (if _ then _ else _) then _ else _)
    by_cases hx : Pref n v x
    · simp [hx, stab_pref g.2 hx]
    · simp [hx]

theorem rho_in {n : ℕ} {v : X d} (g : Stb n v) {x : X d} (hx : Pref n v x) :
    rho n v g x = (g : A d) x := by
  change (if _ then _ else _) = _; rw [if_pos hx]

theorem rho_H {n : ℕ} {v : X d} (g : Stb n v) : rho n v g ∈ H n v := fun x hx => by
  change (if _ then _ else _) = _; rw [if_neg hx]

/-- `P_n`: the action of the stabiliser of the vertex in `U` on the subtree. -/
noncomputable def PP (U : Subgroup (A d)) (n : ℕ) (v : X d) : Subgroup (A d) :=
  (U.subgroupOf (Stb n v)).map (rho n v)

theorem rho_PP {U : Subgroup (A d)} {n : ℕ} {v : X d} {g : A d} (hU : g ∈ U) (h : Stab g n v) :
    rho n v ⟨g, h⟩ ∈ PP U n v := ⟨⟨g, h⟩, by simpa [Subgroup.mem_subgroupOf] using hU, rfl⟩

theorem PP_le {U : Subgroup (A d)} {n : ℕ} {v : X d} : PP U n v ≤ H n v := by
  rintro _ ⟨g, _, rfl⟩; exact rho_H g

theorem PP_countable {U : Subgroup (A d)} {n : ℕ} {v : X d} (h : Countable U) :
    Countable (PP U n v) := by
  let f : {u : U // Stab (u : A d) n v} → PP U n v := fun u => ⟨_, rho_PP u.1.2 u.2⟩
  refine Function.Surjective.countable (f := f) ?_
  rintro ⟨_, ⟨g, hg⟩, hU, rfl⟩
  exact ⟨⟨⟨g, by simpa [Subgroup.mem_subgroupOf] using hU⟩, hg⟩, rfl⟩

theorem PP_TF {v : X d} {n : ℕ} {U : Subgroup (A d)} {C Q : Set (A d)} (S : Stage v n U C Q) :
    TF (PP U n v) n v := by
  rintro _ ⟨⟨g, hg⟩, hU, rfl⟩ m z hm hz hf
  have hU : g ∈ U := by simpa [Subgroup.mem_subgroupOf] using hU
  have : Fixes g m z := fun x hx => by
    have h := hf x hx
    rwa [rho_in _ (hz.trans (hx.mono hm))] at h
  have h2 := S.tf g hU hg m z hm hz this
  ext1 x
  by_cases hx : Pref n v x
  · rw [rho_in _ hx]; exact h2 x hx
  · exact rho_H _ x hx

theorem map_inj_closure {α β : Type} {S : Set α} {θ : α → β} (h : Set.InjOn θ S) {w : FreeGroup α}
    (hw : w ∈ Subgroup.closure (FreeGroup.of '' S)) (h1 : FreeGroup.map θ w = 1) : w = 1 := by
  have : S = Set.range (Subtype.val : S → α) := by simp
  rw [this, ← FreeGroup.range_map] at hw
  obtain ⟨w', rfl⟩ := hw
  rw [FreeGroup.map.comp] at h1
  have hi : Function.Injective (θ ∘ (Subtype.val : S → α)) := h.injective
  rw [FreeGroup.map_injective hi (h1.trans (map_one _).symm), map_one]

/-- The property of `a` used from now on. -/
def KProp {U : Subgroup (A d)} {n : ℕ} {v : X d} (a : A d) (ha : a ∈ H n v) : Prop :=
  ∀ w ∈ Subgroup.closure (FreeGroup.of '' ((col : Om U n v → Lv d n) ⁻¹' {res n v})), ∀ u : U,
    Stab (u : A d) n v → ∀ m z, n ≤ m → Pref n v z → Fixes (ev a ha w * (u : A d)) m z →
      w = 1 ∧ (u : A d) ∈ fixer U n v

theorem keyK (hF : FreeConj) {U : Subgroup (A d)} {n : ℕ} {v : X d} (a : A d) (ha : a ∈ H n v)
    (hw : ∀ w : Monoid.Coprod (PP U n v) (Multiplicative ℤ), w ≠ 1 →
      ∀ m z, n ≤ m → Pref n v z → ¬ Fixes (evalAt (PP U n v) a w) m z) :
    KProp (U := U) a ha := by
  let P := PP U n v
  let cj : P → Monoid.Coprod P (Multiplicative ℤ) := fun q =>
    Monoid.Coprod.inl q * Monoid.Coprod.inr (Multiplicative.ofAdd 1) * (Monoid.Coprod.inl q)⁻¹
  have hcj : ∀ q : P, evalAt P a (cj q) = q * a * (q : A d)⁻¹ := by
    intro q; simp [cj, evalAt, zpowersHom_apply]
  let θ : Om U n v → P := fun ω =>
    if h : Stab (ω.out : A d) n v then ⟨rho n v ⟨_, h⟩, rho_PP ω.out.2 h⟩ else 1
  have hout : ∀ ω : Om U n v, (QuotientGroup.mk ω.out : Om U n v) = ω := fun ω => Quotient.out_eq' ω
  have hst : ∀ ω : Om U n v, col ω = res n v → Stab (ω.out : A d) n v := by
    intro ω h
    rw [← hout ω, col_mk] at h
    exact (res_eq.1 h).symm
  have hθ : ∀ ω (h : col ω = res n v), ((θ ω : P) : A d) = rho n v ⟨_, hst ω h⟩ := by
    intro ω h; simp only [θ]; rw [dif_pos (hst ω h)]
  have hb : ∀ ω, col ω = res n v → bb a ha ω = evalAt P a (cj (θ ω)) := by
    intro ω h
    rw [hcj, hθ ω h]
    conv_lhs => rw [← hout ω, bb_mk]
    set g : A d := (ω.out : A d) with hg
    set r : A d := rho n v ⟨g, hst ω h⟩ with hr
    have hfix : Fixes (r⁻¹ * g) n v := by
      intro x hx
      rw [mul_app, inv_app_eq, hr, rho_in _ hx]
    have hc := fix_comm ha hfix
    calc g * a * g⁻¹ = r * ((r⁻¹ * g) * a) * g⁻¹ := by group
      _ = r * (a * (r⁻¹ * g)) * g⁻¹ := by rw [hc]
      _ = r * a * r⁻¹ := by group
  have hinj : Set.InjOn θ ((col : Om U n v → Lv d n) ⁻¹' {res n v}) := by
    intro ω h ω' h' e
    have e := congrArg (Subtype.val) e
    rw [hθ ω h, hθ ω' h'] at e
    rw [← hout ω, ← hout ω', om_eq]
    refine ⟨U.mul_mem (U.inv_mem ω.out.2) ω'.out.2, fun x hx => ?_⟩
    rw [mul_app, inv_app_eq]
    have := congrArg (fun g : A d => g x) e
    simp only [rho_in _ hx] at this
    exact this.symm
  have hev : ∀ w ∈ Subgroup.closure (FreeGroup.of '' ((col : Om U n v → Lv d n) ⁻¹' {res n v})),
      ev a ha w = evalAt P a (FreeGroup.lift cj (FreeGroup.map θ w)) := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      rw [ev, FreeGroup.lift_apply_of, FreeGroup.map.of, FreeGroup.lift_apply_of]
      exact hb ω hω
    | one => simp
    | mul x y _ _ hx hy => simp only [map_mul, hx, hy]
    | inv x _ hx => simp only [map_inv, hx]
  intro w hwm u hu m z hm hz hf
  let p : P := ⟨rho n v ⟨u, hu⟩, rho_PP u.2 hu⟩
  have h1 : FreeGroup.lift cj (FreeGroup.map θ w) * Monoid.Coprod.inl p = 1 := by
    by_contra hne
    refine hw _ hne m z hm hz fun x hx => ?_
    have hx' : Pref n v x := hz.trans (hx.mono hm)
    have hp : evalAt P a (Monoid.Coprod.inl p) = rho n v ⟨u, hu⟩ := by simp [evalAt, p]
    rw [map_mul, hp, ← hev w hwm, mul_app, rho_in _ hx']
    exact hf x hx
  obtain ⟨h2, h3⟩ := hF P _ _ h1
  refine ⟨map_inj_closure hinj hwm h2, u.2, fun x hx => ?_⟩
  have := congrArg (fun q : P => (q : A d) x) h3
  simpa [p, rho_in _ hx] using this

end BIWB7

-- fg/BIWB7/StepC.lean


/-! # Induction step, part C: the new group, its cone and its relative cone -/
namespace BIWB7
open Classical

variable {d : ℕ → ℕ} {U : Subgroup (A d)} {n : ℕ} {v : X d}

/-- Families of words, the `w`-component using only letters of colour `w`. -/
abbrev CC (U : Subgroup (A d)) (n : ℕ) (v : X d) : Subgroup (Lv d n → FreeGroup (Om U n v)) :=
  Col (col (U := U) (n := n) (v := v))

theorem ev_inv_conj (a : A d) (ha : a ∈ H n v) (u : U) (f : Lv d n → FreeGroup (Om U n v)) :
    (u : A d) * EE a ha f = EE a ha (tw u f) * u := by rw [EE_tw]; group

theorem EE_mul_mul (a : A d) (ha : a ∈ H n v) (f g : Lv d n → FreeGroup (Om U n v)) (u k : U) :
    (EE a ha f * (u : A d)) * (EE a ha g * (k : A d)) = EE a ha (f * tw u g) * ((u * k : U) : A d) := by
  calc _ = EE a ha f * ((u : A d) * EE a ha g) * k := by group
    _ = _ := by rw [ev_inv_conj, map_mul]; push_cast; group

theorem EE_inv (a : A d) (ha : a ∈ H n v) (f : Lv d n → FreeGroup (Om U n v)) (u : U) :
    (EE a ha f * (u : A d))⁻¹ = EE a ha (tw u⁻¹ f⁻¹) * ((u⁻¹ : U) : A d) := by
  rw [EE_tw, map_inv]; push_cast; group

/-- `U_n = N_n U_{n-1}`. -/
def UU (U : Subgroup (A d)) (n : ℕ) (v : X d) (a : A d) (ha : a ∈ H n v) : Subgroup (A d) where
  carrier := {g | ∃ f ∈ CC U n v, ∃ u : U, g = EE a ha f * (u : A d)}
  one_mem' := ⟨1, Subgroup.one_mem _, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, u, rfl⟩ ⟨g, hg, k, rfl⟩
    exact ⟨_, Subgroup.mul_mem _ hf (tw_mem u hg), _, EE_mul_mul a ha f g u k⟩
  inv_mem' := by
    rintro _ ⟨f, hf, u, rfl⟩
    exact ⟨_, tw_mem _ (Subgroup.inv_mem _ hf), _, EE_inv a ha f u⟩

theorem mem_UU {a : A d} {ha : a ∈ H n v} {g : A d} :
    g ∈ UU U n v a ha ↔ ∃ f ∈ CC U n v, ∃ u : U, g = EE a ha f * u := Iff.rfl

theorem U_le_UU (a : A d) (ha : a ∈ H n v) : U ≤ UU U n v a ha :=
  fun u hu => ⟨1, Subgroup.one_mem _, ⟨u, hu⟩, by simp⟩

theorem a_mem_UU (a : A d) (ha : a ∈ H n v) : a ∈ UU U n v a ha := by
  refine ⟨Pi.mulSingle (res n v) (FreeGroup.of (QuotientGroup.mk (1 : U))), ?_, 1, ?_⟩
  · intro w
    by_cases h : w = res n v
    · subst h
      rw [Pi.mulSingle_eq_same]
      exact Subgroup.subset_closure ⟨_, by simp [col_mk], rfl⟩
    · rw [Pi.mulSingle_eq_of_ne h]; exact Subgroup.one_mem _
  · ext1 x
    rw [Subgroup.coe_one, mul_one, EE_app]
    by_cases h : res n x = res n v
    · rw [h, Pi.mulSingle_eq_same, ev, FreeGroup.lift_apply_of, bb_mk]; simp
    · rw [Pi.mulSingle_eq_of_ne h, map_one, ha x (fun hx => h (res_eq.2 hx.symm))]; rfl

theorem UU_countable (hU : Countable U) (a : A d) (ha : a ∈ H n v) : Countable (UU U n v a ha) := by
  have : Countable (Om U n v) := Quotient.countable
  let F : (Lv d n → FreeGroup (Om U n v)) × U → A d := fun p => EE a ha p.1 * p.2
  have : (UU U n v a ha : Set (A d)) ⊆ Set.range F := by
    rintro _ ⟨f, _, u, rfl⟩; exact ⟨(f, u), rfl⟩
  exact ((Set.countable_range F).mono this).to_subtype

theorem stab_EE {a : A d} {ha : a ∈ H n v} {f : Lv d n → FreeGroup (Om U n v)} {u : A d} :
    Stab (EE a ha f * (u : A d)) n v ↔ Stab u n v :=
  ⟨fun h => h.trans (EE_res a ha f _), fun h => h.trans (EE_res a ha f _).symm⟩

theorem keyK' {a : A d} {ha : a ∈ H n v} (hK : KProp (U := U) a ha)
    {f : Lv d n → FreeGroup (Om U n v)} (hf : f ∈ CC U n v) {u : U}
    (hs : Stab (EE a ha f * (u : A d)) n v) {m : ℕ} {z : X d} (hm : n ≤ m) (hz : Pref n v z)
    (hx : Fixes (EE a ha f * (u : A d)) m z) : f (res n v) = 1 ∧ (u : A d) ∈ fixer U n v := by
  have hu := stab_EE.1 hs
  refine hK _ (hf _) u hu m z hm hz fun x h => ?_
  have h1 := hx x h
  rw [mul_app, EE_app, ← res_eq.2 (stab_pref hu (hz.trans (h.mono hm)))] at h1
  exact h1

theorem tw_at (u : U) (f : Lv d n → FreeGroup (Om U n v)) (hu : Stab (u : A d) n v) :
    tw u f (res n v) = FreeGroup.map (sl u) (f (res n v)) := by
  have : (tl v n (u : A d)).symm (res n v) = res n v := by
    rw [Equiv.symm_apply_eq, tl_res]; exact res_eq.2 hu
  rw [tw, this]

theorem EE_unique {a : A d} {ha : a ∈ H n v} (hK : KProp (U := U) a ha)
    (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x))
    {f : Lv d n → FreeGroup (Om U n v)} (hf : f ∈ CC U n v) {u : U}
    (h : EE a ha f * (u : A d) = 1) : f = 1 ∧ u = 1 := by
  have key : ∀ x : X d, f (res n x) = 1 ∧ (u : A d) x = x := by
    intro x
    obtain ⟨g, hg, hgx⟩ := ht v x
    let g' : U := ⟨g, hg⟩
    have h1 : EE a ha (tw g'⁻¹ f) * ((g'⁻¹ * u * g' : U) : A d) = 1 := by
      rw [EE_tw]; push_cast
      calc _ = (g : A d)⁻¹ * (EE a ha f * (u : A d)) * g := by simp only [g']; group
        _ = 1 := by rw [h]; group
    have h2 := keyK' hK (tw_mem g'⁻¹ hf) (u := g'⁻¹ * u * g') (m := n) (z := v)
      (by rw [h1]; exact Pref.refl _ _) le_rfl (Pref.refl _ _) (by rw [h1]; exact fun _ _ => rfl)
    constructor
    · have h3 := h2.1
      have h4 : (tl v n ((g'⁻¹ : U) : A d)).symm (res n v) = res n x := by
        rw [tl_symm_res]; simp only [g', Subgroup.coe_inv, inv_inv]
        exact (res_eq.2 hgx).symm
      rw [tw, h4] at h3
      exact FreeGroup.map_injective (sl g'⁻¹).injective (h3.trans (map_one _).symm)
    · have h3 : g⁻¹ ((u : A d) (g (g⁻¹ x))) = g⁻¹ x := h2.2.2 (g⁻¹ x) (by
        have := (app_pref g⁻¹).2 hgx
        rw [inv_app_self] at this; exact this.symm)
      rw [app_inv_self] at h3
      exact (app_inj g⁻¹).1 h3
  constructor
  · funext w
    have := (key (ext v w)).1
    rwa [res_ext] at this
  · exact Subtype.ext (A.ext fun x => (key x).2)

theorem EE_inj {a : A d} {ha : a ∈ H n v} (hK : KProp (U := U) a ha)
    (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x))
    {f g : Lv d n → FreeGroup (Om U n v)} (hf : f ∈ CC U n v) (hg : g ∈ CC U n v) {u k : U}
    (h : EE a ha f * (u : A d) = EE a ha g * (k : A d)) : f = g ∧ u = k := by
  have h1 : EE a ha (g⁻¹ * f) * ((u * k⁻¹ : U) : A d) = 1 := by
    rw [map_mul, map_inv]; push_cast
    calc _ = (EE a ha g)⁻¹ * (EE a ha f * (u : A d)) * (k : A d)⁻¹ := by group
      _ = 1 := by rw [h]; group
  obtain ⟨h2, h3⟩ := EE_unique hK ht (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hf) h1
  exact ⟨(inv_mul_eq_one.1 h2).symm, mul_inv_eq_one.1 h3⟩

/-! ## The cone of the new group -/

/-- `C(U_n)`: positive image in `U_{n-1}`, or in `N_n` and positive there. -/
def C2 (C : Set (A d)) (a : A d) (ha : a ∈ H n v) (D : Set (Lv d n → FreeGroup (Om U n v))) :
    Set (A d) :=
  {g | ∃ f ∈ CC U n v, ∃ u : U, g = EE a ha f * (u : A d) ∧ ((u : A d) ∈ C ∨ u = 1 ∧ f ∈ D)}

theorem tw_one (f : Lv d n → FreeGroup (Om U n v)) : tw (1 : U) f = f := by
  funext w
  have h1 : (sl (1 : U) : Equiv.Perm (Om U n v)) = 1 := by ext ω; simp [sl]
  have h2 : (tl v n ((1 : U) : A d)).symm w = w := by
    rw [Equiv.symm_apply_eq]; simp [tl]
  rw [tw, h2, h1]; exact FreeGroup.map.id _

theorem C2_cone {C : Set (A d)} (hC : IsCone U C) {a : A d} {ha : a ∈ H n v}
    (hK : KProp (U := U) a ha) (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x))
    {D : Set (Lv d n → FreeGroup (Om U n v))} (hD : IsCone (CC U n v) D)
    (hDt : ∀ u : U, ∀ f ∈ D, tw u f ∈ D) : IsCone (UU U n v a ha) (C2 C a ha D) where
  sub := by rintro _ ⟨f, hf, u, rfl, _⟩; exact ⟨f, hf, u, rfl⟩
  mul := by
    rintro _ ⟨f, hf, u, rfl, h⟩ _ ⟨g, hg, k, rfl, h'⟩
    refine ⟨_, Subgroup.mul_mem _ hf (tw_mem u hg), _, EE_mul_mul a ha f g u k, ?_⟩
    rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
    · exact Or.inl (by push_cast; exact hC.mul _ h _ h')
    · exact Or.inl (by simpa using h)
    · exact Or.inl (by simpa using h')
    · exact Or.inr ⟨by simp, hD.mul _ h _ (hDt _ _ h')⟩
  conj := by
    rintro _ ⟨g, hg, k, rfl⟩ _ ⟨f, hf, u, rfl, h⟩
    have e : EE a ha g * (k : A d) * (EE a ha f * (u : A d)) * (EE a ha g * (k : A d))⁻¹ =
        EE a ha (g * tw k f * tw (k * u * k⁻¹) g⁻¹) * ((k * u * k⁻¹ : U) : A d) := by
      rw [map_mul, map_mul, EE_tw, EE_tw, map_inv]; push_cast; group
    refine ⟨_, Subgroup.mul_mem _ (Subgroup.mul_mem _ hg (tw_mem k hf))
      (tw_mem _ (Subgroup.inv_mem _ hg)), _, e, ?_⟩
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl (by push_cast; exact hC.conj _ k.2 _ h)
    · refine Or.inr ⟨by simp, ?_⟩
      have : k * 1 * k⁻¹ = (1 : U) := by simp
      rw [this, tw_one]
      exact hD.conj _ hg _ (hDt _ _ h)
  one := by
    rintro ⟨f, hf, u, h, h'⟩
    obtain ⟨rfl, rfl⟩ := EE_unique hK ht hf h.symm
    rcases h' with h' | ⟨_, h'⟩
    · exact hC.one (by simpa using h')
    · exact hD.one h'
  tri := by
    rintro _ ⟨f, hf, u, rfl⟩
    rcases hC.tri _ u.2 with h | h | h
    · exact Or.inl ⟨f, hf, u, rfl, Or.inl h⟩
    · have hu : u = 1 := Subtype.ext h
      subst hu
      rcases hD.tri f hf with h | h | h
      · exact Or.inl ⟨f, hf, 1, rfl, Or.inr ⟨rfl, h⟩⟩
      · subst h; exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr ⟨f⁻¹, Subgroup.inv_mem _ hf, 1, by simp, Or.inr ⟨rfl, h⟩⟩)
    · exact Or.inr (Or.inr ⟨_, tw_mem _ (Subgroup.inv_mem _ hf), _, EE_inv a ha f u,
        Or.inl (by simpa using h)⟩)

theorem C2_inter {C : Set (A d)} {a : A d} {ha : a ∈ H n v}
    (hK : KProp (U := U) a ha) (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x))
    {D : Set (Lv d n → FreeGroup (Om U n v))} (hD : IsCone (CC U n v) D) :
    ∀ u ∈ U, u ∈ C2 C a ha D ↔ u ∈ C := by
  intro u hu
  constructor
  · rintro ⟨f, hf, k, h, h'⟩
    have : EE a ha (1 : Lv d n → FreeGroup (Om U n v)) * ((⟨u, hu⟩ : U) : A d) = EE a ha f * k := by
      rw [map_one, one_mul]; exact h
    obtain ⟨rfl, rfl⟩ := EE_inj hK ht (Subgroup.one_mem _) hf this
    rcases h' with h' | ⟨_, h'⟩
    · exact h'
    · exact absurd h' hD.one
  · exact fun h => ⟨1, Subgroup.one_mem _, ⟨u, hu⟩, by simp, Or.inl h⟩

/-! ## The relative cone of the new group -/

/-- Positive elements of the `v`-component. -/
def D0 (D : Set (Lv d n → FreeGroup (Om U n v))) : Set (FreeGroup (Om U n v)) :=
  {w | Pi.mulSingle (res n v) w ∈ D}

def Q2 (Q : Set (A d)) (a : A d) (ha : a ∈ H n v) (D : Set (Lv d n → FreeGroup (Om U n v))) :
    Set (A d) :=
  {g | ∃ f ∈ CC U n v, ∃ u : U, g = EE a ha f * (u : A d) ∧
    ((u : A d) ∈ Q ∨ (u : A d) ∈ fixer U n v ∧ f (res n v) ∈ D0 D)}

theorem mulSingle_mem {w : FreeGroup (Om U n v)} (hw : w ∈ Subgroup.closure
    (FreeGroup.of '' ((col : Om U n v → Lv d n) ⁻¹' {res n v}))) :
    (Pi.mulSingle (res n v) w : Lv d n → FreeGroup (Om U n v)) ∈ CC U n v := by
  intro x
  by_cases h : x = res n v
  · subst h; rwa [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h]; exact Subgroup.one_mem _

theorem D0_map {D : Set (Lv d n → FreeGroup (Om U n v))} (hDt : ∀ u : U, ∀ f ∈ D, tw u f ∈ D)
    {u : U} (hu : Stab (u : A d) n v) {w : FreeGroup (Om U n v)} (hw : w ∈ D0 D) :
    FreeGroup.map (sl u) w ∈ D0 D := by
  have := hDt u _ hw
  refine (fun (e : (Pi.mulSingle (res n v) (FreeGroup.map (sl u) w) : Lv d n → FreeGroup (Om U n v)) =
      tw u (Pi.mulSingle (res n v) w)) => show Pi.mulSingle (res n v) _ ∈ D from e ▸ this) ?_
  funext x
  by_cases h : x = res n v
  · subst h; rw [tw_at u _ hu, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · have : (tl v n (u : A d)).symm x ≠ res n v := by
      rw [Ne, Equiv.symm_apply_eq, tl_res, ← res_eq.2 hu]; exact h
    rw [Pi.mulSingle_eq_of_ne h, tw, Pi.mulSingle_eq_of_ne this, map_one]

theorem fixer_stab {m : ℕ} (_hm : n ≤ m) {U : Subgroup (A d)} {g : A d} (h : g ∈ fixer U m v) :
    Stab g n v := by
  have := h.2 v (Pref.refl _ _)
  rw [Stab, this]; exact Pref.refl _ _

theorem mem_fixer2 {a : A d} {ha : a ∈ H n v} (hK : KProp (U := U) a ha)
    {f : Lv d n → FreeGroup (Om U n v)} (hf : f ∈ CC U n v) {u : U} :
    EE a ha f * (u : A d) ∈ fixer (UU U n v a ha) (n + 1) v ↔
      f (res n v) = 1 ∧ (u : A d) ∈ fixer U n v := by
  constructor
  · intro h
    exact keyK' hK hf (fixer_stab n.le_succ h) n.le_succ (Pref.refl _ _) h.2
  · rintro ⟨h1, h2⟩
    refine ⟨⟨f, hf, u, rfl⟩, fun x hx => ?_⟩
    have hx := hx.mono n.le_succ
    rw [mul_app, h2.2 x hx, EE_app, ← res_eq.2 hx, h1, map_one]; rfl

theorem Q2_rel {Q : Set (A d)} (hQ : IsRelCone U (fixer U n v) Q) {a : A d} {ha : a ∈ H n v}
    (hK : KProp (U := U) a ha) (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x))
    {D : Set (Lv d n → FreeGroup (Om U n v))} (hD : IsCone (CC U n v) D)
    (hDt : ∀ u : U, ∀ f ∈ D, tw u f ∈ D) :
    IsRelCone (UU U n v a ha) (fixer (UU U n v a ha) (n + 1) v) (Q2 Q a ha D) := by
  have hst : ∀ {u : A d}, u ∈ fixer U n v → Stab u n v := fun h => fixer_stab le_rfl h
  have hmul : ∀ x ∈ D0 D, ∀ y ∈ D0 D, x * y ∈ D0 D := by
    intro x hx y hy
    have := hD.mul _ hx _ hy
    rwa [← Pi.mulSingle_mul] at this
  constructor
  · rintro _ ⟨f, hf, u, rfl, _⟩; exact ⟨f, hf, u, rfl⟩
  · rintro _ ⟨f, hf, u, rfl, h⟩ _ ⟨g, hg, k, rfl, h'⟩
    refine ⟨_, Subgroup.mul_mem _ hf (tw_mem u hg), _, EE_mul_mul a ha f g u k, ?_⟩
    rcases h with h | ⟨h, h2⟩ <;> rcases h' with h' | ⟨h', h2'⟩
    · exact Or.inl (hQ.mul _ h _ h')
    · exact Or.inl (hQ.right _ h' _ h)
    · exact Or.inl (hQ.left _ h _ h')
    · refine Or.inr ⟨(fixer U n v).mul_mem h h', ?_⟩
      rw [Pi.mul_apply, tw_at u _ (hst h)]
      exact hmul _ h2 _ (D0_map hDt (hst h) h2')
  · rintro j hj _ ⟨g, hg, k, rfl, h'⟩
    obtain ⟨f, hf, u, rfl⟩ := hj.1
    obtain ⟨h2, h⟩ := (mem_fixer2 hK hf).1 hj
    refine ⟨_, Subgroup.mul_mem _ hf (tw_mem u hg), _, EE_mul_mul a ha f g u k, ?_⟩
    rcases h' with h' | ⟨h', h2'⟩
    · exact Or.inl (hQ.left _ h _ h')
    · refine Or.inr ⟨(fixer U n v).mul_mem h h', ?_⟩
      rw [Pi.mul_apply, tw_at u _ (hst h), h2, one_mul]
      exact D0_map hDt (hst h) h2'
  · rintro j hj _ ⟨f, hf, u, rfl, h⟩
    obtain ⟨g, hg, k, rfl⟩ := hj.1
    obtain ⟨h2', h'⟩ := (mem_fixer2 hK hg).1 hj
    refine ⟨_, Subgroup.mul_mem _ hf (tw_mem u hg), _, EE_mul_mul a ha f g u k, ?_⟩
    rcases h with h | ⟨h, h2⟩
    · exact Or.inl (hQ.right _ h' _ h)
    · refine Or.inr ⟨(fixer U n v).mul_mem h h', ?_⟩
      rw [Pi.mul_apply, tw_at u _ (hst h), h2', map_one, mul_one]
      exact h2
  · rintro _ ⟨f, hf, u, rfl, h⟩ hj
    obtain ⟨h2', h'⟩ := (mem_fixer2 hK hf).1 hj
    rcases h with h | ⟨h, h2⟩
    · exact hQ.disj _ h h'
    · rw [h2'] at h2
      apply hD.one
      have h3 : Pi.mulSingle (res n v) (1 : FreeGroup (Om U n v)) ∈ D := h2
      rwa [Pi.mulSingle_one] at h3
  · rintro _ ⟨f, hf, u, rfl⟩
    rcases hQ.tri _ u.2 with h | h | h
    · exact Or.inl ⟨f, hf, u, rfl, Or.inl h⟩
    · rcases hD.tri _ (mulSingle_mem (hf (res n v))) with h1 | h1 | h1
      · exact Or.inl ⟨f, hf, u, rfl, Or.inr ⟨h, h1⟩⟩
      · refine Or.inr (Or.inl ((mem_fixer2 hK hf).2 ⟨?_, h⟩))
        have := congrFun h1 (res n v)
        rwa [Pi.mulSingle_eq_same] at this
      · refine Or.inr (Or.inr ⟨_, tw_mem _ (Subgroup.inv_mem _ hf), _, EE_inv a ha f u, Or.inr ?_⟩)
        have h3 := (fixer U n v).inv_mem h
        refine ⟨h3, ?_⟩
        rw [tw_at u⁻¹ _ (hst h3)]
        refine D0_map hDt (hst h3) ?_
        rwa [← Pi.mulSingle_inv] at h1
    · exact Or.inr (Or.inr ⟨_, tw_mem _ (Subgroup.inv_mem _ hf), _, EE_inv a ha f u, Or.inl h⟩)

/-! ## Assembly -/

theorem step_of (h1 : Lemma1) (hF : FreeConj) (h4 : Lemma4) : StepStatement := by
  intro d hd v n U C Q S
  obtain ⟨a, ha, hcyc, hw⟩ := h1 d hd n v (PP U n v) (PP_countable S.countable) PP_le (PP_TF S)
  have hK : KProp (U := U) a ha := keyK hF a ha hw
  let _ : LinearOrder (Om U n v) := omOrder S.rel
  obtain ⟨D, hD, hDe⟩ := h4 (Om U n v) (Lv d n) col
  have hDt : ∀ u : U, ∀ f ∈ D, tw u f ∈ D := by
    intro u f hf
    let s : Om U n v ≃o Om U n v := StrictMono.orderIsoOfSurjective (sl u)
      (fun x y h => (sl_lt S.rel u x y).2 h) (sl u).surjective
    exact hDe s (tl v n (u : A d)) (fun ω => col_sl u ω) f hf
  refine ⟨UU U n v a ha, C2 C a ha D, Q2 Q a ha D,
    ⟨UU_countable S.countable a ha, ?_, ?_, C2_cone S.cone hK S.trans hD hDt,
      Q2_rel S.rel hK S.trans hD hDt⟩, U_le_UU a ha, C2_inter hK S.trans hD,
    a, a_mem_UU a ha, ?_, ha⟩
  · intro x y
    obtain ⟨g, hg, hgx⟩ := S.trans x v
    obtain ⟨k, hk, hky⟩ := S.trans y v
    have hpow : ∀ (j : ℕ) (z : X d), Pref n v z →
        Pref n v ((a ^ j) z) ∧ (((a ^ j) z) n).val = ((z n).val + j) % d n := by
      intro j
      induction j with
      | zero => intro z hz; exact ⟨hz, by simp [Nat.mod_eq_of_lt (z n).2]⟩
      | succ j ih =>
        intro z hz
        obtain ⟨i1, i2⟩ := ih z hz
        rw [pow_succ', mul_app]
        refine ⟨i1.trans (H_pref ha _).symm, ?_⟩
        rw [hcyc _ i1, i2, Nat.mod_add_mod, add_assoc]
    let j := ((k y) n).val + (d n - ((g x) n).val)
    obtain ⟨p1, p2⟩ := hpow j (g x) hgx
    refine ⟨k⁻¹ * a ^ j * g, Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.inv_mem _ (U_le_UU a ha hk)) (Subgroup.pow_mem _ (a_mem_UU a ha) _))
      (U_le_UU a ha hg), ?_⟩
    have : Pref (n + 1) (k y) ((a ^ j) (g x)) := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact (hky.symm.trans p1) i h
      · apply Fin.ext
        rw [p2]
        have h1 := ((g x) i).2
        have h2 := ((k y) i).2
        have : ((g x) i).val + j = ((k y) i).val + d i := by simp only [j]; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have h := (app_pref k⁻¹).2 this
    rwa [inv_app_self] at h
  · rintro _ ⟨f, hf, u, rfl⟩ hs m z hm hz hx
    have hs : Stab (EE a ha f * (u : A d)) n v := Pref.mono n.le_succ hs
    have := keyK' hK hf hs (n.le_succ.trans hm) (hz.mono n.le_succ) hx
    exact ((mem_fixer2 hK hf).2 this).2
  · rintro h
    refine hw (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) ?_ n v le_rfl (Pref.refl _ _) ?_
    · intro h
      have := congrArg (Monoid.Coprod.snd) h
      simp at this
    · intro x _
      simp [evalAt, h]

end BIWB7

-- fg/BIWB7/Bridge.lean



/-! The bridge from the ray model `A d` to the tree automorphisms `AutT d`. -/
namespace BIWB7

variable {d : ℕ → ℕ}

/-- Extend a vertex to a ray by zeros. -/
def ext0 (hd : ∀ n, 2 ≤ d n) {n : ℕ} (u : (i : Fin n) → Fin (d i)) : X d :=
  fun i => if h : i < n then u ⟨i, h⟩ else ⟨0, lt_of_lt_of_le two_pos (hd i)⟩

theorem ext0_of_lt (hd : ∀ n, 2 ≤ d n) {n i : ℕ} (u : (i : Fin n) → Fin (d i)) (h : i < n) :
    ext0 hd u i = u ⟨i, h⟩ := dif_pos h

theorem pref_ext0 (hd : ∀ n, 2 ≤ d n) (n : ℕ) (x : X d) :
    Pref n (ext0 hd (n := n) fun i => x i) x := fun _ hi => ext0_of_lt hd _ hi

/-- The vertex of level `n` on the ray `x`. -/
def vert (x : X d) (n : ℕ) : Vertex d := ⟨n, fun i => x i⟩

theorem vert_eq_iff {x y : X d} {n : ℕ} : vert x n = vert y n ↔ Pref n x y := by
  unfold vert
  constructor
  · intro h i hi
    injection h with _ h
    exact congrFun h ⟨i, hi⟩
  · intro h
    congr 1
    funext i
    exact h i i.2

theorem vert_ext0 (hd : ∀ n, 2 ≤ d n) (w : Vertex d) : vert (ext0 hd w.2) w.1 = w := by
  obtain ⟨n, u⟩ := w
  unfold vert
  congr 1
  funext i
  exact ext0_of_lt hd u i.2

theorem parent_vert (x : X d) (n : ℕ) : (vert x (n + 1)).parent = vert x n := rfl

/-- The action on vertices. -/
def act (hd : ∀ n, 2 ≤ d n) (g : A d) (w : Vertex d) : Vertex d := vert (g (ext0 hd w.2)) w.1

theorem act_vert (hd : ∀ n, 2 ≤ d n) (g : A d) (x : X d) (n : ℕ) :
    act hd g (vert x n) = vert (g x) n :=
  vert_eq_iff.2 ((app_pref g).2 (pref_ext0 hd n x))

theorem act_mul (hd : ∀ n, 2 ≤ d n) (g h : A d) (w : Vertex d) :
    act hd (g * h) w = act hd g (act hd h w) := by
  conv_rhs => rw [show act hd h w = vert (h (ext0 hd w.2)) w.1 from rfl, act_vert]
  rfl

theorem act_one (hd : ∀ n, 2 ≤ d n) (w : Vertex d) : act hd 1 w = w := vert_ext0 hd w

def perm (hd : ∀ n, 2 ≤ d n) (g : A d) : Equiv.Perm (Vertex d) where
  toFun := act hd g
  invFun := act hd g⁻¹
  left_inv w := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv w := by rw [← act_mul, mul_inv_cancel, act_one]

theorem perm_mem (hd : ∀ n, 2 ≤ d n) (g : A d) : perm hd g ∈ AutT d := by
  intro w
  change act hd g w.parent = (act hd g w).parent
  rw [← vert_ext0 hd w]
  generalize ext0 hd w.2 = x
  cases w.1 with
  | zero =>
    rw [show (vert x 0).parent = vert x 0 from rfl, act_vert]
    rfl
  | succ n => rw [parent_vert, act_vert, act_vert, parent_vert]

def β (hd : ∀ n, 2 ≤ d n) : A d →* AutT d where
  toFun g := ⟨perm hd g, perm_mem hd g⟩
  map_one' := Subtype.ext (Equiv.ext (act_one hd))
  map_mul' g h := Subtype.ext (Equiv.ext (act_mul hd g h))

theorem β_vert (hd : ∀ n, 2 ≤ d n) (g : A d) (x : X d) (n : ℕ) :
    (β hd g : Equiv.Perm (Vertex d)) (vert x n) = vert (g x) n := act_vert hd g x n

theorem β_injective (hd : ∀ n, 2 ≤ d n) : Function.Injective (β hd) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  refine A.ext fun x => Pref.eq fun n => ?_
  have := β_vert hd g x n
  rw [hg] at this
  exact vert_eq_iff.1 this.symm

end BIWB7

-- fg/BIWB7/Final.lean



namespace BIWB7

variable {d : ℕ → ℕ}

theorem parent_iter (x : X d) (m j : ℕ) : Vertex.parent^[j] (vert x (m + j)) = vert x m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ← Nat.add_assoc, parent_vert, ih]

/-- An automorphism supported below (`v`, `n`) fixes every vertex outside that subtree. -/
theorem β_supp (hd : ∀ n, 2 ≤ d n) {a : A d} {n : ℕ} {v : X d} (ha : Supp a n v)
    (w : Vertex d) (hw : ¬ (vert v n).InSubtree w) : (β hd a : Equiv.Perm (Vertex d)) w = w := by
  rw [← vert_ext0 hd w] at hw ⊢
  generalize ext0 hd w.2 = x at hw ⊢
  generalize w.1 = k at hw ⊢
  rw [β_vert, vert_eq_iff]
  by_cases hx : Pref n v x
  swap
  · rw [ha x hx]; exact Pref.refl _ _
  by_cases hk : n ≤ k
  · refine absurd ?_ hw
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨j, ?_⟩
    rw [parent_iter]
    exact vert_eq_iff.2 hx.symm
  have hkn : k ≤ n := by omega
  have hav : Pref n v (a v) := by
    by_contra h
    have h1 : a (a v) = a v := ha _ h
    rw [app_inj] at h1
    exact h (by rw [h1]; exact Pref.refl _ _)
  have h1 : Pref k (a x) (a v) := (app_pref a).2 (hx.symm.mono hkn)
  exact h1.trans ((hav.symm.mono hkn).trans (hx.mono hkn))

/-- The order of a positive cone. -/
theorem biorderable_of_cone {G : Type*} [Group G] (U : Subgroup G) (C : Set G) (h : IsCone U C) :
    Biorderable U := by
  classical
  let P : U → Prop := fun a => (a : G) ∈ C
  have mul : ∀ a b : U, P a → P b → P (a * b) := fun a b ha hb => h.mul _ ha _ hb
  have one : ¬ P 1 := h.one
  have tri : ∀ a : U, P a ∨ a = 1 ∨ P a⁻¹ := fun a => by
    rcases h.tri a a.2 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (Subtype.ext h1))
    · exact Or.inr (Or.inr h1)
  have conj : ∀ c a : U, P a → P (c * a * c⁻¹) := fun c a ha => h.conj _ c.2 _ ha
  have asymm : ∀ a b : U, P (a⁻¹ * b) → P (b⁻¹ * a) → False := fun a b h1 h2 => by
    have := mul _ _ h1 h2
    rw [show a⁻¹ * b * (b⁻¹ * a) = 1 by group] at this
    exact one this
  have irr : ∀ a : U, ¬ P (a⁻¹ * a) := fun a => by rw [inv_mul_cancel]; exact one
  have tr : ∀ a b c : U, P (a⁻¹ * b) → P (b⁻¹ * c) → P (a⁻¹ * c) := fun a b c h1 h2 => by
    have := mul _ _ h1 h2
    rwa [show a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c by group] at this
  let L : LinearOrder U :=
    { le := fun a b => a = b ∨ P (a⁻¹ * b)
      lt := fun a b => P (a⁻¹ * b)
      le_refl := fun a => Or.inl rfl
      le_trans := by
        rintro a b c (rfl | h1) (rfl | h2)
        · exact Or.inl rfl
        · exact Or.inr h2
        · exact Or.inr h1
        · exact Or.inr (tr _ _ _ h1 h2)
      lt_iff_le_not_ge := fun a b => by
        constructor
        · intro h1
          refine ⟨Or.inr h1, ?_⟩
          rintro (rfl | h2)
          · exact irr _ h1
          · exact asymm _ _ h1 h2
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd (Or.inl rfl) h2
          · exact h1
      le_antisymm := by
        rintro a b (rfl | h1) h2
        · rfl
        · rcases h2 with rfl | h2
          · rfl
          · exact (asymm _ _ h1 h2).elim
      le_total := fun a b => by
        rcases tri (a⁻¹ * b) with h1 | h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl (inv_mul_eq_one.1 h1))
        · rw [mul_inv_rev, inv_inv] at h1
          exact Or.inr (Or.inr h1)
      toDecidableLE := Classical.decRel _ }
  refine ⟨L, fun a b c hab => ?_⟩
  change P (a⁻¹ * b) at hab
  change P ((c * a)⁻¹ * (c * b)) ∧ P ((a * c)⁻¹ * (b * c))
  constructor
  · rwa [show (c * a)⁻¹ * (c * b) = a⁻¹ * b by group]
  · have := conj c⁻¹ _ hab
    rwa [show c⁻¹ * (a⁻¹ * b) * c⁻¹⁻¹ = (a * c)⁻¹ * (b * c) by group] at this

theorem biorderable_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (h : Biorderable G) :
    Biorderable H := by
  obtain ⟨L, hL⟩ := h
  let L' : LinearOrder H := LinearOrder.lift' e.symm e.symm.injective
  refine ⟨L', fun a b c hab => ?_⟩
  have := hL (e.symm a) (e.symm b) (e.symm c) hab
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul] at this
  exact this

/-- A stage of the induction, bundled. -/
structure St (v : X d) (n : ℕ) where
  U : Subgroup (A d)
  C : Set (A d)
  Q : Set (A d)
  h : Stage v n U C Q

theorem stage_zero (v : X d) : Stage v 0 ⊥ ∅ ∅ := by
  have hb : ∀ u ∈ (⊥ : Subgroup (A d)), u = 1 := fun u hu => Subgroup.mem_bot.1 hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · exact fun x y => ⟨1, Subgroup.one_mem _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · intro u hu _ _ _ _ _ _ x _
    rw [hb u hu]; rfl
  · exact ⟨Set.empty_subset _, fun _ h => h.elim, fun _ _ _ h => h.elim, id,
      fun u hu => Or.inr (Or.inl (hb u hu))⟩
  · refine ⟨Set.empty_subset _, fun _ h => h.elim, fun _ _ _ h => h.elim,
      fun _ _ _ h => h.elim, fun _ h => h.elim, fun u hu => Or.inr (Or.inl ?_)⟩
    rw [hb u hu]; exact Subgroup.one_mem _

theorem main_of_step : StepStatement → MainStatement := by
  intro step d hd
  let v : X d := fun i => ⟨0, lt_of_lt_of_le two_pos (hd i)⟩
  have nxt : ∀ n (s : St v n), ∃ t : St v (n + 1), s.U ≤ t.U ∧ (∀ u ∈ s.U, u ∈ t.C ↔ u ∈ s.C) ∧
      ∃ a ∈ t.U, a ≠ 1 ∧ Supp a n v := by
    intro n s
    obtain ⟨U', C', Q', h, h1, h2, h3⟩ := step d hd v n s.U s.C s.Q s.h
    exact ⟨⟨U', C', Q', h⟩, h1, h2, h3⟩
  choose f hU hC ha using nxt
  let s : ∀ n, St v n := fun n => Nat.rec ⟨⊥, ∅, ∅, stage_zero v⟩ f n
  have hs : ∀ n, s (n + 1) = f n (s n) := fun _ => rfl
  have monoU : Monotone fun n => (s n).U :=
    monotone_nat_of_le_succ fun n => by simp only [hs]; exact hU n (s n)
  have monoC : Monotone fun n => (s n).C :=
    monotone_nat_of_le_succ fun n x hx => by
      rw [hs]; exact (hC n (s n) x ((s n).h.cone.sub hx)).2 hx
  let G' : Subgroup (A d) := ⨆ n, (s n).U
  let C : Set (A d) := ⋃ n, (s n).C
  have memG : ∀ x, x ∈ G' ↔ ∃ n, x ∈ (s n).U := fun x =>
    Subgroup.mem_iSup_of_directed monoU.directed_le
  have leG : ∀ n, (s n).U ≤ G' := fun n => le_iSup (fun n => (s n).U) n
  have cone : IsCone G' C := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
      exact leG n ((s n).h.cone.sub hn)
    · intro x hx y hy
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
      exact Set.mem_iUnion.2 ⟨max m n, (s _).h.cone.mul _ (monoC (le_max_left m n) hm) _
        (monoC (le_max_right m n) hn)⟩
    · intro u hu x hx
      obtain ⟨m, hm⟩ := (memG u).1 hu
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨max m n, (s _).h.cone.conj _ (monoU (le_max_left m n) hm) _
        (monoC (le_max_right m n) hn)⟩
    · intro h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
      exact (s n).h.cone.one hn
    · intro u hu
      obtain ⟨n, hn⟩ := (memG u).1 hu
      rcases (s n).h.cone.tri u hn with h | h | h
      · exact Or.inl (Set.mem_iUnion.2 ⟨n, h⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Set.mem_iUnion.2 ⟨n, h⟩))
  have cnt : (G' : Set (A d)).Countable := by
    have : (G' : Set (A d)) = ⋃ n, ((s n).U : Set (A d)) := by
      ext x; simp [memG]
    rw [this]
    exact Set.countable_iUnion fun n => Set.countable_coe_iff.1 (s n).h.countable
  refine ⟨G'.map (β hd), ?_, ?_, ?_, ?_⟩
  · have : ((G'.map (β hd) : Subgroup (AutT d)) : Set (AutT d)).Countable := by
      rw [Subgroup.coe_map]; exact cnt.image _
    exact this.to_subtype
  · exact biorderable_of_equiv (G'.equivMapOfInjective (β hd) (β_injective hd))
      (biorderable_of_cone G' C cone)
  · intro p q hpq
    obtain ⟨n, u⟩ := p
    obtain ⟨m, u'⟩ := q
    change n = m at hpq
    subst hpq
    obtain ⟨g, hg, h⟩ := (s n).h.trans (ext0 hd u) (ext0 hd u')
    refine ⟨β hd g, Subgroup.mem_map_of_mem _ (leG n hg), ?_⟩
    rw [← vert_ext0 hd ⟨n, u⟩, ← vert_ext0 hd ⟨n, u'⟩, β_vert]
    exact vert_eq_iff.2 h.symm
  · intro n hbot
    obtain ⟨a, haU, ha1, hsupp⟩ := ha n (s n)
    have h1 : β hd a ∈ rist (G'.map (β hd)) (vert v n) :=
      ⟨Subgroup.mem_map_of_mem _ (leG (n + 1) haU), β_supp hd hsupp⟩
    have h2 : β hd a ∈ ristLevel (G'.map (β hd)) n :=
      le_iSup (fun w : {w : Vertex d // w.level = n} => rist (G'.map (β hd)) w.1)
        ⟨vert v n, rfl⟩ h1
    rw [hbot, Subgroup.mem_bot] at h2
    exact ha1 (β_injective hd (h2.trans (map_one _).symm))

end BIWB7

#print axioms BIWB7.main_of_step

-- fg/BIWB7/Main.lean







namespace BIWB7

/-- **Theorem.** Let `T` be the rooted tree in which every vertex of level `n` has the same finite
number `d n ≥ 2` of children. There is a countable, biorderable, weakly branch subgroup of `Aut T`. -/
theorem exists_biorderable_weaklyBranch (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ d n) :
    ∃ G : Subgroup (AutT d), Countable G ∧ Biorderable G ∧ WeaklyBranch G :=
  main_of_step (step_of (lemma1_of_density density) freeConj lemma4) d hd

/-- The binary tree, as a special case. -/
theorem exists_biorderable_weaklyBranch_binary :
    ∃ G : Subgroup (AutT fun _ => 2), Countable G ∧ Biorderable G ∧ WeaklyBranch G :=
  exists_biorderable_weaklyBranch _ fun _ => le_rfl

end BIWB7

#print axioms BIWB7.exists_biorderable_weaklyBranch
#print axioms BIWB7.exists_biorderable_weaklyBranch_binary

-- fg/BIWB7/Sanity.lean


/-! Sanity checks on the definitions of `Defs.lean`. -/
namespace BIWB7

variable {d : ℕ → ℕ}

theorem level_zero_unique (v w : Vertex d) (hv : v.level = 0) (hw : w.level = 0) : v = w := by
  obtain ⟨n, u⟩ := v
  obtain ⟨m, u'⟩ := w
  change n = 0 at hv
  change m = 0 at hw
  subst hv; subst hw
  congr 1
  funext i
  exact i.elim0

theorem level_parent (v : Vertex d) : v.parent.level = v.level - 1 := by
  obtain ⟨n, u⟩ := v
  cases n <;> rfl

/-- Elements of `AutT` fix the root. -/
theorem autT_root (f : AutT d) (v : Vertex d) (hv : v.level = 0) :
    ((f : Equiv.Perm (Vertex d)) v).level = 0 := by
  have h1 : v.parent = v := level_zero_unique _ _ (by rw [level_parent, hv]) hv
  have h2 := f.2 v
  rw [h1] at h2
  have h3 := congrArg Vertex.level h2
  rw [level_parent] at h3
  omega

/-- Elements of `AutT` preserve levels. -/
theorem autT_level (f : AutT d) (v : Vertex d) :
    ((f : Equiv.Perm (Vertex d)) v).level = v.level := by
  suffices H : ∀ n (v : Vertex d), v.level = n → ((f : Equiv.Perm (Vertex d)) v).level = n from
    H _ v rfl
  intro n
  induction n with
  | zero => exact fun v hv => autT_root f v hv
  | succ n ih =>
    intro v hv
    have h1 : v.parent.level = n := by rw [level_parent, hv]; rfl
    have h2 := congrArg Vertex.level (f.2 v)
    rw [ih _ h1, level_parent] at h2
    by_cases h0 : ((f : Equiv.Perm (Vertex d)) v).level = 0
    · have h3 := autT_root f⁻¹ _ h0
      rw [Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h3
      omega
    · omega

/-- The trivial subgroup is not level-transitive. -/
theorem not_levelTransitive_bot (h : 2 ≤ d 0) : ¬ LevelTransitive (⊥ : Subgroup (AutT d)) := by
  intro ht
  have h0 : ∀ i : Fin 1, 1 < d i := fun i => by
    have : (i : ℕ) = 0 := by omega
    rw [this]; omega
  obtain ⟨g, hg, he⟩ := ht ⟨1, fun i => ⟨0, by have := h0 i; omega⟩⟩ ⟨1, fun i => ⟨1, h0 i⟩⟩ rfl
  rw [Subgroup.mem_bot] at hg
  subst hg
  change (⟨1, _⟩ : Vertex d) = ⟨1, _⟩ at he
  injection he with _ he
  have := congrArg Fin.val (congrFun (eq_of_heq (heq_of_eq he)) 0)
  exact Nat.zero_ne_one this

/-- A coordinatewise permutation of rays is a tree automorphism. -/
def coordwise (σ : ∀ i, Equiv.Perm (Fin (d i))) : A d :=
  ⟨Equiv.piCongrRight σ, fun n x y => by
    constructor
    · exact fun h i hi => (σ i).injective (h i hi)
    · exact fun h i hi => congrArg (σ i) (h i hi)⟩

/-- The full group is level-transitive. -/
theorem levelTransitive_top (hd : ∀ n, 2 ≤ d n) : LevelTransitive (⊤ : Subgroup (AutT d)) := by
  intro p q hpq
  obtain ⟨n, u⟩ := p
  obtain ⟨m, u'⟩ := q
  change n = m at hpq
  subst hpq
  refine ⟨β hd (coordwise fun i => Equiv.swap (ext0 hd u i) (ext0 hd u' i)), trivial, ?_⟩
  rw [← vert_ext0 hd ⟨n, u⟩, ← vert_ext0 hd ⟨n, u'⟩, β_vert]
  refine vert_eq_iff.2 fun i _ => ?_
  exact Equiv.swap_apply_left _ _

theorem biorderable_int : Biorderable (Multiplicative ℤ) :=
  ⟨inferInstance, fun _ _ c h => ⟨mul_lt_mul_right h c, mul_lt_mul_left h c⟩⟩

theorem not_biorderable_of_involution {G : Type*} [Group G] (g : G) (h1 : g ≠ 1)
    (h2 : g ^ 2 = 1) : ¬ Biorderable G := by
  rintro ⟨L, hL⟩
  rw [pow_two] at h2
  rcases lt_or_gt_of_ne h1 with h | h
  · have := (hL g 1 g h).1
    rw [h2, mul_one] at this
    exact lt_asymm h this
  · have := (hL 1 g g h).1
    rw [h2, mul_one] at this
    exact lt_asymm h this

end BIWB7

#print axioms BIWB7.levelTransitive_top
#print axioms BIWB7.not_biorderable_of_involution

-- fg/BIWB7.lean



-- fg/FGBIWB/Odo.lean


/-! # The odometer: one automorphism that is transitive on every level -/
namespace FGBIWB
open BIWB7

variable {d : ℕ → ℕ}

/-- Number of vertices of level `r`. -/
def N (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => N d r * d r

theorem N_pos (hd : ∀ n, 2 ≤ d n) (r : ℕ) : 0 < N d r := by
  induction r with
  | zero => exact Nat.one_pos
  | succ r ih => exact Nat.mul_pos ih (lt_of_lt_of_le two_pos (hd r))

theorem lt_N (hd : ∀ n, 2 ≤ d n) (r : ℕ) : r < N d r := by
  induction r with
  | zero => exact Nat.one_pos
  | succ r ih =>
    have h1 : N d r * 2 ≤ N d r * d r := Nat.mul_le_mul_left _ (hd r)
    change r + 1 < N d r * d r
    omega

/-- The number of the vertex of level `r` on the ray `x`. -/
def V : ℕ → X d → ℕ
  | 0, _ => 0
  | r + 1, x => V r x + N d r * (x r).val

theorem V_lt (r : ℕ) (x : X d) : V r x < N d r := by
  induction r with
  | zero => exact Nat.one_pos
  | succ r ih =>
    have h1 : N d r * ((x r).val + 1) ≤ N d r * d r := Nat.mul_le_mul_left _ (x r).2
    change V r x + N d r * (x r).val < N d r * d r
    rw [Nat.mul_add] at h1
    omega

theorem V_congr {r : ℕ} {x y : X d} (h : Pref r x y) : V r x = V r y := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change V r x + _ = V r y + _
    rw [ih (h.mono r.le_succ), h r r.lt_succ_self]

theorem V_inj {r : ℕ} {x y : X d} (h : V r x = V r y) : Pref r x y := by
  induction r with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ r ih =>
    change V r x + N d r * (x r).val = V r y + N d r * (y r).val at h
    have hx := V_lt r x
    have hy := V_lt r y
    have h1 : V r x = V r y := by
      have := congrArg (· % N d r) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
    have h2 : (x r).val = (y r).val := by
      rw [h1] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
    · exact ih h1 i h3
    · exact Fin.ext h2

theorem V_modEq {r : ℕ} {x y : X d} : V r x ≡ V r y [MOD N d r] ↔ Pref r x y :=
  ⟨fun h => V_inj (by
    have := h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (V_lt r x), Nat.mod_eq_of_lt (V_lt r y)] at this),
   fun h => by rw [V_congr h]⟩

/-- Carry of `x + 1` into position `i`. -/
def cy (x : X d) : ℕ → ℕ
  | 0 => 1
  | i + 1 => ((x i).val + cy x i) / d i

/-- Borrow of `x - 1` out of position `i`. -/
def bw (x : X d) : ℕ → ℕ
  | 0 => 1
  | i + 1 => if (x i).val < bw x i then 1 else 0

theorem bw_le (x : X d) (i : ℕ) : bw x i ≤ 1 := by
  cases i with
  | zero => exact le_rfl
  | succ i => change (if _ then 1 else 0) ≤ 1; split <;> omega

def suc (hd : ∀ n, 2 ≤ d n) (x : X d) : X d := fun i =>
  ⟨((x i).val + cy x i) % d i, Nat.mod_lt _ (lt_of_lt_of_le two_pos (hd i))⟩

def prd (x : X d) : X d := fun i =>
  ⟨(x i).val + d i * bw x (i + 1) - bw x i, by
    have h1 := (x i).2
    have h2 := bw_le x i
    change _ + d i * (if (x i).val < bw x i then 1 else 0) - _ < _
    split <;> omega⟩

theorem V_suc (hd : ∀ n, 2 ≤ d n) (r : ℕ) (x : X d) :
    V r (suc hd x) + N d r * cy x r = V r x + 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h1 : ((x r).val + cy x r) % d r + d r * (((x r).val + cy x r) / d r) =
      (x r).val + cy x r := Nat.mod_add_div _ _
    change V r (suc hd x) + N d r * (((x r).val + cy x r) % d r) +
      N d r * d r * (((x r).val + cy x r) / d r) = V r x + N d r * (x r).val + 1
    have h2 := congrArg (N d r * ·) h1
    simp only [Nat.mul_add, ← Nat.mul_assoc] at h2
    omega

theorem V_prd (r : ℕ) (x : X d) : V r (prd x) + 1 = V r x + N d r * bw x r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h1 : ((x r).val + d r * bw x (r + 1) - bw x r) + bw x r =
        (x r).val + d r * bw x (r + 1) := by
      have h1 := (x r).2
      have h2 := bw_le x r
      change _ + d r * (if (x r).val < bw x r then 1 else 0) - _ + _ =
        _ + d r * (if (x r).val < bw x r then 1 else 0)
      split <;> omega
    change V r (prd x) + N d r * ((x r).val + d r * bw x (r + 1) - bw x r) + 1 =
      V r x + N d r * (x r).val + N d r * d r * bw x (r + 1)
    have h2 := congrArg (N d r * ·) h1
    simp only [Nat.mul_add, ← Nat.mul_assoc] at h2
    omega

theorem V_suc_mod (hd : ∀ n, 2 ≤ d n) (r : ℕ) (x : X d) :
    V r (suc hd x) ≡ V r x + 1 [MOD N d r] := by
  rw [← V_suc hd r x]
  simp [Nat.ModEq]

theorem V_prd_mod (r : ℕ) (x : X d) : V r (prd x) + 1 ≡ V r x [MOD N d r] := by
  rw [V_prd]
  simp [Nat.ModEq]

/-- The odometer. -/
def odo (hd : ∀ n, 2 ≤ d n) : A d :=
  ⟨⟨suc hd, prd, fun x => Pref.eq fun r => V_modEq.1 (Nat.ModEq.add_right_cancel' 1
        ((V_prd_mod r _).trans (V_suc_mod hd r x))),
      fun x => Pref.eq fun r => V_modEq.1 ((V_suc_mod hd r _).trans (V_prd_mod r x))⟩, by
    intro r x y
    change Pref r (suc hd x) (suc hd y) ↔ _
    rw [← V_modEq, ← V_modEq]
    constructor
    · intro h
      exact Nat.ModEq.add_right_cancel' 1
        ((V_suc_mod hd r x).symm.trans (h.trans (V_suc_mod hd r y)))
    · intro h
      exact (V_suc_mod hd r x).trans ((h.add_right 1).trans (V_suc_mod hd r y).symm)⟩

theorem V_pow (hd : ∀ n, 2 ≤ d n) (r j : ℕ) (x : X d) :
    V r ((odo hd ^ j) x) ≡ V r x + j [MOD N d r] := by
  induction j with
  | zero => exact Nat.ModEq.refl _
  | succ j ih =>
    rw [pow_succ', mul_app]
    exact (V_suc_mod hd r _).trans (ih.add_right 1)

/-- Transitivity on every level. -/
theorem odo_trans (hd : ∀ n, 2 ≤ d n) (r : ℕ) (x y : X d) : ∃ j : ℕ, Pref r y ((odo hd ^ j) x) := by
  refine ⟨N d r - V r x + V r y, V_modEq.1 (Nat.ModEq.symm ((V_pow hd r _ x).trans ?_))⟩
  have h := V_lt r x
  have : V r x + (N d r - V r x + V r y) = V r y + N d r := by omega
  rw [this]
  simp [Nat.ModEq]

/-- A non-zero power fixes no ray. -/
theorem odo_free (hd : ∀ n, 2 ≤ d n) (j : ℕ) (x : X d) (h : (odo hd ^ j) x = x) : j = 0 := by
  have h1 := V_pow hd j j x
  rw [h] at h1
  have h2 : 0 ≡ j [MOD N d j] := Nat.ModEq.add_left_cancel' (V j x) h1
  exact Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_zero_iff_dvd).1 h2.symm) (lt_N hd j)

/-- `t ^ N_k` keeps the first `k` digits and adds `1` to digit `k`. -/
theorem odo_shift (hd : ∀ n, 2 ≤ d n) (k : ℕ) (x : X d) :
    Pref k ((odo hd ^ N d k) x) x ∧
      (((odo hd ^ N d k) x) k).val = ((x k).val + 1) % d k := by
  have h1 : Pref k ((odo hd ^ N d k) x) x :=
    V_modEq.1 ((V_pow hd k _ x).trans (by simp [Nat.ModEq]))
  refine ⟨h1, ?_⟩
  have h2 := V_pow hd (k + 1) (N d k) x
  change V k _ + N d k * _ ≡ V k x + N d k * _ + N d k [MOD N d k * d k] at h2
  rw [V_congr h1, Nat.add_assoc, ← Nat.mul_succ] at h2
  have h3 := Nat.ModEq.mul_left_cancel' (N_pos hd k).ne' (Nat.ModEq.add_left_cancel' _ h2)
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (Fin.is_lt _)] at h3

end FGBIWB

-- fg/FGBIWB/Move.lean


/-! # Moving a stage to another vertex, and the stage of the odometer -/
namespace FGBIWB
open BIWB7

variable {d : ℕ → ℕ}

/-- `U` is transitive on every level. -/
def Trans (U : Subgroup (A d)) : Prop := ∀ (r : ℕ) (x y : X d), ∃ g ∈ U, Pref r y (g x)

/-- Almost topologically free from level `k` on, at every vertex. -/
theorem stage_tf {v : X d} {k : ℕ} {U : Subgroup (A d)} {C Q : Set (A d)} (S : Stage v k U C Q)
    {u : A d} (hu : u ∈ U) {m : ℕ} (hm : k ≤ m) {z : X d} (h : Fixes u m z) : Fixes u k z := by
  obtain ⟨s, hs, hsz⟩ := S.trans v z
  have e : ∀ x, (s⁻¹ * u * s) x = s⁻¹ (u (s x)) := fun _ => rfl
  have hv : Pref k v (s⁻¹ z) := by
    have := (app_pref s⁻¹).2 hsz
    rw [inv_app_self] at this; exact this.symm
  have h1 : Fixes (s⁻¹ * u * s) m (s⁻¹ z) := fun x hx => by
    have := (app_pref s).2 hx
    rw [app_inv_self] at this
    rw [e, h _ this, inv_app_self]
  have h2 : Stab (s⁻¹ * u * s) k v := by
    have h3 := (app_pref (s⁻¹ * u * s)).2 hv
    rw [h1 _ (Pref.refl _ _)] at h3
    exact hv.trans h3.symm
  have h3 := S.tf _ (U.mul_mem (U.mul_mem (U.inv_mem hs) hu) hs) h2 m _ hm hv h1
  intro x hx
  have h4 := (app_pref s⁻¹).2 hx
  have h5 := h3 _ (hv.trans h4)
  rw [e, app_inv_self, app_inj] at h5
  exact h5

/-- The move lemma: a stage at (`v`, `k`) gives one at every vertex (`w`, `m`) with `k ≤ m`. -/
theorem stage_move {v : X d} {k : ℕ} {U : Subgroup (A d)} {C Q : Set (A d)} (S : Stage v k U C Q)
    (hT : Trans U) {m : ℕ} (hm : k ≤ m) (w : X d) : ∃ Q', Stage w m U C Q' := by
  obtain ⟨s, hs, hsw⟩ := S.trans v w
  have hv : Pref k v (s⁻¹ w) := by
    have := (app_pref s⁻¹).2 hsw
    rw [inv_app_self] at this; exact this.symm
  have hcU : ∀ u ∈ U, s⁻¹ * u * s ∈ U := fun u hu => U.mul_mem (U.mul_mem (U.inv_mem hs) hu) hs
  have key : ∀ u ∈ U, (s⁻¹ * u * s ∈ fixer U k v ↔ u ∈ fixer U m w) := by
    intro u hu
    constructor
    · rintro ⟨_, h⟩
      refine ⟨hu, fun x hx => ?_⟩
      have h5 := h _ (hv.trans ((app_pref s⁻¹).2 (hx.mono hm)))
      change s⁻¹ (u (s (s⁻¹ x))) = _ at h5
      rwa [app_inv_self, app_inj] at h5
    · rintro ⟨_, h⟩
      have h := stage_tf S hu hm h
      refine ⟨hcU u hu, fun x hx => ?_⟩
      have h5 := h (s x) (hsw.trans ((app_pref s).2 hx))
      change s⁻¹ (u (s x)) = x
      rw [h5, inv_app_self]
  refine ⟨{g | s⁻¹ * g * s ∈ Q}, S.countable, hT m, ?_, S.cone, ?_⟩
  · intro u hu _ m' z hm' hz h x hx
    exact stage_tf S hu (hm.trans hm') h x ((hz.symm.trans hx).mono hm)
  · have mulc : ∀ x y : A d, s⁻¹ * (x * y) * s = (s⁻¹ * x * s) * (s⁻¹ * y * s) := by
      intro x y; group
    have back : ∀ x : A d, s⁻¹ * x * s ∈ U → x ∈ U := by
      intro x hx
      have := U.mul_mem (U.mul_mem hs hx) (U.inv_mem hs)
      rwa [show s * (s⁻¹ * x * s) * s⁻¹ = x by group] at this
    refine ⟨fun x hx => back x (S.rel.sub hx), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      change _ ∈ Q
      rw [mulc]; exact S.rel.mul _ hx _ hy
    · intro j hj x hx
      change _ ∈ Q
      rw [mulc]; exact S.rel.left _ ((key j hj.1).2 hj) _ hx
    · intro j hj x hx
      change _ ∈ Q
      rw [mulc]; exact S.rel.right _ ((key j hj.1).2 hj) _ hx
    · intro x hx hj
      exact S.rel.disj _ hx ((key x hj.1).2 hj)
    · intro u hu
      rcases S.rel.tri _ (hcU u hu) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ((key u hu).1 h))
      · refine Or.inr (Or.inr ?_)
        change _ ∈ Q
        rwa [show s⁻¹ * u⁻¹ * s = (s⁻¹ * u * s)⁻¹ by group]

/-- Integer powers of the odometer. -/
theorem odo_zfree (hd : ∀ n, 2 ≤ d n) (j : ℤ) (x : X d) (h : (odo hd ^ j) x = x) : j = 0 := by
  obtain ⟨i, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [zpow_natCast] at h
    rw [odo_free hd i x h]; rfl
  · rw [zpow_neg, zpow_natCast, inv_app_eq] at h
    rw [odo_free hd i x h.symm]; rfl

theorem trans_odo (hd : ∀ n, 2 ≤ d n) {U : Subgroup (A d)} (h : odo hd ∈ U) : Trans U := by
  intro r x y
  obtain ⟨j, hj⟩ := odo_trans hd r x y
  exact ⟨_, U.pow_mem h j, hj⟩

/-- The first stage: the infinite cyclic group generated by the odometer. -/
theorem stage_odo (hd : ∀ n, 2 ≤ d n) (v : X d) :
    ∃ C Q, Stage v 0 (Subgroup.zpowers (odo hd)) C Q := by
  let P : Set (A d) := {g | ∃ j : ℕ, 0 < j ∧ g = odo hd ^ j}
  have hj : ∀ j : ℕ, 0 < j → odo hd ^ j ≠ 1 := by
    intro j h0 h
    have := odo_free hd j v (by rw [h]; rfl)
    omega
  have tri : ∀ u ∈ Subgroup.zpowers (odo hd), u ∈ P ∨ u = 1 ∨ u⁻¹ ∈ P := by
    rintro _ ⟨j, rfl⟩
    change odo hd ^ j ∈ P ∨ odo hd ^ j = 1 ∨ (odo hd ^ j)⁻¹ ∈ P
    obtain ⟨i, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · rcases Nat.eq_zero_or_pos i with rfl | h
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inl ⟨i, h, by simp⟩
    · rcases Nat.eq_zero_or_pos i with rfl | h
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr ⟨i, h, by simp⟩)
  have sub : P ⊆ Subgroup.zpowers (odo hd) := by
    rintro _ ⟨j, _, rfl⟩; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) j
  have mul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, _, rfl⟩
    exact ⟨i + j, by omega, (pow_add _ _ _).symm⟩
  have fix : ∀ u ∈ Subgroup.zpowers (odo hd), ∀ m z, Fixes u m z → u = 1 := by
    rintro _ ⟨j, rfl⟩ m z h
    have := odo_zfree hd j z (h z (Pref.refl _ _))
    subst this; exact zpow_zero _
  have fx : ∀ j ∈ fixer (Subgroup.zpowers (odo hd)) 0 v, j = 1 := fun j h => fix j h.1 _ _ h.2
  refine ⟨P, P, ?_, trans_odo hd (Subgroup.mem_zpowers _) 0, ?_, ⟨sub, mul, ?_, ?_, tri⟩,
    ⟨sub, mul, ?_, ?_, ?_, ?_⟩⟩
  · exact Function.Surjective.countable (f := fun j : ℤ =>
      (⟨odo hd ^ j, j, rfl⟩ : Subgroup.zpowers (odo hd))) (by rintro ⟨_, j, rfl⟩; exact ⟨j, rfl⟩)
  · intro u hu _ m z _ _ h
    rw [fix u hu m z h]; exact fun _ _ => rfl
  · rintro _ ⟨i, rfl⟩ _ ⟨j, h0, rfl⟩
    refine ⟨j, h0, ?_⟩
    change odo hd ^ i * _ * (odo hd ^ i)⁻¹ = _
    rw [((Commute.refl (odo hd)).zpow_left i).pow_right j |>.eq, mul_inv_cancel_right]
  · rintro ⟨j, h0, h⟩; exact hj j h0 h.symm
  · intro j h x hx; rw [fx j h, one_mul]; exact hx
  · intro j h x hx; rw [fx j h, mul_one]; exact hx
  · rintro _ ⟨j, h0, rfl⟩ h; exact hj j h0 (fx _ h)
  · intro u hu
    rcases tri u hu with h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Subgroup.one_mem _))
    · exact Or.inr (Or.inr h)

end FGBIWB

-- fg/FGBIWB/StepPlus.lean


/-! # The induction step of BIWB7, exporting more of what its proof gives -/
namespace FGBIWB
open BIWB7 Classical

variable {d : ℕ → ℕ}

/-- What a step from `U` to `U' = ⟨U, a⟩` provides. -/
structure Step (v : X d) (n : ℕ) (U : Subgroup (A d)) (C : Set (A d)) (U' : Subgroup (A d))
    (C' : Set (A d)) (a : A d) (ρ : U' →* A d) : Prop where
  le : U ≤ U'
  mem : a ∈ U'
  supp : a ∈ H n v
  ret : ∀ u (h : u ∈ U), ρ ⟨u, le h⟩ = u
  ret_a : ρ ⟨a, mem⟩ = 1
  pos : ∀ g : U', ρ g ∈ C → (g : A d) ∈ C'
  moves : ∀ m z, n ≤ m → Pref n v z → ¬ Fixes a m z
  comm : ∀ u ∈ U, Stab u n v → u * a = a * u → Fixes u n v

theorem comm_of_K {U : Subgroup (A d)} {n : ℕ} {v : X d} {a : A d} {ha : a ∈ H n v}
    (hK : KProp (U := U) a ha) (u : A d) (hu : u ∈ U) (hs : Stab u n v) (hc : u * a = a * u) :
    Fixes u n v := by
  let u' : U := ⟨u, hu⟩
  let w : FreeGroup (Om U n v) :=
    FreeGroup.of (QuotientGroup.mk 1) * (FreeGroup.of (QuotientGroup.mk u'))⁻¹
  have hw : w ∈ Subgroup.closure (FreeGroup.of '' ((col : Om U n v → Lv d n) ⁻¹' {res n v})) := by
    refine Subgroup.mul_mem _ (Subgroup.subset_closure ⟨_, ?_, rfl⟩)
      (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨_, ?_, rfl⟩))
    · rfl
    · exact (res_eq.2 hs).symm
  have he : ev a ha w = 1 := by
    simp only [w, map_mul, map_inv, ev, FreeGroup.lift_apply_of, bb_mk]
    simp only [u', hc]
    simp
  have h1 := (hK w hw 1 (Pref.refl _ _) n v le_rfl (Pref.refl _ _)
    (by rw [he]; exact fun _ _ => rfl)).1
  have h2 : (QuotientGroup.mk 1 : Om U n v) = QuotientGroup.mk u' :=
    FreeGroup.of_injective (mul_inv_eq_one.1 h1)
  have h3 := (om_eq.1 h2).2
  simpa [u'] using h3

section ret
variable {U : Subgroup (A d)} {n : ℕ} {v : X d} {a : A d} {ha : a ∈ H n v}

/-- The `U`-part of an element of the new group. -/
noncomputable def rt (g : UU U n v a ha) : U := (mem_UU.1 g.2).choose_spec.2.choose

theorem rt_spec (g : UU U n v a ha) : ∃ f ∈ CC U n v, (g : A d) = EE a ha f * (rt g : A d) :=
  ⟨_, (mem_UU.1 g.2).choose_spec.1, (mem_UU.1 g.2).choose_spec.2.choose_spec⟩

theorem rt_eq (hK : KProp (U := U) a ha) (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x))
    (g : UU U n v a ha) {f : Lv d n → FreeGroup (Om U n v)} (hf : f ∈ CC U n v) {u : U}
    (h : (g : A d) = EE a ha f * (u : A d)) : rt g = u := by
  obtain ⟨f', hf', h'⟩ := rt_spec g
  exact (EE_inj hK ht hf' hf (h'.symm.trans h)).2

/-- The retraction onto `U`. -/
noncomputable def rtHom (hK : KProp (U := U) a ha) (ht : ∀ x y : X d, ∃ g ∈ U, Pref n y (g x)) :
    UU U n v a ha →* A d where
  toFun g := rt g
  map_one' := by
    rw [rt_eq hK ht 1 (Subgroup.one_mem _) (u := 1) (by simp)]; rfl
  map_mul' g k := by
    obtain ⟨f, hf, h⟩ := rt_spec g
    obtain ⟨f', hf', h'⟩ := rt_spec k
    rw [rt_eq hK ht (g * k) (Subgroup.mul_mem _ hf (tw_mem (rt g) hf')) (u := rt g * rt k) (by
      rw [Subgroup.coe_mul, h, h']; exact EE_mul_mul a ha f f' _ _)]
    rfl
end ret

theorem step_plus (h1 : Lemma1) (hF : FreeConj) (h4 : Lemma4) (hd : ∀ n, 2 ≤ d n) {v : X d} {n : ℕ}
    {U : Subgroup (A d)} {C Q : Set (A d)} (S : Stage v n U C Q)
    (hT : ∀ x y : X d, ∃ g ∈ U, Pref (n + 1) y (g x)) :
    ∃ (U' : Subgroup (A d)) (C' Q' : Set (A d)) (a : A d) (ρ : U' →* A d), Stage v (n + 1) U' C' Q' ∧ Step v n U C U' C' a ρ := by
  obtain ⟨a, ha, _, hw⟩ := h1 d hd n v (PP U n v) (PP_countable S.countable) PP_le (PP_TF S)
  have hK : KProp (U := U) a ha := keyK hF a ha hw
  let _ : LinearOrder (Om U n v) := omOrder S.rel
  obtain ⟨D, hD, hDe⟩ := h4 (Om U n v) (Lv d n) col
  have hDt : ∀ u : U, ∀ f ∈ D, tw u f ∈ D := by
    intro u f hf
    let s : Om U n v ≃o Om U n v := StrictMono.orderIsoOfSurjective (sl u)
      (fun x y h => (sl_lt S.rel u x y).2 h) (sl u).surjective
    exact hDe s (tl v n (u : A d)) (fun ω => col_sl u ω) f hf
  refine ⟨UU U n v a ha, C2 C a ha D, Q2 Q a ha D, a, rtHom hK S.trans,
    ⟨UU_countable S.countable a ha, ?_, ?_, C2_cone S.cone hK S.trans hD hDt,
      Q2_rel S.rel hK S.trans hD hDt⟩,
    ⟨U_le_UU a ha, a_mem_UU a ha, ha, ?_, ?_, ?_, ?_, comm_of_K hK⟩⟩
  · intro x y
    obtain ⟨g, hg, h⟩ := hT x y
    exact ⟨g, U_le_UU a ha hg, h⟩
  · rintro _ ⟨f, hf, u, rfl⟩ hs m z hm hz hx
    have hs : Stab (EE a ha f * (u : A d)) n v := Pref.mono n.le_succ hs
    have := keyK' hK hf hs (n.le_succ.trans hm) (hz.mono n.le_succ) hx
    exact ((mem_fixer2 hK hf).2 this).2
  · intro u hu
    exact congrArg Subtype.val (rt_eq hK S.trans ⟨u, U_le_UU a ha hu⟩ (Subgroup.one_mem _)
      (u := ⟨u, hu⟩) (by simp))
  · refine congrArg Subtype.val (rt_eq hK S.trans ⟨a, a_mem_UU a ha⟩
      (f := Pi.mulSingle (res n v) (FreeGroup.of (QuotientGroup.mk 1)))
      (mulSingle_mem (Subgroup.subset_closure ⟨_, rfl, rfl⟩)) (u := 1) ?_)
    ext1 x
    rw [Subgroup.coe_one, mul_one, EE_app]
    by_cases h : res n x = res n v
    · rw [h, Pi.mulSingle_eq_same, ev, FreeGroup.lift_apply_of, bb_mk]; simp
    · rw [Pi.mulSingle_eq_of_ne h, map_one, ha x (fun hx => h (res_eq.2 hx.symm))]; rfl
  · intro g hg
    obtain ⟨f, hf, h⟩ := rt_spec g
    exact ⟨f, hf, rt g, h, Or.inl hg⟩
  · intro m z hm hz h
    refine hw (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) ?_ m z hm hz ?_
    · intro h
      have := congrArg (Monoid.Coprod.snd) h
      simp at this
    · simpa [evalAt] using h

end FGBIWB

-- fg/FGBIWB/Block.lean



/-! # One block: two steps, one generator for `b` and one for `c` -/
namespace FGBIWB
open BIWB7

variable {d : ℕ → ℕ}

/-- The ray with digit `1` at `R` only. -/
def e1 (hd : ∀ n, 2 ≤ d n) (R : ℕ) : X d := fun i =>
  ⟨if i = R then 1 else 0, by have := hd i; split <;> omega⟩

/-- The ray with digit `1` at `R` and `R + 1` only. -/
def e2 (hd : ∀ n, 2 ≤ d n) (R : ℕ) : X d := fun i =>
  ⟨if i = R ∨ i = R + 1 then 1 else 0, by have := hd i; split <;> omega⟩

theorem pos_of_step {v : X d} {n : ℕ} {U : Subgroup (A d)} {C : Set (A d)} {U' : Subgroup (A d)}
    {C' : Set (A d)} {a : A d} {ρ : U' →* A d} (S : Step v n U C U' C' a ρ) (g g' : Fin 3 → A d)
    (hg : ∀ i, g i ∈ U) (h : ∀ i, g' i = g i ∨ g' i = g i * a) (W : FreeGroup (Fin 3))
    (hW : FreeGroup.lift g W ∈ C) : FreeGroup.lift g' W ∈ C' := by
  have hg' : ∀ i, g' i ∈ U' := by
    intro i
    rcases h i with h | h <;> rw [h]
    · exact S.le (hg i)
    · exact U'.mul_mem (S.le (hg i)) S.mem
  let ψ : FreeGroup (Fin 3) →* U' := FreeGroup.lift fun i => ⟨g' i, hg' i⟩
  have h1 : U'.subtype.comp ψ = FreeGroup.lift g' := by
    ext1 i; simp [ψ]
  have h2 : ρ.comp ψ = FreeGroup.lift g := by
    ext1 i
    simp only [MonoidHom.comp_apply, ψ, FreeGroup.lift_apply_of]
    rcases h i with h | h
    · rw [show (⟨g' i, hg' i⟩ : U') = ⟨g i, S.le (hg i)⟩ from Subtype.ext h, S.ret _ (hg i)]
    · rw [show (⟨g' i, hg' i⟩ : U') = ⟨g i, S.le (hg i)⟩ * ⟨a, S.mem⟩ from Subtype.ext h,
        map_mul, S.ret _ (hg i), S.ret_a, mul_one]
  have h3 := S.pos (ψ W) (by rw [← MonoidHom.comp_apply, h2]; exact hW)
  rwa [← h1]

/-- A stage together with the current partial products `b`, `c`. -/
structure State (hd : ∀ n, 2 ≤ d n) where
  U : Subgroup (A d)
  C : Set (A d)
  Q : Set (A d)
  v : X d
  k : ℕ
  b : A d
  c : A d
  S : Stage v k U C Q
  ht : odo hd ∈ U
  hb : b ∈ U
  hc : c ∈ U

/-- The letters go to `t`, `b`, `c`. -/
def State.φ {hd : ∀ n, 2 ≤ d n} (s : State hd) : FreeGroup (Fin 3) →* A d :=
  FreeGroup.lift ![odo hd, s.b, s.c]

/-- `s'` comes from `s` by the block at `R`, with new generators `a`, `a'`. -/
structure Link {hd : ∀ n, 2 ≤ d n} (s : State hd) (R : ℕ) (s' : State hd) (a a' : A d) : Prop where
  b : s'.b = s.b * a
  c : s'.c = s.c * a'
  k : s'.k = R + 4
  ha : a ∈ H (R + 2) (e2 hd R)
  ha' : a' ∈ H (R + 3) (e1 hd R)
  pos : ∀ W, s.φ W ∈ s.C → s'.φ W ∈ s'.C
  nc : a * (odo hd ^ N d (R + 1) * a' * (odo hd ^ N d (R + 1))⁻¹) ≠
    (odo hd ^ N d (R + 1) * a' * (odo hd ^ N d (R + 1))⁻¹) * a

/-- `t ^ N_{R+1}` moves `T(e1, R+3)` into `T(e2, R+2)`. -/
theorem shift_e (hd : ∀ n, 2 ≤ d n) (R : ℕ) {x : X d} (hx : Pref (R + 2) (e1 hd R) x) :
    Pref (R + 2) (e2 hd R) ((odo hd ^ N d (R + 1)) x) := by
  obtain ⟨h1, h2⟩ := odo_shift hd (R + 1) x
  intro i hi
  apply Fin.ext
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
  · rw [h1 i h, ← hx i hi]
    change (if _ then 1 else 0) = if _ then 1 else 0
    by_cases h' : i = R
    · simp [h']
    · rw [ite_eq_right h', ite_eq_right (by omega)]
  · rw [h2, ← hx _ hi]
    change (if _ then 1 else 0) = ((if _ then 1 else 0) + 1) % _
    rw [ite_eq_left (Or.inr rfl), ite_eq_right (by omega)]
    exact (Nat.mod_eq_of_lt (hd _)).symm

/-- If `x` commutes with `a` in `H n v` and `a` moves something, then `x` fixes the vertex. -/
theorem stab_of_comm {n : ℕ} {v : X d} {a x : A d} (ha : a ∈ H n v) (h1 : ¬ Fixes a n v)
    (hc : x * a = a * x) : Stab x n v := by
  by_contra hs
  refine h1 fun y hy => ?_
  have h2 : ¬ Pref n v (x y) := fun h => hs (h.trans ((app_pref x).2 hy.symm))
  have h3 := congrArg (fun g : A d => g y) hc
  simp only [mul_app] at h3
  rw [ha _ h2, app_inj] at h3
  exact h3

theorem block (h1 : Lemma1) (hF : FreeConj) (h4 : Lemma4) {hd : ∀ n, 2 ≤ d n} (s : State hd)
    (R : ℕ) (hR : s.k ≤ R) : ∃ (s' : State hd) (a a' : A d), Link s R s' a a' := by
  obtain ⟨Q1, S1⟩ := stage_move s.S (trans_odo hd s.ht) (m := R + 2) (by omega) (e2 hd R)
  obtain ⟨U1, C1, Q2, a, ρ1, S2, T1⟩ := step_plus h1 hF h4 hd S1 (trans_odo hd s.ht _)
  have ht1 : odo hd ∈ U1 := T1.le s.ht
  obtain ⟨Q3, S3⟩ := stage_move S2 (trans_odo hd ht1) (m := R + 3) le_rfl (e1 hd R)
  obtain ⟨U2, C2, Q4, a', ρ2, S4, T2⟩ := step_plus h1 hF h4 hd S3 (trans_odo hd ht1 _)
  refine ⟨⟨U2, C2, Q4, e1 hd R, R + 4, s.b * a, s.c * a', S4, T2.le ht1,
    T2.le (U1.mul_mem (T1.le s.hb) T1.mem), U2.mul_mem (T2.le (T1.le s.hc)) T2.mem⟩, a, a',
    rfl, rfl, rfl, T1.supp, T2.supp, ?_, ?_⟩
  · intro W hW
    have h5 : FreeGroup.lift ![odo hd, s.b * a, s.c] W ∈ C1 := by
      refine pos_of_step T1 _ _ ?_ ?_ W hW
      · intro i; fin_cases i
        · exact s.ht
        · exact s.hb
        · exact s.hc
      · intro i; fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
    refine pos_of_step T2 _ _ ?_ ?_ W h5
    · intro i; fin_cases i
      · exact ht1
      · exact U1.mul_mem (T1.le s.hb) T1.mem
      · exact T1.le s.hc
    · intro i; fin_cases i
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · set T := odo hd ^ N d (R + 1) with hT
    intro hc
    have hTU : T ∈ U1 := U1.pow_mem ht1 _
    have hc' : (T⁻¹ * a * T) * a' = a' * (T⁻¹ * a * T) := by
      calc _ = T⁻¹ * (a * (T * a' * T⁻¹)) * T := by group
        _ = _ := by rw [hc]; group
    have hst := stab_of_comm T2.supp (T2.moves _ _ le_rfl (Pref.refl _ _)) hc'
    have hfx := T2.comm _ (U1.mul_mem (U1.mul_mem (U1.inv_mem hTU) T1.mem) hTU) hst hc'
    refine T1.moves (R + 3) (T (e1 hd R)) (by omega) (shift_e hd R (Pref.refl _ _)) fun x hx => ?_
    have h6 := hfx (T⁻¹ x) (by
      have := (app_pref T⁻¹).2 hx
      rwa [inv_app_self] at this)
    change T⁻¹ (a (T (T⁻¹ x))) = _ at h6
    rwa [app_inv_self, app_inj] at h6

end FGBIWB

-- fg/FGBIWB/Seq.lean


/-! # The sequence of blocks, with detection -/
namespace FGBIWB
open BIWB7

variable {d : ℕ → ℕ}

/-- The state before the first block. -/
theorem state_zero (hd : ∀ n, 2 ≤ d n) : ∃ s : State hd, s.b = 1 ∧ s.c = 1 := by
  obtain ⟨C, Q, S⟩ := stage_odo hd (e1 hd 0)
  exact ⟨⟨_, C, Q, _, _, 1, 1, S, Subgroup.mem_zpowers _, Subgroup.one_mem _, Subgroup.one_mem _⟩,
    rfl, rfl⟩

/-- The words numbered up to `i` that are non-trivial at this state move a vertex of level `R`. -/
def Det {hd : ∀ n, 2 ≤ d n} (W : ℕ → FreeGroup (Fin 3)) (i : ℕ) (s : State hd) (R : ℕ) : Prop :=
  ∀ j ≤ i, s.φ (W j) ≠ 1 → ∃ x, ¬ Pref R (s.φ (W j) x) x

theorem exists_level {g : A d} (h : g ≠ 1) : ∃ R x, ¬ Pref R (g x) x := by
  by_contra hc
  push Not at hc
  exact h (A.ext fun x => Pref.eq fun n => hc n x)

theorem exists_R {hd : ∀ n, 2 ≤ d n} (W : ℕ → FreeGroup (Fin 3)) (i : ℕ) (s : State hd) :
    ∃ R, s.k ≤ R ∧ i ≤ R ∧ Det W i s R := by
  have h : ∀ j, ∃ R, s.φ (W j) ≠ 1 → ∃ x, ¬ Pref R (s.φ (W j) x) x := by
    intro j
    by_cases h : s.φ (W j) = 1
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨R, hR⟩ := exists_level h
      exact ⟨R, fun _ => hR⟩
  choose f hf using h
  refine ⟨s.k + i + (Finset.range (i + 1)).sup f, by omega, by omega, fun j hj h => ?_⟩
  obtain ⟨x, hx⟩ := hf j h
  have h1 : f j ≤ (Finset.range (i + 1)).sup f :=
    Finset.le_sup (f := f) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  exact ⟨x, fun h2 => hx (h2.mono (by omega))⟩

theorem exists_seq (h1 : Lemma1) (hF : FreeConj) (h4 : Lemma4) (hd : ∀ n, 2 ≤ d n)
    (W : ℕ → FreeGroup (Fin 3)) : ∃ (s : ℕ → State hd) (R : ℕ → ℕ) (a a' : ℕ → A d),
      (s 0).b = 1 ∧ (s 0).c = 1 ∧ ∀ i, (s i).k ≤ R i ∧ i ≤ R i ∧ Det W i (s i) (R i) ∧
        Link (s i) (R i) (s (i + 1)) (a i) (a' i) := by
  obtain ⟨s0, hb, hc⟩ := state_zero hd
  choose R hk hi hD using fun i (s : State hd) => exists_R W i s
  choose nx a a' hL using fun i (s : State hd) => block h1 hF h4 s (R i s) (hk i s)
  let s : ℕ → State hd := fun i => Nat.rec s0 (fun i s => nx i s) i
  exact ⟨s, fun i => R i (s i), fun i => a i (s i), fun i => a' i (s i), hb, hc,
    fun i => ⟨hk i _, hi i _, hD i _, hL i (s i)⟩⟩

end FGBIWB

-- fg/FGBIWB/Comm.lean


/-! # Commutators of maps that overlap in one place; infinite products with disjoint supports -/
namespace FGBIWB
open BIWB7

variable {d : ℕ → ℕ}

/-- If `f`, `g` agree with `α`, `α'` on `E` and have disjoint supports elsewhere, the commutators agree. -/
theorem comm_sets {f g α α' : A d} {E S1 S2 : Set (X d)}
    (hf : ∀ x, x ∉ E → x ∉ S1 → f x = x) (hg : ∀ x, x ∉ E → x ∉ S2 → g x = x)
    (hS : ∀ x, x ∈ S1 → x ∈ S2 → x ∈ E) (hα : ∀ x, x ∉ E → α x = x) (hα' : ∀ x, x ∉ E → α' x = x)
    (hfα : ∀ x ∈ E, f x = α x) (hgα : ∀ x ∈ E, g x = α' x) :
    f * g * f⁻¹ * g⁻¹ = α * α' * α⁻¹ * α'⁻¹ := by
  have pres : ∀ β : A d, (∀ x, x ∉ E → β x = x) → ∀ x ∈ E, β x ∈ E := by
    intro β hβ x hx
    by_contra h
    have := hβ _ h
    rw [app_inj] at this
    rw [this] at h; exact h hx
  have presi : ∀ β : A d, (∀ x, x ∉ E → β x = x) → ∀ x, x ∉ E → β⁻¹ x = x := by
    intro β hβ x hx
    rw [inv_app_eq, hβ x hx]
  have off : ∀ f α : A d, (∀ x, x ∉ E → α x = x) → (∀ x ∈ E, f x = α x) →
      ∀ x, x ∉ E → f x ∉ E := by
    intro f α hα hfα x hx h
    have h1 := pres α⁻¹ (presi α hα) _ h
    have h2 := hfα _ h1
    rw [app_inv_self, app_inj] at h2
    rw [h2] at h1; exact hx h1
  have stay : ∀ (f : A d) (S : Set (X d)), (∀ x, x ∉ E → x ∉ S → f x = x) → 
      (∀ x, x ∉ E → f x ∉ E) → ∀ x, x ∉ E → x ∈ S → f x ∈ S := by
    intro f S hf ho x hx hxS
    by_contra h
    have := hf _ (ho x hx) h
    rw [app_inj] at this
    rw [this] at h; exact h hxS
  have of := off f α hα hfα
  have og := off g α' hα' hgα
  have key : f * g = (α * α' * α⁻¹ * α'⁻¹) * (g * f) := by
    ext1 x
    by_cases hx : x ∈ E
    · have e1 : g x = α' x := hgα x hx
      have e2 : f x = α x := hfα x hx
      have h3 : (f * g) x = (α * α') x := by
        rw [mul_app, mul_app, e1, hfα _ (pres α' hα' x hx)]
      have h4 : (g * f) x = (α' * α) x := by
        rw [mul_app, mul_app, e2, hgα _ (pres α hα x hx)]
      rw [mul_app (α * α' * α⁻¹ * α'⁻¹), h3, h4, ← mul_app]
      congr 2; group
    · have h3 : f (g x) = g (f x) := by
        by_cases h1 : x ∈ S1
        · have h2 : x ∉ S2 := fun h => hx (hS x h1 h)
          have h5 := stay f S1 hf of x hx h1
          rw [hg x hx h2, hg _ (of x hx) fun h => of x hx (hS _ h5 h)]
        · rw [hf x hx h1]
          refine hf _ (og x hx) fun h => ?_
          by_cases h2 : x ∈ S2
          · exact og x hx (hS _ h (stay g S2 hg og x hx h2))
          · rw [hg x hx h2] at h; exact h1 h
      have hy : g (f x) ∉ E := og _ (of x hx)
      change f (g x) = α (α' (α⁻¹ (α'⁻¹ (g (f x)))))
      rw [presi α' hα' _ hy, presi α hα _ hy, hα' _ hy, hα _ hy, h3]
  calc f * g * f⁻¹ * g⁻¹ = (f * g) * (g * f)⁻¹ := by group
    _ = _ := by rw [key]; group

/-- An infinite product with pairwise disjoint supports acts on each piece like its factor. -/
theorem prod_lim (v : ℕ → X d) (l R : ℕ → ℕ) (a s : ℕ → A d) (ha : ∀ i, a i ∈ H (l i) (v i))
    (disj : ∀ i j x, i ≠ j → Pref (l i) (v i) x → ¬ Pref (l j) (v j) x) (s0 : s 0 = 1)
    (ss : ∀ i, s (i + 1) = s i * a i) (hR : ∀ i, i ≤ R i) (b : A d)
    (hb : ∀ i, AgreeTo (R i) (s i) b) :
    (∀ x, (∀ q, ¬ Pref (l q) (v q) x) → b x = x) ∧
      ∀ q x, Pref (l q) (v q) x → b x = a q x := by
  have h1 : ∀ j x, (∀ q < j, ¬ Pref (l q) (v q) x) → s j x = x := by
    intro j
    induction j with
    | zero => intro x _; rw [s0]; rfl
    | succ j ih =>
      intro x hx
      rw [ss, mul_app, ha j x (hx j j.lt_succ_self), ih x fun q hq => hx q (by omega)]
  have h2 : ∀ q x, Pref (l q) (v q) x → ∀ j, q + 1 ≤ j → s j x = a q x := by
    intro q x hx j hj
    induction j, hj using Nat.le_induction with
    | base =>
      rw [ss, mul_app]
      have h3 : Pref (l q) (v q) (a q x) := by
        by_contra h
        have := ha q _ h
        rw [app_inj] at this
        rw [this] at h; exact h hx
      exact h1 q _ fun p hp => disj q p _ (by omega) h3
    | succ j hj ih => rw [ss, mul_app, ha j x (disj q j x (by omega) hx), ih]
  constructor
  · intro x hx
    refine (Pref.eq fun n => ?_)
    have := (hb n x).mono (hR n)
    rw [h1 n x fun q _ => hx q] at this
    exact this.symm
  · intro q x hx
    refine (Pref.eq fun n => ?_)
    have := (hb (max n (q + 1)) x).mono ((le_max_left n (q + 1)).trans (hR _))
    rw [h2 q x hx _ (le_max_right _ _)] at this
    exact this.symm

end FGBIWB

-- fg/FGBIWB/Lim.lean




/-! # The limit group: positive cone and commutators with small support -/
namespace FGBIWB
open BIWB7

variable {d : ℕ → ℕ}

theorem agree_lift {m : ℕ} {g g' : Fin 3 → A d} (h : ∀ i, AgreeTo m (g i) (g' i))
    (W : FreeGroup (Fin 3)) : AgreeTo m (FreeGroup.lift g W) (FreeGroup.lift g' W) := by
  induction W using FreeGroup.induction_on with
  | one => rw [map_one, map_one]; exact agree_refl _ _
  | of i => rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]; exact h i
  | inv_of i ih => rw [map_inv, map_inv]; exact agree_inv ih
  | mul x y hx hy => rw [map_mul, map_mul]; exact agree_mul hx hy

theorem agree_of_H {m n : ℕ} (h : m ≤ n) {v : X d} {s a : A d} (ha : a ∈ H n v) :
    AgreeTo m s (s * a) := fun x => (app_pref s).2 ((H_pref ha x).symm.mono h)

theorem e1_val (hd : ∀ n, 2 ≤ d n) (R i : ℕ) : (e1 hd R i).val = if i = R then 1 else 0 := rfl
theorem e2_val (hd : ∀ n, 2 ≤ d n) (R i : ℕ) :
    (e2 hd R i).val = if i = R ∨ i = R + 1 then 1 else 0 := rfl

/-- Digits of a ray in `T(e1, R+3)`. -/
theorem e1_at (hd : ∀ n, 2 ≤ d n) {R n i : ℕ} {x : X d} (h : Pref n (e1 hd R) x) (hi : i < n) :
    (x i).val = if i = R then 1 else 0 := by rw [← h i hi, e1_val]
theorem e2_at (hd : ∀ n, 2 ≤ d n) {R n i : ℕ} {x : X d} (h : Pref n (e2 hd R) x) (hi : i < n) :
    (x i).val = if i = R ∨ i = R + 1 then 1 else 0 := by rw [← h i hi, e2_val]

theorem e1_disj (hd : ∀ n, 2 ≤ d n) {R : ℕ → ℕ} (hR : ∀ p q, p < q → R p + 3 ≤ R q) (i j : ℕ)
    (x : X d) (hij : i ≠ j) (h : Pref (R i + 3) (e1 hd (R i)) x) :
    ¬ Pref (R j + 3) (e1 hd (R j)) x := by
  have key : ∀ i j, i < j → Pref (R i + 3) (e1 hd (R i)) x → ¬ Pref (R j + 3) (e1 hd (R j)) x := by
    intro i j hij h h'
    have h0 := hR i j hij
    have h1 := e1_at hd h (i := R i) (by omega)
    have h2 := e1_at hd h' (i := R i) (by omega)
    split_ifs at h1 h2 <;> omega
  rcases Nat.lt_or_gt_of_ne hij with h0 | h0
  · exact key i j h0 h
  · exact fun h' => key j i h0 h' h

theorem e2_disj (hd : ∀ n, 2 ≤ d n) {R : ℕ → ℕ} (hR : ∀ p q, p < q → R p + 3 ≤ R q) (i j : ℕ)
    (x : X d) (hij : i ≠ j) (h : Pref (R i + 2) (e2 hd (R i)) x) :
    ¬ Pref (R j + 2) (e2 hd (R j)) x := by
  have key : ∀ i j, i < j → Pref (R i + 2) (e2 hd (R i)) x → ¬ Pref (R j + 2) (e2 hd (R j)) x := by
    intro i j hij h h'
    have h0 := hR i j hij
    have h1 := e2_at hd h (i := R i) (by omega)
    have h2 := e2_at hd h' (i := R i) (by omega)
    split_ifs at h1 h2 <;> omega
  rcases Nat.lt_or_gt_of_ne hij with h0 | h0
  · exact key i j h0 h
  · exact fun h' => key j i h0 h' h

/-- The case list: after the shift by `t ^ N_{R q + 1}` the pieces of `b` and `c` other than
the `q`-th ones are disjoint. -/
theorem cross_disj (hd : ∀ n, 2 ≤ d n) {R : ℕ → ℕ} (hR : ∀ p q, p < q → R p + 3 ≤ R q)
    (q p p' : ℕ) (hp : p ≠ q) (hp' : p' ≠ q) (y : X d)
    (h : Pref (R p + 2) (e2 hd (R p)) ((odo hd ^ N d (R q + 1)) y))
    (h' : Pref (R p' + 3) (e1 hd (R p')) y) : False := by
  obtain ⟨s1, s2⟩ := odo_shift hd (R q + 1) y
  have low : ∀ i, i < R q + 1 → (((odo hd ^ N d (R q + 1)) y) i).val = (y i).val :=
    fun i hi => congrArg Fin.val (s1 i hi)
  have hx := fun i (hi : i < R p + 2) => e2_at hd h hi
  have hy := fun i (hi : i < R p' + 3) => e1_at hd h' hi
  rcases Nat.lt_or_gt_of_ne hp with a1 | a1 <;> rcases Nat.lt_or_gt_of_ne hp' with a2 | a2
  · have b1 := hR _ _ a1
    have b2 := hR _ _ a2
    rcases Nat.lt_trichotomy p p' with a3 | rfl | a3
    · have b3 := hR _ _ a3
      have c1 := hx (R p) (by omega)
      have c2 := hy (R p) (by omega)
      rw [low _ (by omega)] at c1
      split_ifs at c1 c2 <;> omega
    · have c1 := hx (R p + 1) (by omega)
      have c2 := hy (R p + 1) (by omega)
      rw [low _ (by omega)] at c1
      split_ifs at c1 c2 <;> omega
    · have b3 := hR _ _ a3
      have c1 := hx (R p') (by omega)
      have c2 := hy (R p') (by omega)
      rw [low _ (by omega)] at c1
      split_ifs at c1 c2 <;> omega
  · have b1 := hR _ _ a1
    have b2 := hR _ _ a2
    have c1 := hx (R p) (by omega)
    have c2 := hy (R p) (by omega)
    rw [low _ (by omega)] at c1
    split_ifs at c1 c2 <;> omega
  · have b1 := hR _ _ a1
    have b2 := hR _ _ a2
    have c1 := hx (R p') (by omega)
    have c2 := hy (R p') (by omega)
    rw [low _ (by omega)] at c1
    split_ifs at c1 c2 <;> omega
  · have b1 := hR _ _ a1
    have b2 := hR _ _ a2
    have c1 := hx (R q + 1) (by omega)
    have c2 := hy (R q + 1) (by omega)
    have c3 : (y (R q + 1)).val = 0 := by rw [c2]; split_ifs <;> omega
    rw [s2, c3, Nat.zero_add, Nat.mod_eq_of_lt (hd _)] at c1
    split_ifs at c1 <;> omega

/-- The group generated by `t`, `b`, `c` in the ray model. -/
theorem limit_group (h1 : Lemma1) (hF : FreeConj) (h4 : Lemma4) (hd : ∀ n, 2 ≤ d n) :
    ∃ b c : A d, (∃ C, IsCone (Subgroup.closure (Set.range ![odo hd, b, c])) C) ∧
      ∀ n, ∃ g ∈ Subgroup.closure (Set.range ![odo hd, b, c]), g ≠ 1 ∧ ∃ v, Supp g n v := by
  obtain ⟨W, hW⟩ := exists_surjective_nat (FreeGroup (Fin 3))
  obtain ⟨s, R, a, a', b0, c0, hs⟩ := exists_seq h1 hF h4 hd W
  have hk : ∀ i, (s i).k ≤ R i := fun i => (hs i).1
  have hi : ∀ i, i ≤ R i := fun i => (hs i).2.1
  have hD : ∀ i, Det W i (s i) (R i) := fun i => (hs i).2.2.1
  have hL : ∀ i, Link (s i) (R i) (s (i + 1)) (a i) (a' i) := fun i => (hs i).2.2.2
  have hR1 : ∀ i, R i + 4 ≤ R (i + 1) := fun i => (hL i).k ▸ hk (i + 1)
  have hmono : StrictMono R := strictMono_nat_of_lt_succ fun i => by have := hR1 i; omega
  have hR : ∀ p q, p < q → R p + 3 ≤ R q := fun p q h => by
    have h2 := hmono.monotone (Nat.succ_le_of_lt h)
    have h3 := hR1 p
    change R (p + 1) ≤ R q at h2
    omega
  obtain ⟨b, hb⟩ := limit (fun i => (s i).b) R hmono.monotone hi fun i => by
    simp only [(hL i).b]; exact agree_of_H (by omega) (hL i).ha
  obtain ⟨c, hc⟩ := limit (fun i => (s i).c) R hmono.monotone hi fun i => by
    simp only [(hL i).c]; exact agree_of_H (by omega) (hL i).ha'
  refine ⟨b, c, ?_, ?_⟩
  · let φ : FreeGroup (Fin 3) →* A d := FreeGroup.lift ![odo hd, b, c]
    have hφ : ∀ i w, AgreeTo (R i) ((s i).φ w) (φ w) := by
      intro i w
      refine agree_lift (fun j => ?_) w
      fin_cases j
      · exact agree_refl _ _
      · exact hb i
      · exact hc i
    have up : ∀ w i j, i ≤ j → (s i).φ w ∈ (s i).C → (s j).φ w ∈ (s j).C := by
      intro w i j hij h
      induction j, hij using Nat.le_induction with
      | base => exact h
      | succ j _ ih => exact (hL j).pos w ih
    have rng : Subgroup.closure (Set.range ![odo hd, b, c]) = φ.range :=
      (FreeGroup.range_lift_eq_closure).symm
    rw [rng]
    refine ⟨{g | ∃ w, g = φ w ∧ ∃ i, (s i).φ w ∈ (s i).C}, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨w, rfl, _⟩; exact ⟨w, rfl⟩
    · rintro _ ⟨w, rfl, i, h⟩ _ ⟨w', rfl, j, h'⟩
      refine ⟨w * w', (map_mul _ _ _).symm, max i j, ?_⟩
      rw [map_mul]
      exact (s _).S.cone.mul _ (up w _ _ (le_max_left i j) h) _ (up w' _ _ (le_max_right i j) h')
    · rintro _ ⟨u, rfl⟩ _ ⟨w, rfl, i, h⟩
      refine ⟨u * w * u⁻¹, by simp, i, ?_⟩
      rw [map_mul, map_mul, map_inv]
      refine (s i).S.cone.conj _ ?_ _ h
      have : (s i).φ.range ≤ (s i).U := by
        refine FreeGroup.range_lift_le ?_
        rintro _ ⟨j, rfl⟩
        fin_cases j
        · exact (s i).ht
        · exact (s i).hb
        · exact (s i).hc
      exact this ⟨u, rfl⟩
    · rintro ⟨w, h, i, h'⟩
      obtain ⟨j, rfl⟩ := hW w
      have h2 := up _ _ _ (le_max_left i j) h'
      have h3 : (s (max i j)).φ (W j) ≠ 1 := fun h => (s _).S.cone.one (h ▸ h2)
      obtain ⟨x, hx⟩ := hD _ j (le_max_right i j) h3
      refine hx ?_
      have := hφ (max i j) (W j) x
      rwa [← h] at this
    · rintro _ ⟨w, rfl⟩
      by_cases hw : φ w = 1
      · exact Or.inr (Or.inl hw)
      obtain ⟨n, x, hx⟩ := exists_level hw
      have h2 : (s n).φ w ≠ 1 := fun h => hx (by
        have := (hφ n w x).mono (hi n)
        rw [h] at this; exact this.symm)
      have hU : (s n).φ w ∈ (s n).U := by
        have : (s n).φ.range ≤ (s n).U := by
          refine FreeGroup.range_lift_le ?_
          rintro _ ⟨j, rfl⟩
          fin_cases j
          · exact (s n).ht
          · exact (s n).hb
          · exact (s n).hc
        exact this ⟨w, rfl⟩
      rcases (s n).S.cone.tri _ hU with h | h | h
      · exact Or.inl ⟨w, rfl, n, h⟩
      · exact absurd h h2
      · exact Or.inr (Or.inr ⟨w⁻¹, (map_inv _ _).symm, n, by rwa [map_inv]⟩)
  · intro q
    obtain ⟨b1, b2⟩ := prod_lim (fun i => e2 hd (R i)) (fun i => R i + 2) R a (fun i => (s i).b)
      (fun i => (hL i).ha) (e2_disj hd hR) b0 (fun i => (hL i).b) hi b hb
    obtain ⟨c1, c2⟩ := prod_lim (fun i => e1 hd (R i)) (fun i => R i + 3) R a' (fun i => (s i).c)
      (fun i => (hL i).ha') (e1_disj hd hR) c0 (fun i => (hL i).c) hi c hc
    set T := odo hd ^ N d (R q + 1) with hT
    have mt : odo hd ∈ Subgroup.closure (Set.range ![odo hd, b, c]) :=
      Subgroup.subset_closure ⟨0, rfl⟩
    have mb : b ∈ Subgroup.closure (Set.range ![odo hd, b, c]) :=
      Subgroup.subset_closure ⟨1, rfl⟩
    have mc : c ∈ Subgroup.closure (Set.range ![odo hd, b, c]) :=
      Subgroup.subset_closure ⟨2, rfl⟩
    have mT : T ∈ Subgroup.closure (Set.range ![odo hd, b, c]) := Subgroup.pow_mem _ mt _
    have mc' := Subgroup.mul_mem _ (Subgroup.mul_mem _ mT mc) (Subgroup.inv_mem _ mT)
    let E : Set (X d) := {x | Pref (R q + 2) (e2 hd (R q)) x}
    -- the shifted q-th piece of `c` lies in `E`
    have hin : ∀ x, x ∉ E → ¬ Pref (R q + 3) (e1 hd (R q)) (T⁻¹ x) := by
      intro x hx h
      have := shift_e hd (R q) (h.mono (by omega))
      rw [← hT, app_inv_self] at this
      exact hx this
    have hα' : ∀ x, x ∉ E → (T * a' q * T⁻¹) x = x := by
      intro x hx
      rw [mul_app, mul_app, (hL q).ha' _ (hin x hx), app_inv_self]
    have hcomm := comm_sets (f := b) (g := T * c * T⁻¹) (α := a q) (α' := T * a' q * T⁻¹) (E := E)
      (S1 := {x | ∃ p, p ≠ q ∧ Pref (R p + 2) (e2 hd (R p)) x})
      (S2 := {x | ∃ p, p ≠ q ∧ Pref (R p + 3) (e1 hd (R p)) (T⁻¹ x)})
      (by
        intro x hx h
        refine b1 x fun p hp => ?_
        by_cases hpq : p = q
        · subst hpq; exact hx hp
        · exact h ⟨p, hpq, hp⟩)
      (by
        intro x hx h
        rw [mul_app, mul_app, c1 (T⁻¹ x), app_inv_self]
        intro p hp
        by_cases hpq : p = q
        · subst hpq; exact hin x hx hp
        · exact h ⟨p, hpq, hp⟩)
      (by
        rintro x ⟨p, hp, h⟩ ⟨p', hp', h'⟩
        refine (cross_disj hd hR q p p' hp hp' (T⁻¹ x) ?_ h').elim
        rwa [← hT, app_inv_self])
      (fun x hx => (hL q).ha x hx) hα'
      (fun x hx => b2 q x hx)
      (by
        intro x hx
        rw [mul_app, mul_app, mul_app, mul_app]
        congr 1
        by_cases h : Pref (R q + 3) (e1 hd (R q)) (T⁻¹ x)
        · exact c2 q _ h
        rw [(hL q).ha' _ h]
        refine c1 _ fun p hp => ?_
        by_cases hpq : p = q
        · subst hpq; exact h hp
        have low := (odo_shift hd (R q + 1) (T⁻¹ x)).1
        rw [← hT, app_inv_self] at low
        rcases Nat.lt_or_gt_of_ne hpq with h0 | h0
        · have h5 := hR _ _ h0
          have e3 := e1_at hd hp (i := R p) (by omega)
          rw [← low _ (by omega), e2_at hd hx (by omega)] at e3
          split_ifs at e3 <;> omega
        · have h5 := hR _ _ h0
          have e3 := e1_at hd hp (i := R q) (by omega)
          rw [← low _ (by omega), e2_at hd hx (by omega)] at e3
          split_ifs at e3 <;> omega)
    refine ⟨b * (T * c * T⁻¹) * b⁻¹ * (T * c * T⁻¹)⁻¹, Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ mb mc') (Subgroup.inv_mem _ mb)) (Subgroup.inv_mem _ mc'), ?_,
      e2 hd (R q), ?_⟩
    · rw [hcomm]
      intro h
      refine (hL q).nc ?_
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
      exact h
    · rw [hcomm]
      have m1 : a q ∈ H (R q + 2) (e2 hd (R q)) := (hL q).ha
      have m2 : T * a' q * T⁻¹ ∈ H (R q + 2) (e2 hd (R q)) := hα'
      have m3 := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ m1 m2)
        (Subgroup.inv_mem _ m1)) (Subgroup.inv_mem _ m2)
      intro x hx
      exact m3 x fun h => hx (h.mono ((hi q).trans (by omega)))

end FGBIWB

-- fg/FGBIWB/Target.lean


/-! # Statement: a biorderable weakly branch group generated by three elements.
`Vertex`, `AutT`, `WeaklyBranch`, `Biorderable` are the BIWB7 definitions, unchanged. -/
namespace FGBIWB
open BIWB7

/-- On every rooted tree whose level-`n` vertices all have `d n ≥ 2` children there are three
automorphisms generating a biorderable weakly branch group. -/
def FGStatement : Prop :=
  ∀ d : ℕ → ℕ, (∀ n, 2 ≤ d n) → ∃ g : Fin 3 → AutT d,
    Biorderable (Subgroup.closure (Set.range g)) ∧ WeaklyBranch (Subgroup.closure (Set.range g))

/-- The same in the form "there is a finitely generated group ...". -/
theorem fg_of_target (h : FGStatement) (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ d n) :
    ∃ G : Subgroup (AutT d), G.FG ∧ Biorderable G ∧ WeaklyBranch G := by
  obtain ⟨g, h1, h2⟩ := h d hd
  exact ⟨_, (Subgroup.fg_iff _).2 ⟨Set.range g, rfl, Set.finite_range g⟩, h1, h2⟩

end FGBIWB

-- fg/FGBIWB/Transport.lean




/-! # From rays to the tree -/
namespace FGBIWB
open BIWB7

theorem target_of (h1 : Lemma1) (hF : FreeConj) (h4 : Lemma4) : FGStatement := by
  intro d hd
  obtain ⟨b, c, ⟨C, hC⟩, hr⟩ := limit_group h1 hF h4 hd
  let G : Subgroup (A d) := Subgroup.closure (Set.range ![odo hd, b, c])
  have hG : Subgroup.closure (Set.range fun i => β hd (![odo hd, b, c] i)) = G.map (β hd) := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; rfl
  refine ⟨fun i => β hd (![odo hd, b, c] i), ?_⟩
  rw [hG]
  refine ⟨?_, ?_, ?_⟩
  · exact biorderable_of_equiv (G.equivMapOfInjective (β hd) (β_injective hd))
      (biorderable_of_cone G C hC)
  · rintro ⟨n, u⟩ ⟨m, u'⟩ hpq
    change n = m at hpq
    subst hpq
    obtain ⟨g, hg, h⟩ := trans_odo hd (U := G) (Subgroup.subset_closure ⟨0, rfl⟩) n
      (ext0 hd u) (ext0 hd u')
    refine ⟨β hd g, Subgroup.mem_map_of_mem _ hg, ?_⟩
    rw [← vert_ext0 hd ⟨n, u⟩, ← vert_ext0 hd ⟨n, u'⟩, β_vert]
    exact vert_eq_iff.2 h.symm
  · intro n hbot
    obtain ⟨a, haG, ha1, v, hsupp⟩ := hr n
    have h1 : β hd a ∈ rist (G.map (β hd)) (vert v n) :=
      ⟨Subgroup.mem_map_of_mem _ haG, β_supp hd hsupp⟩
    have h2 : β hd a ∈ ristLevel (G.map (β hd)) n :=
      le_iSup (fun w : {w : Vertex d // w.level = n} => rist (G.map (β hd)) w.1)
        ⟨vert v n, rfl⟩ h1
    rw [hbot, Subgroup.mem_bot] at h2
    exact ha1 (β_injective hd (h2.trans (map_one _).symm))

end FGBIWB

-- fg/FGBIWB/Main.lean






namespace FGBIWB
open BIWB7

/-- **Theorem.** Let `T` be the rooted tree in which every vertex of level `n` has the same finite
number `d n ≥ 2` of children. Three automorphisms of `T` generate a biorderable weakly branch group. -/
theorem exists_three_generators (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ d n) :
    ∃ g : Fin 3 → AutT d, Biorderable (Subgroup.closure (Set.range g)) ∧
      WeaklyBranch (Subgroup.closure (Set.range g)) :=
  target_of (lemma1_of_density density) freeConj lemma4 d hd

/-- There is a finitely generated biorderable weakly branch group on every such tree. -/
theorem exists_fg_biorderable_weaklyBranch (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ d n) :
    ∃ G : Subgroup (AutT d), G.FG ∧ Biorderable G ∧ WeaklyBranch G :=
  fg_of_target exists_three_generators d hd

end FGBIWB

#print axioms FGBIWB.exists_three_generators
#print axioms FGBIWB.exists_fg_biorderable_weaklyBranch

-- fg/FGBIWB.lean


