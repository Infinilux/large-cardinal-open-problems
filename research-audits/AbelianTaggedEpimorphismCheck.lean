import AbelianRingRetractCheck

/-!
# Abelian Nielsen–Schreier, §6: the tagged epimorphism and its kernel

This checks the previously uncovered link to the *actual* finite-support
block-sum map. Everything is relational: totality and uniqueness give a graph
without choosing a family of finite support lists. Surjectivity involves
only finitely many elements from the input family in any one proof.

For integer coefficients, regular nonzero integers give the fixed and
coordinate-dependent modulus instances. This file checks the kernel/pullback
reduction and transport of the stipulated retract, not the classical
subgroup theorem under AC or an internal ZF syntax encoding.
-/

namespace AbelianTaggedEpimorphism
open AbelianRingRetract
open Lean.Grind
set_option autoImplicit false
universe u v w x

variable {R : Type u} [CommRing R] [DecidableEq R]

section Diagonal
variable {I : Type v} [DecidableEq I]

def diagonal (m : I → R) (f : Vec R I) : Vec R I where
  coeff i := m i * f.coeff i
  finite := by
    obtain ⟨l,hl⟩ := f.finite
    refine ⟨l,fun i hi => hl i (fun h => hi ?_)⟩
    change m i * f.coeff i = 0
    rw [h,Semiring.mul_zero]

omit [DecidableEq R] [DecidableEq I] in
theorem diagonal_zero (m : I → R) : diagonal m Vec.zero = Vec.zero :=
  Vec.ext (fun _ => Semiring.mul_zero _)

omit [DecidableEq I] in
theorem diagonal_add (m : I → R) (f g : Vec R I) :
    diagonal m (f.add g) = (diagonal m f).add (diagonal m g) :=
  Vec.ext (fun _ => Semiring.left_distrib _ _ _)

omit [DecidableEq R] [DecidableEq I] in
theorem diagonal_scale (m : I → R) (r : R) (f : Vec R I) :
    diagonal m (f.scale r) = (diagonal m f).scale r := by
  ext i
  change m i * (r * f.coeff i) = r * (m i * f.coeff i)
  rw [← Semiring.mul_assoc, CommSemiring.mul_comm (m i) r, Semiring.mul_assoc]

omit [DecidableEq R] [DecidableEq I] in
theorem diagonal_injective (m : I → R)
    (reg : ∀ i b c, m i * b = m i * c → b = c)
    {f g : Vec R I} (he : diagonal m f = diagonal m g) : f = g :=
  Vec.ext (fun i => reg i _ _ (congrArg (fun h : Vec R I => h.coeff i) he))

theorem diagonal_range (m : I → R) (b : Vec R I) :
    (∀ i, Multiple (m i) (b.coeff i)) ↔ ∃ v, diagonal m v = b := by
  constructor
  · intro h
    obtain ⟨l,hl⟩ := b.finite
    induction l generalizing b with
    | nil =>
      have hz : b = Vec.zero := by
        ext i
        change b.coeff i = 0
        by_cases h' : b.coeff i = 0
        · exact h'
        · exact False.elim (List.not_mem_nil (hl i h'))
      exact ⟨Vec.zero,(diagonal_zero m).trans hz.symm⟩
    | cons j l ih =>
      let d := b.restrict (fun i => i ≠ j)
      have hd : Covers d.coeff l := by
        intro i hi
        change (if i ≠ j then b.coeff i else 0) ≠ 0 at hi
        by_cases he : i = j
        · exact False.elim (hi (ite_eq_right (fun h' => h' he)))
        · rw [ite_eq_left he] at hi
          exact (List.mem_cons.mp (hl i hi)).elim (fun he' => False.elim (he he')) id
      have dvd : ∀ i, Multiple (m i) (d.coeff i) := by
        intro i
        change Multiple (m i) (if i ≠ j then b.coeff i else 0)
        by_cases he : i = j
        · rw [ite_eq_right (show ¬ i ≠ j from fun h' => h' he)]
          exact multiple_zero (m i)
        · rw [ite_eq_left he]
          exact h i
      obtain ⟨v,hv⟩ := ih d dvd hd
      obtain ⟨r,hr⟩ := h j
      refine ⟨((Vec.unit j).scale r).add v,?_⟩
      have hu : diagonal m ((Vec.unit j).scale r) = (Vec.unit j).scale (b.coeff j) := by
        ext i
        change m i * (r * (if i = j then 1 else 0)) =
          b.coeff j * (if i = j then 1 else 0)
        by_cases he : i = j
        · subst i
          simpa [Semiring.mul_one] using hr.symm
        · simp [he,Semiring.mul_zero]
      rw [diagonal_add,hu,hv]
      exact (Vec.head_decompose b j).symm
  · rintro ⟨v,rfl⟩ i
    exact ⟨v.coeff i,rfl⟩

end Diagonal

section Graph
variable {I : Type v} {X : I → Type w} [DecidableEq I] [DecidableEq (Sigma X)]

/-- The graph of the tagged map e_(i,x) ↦ e_i. -/
def TaggedGraph (f : Vec R (Sigma X)) (q : Vec R I) : Prop :=
  ∀ i, BlockSum i f (q.coeff i)

omit [DecidableEq (Sigma X)] in
theorem taggedGraph_unique {f : Vec R (Sigma X)} {q q' : Vec R I}
    (h : TaggedGraph f q) (h' : TaggedGraph f q') : q = q' :=
  Vec.ext (fun i => sum_unique (h i) (h' i))

omit [DecidableEq R] in
theorem taggedGraph_total (f : Vec R (Sigma X)) : ∃ q, TaggedGraph f q := by
  obtain ⟨l,hl⟩ := f.finite
  obtain ⟨L,hL,hc⟩ := nodup_cover l
  let q : Vec R I :=
    ⟨fun i => val (blockRestrict i f) L, ⟨L.map Sigma.fst,fun i hi => ?_⟩⟩
  · refine ⟨q,fun i => ⟨L,hL,fun j hj => hc j (hl j ?_),rfl⟩⟩
    intro hz
    exact hj (by simp [blockRestrict,hz])
  · by_cases h : i ∈ L.map Sigma.fst
    · exact h
    · exfalso
      apply hi
      change val (blockRestrict i f) L = 0
      have hzero : ∀ j, j ∈ L → blockRestrict i f j = 0 := by
        intro j hj
        have hn : j.1 ≠ i := fun he => h (List.mem_map.mpr ⟨j,hj,he⟩)
        exact ite_eq_right hn
      clear h hi hc hL hl l
      induction L with
      | nil => rfl
      | cons j L ih =>
        change blockRestrict i f j + val (blockRestrict i f) L = 0
        rw [hzero j List.mem_cons_self,AddCommMonoid.zero_add]
        exact ih (fun j hj => hzero j (List.mem_cons_of_mem _ hj))

omit [DecidableEq (Sigma X)] [DecidableEq R] in
theorem taggedGraph_zero : TaggedGraph (X := X) (Vec.zero : Vec R (Sigma X)) Vec.zero :=
  fun i => block_zero i

theorem taggedGraph_add {f g : Vec R (Sigma X)} {p q : Vec R I}
    (hf : TaggedGraph f p) (hg : TaggedGraph g q) :
    TaggedGraph (f.add g) (p.add q) := fun i => block_add (hf i) (hg i)

omit [DecidableEq (Sigma X)] [DecidableEq R] in
theorem taggedGraph_scale {f : Vec R (Sigma X)} {p : Vec R I}
    (r : R) (hf : TaggedGraph f p) : TaggedGraph (f.scale r) (p.scale r) :=
  fun i => block_scale r (hf i)

omit [DecidableEq R] in
theorem taggedGraph_unit (i : I) (x : X i) :
    TaggedGraph (R := R) (Vec.unit (⟨i,x⟩ : Sigma X)) (Vec.unit i) := by
  intro j
  by_cases h : i = j
  · subst j
    exact block_unit i ⟨i,x⟩
  · have h' : j ≠ i := fun e => h e.symm
    simpa [Vec.unit,h,h'] using (block_unit (R := R) j (⟨i,x⟩ : Sigma X))

/-- Finite choice suffices for surjectivity of the tagged block-sum map. -/
theorem taggedGraph_surjective (H : ∀ i : I, Nonempty (X i)) (q : Vec R I) :
    ∃ f : Vec R (Sigma X), TaggedGraph f q := by
  obtain ⟨l, hl⟩ := q.finite
  induction l generalizing q with
  | nil =>
    refine ⟨Vec.zero,?_⟩
    have hz : q = Vec.zero := by
      ext i
      change q.coeff i = 0
      by_cases h : q.coeff i = 0
      · exact h
      · exact False.elim (List.not_mem_nil (hl i h))
    rw [hz]
    exact taggedGraph_zero
  | cons i l ih =>
    let d := q.restrict (fun j => j ≠ i)
    have hd : Covers d.coeff l := by
      intro j hj
      change (if j ≠ i then q.coeff j else 0) ≠ 0 at hj
      by_cases he : j = i
      · exact False.elim (hj (ite_eq_right (fun h => h he)))
      · rw [ite_eq_left he] at hj
        exact (List.mem_cons.mp (hl j hj)).elim (fun h' => False.elim (he h')) id
    obtain ⟨g,hg⟩ := ih d hd
    obtain ⟨x⟩ := H i
    refine ⟨((Vec.unit (⟨i,x⟩ : Sigma X)).scale (q.coeff i)).add g,?_⟩
    have h := taggedGraph_add (taggedGraph_scale (q.coeff i) (taggedGraph_unit i x)) hg
    rwa [← Vec.head_decompose q i] at h

/-- Graph of the morphism h(f,v)=q(f)-diag_m(v) between the actual
finitely supported spaces. The product is the two-summand direct sum. -/
def DiffGraph (m : I → R) (p : Vec R (Sigma X) × Vec R I) (y : Vec R I) : Prop :=
  TaggedGraph p.1 (y.add (diagonal m p.2))

theorem diffGraph_total_unique (m : I → R) (p : Vec R (Sigma X) × Vec R I) :
    ∃ y, DiffGraph m p y ∧ (∀ z, DiffGraph m p z → z = y) := by
  obtain ⟨q,hq⟩ := taggedGraph_total p.1
  refine ⟨q.sub (diagonal m p.2),?_,?_⟩
  · unfold DiffGraph
    rwa [Vec.sub_add_cancel]
  · intro z hz
    have h := congrArg (fun d => d.sub (diagonal m p.2)) (taggedGraph_unique hz hq)
    rwa [Vec.add_sub_cancel] at h

theorem diffGraph_surjective (m : I → R) (H : ∀ i : I, Nonempty (X i)) (y : Vec R I) :
    ∃ p : Vec R (Sigma X) × Vec R I, DiffGraph m p y := by
  obtain ⟨f,hf⟩ := taggedGraph_surjective H y
  refine ⟨(f,Vec.zero),?_⟩
  change TaggedGraph f (y.add (diagonal m Vec.zero))
  rwa [diagonal_zero,Vec.add_zero]

def PairScale (k : R) (v : Vec R (Sigma X) × Vec R I) : Vec R (Sigma X) × Vec R I :=
  (v.1.scale k,v.2.scale k)

omit [DecidableEq (Sigma X)] in
theorem diffGraph_scale {m : I → R} {p : Vec R (Sigma X) × Vec R I} {y : Vec R I}
    (k : R) (hy : DiffGraph m p y) : DiffGraph m (PairScale k p) (y.scale k) := by
  change TaggedGraph (p.1.scale k) ((y.scale k).add (diagonal m (p.2.scale k)))
  rw [diagonal_scale,← Vec.scale_add]
  exact taggedGraph_scale k hy

def PureKernel (m : I → R) (p : Vec R (Sigma X) × Vec R I) : Prop :=
  DiffGraph m p Vec.zero

/-- With integer coefficients use any k≠0. No assumption that the
epimorphism splits is used in the purity argument. -/
theorem pullback_pure (m : I → R) (k : R)
    (regular : ∀ b c, k * b = k * c → b = c)
    (p : Vec R (Sigma X) × Vec R I) (h : PureKernel m (PairScale k p)) :
    PureKernel m p := by
  obtain ⟨y,hy,_⟩ := diffGraph_total_unique m p
  have he := taggedGraph_unique (diffGraph_scale k hy) h
  have hk : y.scale k = Vec.zero := by
    change (y.scale k).add (diagonal m (p.2.scale k)) =
      Vec.zero.add (diagonal m (p.2.scale k)) at he
    have hp := congrArg (fun z => z.sub (diagonal m (p.2.scale k))) he
    simpa only [Vec.add_sub_cancel] using hp
  have hz : y = Vec.zero := by
    ext i
    apply regular
    change k * y.coeff i = k * 0
    rw [Semiring.mul_zero]
    exact congrArg (fun u : Vec R I => u.coeff i) hk
  exact (hz ▸ hy : DiffGraph m p Vec.zero)

def VarKernel (m : I → R) (f : Vec R (Sigma X)) : Prop :=
  ∀ i b, BlockSum i f b → Multiple (m i) b

abbrev PureVec (m : I → R) :=
  {p : Vec R (Sigma X) × Vec R I // PureKernel m p}

omit [DecidableEq (Sigma X)] in
theorem pureKernel_iff_taggedGraph (m : I → R) (f : Vec R (Sigma X)) (v : Vec R I) :
    PureKernel m (f,v) ↔ TaggedGraph f (diagonal m v) := by
  change TaggedGraph f (Vec.zero.add (diagonal m v)) ↔ _
  rw [Vec.add_comm,Vec.add_zero]

omit [DecidableEq (Sigma X)] in
theorem varKernel_of_taggedDiagonal {m : I → R} {f : Vec R (Sigma X)} {v : Vec R I}
    (hf : TaggedGraph f (diagonal m v)) : VarKernel m f := by
  intro i r hr
  exact ⟨v.coeff i,sum_unique hr (hf i)⟩

/-- The pullback has exactly the congruence kernel as first-coordinate
range, even for the variable modulus; it does not merely have a pointwise
analogue on arbitrary functions with a provided range constraint. -/
theorem varKernel_iff_lift (m : I → R) (f : Vec R (Sigma X)) :
    VarKernel m f ↔ ∃ p : PureVec (X := X) m, p.val.1 = f := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := taggedGraph_total f
    obtain ⟨v,hv⟩ := (diagonal_range m q).mp (fun i => h i _ (hq i))
    exact ⟨⟨(f,v),(pureKernel_iff_taggedGraph m f v).mpr (hv.symm ▸ hq)⟩,rfl⟩
  · rintro ⟨⟨⟨f,v⟩,hp⟩,rfl⟩
    exact varKernel_of_taggedDiagonal ((pureKernel_iff_taggedGraph m f v).mp hp)

omit [DecidableEq (Sigma X)] in
theorem lift_unique {m : I → R}
    (reg : ∀ i b c, m i * b = m i * c → b = c)
    (p r : PureVec (X := X) m) (he : p.val.1 = r.val.1) : p = r := by
  have hp := (pureKernel_iff_taggedGraph m p.val.1 p.val.2).mp p.property
  have hr := (pureKernel_iff_taggedGraph m r.val.1 r.val.2).mp r.property
  exact Subtype.ext (Prod.ext he (diagonal_injective m reg (taggedGraph_unique hp (he.symm ▸ hr))))

theorem varKernel_iff_unique_lift (m : I → R)
    (reg : ∀ i b c, m i * b = m i * c → b = c) (f : Vec R (Sigma X)) :
    VarKernel m f ↔ ∃ p : PureVec (X := X) m, p.val.1 = f ∧
      ∀ r : PureVec (X := X) m, r.val.1 = f → r = p := by
  constructor
  · intro hf
    obtain ⟨p,hp⟩ := (varKernel_iff_lift m f).mp hf
    exact ⟨p,hp,fun r hr => lift_unique reg r p (hr.trans hp.symm)⟩
  · rintro ⟨p,hp,_⟩
    exact (varKernel_iff_lift m f).mpr ⟨p,hp⟩

omit [DecidableEq I] in
private theorem diag_sub (m : I → R) (f g : Vec R I) :
    diagonal m (f.sub g) = (diagonal m f).sub (diagonal m g) := by
  ext i
  change m i * (f.coeff i - g.coeff i) = m i * f.coeff i - m i * g.coeff i
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg]

omit [DecidableEq (Sigma X)] in
private theorem pureScale {m : I → R} (k : R) (p : PureVec (X := X) m) :
    PureKernel m (PairScale k p.val) := by
  have h := diffGraph_scale k p.property
  rw [Vec.scale_zero] at h
  exact h

private def varSub {m : I → R} (p r : PureVec (X := X) m) : PureVec (X := X) m :=
  ⟨(p.val.1.sub r.val.1,p.val.2.sub r.val.2),by
    apply (pureKernel_iff_taggedGraph _ _ _).mpr
    rw [diag_sub]
    exact fun i => block_sub ((pureKernel_iff_taggedGraph _ _ _).mp p.property i)
      ((pureKernel_iff_taggedGraph _ _ _).mp r.property i)⟩

private def varScale {m : I → R} (k : R) (p : PureVec (X := X) m) : PureVec (X := X) m :=
  ⟨PairScale k p.val,pureScale k p⟩

end Graph

section Transport
variable {I : Type v} {X : I → Type w} [DecidableEq I] [DecidableEq (Sigma X)]
variable {m : I → R} {J : Type x}

/-- A retract of a free module, given by its maps and linearity. Two
linear maps are used to record the two components of t. The hypothesis
retract laws have their usual meaning, not a disguised choice principle. -/
structure PullbackRetract (m : I → R) (J : Type x) where
  s : PureVec (X := X) m → Vec R J
  s_sub : ∀ p r, s (varSub p r) = (s p).sub (s r)
  s_scale : ∀ k p, s (varScale k p) = (s p).scale k
  t₁ : LinearMap R J (Sigma X)
  t₂ : LinearMap R J I
  t_mem : ∀ v, PureKernel m (t₁.map v,t₂.map v)
  retract : ∀ p, (t₁.map (s p),t₂.map (s p)) = p.val

section Constant
variable {a : R} (nonunit : ¬ Multiple a 1)

/-- An actual function presenting the unique first-coordinate inverse can
be supplied using the total unique graph above (ZF Replacement). In the
integer instance below it is also computed coordinate by coordinate from
the tagged sum map by ordinary integer division. -/
def transported_constant_maps
    (areg : ∀ b c, a * b = a * c → b = c)
    (M : PullbackRetract (X := X) (fun _ => a) J)
    (lift : KernelVec (X := X) (principal a nonunit) → PureVec (X := X) (fun _ => a))
    (first : ∀ f, (lift f).val.1 = f.val) :
    SplitMaps (X := X) (principal a nonunit) J where
  s f := M.s (lift f)
  s_sub := by
    intro f g
    rw [← M.s_sub]
    apply congrArg M.s
    apply lift_unique (fun _ => areg)
    change (lift ⟨f.val.sub g.val,kernel_sub _ f.property g.property⟩).val.1 =
      (lift f).val.1.sub (lift g).val.1
    rw [first,first,first]
  s_scale := by
    intro k f
    rw [← M.s_scale]
    apply congrArg M.s
    apply lift_unique (fun _ => areg)
    change (lift ⟨f.val.scale k,kernel_scale _ k f.property⟩).val.1 = (lift f).val.1.scale k
    rw [first,first]
  t := M.t₁
  t_kernel := fun v =>
    (varKernel_iff_lift (fun _ : I => a) (M.t₁.map v)).mpr
      ⟨⟨(M.t₁.map v,M.t₂.map v), M.t_mem v⟩,rfl⟩

theorem transported_is_exact
    (areg : ∀ b c, a * b = a * c → b = c)
    (M : PullbackRetract (X := X) (fun _ => a) J)
    (lift : KernelVec (X := X) (principal a nonunit) → PureVec (X := X) (fun _ => a))
    (first : ∀ f, (lift f).val.1 = f.val) :
    ∀ f, (transported_constant_maps nonunit areg M lift first).t.map
      ((transported_constant_maps nonunit areg M lift first).s f) = f.val := by
  intro f
  exact (congrArg Prod.fst (M.retract (lift f))).trans (first f)

variable [DecidableEq J] [DecidablePred (Multiple a)]

theorem pure_kernel_retract_multiple_choice
    (areg : ∀ b c, a * b = a * c → b = c)
    (M : PullbackRetract (X := X) (fun _ => a) J)
    (lift : KernelVec (X := X) (principal a nonunit) → PureVec (X := X) (fun _ => a))
    (first : ∀ f, (lift f).val.1 = f.val)
    (H : ∀ i : I, Nonempty (X i)) :
    ∃ C : ∀ i, X i → Prop, ∀ i,
      (∃ l : List (X i), ∀ z, C i z → z ∈ l) ∧ ∃ z, C i z := by
  let N := transported_constant_maps nonunit areg M lift first
  exact regular_retract_multiple_choice a nonunit areg N
    (exact_to_mod_retraction N a (transported_is_exact nonunit areg M lift first)) H

end Constant
end Transport

section IntegerInverse
variable {I : Type v} {X : I → Type w} [DecidableEq I]

def diagonalDiv (m : I → Int) (b : Vec Int I) : Vec Int I where
  coeff i := b.coeff i / m i
  finite := by
    obtain ⟨l,hl⟩ := b.finite
    refine ⟨l,fun i hi => hl i (fun h => hi ?_)⟩
    change b.coeff i / m i = 0
    rw [h,Int.zero_ediv]

omit [DecidableEq I] in
theorem diagonalDiv_exact {m : I → Int} {b : Vec Int I}
    (hm : ∀ i, Multiple (m i) (b.coeff i)) : diagonal m (diagonalDiv m b) = b := by
  ext i
  change m i * (b.coeff i / m i) = b.coeff i
  exact Int.mul_ediv_cancel' (hm i)

/-- Explicit variable-modulus lift once the usual tagged block-sum map
q is presented as a function. Its graph is verified to be total and
unique above without selecting any index-wide family of lists. -/
def int_pullback_lift (m : I → Int)
    (q : Vec Int (Sigma X) → Vec Int I) (q_correct : ∀ f, TaggedGraph f (q f))
    (f : {f : Vec Int (Sigma X) // VarKernel m f}) : PureVec (X := X) m := by
  have hq : ∀ i, Multiple (m i) ((q f.val).coeff i) :=
    fun i => f.property i _ (q_correct f.val i)
  refine ⟨(f.val,diagonalDiv m (q f.val)),(pureKernel_iff_taggedGraph _ _ _).mpr ?_⟩
  rw [diagonalDiv_exact hq]
  exact q_correct f.val

theorem int_modulus_nonunit (a : Int) (ha : 2 ≤ a) : ¬ Multiple a 1 := by
  intro h
  have he : a = 1 := Int.eq_one_of_dvd_one (by omega) h
  omega

@[instance_reducible] private def intDecidableMultiple (a : Int) : DecidablePred (Multiple a) :=
  fun b => inferInstanceAs (Decidable (a ∣ b))

/-- The paper's fixed-modulus integer consequence, with both actual
finite-support domains and an explicitly computed first-coordinate
inverse. The supplied q is the previously verified graph presented as
a function. The input M is the retraction of this particular pure kernel,
not a choice function or a split surjection. -/
theorem integer_pure_kernel_retract_multiple_choice [DecidableEq (Sigma X)]
    {J : Type x} [DecidableEq J] (a : Int) (ha : 2 ≤ a)
    (q : Vec Int (Sigma X) → Vec Int I) (q_correct : ∀ f, TaggedGraph f (q f))
    (M : PullbackRetract (X := X) (fun _ => a) J)
    (H : ∀ i : I, Nonempty (X i)) :
    ∃ C : ∀ i, X i → Prop, ∀ i,
      (∃ l : List (X i), ∀ z, C i z → z ∈ l) ∧ ∃ z, C i z := by
  letI : DecidablePred (Multiple a) := intDecidableMultiple a
  have hregular : ∀ b c, a * b = a * c → b = c :=
    fun _ _ h => Int.eq_of_mul_eq_mul_left (by omega) h
  let lift : KernelVec (X := X) (principal a (int_modulus_nonunit a ha)) →
      PureVec (X := X) (fun _ => a) := int_pullback_lift (fun _ => a) q q_correct
  exact pure_kernel_retract_multiple_choice (int_modulus_nonunit a ha) hregular M lift
    (fun _ => rfl) H

end IntegerInverse

end AbelianTaggedEpimorphism

#print axioms AbelianTaggedEpimorphism.diagonal_range
#print axioms AbelianTaggedEpimorphism.taggedGraph_total
#print axioms AbelianTaggedEpimorphism.taggedGraph_surjective
#print axioms AbelianTaggedEpimorphism.diffGraph_surjective
#print axioms AbelianTaggedEpimorphism.pullback_pure

#print axioms AbelianTaggedEpimorphism.varKernel_iff_unique_lift
#print axioms AbelianTaggedEpimorphism.transported_constant_maps
#print axioms AbelianTaggedEpimorphism.pure_kernel_retract_multiple_choice
#print axioms AbelianTaggedEpimorphism.int_pullback_lift
#print axioms AbelianTaggedEpimorphism.integer_pure_kernel_retract_multiple_choice
