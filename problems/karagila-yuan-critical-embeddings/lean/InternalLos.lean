import Std

namespace KaragilaYuan.InternalLos

universe u v

variable {I : Type u} {M : Type v}

/-- Codes for the subsets and graphs belonging to W. The only use of
ambient functions is to present their graphs; not all such graphs are
required to satisfy GraphOK. -/
structure InternalData (I : Type u) (M : Type v) where
  SetOK : (I → Prop) → Prop
  GraphOK : (I → M → Prop) → Prop
  wholeOK : SetOK (fun _ => True)
  emptyOK : SetOK (fun _ => False)
  interOK : ∀ {A B}, SetOK A → SetOK B → SetOK (fun i => A i ∧ B i)
  complOK : ∀ {A}, SetOK A → SetOK (fun i => ¬ A i)
  constantOnOK : ∀ {A}, SetOK A → ∀ a : M, GraphOK (fun i x => A i ∧ x = a)
  unionGraphOK : ∀ {R S}, GraphOK R → GraphOK S → GraphOK (fun i x => R i x ∨ S i x)

abbrev IFun (W : InternalData I M) := {f : I → M // W.GraphOK (fun i x => x = f i) }

def IFun.constant (W : InternalData I M) (a : M) : IFun W :=
  ⟨fun _ => a, by simpa only [true_and] using W.constantOnOK W.wholeOK a⟩

/-- U only has to be an ultrafilter on W's subsets of I. In particular
monotonicity and the complement law have internalness guards. -/
structure InternalU (W : InternalData I M) where
  Large : (I → Prop) → Prop
  whole : Large (fun _ => True)
  proper : ¬ Large (fun _ => False)
  upwards : ∀ {A B}, W.SetOK A → W.SetOK B → (∀ i, A i → B i) → Large A → Large B
  intersection : ∀ {A B}, W.SetOK A → W.SetOK B → Large A → Large B →
    Large (fun i => A i ∧ B i)
  complement : ∀ {A}, W.SetOK A → (Large (fun i => ¬ A i) ↔ ¬ Large A)

theorem InternalU.inter_iff {W : InternalData I M} (U : InternalU W) {A B : I → Prop}
    (hA : W.SetOK A) (hB : W.SetOK B) :
    U.Large (fun i => A i ∧ B i) ↔ U.Large A ∧ U.Large B :=
  ⟨fun h => ⟨U.upwards (W.interOK hA hB) hA (fun _ hp => hp.1) h,
             U.upwards (W.interOK hA hB) hB (fun _ hp => hp.2) h⟩,
    fun h => U.intersection hA hB h.1 h.2⟩

/-- U-choice for an internal set-coded nonempty family. The output is a
W-internal partial graph on an internal U-large domain, not a total
ambient function and not Łoś's theorem. -/
def UChoice {W : InternalData I M} (U : InternalU W) : Prop :=
  ∀ R : I → M → Prop, W.GraphOK R → (∀ i, ∃ x, R i x) →
    ∃ (A : I → Prop) (G : I → M → Prop),
      W.SetOK A ∧ U.Large A ∧ W.GraphOK G ∧
      (∀ i, A i → ∃ x, G i x ∧ ∀ y, G i y → y = x) ∧
      (∀ i x, G i x → A i ∧ R i x)

/-- Fill a partial admissible graph on an admissible domain with a fixed
constant on its complement. Extracting the unique value is metatheoretic;
admissibility is proved by identifying its graph with a union of two
explicit internal graphs. -/
theorem totalize {W : InternalData I M} {A : I → Prop} {G : I → M → Prop}
    (a₀ : M) (hA : W.SetOK A) (hG : W.GraphOK G)
    (hUnique : ∀ i, A i → ∃ x, G i x ∧ ∀ y, G i y → y = x)
    (hDomain : ∀ i x, G i x → A i) :
    ∃ f : IFun W, ∀ i, A i → G i (f.val i) := by
  classical
  let f : I → M := fun i =>
    if h : A i then Classical.choose (hUnique i h) else a₀
  have hgraph :
      (fun i x => x = f i) = (fun i x => G i x ∨ (¬ A i ∧ x = a₀)) := by
    funext i x
    apply propext
    by_cases hi : A i
    · have hw := Classical.choose_spec (hUnique i hi)
      simp only [f, dite_eq_left hi, hi, not_true_eq_false, false_and, or_false]
      exact ⟨fun he => he ▸ hw.1, hw.2 x⟩
    · simp only [f, dite_eq_right hi, hi, not_false_eq_true, true_and]
      exact ⟨Or.inr, fun h => h.elim (fun hGix => (hi (hDomain i x hGix)).elim) id⟩
  have hf : W.GraphOK (fun i x => x = f i) := by
    rw [hgraph]
    exact W.unionGraphOK hG (W.constantOnOK (W.complOK hA) a₀)
  refine ⟨⟨f,hf⟩, ?_⟩
  intro i hi
  change G i (f i)
  rw [show f i = Classical.choose (hUnique i hi) from dite_eq_left hi]
  exact (Classical.choose_spec (hUnique i hi)).1

/-- First-order membership formulas with n free-variable slots, newest
bound variable at slot zero. Other Boolean connectives and the universal
quantifier can be defined from these. -/
inductive Formula : Nat → Type
  | eq (i j : Fin n) : Formula n
  | mem (i j : Fin n) : Formula n
  | not (p : Formula n) : Formula n
  | and (p q : Formula n) : Formula n
  | ex (p : Formula (n+1)) : Formula n

def extend {A : Type w} {n : Nat} (x : A) (env : Fin n → A) : Fin (n+1) → A :=
  Fin.cases x env

def realize {A : Type w} (membership : A → A → Prop) :
    Formula n → (Fin n → A) → Prop
  | .eq a b, env => env a = env b
  | .mem a b, env => membership (env a) (env b)
  | .not p, env => ¬ realize membership p env
  | .and p q, env => realize membership p env ∧ realize membership q env
  | .ex p, env => ∃ x : A, realize membership p (extend x env)

def atIndex {W : InternalData I M} (env : Fin n → IFun W) (i : I) (v : Fin n) : M :=
  (env v).val i

theorem atIndex_extend {W : InternalData I M} (env : Fin n → IFun W) (f : IFun W) (i : I) :
    atIndex (extend f env) i = extend (f.val i) (atIndex env i) := by
  funext v
  exact Fin.cases rfl (fun _ => rfl) v

def evSet {W : InternalData I M} (base : M → M → Prop)
    (φ : Formula n) (env : Fin n → IFun W) : I → Prop :=
  fun i => realize base φ (atIndex env i)

/-- The base-model inputs are Separation and bounded Collection for the
ordinary satisfaction relation in M, before there is any ultrapower.
Collection produces a set-coded nonempty family. On the existential truth
set its values are witnesses; elsewhere they can be a fixed dummy value. -/
structure BaseClosure (W : InternalData I M) (base : M → M → Prop) where
  separation : ∀ {n} (p : Formula n) (env : Fin n → IFun W), W.SetOK (evSet base p env)
  collection : ∀ {n} (p : Formula (n+1)) (env : Fin n → IFun W),
    ∃ R : I → M → Prop, W.GraphOK R ∧ (∀ i, ∃ x, R i x) ∧
      ∀ i x, R i x → evSet base (.ex p) env i → realize base p (extend x (atIndex env i))

/-- The existential witness can be represented by a W-internal total
function, even though U-choice initially gave only a partial graph. -/
theorem exists_internal_witness {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (U : InternalU W) (uc : UChoice U) (a₀ : M)
    (p : Formula (n+1)) (env : Fin n → IFun W) (h : U.Large (evSet base (.ex p) env)) :
    ∃ f : IFun W, U.Large (evSet base p (extend f env)) := by
  obtain ⟨R,hR,hNonempty,hsound⟩ := C.collection p env
  obtain ⟨A,G,hA,hUA,hG,hUnique,hChoice⟩ := uc R hR hNonempty
  obtain ⟨f,hf⟩ := totalize a₀ hA hG hUnique (fun i x hg => (hChoice i x hg).1)
  refine ⟨f, ?_⟩
  have hE := C.separation (.ex p) env
  apply U.upwards (W.interOK hA hE) (C.separation p (extend f env)) ?_
    (U.intersection hA hE hUA h)
  rintro i ⟨hi,he⟩
  have hr := (hChoice i (f.val i) (hf i hi)).2
  unfold evSet
  rw [atIndex_extend]
  exact hsound i (f.val i) hr he

#print axioms totalize
#print axioms exists_internal_witness

def pairEnv {A : Type w} (a b : A) (v : Fin 2) : A :=
  if v.val = 0 then a else b

def agree {W : InternalData I M} (f g : IFun W) (i : I) : Prop := f.val i = g.val i

def related {W : InternalData I M} (base : M → M → Prop) (f g : IFun W) (i : I) : Prop :=
  base (f.val i) (g.val i)

theorem BaseClosure.agreeOK {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (f g : IFun W) : W.SetOK (agree f g) := by
  exact C.separation (.eq (0 : Fin 2) 1) (pairEnv f g)

theorem BaseClosure.relatedOK {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (f g : IFun W) : W.SetOK (related base f g) := by
  exact C.separation (.mem (0 : Fin 2) 1) (pairEnv f g)

def internalSetoid {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (U : InternalU W) : Setoid (IFun W) where
  r f g := U.Large (agree f g)
  iseqv := by
    constructor
    · intro f
      exact U.upwards W.wholeOK (C.agreeOK f f) (fun _ _ => rfl) U.whole
    · intro f g h
      exact U.upwards (C.agreeOK f g) (C.agreeOK g f) (fun _ h => h.symm) h
    · intro f g h hfg hgh
      have hf := C.agreeOK f g
      have hg := C.agreeOK g h
      exact U.upwards (W.interOK hf hg) (C.agreeOK f h) (fun _ hs => hs.1.trans hs.2)
        (U.intersection hf hg hfg hgh)

theorem related_congr {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (U : InternalU W) {f f' g g' : IFun W}
    (hf : U.Large (agree f f')) (hg : U.Large (agree g g')) :
    U.Large (related base f g) ↔ U.Large (related base f' g') := by
  have hF := C.agreeOK f f'
  have hG := C.agreeOK g g'
  have hR := C.relatedOK f g
  have hR' := C.relatedOK f' g'
  have huge := U.intersection hF hG hf hg
  constructor
  · intro h
    refine U.upwards (W.interOK (W.interOK hF hG) hR) hR' ?_
      (U.intersection (W.interOK hF hG) hR huge h)
    rintro i ⟨⟨hfi,hgi⟩,hr⟩
    unfold related at hr ⊢
    exact hfi ▸ hgi ▸ hr
  · intro h
    refine U.upwards (W.interOK (W.interOK hF hG) hR') hR ?_
      (U.intersection (W.interOK hF hG) hR' huge h)
    rintro i ⟨⟨hfi,hgi⟩,hr⟩
    unfold related at hr ⊢
    exact hfi.symm ▸ hgi.symm ▸ hr

/-- Quotient of the W-admissible functions, not of all ambient functions. -/
abbrev InternalUltrapower {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (U : InternalU W) := Quotient (internalSetoid C U)

def classOf {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (U : InternalU W) (f : IFun W) : InternalUltrapower C U :=
  Quotient.mk (internalSetoid C U) f

def ultraMem {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (U : InternalU W) (a b : InternalUltrapower C U) : Prop :=
  Quotient.liftOn₂ a b (fun f g => U.Large (related base f g))
    (fun _ _ _ _ hf hg => propext (related_congr C U hf hg))

theorem classOf_extend {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (U : InternalU W) (f : IFun W) (env : Fin n → IFun W) :
    extend (classOf C U f) (fun i => classOf C U (env i)) =
      (fun i => classOf C U (extend f env i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Full first-order Łoś for the membership structure on the internal
quotient. The existential direction uses the totalized U-choice witness. -/
theorem los {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (U : InternalU W) (uc : UChoice U) (a₀ : M)
    (φ : Formula n) : ∀ env : Fin n → IFun W,
    realize (ultraMem C U) φ (fun i => classOf C U (env i)) ↔ U.Large (evSet base φ env) := by
  induction φ with
  | eq i j =>
    intro env
    change classOf C U (env i) = classOf C U (env j) ↔ U.Large (agree (env i) (env j))
    exact ⟨@Quotient.exact _ (internalSetoid C U) _ _,
      @Quotient.sound _ (internalSetoid C U) _ _⟩
  | mem i j =>
    intro env
    exact Iff.rfl
  | not p ih =>
    intro env
    change (¬ realize (ultraMem C U) p (fun i => classOf C U (env i))) ↔
      U.Large (fun i => ¬evSet base p env i)
    rw [U.complement (C.separation p env), ih env]
  | and p q ihp ihq =>
    intro env
    change (realize (ultraMem C U) p (fun i => classOf C U (env i)) ∧
      realize (ultraMem C U) q (fun i => classOf C U (env i))) ↔
      U.Large (fun i => evSet base p env i ∧ evSet base q env i)
    rw [U.inter_iff (C.separation p env) (C.separation q env), ihp env, ihq env]
  | ex p ih =>
    intro env
    change (∃ x, realize (ultraMem C U) p (extend x (fun i => classOf C U (env i)))) ↔
      U.Large (evSet base (.ex p) env)
    constructor
    · rintro ⟨x,hx⟩
      induction x using Quotient.ind
      rename_i f
      change realize (ultraMem C U) p (extend (classOf C U f) _) at hx
      rw [classOf_extend] at hx
      have hf := (ih (extend f env)).mp hx
      refine U.upwards (C.separation p (extend f env)) (C.separation (.ex p) env) ?_ hf
      intro i hi
      exact ⟨f.val i, by simpa only [evSet,atIndex_extend] using hi⟩
    · intro h
      obtain ⟨f,hf⟩ := exists_internal_witness C U uc a₀ p env h
      refine ⟨classOf C U f, ?_⟩
      rw [classOf_extend]
      exact (ih (extend f env)).mpr hf

theorem InternalU.constant_iff {W : InternalData I M} (U : InternalU W) (P : Prop) :
    U.Large (fun _ => P) ↔ P := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hp
    exact U.proper (by simpa only [hp] using h)
  · intro hp
    simpa only [hp] using U.whole

/-- The diagonal map into the W-internal quotient is elementary for the
first-order membership language. -/
theorem diagonal_elementary {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (U : InternalU W) (uc : UChoice U) (a₀ : M)
    (φ : Formula n) (env : Fin n → M) :
    realize (ultraMem C U) φ (fun i => classOf C U (IFun.constant W (env i))) ↔
      realize base φ env := by
  rw [los C U uc a₀ φ (fun i => IFun.constant W (env i))]
  exact U.constant_iff (realize base φ env)

#print axioms los
#print axioms diagonal_elementary

end KaragilaYuan.InternalLos
