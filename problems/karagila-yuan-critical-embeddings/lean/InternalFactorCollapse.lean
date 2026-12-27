import InternalLos

namespace KaragilaYuan.InternalLos

universe u v
variable {I : Type u} {M : Type v}

universe w t

def liftVars (σ : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (σ i).succ)

def Formula.rename : (p : Formula n) → (Fin n → Fin m) → Formula m
  | .eq i j, σ => .eq (σ i) (σ j)
  | .mem i j, σ => .mem (σ i) (σ j)
  | .not p, σ => .not (p.rename σ)
  | .and p q, σ => .and (p.rename σ) (q.rename σ)
  | .ex p, σ => .ex (p.rename (liftVars σ))

theorem extend_liftVars {A : Type w} (x : A) (env : Fin m → A) (σ : Fin n → Fin m) :
    (fun i => extend x env (liftVars σ i)) = extend x (fun i => env (σ i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem realize_rename {A : Type w} (R : A → A → Prop) (p : Formula n) :
    ∀ {m} (σ : Fin n → Fin m) (env : Fin m → A),
      realize R (p.rename σ) env ↔ realize R p (fun i => env (σ i)) := by
  induction p with
  | eq i j => intros; exact Iff.rfl
  | mem i j => intros; exact Iff.rfl
  | not p ih =>
    intros
    simp only [Formula.rename, realize, ih]
  | and p q ihp ihq =>
    intros
    simp only [Formula.rename, realize, ihp, ihq]
  | ex p ih =>
    intro m σ env
    simp only [Formula.rename, realize, ih, extend_liftVars]

def Formula.all (p : Formula (n+1)) : Formula n := .not (.ex (.not p))
def Formula.imp (p q : Formula n) : Formula n := .not (.and p (.not q))
def Formula.iff (p q : Formula n) : Formula n := .and (p.imp q) (q.imp p)

theorem realize_all {A : Type w} (R : A → A → Prop) (p : Formula (n+1))
    (env : Fin n → A) :
    realize R p.all env ↔ ∀ x, realize R p (extend x env) := by
  classical
  simp [Formula.all, realize]

theorem realize_imp {A : Type w} (R : A → A → Prop) (p q : Formula n) (env : Fin n → A) :
    realize R (p.imp q) env ↔ (realize R p env → realize R q env) := by
  classical
  simp [Formula.imp, realize]

theorem realize_iff {A : Type w} (R : A → A → Prop) (p q : Formula n) (env : Fin n → A) :
    realize R (p.iff q) env ↔ (realize R p env ↔ realize R q env) := by
  simp only [Formula.iff, realize, realize_imp, iff_iff_implies_and_implies]

def emptyEnv {A : Type w} : Fin 0 → A := Fin.elim0

def vec2 {A : Type w} (a b : A) : Fin 2 → A :=
  extend a (extend b emptyEnv)

def vec3 {A : Type w} (a b c : A) : Fin 3 → A :=
  extend a (vec2 b c)

def vec4 {A : Type w} (a b c d : A) : Fin 4 → A :=
  extend a (vec3 b c d)

theorem map_extend {A : Type w} {D : Type t} (f : A → D) (a : A) (env : Fin n → A) :
    (fun i => f (extend a env i)) = extend (f a) (fun i => f (env i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem map_empty {A : Type w} {D : Type t} (f : A → D) :
    (fun i => f (emptyEnv i)) = emptyEnv := by
  funext i
  exact Fin.elim0 i

theorem map_vec3 {A : Type w} {D : Type t} (f : A → D) (a b c : A) :
    (fun i => f (vec3 a b c i)) = vec3 (f a) (f b) (f c) := by
  simp only [vec3,vec2,map_extend,map_empty]

def applicationAt {A : Type w} (R : A → A → Prop) (app : Formula 3)
    (graph index value : A) : Prop :=
  realize R app (vec3 value index graph)

def graphTotalFormula (app : Formula 3) : Formula 2 :=
  Formula.all ((Formula.mem 0 2).imp (.ex (app.rename (vec3 0 1 2))))

theorem realize_graphTotal {A : Type w} (R : A → A → Prop) (app : Formula 3) (g d : A) :
    realize R (graphTotalFormula app) (vec2 g d) ↔
      ∀ i, R i d → ∃ x, applicationAt R app g i x := by
  simp only [graphTotalFormula, realize_all, realize_imp, realize, realize_rename,
    map_vec3, applicationAt] <;> rfl

def comparison {A : Type w} (R : A → A → Prop) (kind : Bool) (x y : A) : Prop :=
  if kind then R x y else x = y

def binaryFormula (kind : Bool) (x y : Fin n) : Formula n :=
  if kind then .mem x y else .eq x y

theorem realize_binary {A : Type w} (R : A → A → Prop) (kind : Bool)
    (x y : Fin n) (env : Fin n → A) :
    realize R (binaryFormula kind x y) env ↔ comparison R kind (env x) (env y) := by
  cases kind <;> rfl

def compareFormula (app : Formula 3) (kind : Bool) : Formula 4 :=
  Formula.all ((Formula.mem 0 4).imp (Formula.all (Formula.all
    ((Formula.and (app.rename (vec3 1 2 4)) (app.rename (vec3 0 2 3))).imp
      ((Formula.mem 2 5).iff (binaryFormula kind 1 0))))))

theorem realize_compare {A : Type w} (R : A → A → Prop) (app : Formula 3) (kind : Bool)
    (f g s d : A) :
    realize R (compareFormula app kind) (vec4 g f s d) ↔
      ∀ i, R i d → ∀ x y, applicationAt R app f i x ∧ applicationAt R app g i y →
        (R i s ↔ comparison R kind x y) := by
  simp only [compareFormula,realize_all,realize_imp,realize_iff,realize_binary,realize,
    realize_rename, map_vec3, applicationAt] <;> rfl

namespace Ambient

/-- A small-branching well-founded presentation of a set. Its carrier types
index members, not arbitrary branches of the universe. -/
inductive Code : Type (u+1)
  | sup (Index : Type u) (member : Index → Code)

/-- Extensional equivalence of two well-founded set presentations. -/
def Code.Equiv : Code.{u} → Code.{u} → Prop :=
  Code.rec (motive := fun _ => Code → Prop) (fun A _ rec y =>
    match y with
    | .sup B b => (∀ a : A, ∃ j : B, rec a (b j)) ∧ (∀ j : B, ∃ a : A, rec a (b j)))

theorem Code.equiv_refl (x : Code.{u}) : x.Equiv x := by
  induction x with
  | sup A a ih =>
    exact ⟨fun i => ⟨i,ih i⟩, fun i => ⟨i,ih i⟩⟩

theorem Code.equiv_symm {x y : Code.{u}} (h : x.Equiv y) : y.Equiv x := by
  induction x generalizing y with
  | sup A a ih =>
    cases y with
    | sup B b =>
      change (∀ i, ∃ j, (a i).Equiv (b j)) ∧ (∀ j, ∃ i, (a i).Equiv (b j)) at h
      constructor
      · intro j
        obtain ⟨i,hi⟩ := h.2 j
        exact ⟨i,ih i hi⟩
      · intro i
        obtain ⟨j,hj⟩ := h.1 i
        exact ⟨j,ih i hj⟩

theorem Code.equiv_trans {x y z : Code.{u}} (h : x.Equiv y) (k : y.Equiv z) : x.Equiv z := by
  induction x generalizing y z with
  | sup A a ih =>
    cases y with
    | sup B b =>
      cases z with
      | sup D d =>
        change (∀ i, ∃ j, (a i).Equiv (b j)) ∧ (∀ j, ∃ i, (a i).Equiv (b j)) at h
        change (∀ j, ∃ t, (b j).Equiv (d t)) ∧ (∀ t, ∃ j, (b j).Equiv (d t)) at k
        constructor
        · intro i
          obtain ⟨j,hij⟩ := h.1 i
          obtain ⟨t,hjt⟩ := k.1 j
          exact ⟨t,ih i hij hjt⟩
        · intro t
          obtain ⟨j,hjt⟩ := k.2 t
          obtain ⟨i,hij⟩ := h.2 j
          exact ⟨i,ih i hij hjt⟩

def codeSetoid : Setoid Code.{u} :=
  ⟨Code.Equiv, ⟨Code.equiv_refl, Code.equiv_symm, Code.equiv_trans⟩⟩

/-- Extensional well-founded sets with membership indexed in universe u. -/
abbrev VSet := Quotient codeSetoid.{u}

def ofCode (x : Code.{u}) : VSet.{u} := Quotient.mk codeSetoid x

def Code.mem (x y : Code.{u}) : Prop :=
  match y with
  | .sup A a => ∃ i : A, x.Equiv (a i)

theorem Code.mem_congr {a a' b b' : Code.{u}} (ha : a.Equiv a') (hb : b.Equiv b') :
    a.mem b ↔ a'.mem b' := by
  cases b with
  | sup B g =>
    cases b' with
    | sup B' g' =>
      change (∀ j, ∃ j', (g j).Equiv (g' j')) ∧ (∀ j', ∃ j, (g j).Equiv (g' j')) at hb
      change (∃ j, a.Equiv (g j)) ↔ (∃ j', a'.Equiv (g' j'))
      constructor
      · rintro ⟨j,h⟩
        obtain ⟨j',hj⟩ := hb.1 j
        exact ⟨j',Code.equiv_trans (Code.equiv_symm ha) (Code.equiv_trans h hj)⟩
      · rintro ⟨j',h⟩
        obtain ⟨j,hj⟩ := hb.2 j'
        exact ⟨j,Code.equiv_trans ha (Code.equiv_trans h (Code.equiv_symm hj))⟩

def mem (x y : VSet.{u}) : Prop :=
  Quotient.liftOn₂ x y Code.mem (fun _ _ _ _ hx hy => propext (Code.mem_congr hx hy))

theorem mem_of_sup_iff (z : VSet.{u}) (A : Type u) (a : A → Code.{u}) :
    mem z (ofCode (.sup A a)) ↔ ∃ i : A, ofCode (a i) = z := by
  induction z using Quotient.ind
  rename_i z
  change (∃ i : A, z.Equiv (a i)) ↔ ∃ i : A, ofCode (a i) = ofCode z
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,(@Quotient.sound _ codeSetoid _ _ h).symm⟩
  · rintro ⟨i,h⟩
    exact ⟨i,@Quotient.exact _ codeSetoid _ _ h.symm⟩

/-- Ambient Foundation is proved by induction on set codes rather than
assumed for the target or for the quotient. -/
theorem mem_wf : WellFounded mem.{u} := by
  constructor
  intro z
  induction z using Quotient.ind
  rename_i z
  induction z with
  | sup A a ih =>
    apply Acc.intro
    intro y hy
    obtain ⟨i,he⟩ := (mem_of_sup_iff y A a).mp hy
    rw [← he]
    exact ih i

/-- A transitive target is represented by a subclass of actual ambient sets. -/
structure Target where
  has : VSet.{u} → Prop
  transitive : ∀ {x y}, has y → mem x y → has x

abbrev Target.Carrier (N : Target.{u}) := {x : VSet.{u} // N.has x}

def Target.rel (N : Target.{u}) (x y : N.Carrier) : Prop := mem x.val y.val

theorem Target.rel_wf (N : Target.{u}) : WellFounded N.rel :=
  InvImage.wf Subtype.val mem_wf

structure Enumeration (x : VSet.{u}) where
  Index : Type u
  val : Index → VSet.{u}
  sound : ∀ i, mem (val i) x
  complete : ∀ y, mem y x → ∃ i, val i = y

theorem enumeration_exists (x : VSet.{u}) : Nonempty (Enumeration x) := by
  induction x using Quotient.ind
  rename_i x
  cases x with
  | sup A a =>
    exact ⟨⟨A, fun i => ofCode (a i),
      fun i => (mem_of_sup_iff _ _ _).mpr ⟨i,rfl⟩,
      fun y => (mem_of_sup_iff y A a).mp⟩⟩

/-- Universe-controlled set-likeness: a predecessor collection has an
enumeration indexed in the ambient set's branching universe. -/
structure SmallPred {X : Type w} (R : X → X → Prop) (x : X) where
  Index : Type u
  val : Index → X
  sound : ∀ i, R (val i) x
  complete : ∀ y, R y x → ∃ i, val i = y

theorem small_predecessors {X : Type w} {R : X → X → Prop} (f : X → VSet.{u})
    (inj : Function.Injective f) (h : ∀ x y, R x y ↔ mem (f x) (f y)) (x : X) :
    Nonempty (SmallPred.{u,w} R x) := by
  classical
  obtain ⟨e⟩ := enumeration_exists (f x)
  let J := {i : e.Index // ∃ y, f y = e.val i}
  let g (i : J) : X := Classical.choose i.property
  have hg : ∀ i : J, f (g i) = e.val i := fun i => Classical.choose_spec i.property
  refine ⟨⟨J,g,?_,?_⟩⟩
  · intro i
    exact (h _ _).mpr ((hg i).symm ▸ e.sound i.val)
  · intro y hy
    obtain ⟨i,hi⟩ := e.complete (f y) ((h _ _).mp hy)
    let j : J := ⟨i,y,hi.symm⟩
    exact ⟨j,inj ((hg j).trans hi)⟩

noncomputable def collapseCode {X : Type w} {R : X → X → Prop}
    (wf : WellFounded R) (small : ∀ x, SmallPred.{u,w} R x) (x : X) : Code.{u} :=
  wf.fix (C := fun _ => Code.{u}) (fun x rec =>
    .sup (small x).Index (fun i => rec ((small x).val i) ((small x).sound i))) x

noncomputable def collapse {X : Type w} {R : X → X → Prop}
    (wf : WellFounded R) (small : ∀ x, SmallPred.{u,w} R x) (x : X) : VSet.{u} :=
  ofCode (collapseCode wf small x)

theorem collapse_mem_iff {X : Type w} {R : X → X → Prop}
    (wf : WellFounded R) (small : ∀ x, SmallPred.{u,w} R x) (x : X) (z : VSet.{u}) :
    mem z (collapse wf small x) ↔ ∃ y, R y x ∧ collapse wf small y = z := by
  have hcode : collapseCode wf small x =
      .sup (small x).Index (fun i => collapseCode wf small ((small x).val i)) := by
    unfold collapseCode
    rw [WellFounded.fix_eq]
  unfold collapse at *
  rw [hcode,mem_of_sup_iff]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨(small x).val i,(small x).sound i,hi⟩
  · rintro ⟨y,hy,he⟩
    obtain ⟨i,hi⟩ := (small x).complete y hy
    exact ⟨i,hi.symm ▸ he⟩

def Extensional {X : Type w} (R : X → X → Prop) : Prop :=
  ∀ x y, (∀ z, R z x ↔ R z y) → x = y

theorem collapse_injective {X : Type w} {R : X → X → Prop}
    (wf : WellFounded R) (small : ∀ x, SmallPred.{u,w} R x) (ex : Extensional R) :
    Function.Injective (collapse wf small) := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro y hxy
    apply ex
    intro z
    constructor
    · intro hz
      have hm := (collapse_mem_iff wf small x (collapse wf small z)).mpr ⟨z,hz,rfl⟩
      rw [hxy] at hm
      obtain ⟨v,hv,he⟩ := (collapse_mem_iff wf small y _).mp hm
      exact (ih z hz he.symm) ▸ hv
    · intro hz
      have hm := (collapse_mem_iff wf small y (collapse wf small z)).mpr ⟨z,hz,rfl⟩
      rw [← hxy] at hm
      obtain ⟨v,hv,he⟩ := (collapse_mem_iff wf small x _).mp hm
      exact (ih v hv he) ▸ hv

theorem collapse_iff {X : Type w} {R : X → X → Prop}
    (wf : WellFounded R) (small : ∀ x, SmallPred.{u,w} R x) (ex : Extensional R)
    (x y : X) : R x y ↔ mem (collapse wf small x) (collapse wf small y) := by
  rw [collapse_mem_iff]
  constructor
  · intro h
    exact ⟨x,h,rfl⟩
  · rintro ⟨z,hz,he⟩
    exact (collapse_injective wf small ex he) ▸ hz

theorem collapse_transitive {X : Type w} {R : X → X → Prop}
    (wf : WellFounded R) (small : ∀ x, SmallPred.{u,w} R x) (x : X) (z : VSet.{u})
    (h : mem z (collapse wf small x)) : ∃ y, collapse wf small y = z := by
  obtain ⟨y,_,he⟩ := (collapse_mem_iff wf small x z).mp h
  exact ⟨y,he⟩

theorem mem_ext {x y : VSet.{u}} (h : ∀ z, mem z x ↔ mem z y) : x = y := by
  revert h
  refine Quotient.ind₂ ?_ x y
  intro a b h
  apply @Quotient.sound _ codeSetoid a b
  cases a with
  | sup A f =>
    cases b with
    | sup B g =>
      change (∀ i, ∃ j, (f i).Equiv (g j)) ∧ (∀ j, ∃ i, (f i).Equiv (g j))
      constructor
      · intro i
        have hf := (mem_of_sup_iff (ofCode (f i)) A f).mpr ⟨i,rfl⟩
        obtain ⟨j,hj⟩ := (mem_of_sup_iff (ofCode (f i)) B g).mp ((h _).mp hf)
        exact ⟨j,@Quotient.exact _ codeSetoid _ _ hj.symm⟩
      · intro j
        have hg := (mem_of_sup_iff (ofCode (g j)) B g).mpr ⟨j,rfl⟩
        obtain ⟨i,hi⟩ := (mem_of_sup_iff (ofCode (g j)) A f).mp ((h _).mpr hg)
        exact ⟨i,@Quotient.exact _ codeSetoid _ _ hi⟩

end Ambient

/-- Inputs supplied by the amenable lifted embedding and W's actual
set/ordered-pair/graph coding. Elementary means elementary for ordinary
membership formulas, not for an ultrapower semantics interface. -/
structure LiftCoding (W : InternalData I M) (base : M → M → Prop)
    (N : Ambient.Target.{w}) where
  j : M → N.Carrier
  elementary : ∀ {n} (p : Formula n) (env : Fin n → M),
    realize N.rel p (fun i => j (env i)) ↔ realize base p env
  indexSet : M
  indexCode : I → M
  indexes : ∀ x, base x indexSet ↔ ∃ i, indexCode i = x
  seed : N.Carrier
  seedIndex : N.rel seed (j indexSet)
  setCode : (A : I → Prop) → W.SetOK A → M
  setCode_mem : ∀ A h i, base (indexCode i) (setCode A h) ↔ A i
  graphCode : IFun W → M
  application : Formula 3
  application_correct : ∀ f i x,
    applicationAt base application (graphCode f) (indexCode i) x ↔ x = f.val i

def LiftCoding.Derived {W : InternalData I M} {base : M → M → Prop} {N : Ambient.Target.{w}}
    (J : LiftCoding W base N) (U : InternalU W) : Prop :=
  ∀ A h, U.Large A ↔ N.rel J.seed (J.j (J.setCode A h))

theorem LiftCoding.seed_application_exists {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{w}} (J : LiftCoding W base N) (f : IFun W) :
    ∃ x, applicationAt N.rel J.application (J.j (J.graphCode f)) J.seed x := by
  have hs := (realize_graphTotal base J.application (J.graphCode f) J.indexSet).mpr
    (fun k hk => by
      obtain ⟨i,hi⟩ := (J.indexes k).mp hk
      subst k
      exact ⟨f.val i,(J.application_correct f i (f.val i)).mpr rfl⟩)
  have h := (J.elementary _ _).mpr hs
  have ht : realize N.rel (graphTotalFormula J.application)
      (vec2 (J.j (J.graphCode f)) (J.j J.indexSet)) := by
    simpa only [vec2,map_extend,map_empty] using h
  exact (realize_graphTotal N.rel _ _ _).mp ht J.seed J.seedIndex

noncomputable def LiftCoding.seedValue {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{w}} (J : LiftCoding W base N) (f : IFun W) : N.Carrier :=
  Classical.choose (J.seed_application_exists f)

theorem LiftCoding.seedValue_spec {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{w}} (J : LiftCoding W base N) (f : IFun W) :
    applicationAt N.rel J.application (J.j (J.graphCode f)) J.seed (J.seedValue f) :=
  Classical.choose_spec (J.seed_application_exists f)

theorem comparisonOK {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (kind : Bool) (f g : IFun W) :
    W.SetOK (fun i => comparison base kind (f.val i) (g.val i)) := by
  cases kind
  · exact C.agreeOK f g
  · exact C.relatedOK f g

/-- Transfer the source fact that membership in the comparison set is
equivalent to the comparison of the two graph values. This proves the
factor compatibility from elementarity and the derived-measure equation. -/
theorem seed_comparison {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{w}} (C : BaseClosure W base) (U : InternalU W)
    (J : LiftCoding W base N) (derived : J.Derived U) (kind : Bool) (f g : IFun W) (x y : N.Carrier)
    (hx : applicationAt N.rel J.application (J.j (J.graphCode f)) J.seed x)
    (hy : applicationAt N.rel J.application (J.j (J.graphCode g)) J.seed y) :
    U.Large (fun i => comparison base kind (f.val i) (g.val i)) ↔ comparison N.rel kind x y := by
  let A (i : I) := comparison base kind (f.val i) (g.val i)
  let hA := comparisonOK C kind f g
  let S := J.setCode A hA
  have hs := (realize_compare base J.application kind (J.graphCode f) (J.graphCode g)
    S J.indexSet).mpr (fun z hz a b hab => by
      obtain ⟨i,hi⟩ := (J.indexes z).mp hz
      subst z
      have ha := (J.application_correct f i a).mp hab.1
      have hb := (J.application_correct g i b).mp hab.2
      subst a
      subst b
      exact J.setCode_mem A hA i)
  have h := (J.elementary _ _).mpr hs
  have ht : realize N.rel (compareFormula J.application kind)
      (vec4 (J.j (J.graphCode g)) (J.j (J.graphCode f)) (J.j S) (J.j J.indexSet)) := by
    simpa only [vec4,vec3,vec2,map_extend,map_empty] using h
  exact (derived A hA).trans ((realize_compare N.rel _ _ _ _ _ _).mp ht
    J.seed J.seedIndex x y ⟨hx,hy⟩)

theorem seed_application_unique {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{w}} (C : BaseClosure W base) (U : InternalU W)
    (J : LiftCoding W base N) (derived : J.Derived U) (f : IFun W) (x y : N.Carrier)
    (hx : applicationAt N.rel J.application (J.j (J.graphCode f)) J.seed x)
    (hy : applicationAt N.rel J.application (J.j (J.graphCode f)) J.seed y) :
    x = y := by
  apply (seed_comparison C U J derived false f f x y hx hy).mp
  exact U.upwards W.wholeOK (C.agreeOK f f) (fun _ _ => rfl) U.whole

theorem seed_eq_iff {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{w}} (C : BaseClosure W base) (U : InternalU W)
    (J : LiftCoding W base N) (derived : J.Derived U) (f g : IFun W) :
    U.Large (agree f g) ↔ J.seedValue f = J.seedValue g :=
  seed_comparison C U J derived false f g _ _ (J.seedValue_spec f) (J.seedValue_spec g)

theorem seed_mem_iff {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{w}} (C : BaseClosure W base) (U : InternalU W)
    (J : LiftCoding W base N) (derived : J.Derived U) (f g : IFun W) :
    U.Large (related base f g) ↔ N.rel (J.seedValue f) (J.seedValue g) :=
  seed_comparison C U J derived true f g _ _ (J.seedValue_spec f) (J.seedValue_spec g)

/-- The usual factor [f] ↦ j(f)(seed), with descent to the W-internal quotient
proved by the transferred comparison formula. -/
noncomputable def derivedFactor {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{w}} (C : BaseClosure W base) (U : InternalU W)
    (J : LiftCoding W base N) (derived : J.Derived U) :
    InternalUltrapower C U → N.Carrier :=
  Quotient.lift J.seedValue (fun f g h => (seed_eq_iff C U J derived f g).mp h)

theorem derivedFactor_injective {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{w}} (C : BaseClosure W base) (U : InternalU W)
    (J : LiftCoding W base N) (derived : J.Derived U) :
    Function.Injective (derivedFactor C U J derived) := by
  intro x y
  refine Quotient.ind₂ ?_ x y
  intro f g h
  exact @Quotient.sound _ (internalSetoid C U) f g
    ((seed_eq_iff C U J derived f g).mpr h)

theorem derivedFactor_mem {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{w}} (C : BaseClosure W base) (U : InternalU W)
    (J : LiftCoding W base N) (derived : J.Derived U) (x y : InternalUltrapower C U) :
    ultraMem C U x y ↔ N.rel (derivedFactor C U J derived x) (derivedFactor C U J derived y) := by
  exact Quotient.ind₂ (fun f g => seed_mem_iff C U J derived f g) x y

theorem ultrapower_wellFounded {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{w}} (C : BaseClosure W base) (U : InternalU W)
    (J : LiftCoding W base N) (derived : J.Derived U) :
    WellFounded (ultraMem C U) :=
  Subrelation.wf (fun h => (derivedFactor_mem C U J derived _ _).mp h)
    (InvImage.wf (derivedFactor C U J derived) N.rel_wf)

theorem ultrapower_set_like {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{w}} (C : BaseClosure W base) (U : InternalU W)
    (J : LiftCoding W base N) (derived : J.Derived U) (x : InternalUltrapower C U) :
    Nonempty (Ambient.SmallPred.{w,max u v} (ultraMem C U) x) :=
  Ambient.small_predecessors (fun x => (derivedFactor C U J derived x).val)
    (fun {_ _} h => derivedFactor_injective C U J derived (Subtype.ext h))
    (derivedFactor_mem C U J derived) x

/-- Ordinary extensionality as a closed formula in the membership language. -/
def extensionalityFormula : Formula 0 :=
  Formula.all (Formula.all
    ((Formula.all ((Formula.mem 0 2).iff (.mem 0 1))).imp (.eq 1 0)))

theorem realize_extensionality {A : Type w} (R : A → A → Prop) :
    realize R extensionalityFormula emptyEnv ↔ Ambient.Extensional R := by
  simp only [extensionalityFormula, realize_all, realize_imp, realize_iff, realize,
    Ambient.Extensional]
  rfl

theorem ultrapower_extensional {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (U : InternalU W) (uc : UChoice U) (a₀ : M)
    (hExt : Ambient.Extensional base) : Ambient.Extensional (ultraMem C U) := by
  apply (realize_extensionality (ultraMem C U)).mp
  have hb := (realize_extensionality base).mpr hExt
  have hu : U.Large (evSet base extensionalityFormula (emptyEnv : Fin 0 → IFun W)) := by
    apply U.upwards W.wholeOK (C.separation _ _) ?_ U.whole
    intro i _
    have he : atIndex (emptyEnv : Fin 0 → IFun W) i = (emptyEnv : Fin 0 → M) := by
      funext j
      exact Fin.elim0 j
    dsimp only [evSet]
    rwa [he]
  simpa only [map_empty] using (los C U uc a₀ extensionalityFormula emptyEnv).mpr hu

/-- Choose a range-bounded representative of a predecessor of [f] by
keeping g on its membership set and using one fixed fallback elsewhere.
The additional operation is just Separation for restriction of a graph. -/
theorem bounded_predecessor_representative {W : InternalData I M} {base : M → M → Prop}
    (C : BaseClosure W base) (U : InternalU W)
    (restriction : ∀ (A : I → Prop) (g : IFun W), W.SetOK A →
      W.GraphOK (fun i x => A i ∧ x = g.val i))
    (f g : IFun W) (h : U.Large (related base g f))
    (Bound : M → Prop) (a₀ : M) (h₀ : Bound a₀)
    (hBound : ∀ i x, base x (f.val i) → Bound x) :
    ∃ g' : IFun W, classOf C U g' = classOf C U g ∧ ∀ i, Bound (g'.val i) := by
  classical
  let A := related base g f
  let u (i : I) := if A i then g.val i else a₀
  have hA := C.relatedOK g f
  have hu : W.GraphOK (fun i x => x = u i) := by
    have he : (fun i x => x = u i) =
        (fun i x => (A i ∧ x = g.val i) ∨ (¬ A i ∧ x = a₀)) := by
      funext i x
      by_cases hi : A i <;> simp [u,hi]
    rw [he]
    exact W.unionGraphOK (restriction A g hA) (W.constantOnOK (W.complOK hA) a₀)
  let g' : IFun W := ⟨u,hu⟩
  refine ⟨g', ?_, ?_⟩
  · apply @Quotient.sound _ (internalSetoid C U) g' g
    change U.Large (agree g' g)
    exact U.upwards hA (C.agreeOK g' g) (fun i hi => ite_eq_left hi) h
  · intro i
    change Bound (u i)
    by_cases hi : A i
    · simpa only [u,ite_eq_left hi] using hBound i (g.val i) hi
    · simpa only [u,ite_eq_right hi] using h₀

/-- With the displayed internal-model and lifted-coding inputs, the
internal ultrapower admits an injective membership-isomorphism onto a
transitive class of actual well-founded extensional sets. -/
theorem ultrapower_transitive_collapse {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{w}} (C : BaseClosure W base) (U : InternalU W)
    (J : LiftCoding W base N) (derived : J.Derived U)
    (uc : UChoice U) (a₀ : M) (hExt : Ambient.Extensional base) :
    ∃ collapse : InternalUltrapower C U → Ambient.VSet.{w}, Function.Injective collapse ∧
      (∀ x y, ultraMem C U x y ↔ Ambient.mem (collapse x) (collapse y)) ∧
      (∀ x z, Ambient.mem z (collapse x) → ∃ y, collapse y = z) := by
  classical
  let wf := ultrapower_wellFounded C U J derived
  let sm (x : InternalUltrapower C U) := Classical.choice (ultrapower_set_like C U J derived x)
  have ex := ultrapower_extensional C U uc a₀ hExt
  exact ⟨Ambient.collapse wf sm, Ambient.collapse_injective wf sm ex,
    Ambient.collapse_iff wf sm ex, Ambient.collapse_transitive wf sm⟩

#print axioms derivedFactor_injective
#print axioms derivedFactor_mem
#print axioms ultrapower_wellFounded
#print axioms ultrapower_set_like
#print axioms bounded_predecessor_representative
#print axioms ultrapower_transitive_collapse

end KaragilaYuan.InternalLos
