import KYActualPositive

/-! A set-sized, internally coded slice of the actual W-ultrapower.
Every representative here is an exact Kuratowski graph in the source
model, not an arbitrary metatheoretic function. -/
namespace KYGroundModel.BoundedUltrapower

open KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge
open KYForcingNames
open scoped Classical
universe u v

section SetModel

variable {X : Set ZFSet.{u}}
abbrev Elem (X : Set ZFSet.{u}) := {a // a ∈ X}
def Mem (a b : Elem X) : Prop := a.val ∈ b.val

def Tr (X : Set ZFSet.{u}) : Prop :=
  ∀ ⦃a b⦄, a ∈ b → b ∈ X → a ∈ X

def Sep (X : Set ZFSet.{u}) : Prop :=
  ∀ {n} (φ : Formula (n+1)) (ρ : Fin n → Elem X) (a : Elem X),
    ∃ b : Elem X, ∀ z : Elem X, Mem z b ↔ Mem z a ∧ realize Mem φ (extend z ρ)

def Repl (X : Set ZFSet.{u}) : Prop :=
  ∀ {n} (φ : Formula (n+2)) (ρ : Fin n → Elem X) (a : Elem X),
    (∀ x : Elem X, Mem x a → ∃! y : Elem X, realize Mem φ (extend y (extend x ρ))) →
    ∃ b : Elem X, ∀ z : Elem X, Mem z b ↔
      ∃ x : Elem X, Mem x a ∧ realize Mem φ (extend z (extend x ρ))

def Pairs (X : Set ZFSet.{u}) : Prop :=
  ∀ a b : Elem X, ({a.val,b.val} : ZFSet.{u}) ∈ X

theorem ext_val (hX : Tr X) (a b : Elem X)
    (h : ∀ z : Elem X, Mem z a ↔ Mem z b) : a = b := by
  apply Subtype.ext
  ext z
  exact ⟨fun hz => (h ⟨z,hX hz a.property⟩).1 hz,
    fun hz => (h ⟨z,hX hz b.property⟩).2 hz⟩

/-- Exact, first-order Kuratowski-pair formula. -/
def pairF {n} (z a b : Fin n) : Formula n :=
  .ex (.ex
    ((Formula.all ((Formula.mem 0 2).iff (.eq 0 a.succ.succ.succ))).and
     ((Formula.all ((Formula.mem 0 1).iff
        (Axioms.disj (.eq 0 a.succ.succ.succ) (.eq 0 b.succ.succ.succ)))).and
       (Formula.all ((Formula.mem 0 z.succ.succ.succ).iff
         (Axioms.disj (.eq 0 2) (.eq 0 1)))))))

theorem realize_pairF (hX : Tr X) (hP : Pairs X)
    {n} (z a b : Fin n) (ρ : Fin n → Elem X) :
    realize Mem (pairF z a b) ρ ↔ (ρ z).val = ZFSet.pair (ρ a).val (ρ b).val := by
  simp only [pairF,realize,realize_all,realize_iff,Axioms.realize_disj]
  change (∃ r s : Elem X, (∀ t, Mem t r ↔ t = ρ a) ∧
    (∀ t, Mem t s ↔ t = ρ a ∨ t = ρ b) ∧ (∀ t, Mem t (ρ z) ↔ t = r ∨ t = s)) ↔ _
  have pairMem (x y w : Elem X) :
      w.val ∈ ({x.val,y.val} : ZFSet.{u}) ↔ w = x ∨ w = y :=
    ZFSet.mem_pair.trans (or_congr ⟨Subtype.ext,congrArg Subtype.val⟩
      ⟨Subtype.ext,congrArg Subtype.val⟩)
  let r : Elem X := ⟨{(ρ a).val}, by simpa only [ZFSet.pair_eq_singleton] using hP (ρ a) (ρ a)⟩
  let s : Elem X := ⟨{(ρ a).val,(ρ b).val},hP (ρ a) (ρ b)⟩
  have hr (t : Elem X) : Mem t r ↔ t = ρ a :=
    ZFSet.mem_singleton.trans ⟨Subtype.ext,congrArg Subtype.val⟩
  have hs (t : Elem X) : Mem t s ↔ t = ρ a ∨ t = ρ b := pairMem _ _ _
  let pair : Elem X := ⟨{r.val,s.val},hP r s⟩
  constructor
  · rintro ⟨r',s',hr',hs',hz⟩
    have her : r' = r := ext_val hX _ _ (fun t => (hr' t).trans (hr t).symm)
    have hes : s' = s := ext_val hX _ _ (fun t => (hs' t).trans (hs t).symm)
    subst r'
    subst s'
    exact congrArg Subtype.val (ext_val hX _ pair (fun t => (hz t).trans (pairMem _ _ _).symm))
  · intro hz
    exact ⟨r,s,hr,hs,fun t => by
      change t.val ∈ (ρ z).val ↔ _
      rw [hz]
      exact pairMem r s t⟩

/-- Ordered pair of variables a,b belongs to graph g. -/
def pairInF {n} (a b g : Fin n) : Formula n :=
  .ex ((Formula.mem 0 g.succ).and (pairF 0 a.succ b.succ))

theorem realize_pairInF (hX : Tr X) (hP : Pairs X)
    {n} (a b g : Fin n) (ρ : Fin n → Elem X) :
    realize Mem (pairInF a b g) ρ ↔ ZFSet.pair (ρ a).val (ρ b).val ∈ (ρ g).val := by
  simp only [pairInF,realize,realize_pairF hX hP]
  change (∃ p : Elem X, Mem p (ρ g) ∧ p.val = _) ↔ _
  exact ⟨fun ⟨_,hp,e⟩ => e ▸ hp, fun hp => ⟨⟨_,hX hp (ρ g).property⟩,hp,rfl⟩⟩

/-- The candidate is already a subset of K × t. Check totality and uniqueness. -/
def graphIntoF : Formula 2 :=
  Formula.all ((Formula.mem 0 2).imp
    (.ex ((pairInF 1 0 2).and
      (Formula.all ((pairInF 2 0 3).imp (.eq 0 1))))))

theorem realize_graphIntoF (hX : Tr X) (hP : Pairs X) (g K : Elem X) :
    realize Mem graphIntoF (vec2 g K) ↔
      ∀ i ∈ K.val, ∃! y, ZFSet.pair i y ∈ g.val := by
  simp only [graphIntoF,realize,realize_imp,realize_all,realize_pairInF hX hP]
  change (∀ i : Elem X, Mem i K →
    ∃ y : Elem X, ZFSet.pair i.val y.val ∈ g.val ∧
      ∀ y' : Elem X, ZFSet.pair i.val y'.val ∈ g.val → y' = y) ↔ _
  have hRight {i y : ZFSet.{u}} (hy : ZFSet.pair i y ∈ g.val) : y ∈ X :=
    hX (ZFSet.mem_pair.mpr (.inr rfl))
      (hX (ZFSet.mem_pair.mpr (.inr rfl)) (hX hy g.property))
  constructor
  · intro h i hi
    obtain ⟨y,hy,uniq⟩ := h ⟨i,hX hi K.property⟩ hi
    exact ⟨y.val,hy,fun z hz => congrArg Subtype.val (uniq ⟨z,hRight hz⟩ hz)⟩
  · intro h i hi
    obtain ⟨y,hy,uniq⟩ := h i.val hi
    exact ⟨⟨y,hRight hy⟩,hy,fun z hz => Subtype.ext (uniq z.val hz)⟩

/-- The internally coded set of actual W functions K → t.
The powerset input contains exactly W subsets, not all ambient subsets. -/
theorem graph_pool (hX : Tr X) (hP : Pairs X) (hSep : Sep X)
    (K t prod power : Elem X) (hprod : prod.val = ZFSet.prod K.val t.val)
    (hpower : ∀ g : Elem X, Mem g power ↔ g.val ⊆ prod.val) :
    ∃ F : Elem X, ∀ g : Elem X, Mem g F ↔ ZFSet.IsFunc K.val t.val g.val := by
  obtain ⟨F,hF⟩ := hSep graphIntoF (fun _ => K) power
  have hEnv (g : Elem X) : extend g (fun _ : Fin 1 => K) = vec2 g K := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  refine ⟨F,fun g => ?_⟩
  change Mem g F ↔ (g.val ⊆ ZFSet.prod K.val t.val ∧ ∀ i ∈ K.val, ∃! y, ZFSet.pair i y ∈ g.val)
  rw [hF,hEnv,realize_graphIntoF hX hP,hpower,hprod]

end SetModel

section Actual

variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}

local notation "X" => (Set.ofPred (InW V (acceptable H) F))
local notation "W₀" => WType V (acceptable H) F
local notation "D" => groundData O

theorem actual_tr : Tr X := by
  intro a b hab hb
  exact transitive hb hab

/-- Every trace-coded W function whose values land in t has an exact W
graph in the graph pool: remove junk outside the true product. -/
theorem exact_bounded_graph (hSep : Sep X) (K t prod : W₀)
    (hprod : prod.val = ZFSet.prod K.val t.val)
    (indexes : ∀ i : ZFSet.{u}, i ∈ K.val ↔ ∃ j, idx j = i)
    (f : IFun D) (hf : ∀ i, WMem (f.val i) t) :
    ∃ g : W₀, ZFSet.IsFunc K.val t.val g.val ∧
      ∀ a, a ∈ g.val ↔ ∃ i, a = ZFSet.pair (idx i) (f.val i).val := by
  obtain ⟨g,hg⟩ := f.property
  have htrace (i : I) (a : W₀) : a = f.val i ↔ ZFSet.pair (idx i) a.val ∈ g.val := by
    change (fun i a => a = f.val i) i a ↔ _
    rw [hg]
  obtain ⟨g',hg'⟩ := hSep (.mem 0 1) (fun _ => g) prod
  have hcode (z : W₀) : WMem z g' ↔ WMem z prod ∧ WMem z g := by
    have hEnv : extend z (fun _ : Fin 1 => g) = vec2 z g := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
    have hh := hg' z
    rw [hEnv] at hh
    exact hh
  have g'_iff (a : ZFSet.{u}) : a ∈ g'.val ↔ a ∈ prod.val ∧ a ∈ g.val := by
    constructor
    · intro ha
      exact (hcode ⟨a,transitive g'.property ha⟩).1 ha
    · rintro ⟨hp,ha⟩
      exact (hcode ⟨a,transitive prod.property hp⟩).2 ⟨hp,ha⟩
  have g'_exact (a : ZFSet.{u}) : a ∈ g'.val ↔ ∃ i, a = ZFSet.pair (idx i) (f.val i).val := by
    rw [g'_iff,hprod]
    constructor
    · rintro ⟨h₁,h₂⟩
      obtain ⟨i,hi,y,hy,ea⟩ := ZFSet.mem_prod.mp h₁
      subst a
      obtain ⟨j,rfl⟩ := (indexes i).mp hi
      have hVal := (htrace j ⟨y,transitive t.property hy⟩).2 h₂
      exact ⟨j,congrArg (ZFSet.pair (idx j)) (congrArg Subtype.val hVal)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨ZFSet.pair_mem_prod.mpr ⟨(indexes (idx i)).2 ⟨i,rfl⟩,hf i⟩,
        (htrace i (f.val i)).1 rfl⟩
  refine ⟨g',⟨fun a ha => (hprod ▸ ((g'_iff a).1 ha).1),?_⟩,g'_exact⟩
  intro i hi
  obtain ⟨j,rfl⟩ := (indexes i).mp hi
  refine ⟨(f.val j).val,(g'_exact _).2 ⟨j,rfl⟩,?_⟩
  intro a ha
  have hp := ((g'_iff _).1 ha).1
  rw [hprod,ZFSet.pair_mem_prod] at hp
  exact congrArg Subtype.val ((htrace j ⟨a,transitive t.property hp.2⟩).2 ((g'_iff _).1 ha).2)

/-- Real restriction of a W graph by its index trace. -/
def restrictByF : Formula 2 :=
  .ex (.ex ((pairF 2 1 0).and (.mem 1 3)))

theorem actual_restrict_graph (hPairs : Pairs X) (hSep : Sep X)
    (A : I → Prop) (f : IFun D) (hA : (groundData O).SetOK A) :
    (groundData O).GraphOK (fun i a => A i ∧ a = f.val i) := by
  obtain ⟨S,hS⟩ := hA
  obtain ⟨g,hg⟩ := f.property
  obtain ⟨g',hg'⟩ := hSep restrictByF (fun _ => S) g
  have test (p : W₀) :
      realize (@Mem X) restrictByF (extend p (fun _ : Fin 1 => S)) ↔
        ∃ i y : W₀, p.val = ZFSet.pair i.val y.val ∧ WMem i S := by
    simp only [restrictByF,realize,realize_pairF (actual_tr (V := V) (H := H) (F := F)) hPairs]
    rfl
  refine ⟨g',?_⟩
  funext i a
  apply propext
  have af (x : W₀) : x = f.val i ↔ ZFSet.pair (idx i) x.val ∈ g.val := by
    change (fun i x => x = f.val i) i x ↔ _
    rw [hg]
  have hi : A i ↔ idx i ∈ S.val := by rw [hS]
  constructor
  · rintro ⟨hai,hea⟩
    have hpg := (af a).1 hea
    let p : W₀ := ⟨ZFSet.pair (idx i) a.val,transitive g.property hpg⟩
    exact (hg' p).2 ⟨hpg,(test p).2
      ⟨⟨idx i,transitive S.property (hi.1 hai)⟩,a,rfl,hi.1 hai⟩⟩
  · intro ha
    let p : W₀ := ⟨ZFSet.pair (idx i) a.val,transitive g'.property ha⟩
    obtain ⟨hpg,htest⟩ := (hg' p).1 ha
    obtain ⟨j,b,hjb,hj⟩ := (test p).1 htest
    exact ⟨hi.2 ((ZFSet.pair_inj.1 hjb).1.symm ▸ hj), (af _).2 hpg⟩

/-- The internally represented bounded part of the class ultrapower. -/
def InSlice (C : BaseClosure D WMem) (U : InternalU D) (t : W₀)
    (x : InternalUltrapower C U) : Prop :=
  ∃ f : IFun D, classOf C U f = x ∧ ∀ i, WMem (f.val i) t

theorem inSlice_downwards (hPairs : Pairs X) (hSep : Sep X)
    (C : BaseClosure D WMem) (U : InternalU D) (t a₀ : W₀) (h₀ : WMem a₀ t)
    (ht : t.val.IsTransitive) {x y : InternalUltrapower C U} :
    InSlice C U t y → ultraMem C U x y → InSlice C U t x := by
  rintro ⟨f,rfl,hf⟩ h
  induction x using Quotient.inductionOn with
  | h g =>
    change U.Large (related WMem g f) at h
    exact bounded_predecessor_representative C U (actual_restrict_graph hPairs hSep)
      f g h (fun a => WMem a t) a₀ h₀ (fun i a ha => ht _ (hf i) ha)

theorem inSlice_constant (C : BaseClosure D WMem) (U : InternalU D) {t a : W₀}
    (ha : WMem a t) : InSlice C U t (classOf C U (IFun.constant D a)) :=
  ⟨IFun.constant D a,rfl,fun _ => ha⟩

end Actual

section QuotientObjects

variable {X : Set ZFSet.{u}}

theorem map_vec2_local {A B : Type*} (k : A → B) (a b : A) :
    (fun i => k (vec2 a b i)) = vec2 (k a) (k b) := by
  simp only [vec2,map_extend,map_empty]

def vec5 {A : Type*} (a b c d e : A) : Fin 5 → A := extend a (vec4 b c d e)

theorem map_vec4_local {A B : Type*} (k : A → B) (a b c d : A) :
    (fun i => k (vec4 a b c d i)) = vec4 (k a) (k b) (k c) (k d) := by
  simp only [vec4,map_extend,map_vec3]

/-- Free variables are class, representative, function pool and two parameters. -/
def classF (E : Formula 4) : Formula 5 :=
  Formula.all ((Formula.mem 0 1).iff
    ((Formula.mem 0 3).and (E.rename (vec4 0 2 4 5))))

theorem realize_classF (E : Formula 4) (q f B K U : Elem X) :
    realize Mem (classF E) (vec5 q f B K U) ↔
      ∀ g : Elem X, Mem g q ↔ Mem g B ∧ realize Mem E (vec4 g f K U) := by
  simp only [classF,realize_all,realize_iff,realize_rename,realize,map_vec4_local]
  rfl

/-- Replacement assembles the actual set of equivalence classes of bounded
representatives. No simultaneous choice of representatives is needed. -/
theorem quotient_object (hX : Tr X) (hSep : Sep X) (hRep : Repl X)
    (E : Formula 4) (B K U : Elem X) :
    ∃ Q : Elem X, ∀ q : Elem X, Mem q Q ↔
      ∃ f : Elem X, Mem f B ∧ realize Mem (classF E) (vec5 q f B K U) := by
  have hEnv (q f : Elem X) : extend q (extend f (vec3 B K U)) = vec5 q f B K U := by
    rfl
  have hTot (r : Elem X) (_ : Mem r B) :
      ∃! q : Elem X, realize Mem (classF E) (extend q (extend r (vec3 B K U))) := by
    obtain ⟨q,hq⟩ := hSep E (vec3 r K U) B
    refine ⟨q,?_⟩
    simp only [hEnv,realize_classF]
    exact ⟨hq,fun z hz => ext_val hX _ _ (fun g => (hz g).trans (hq g).symm)⟩

  obtain ⟨Q,hQ⟩ := hRep (classF E) (vec3 B K U) B hTot
  exact ⟨Q,fun q => by simpa only [hEnv] using hQ q⟩

/-- Relate two class codes by existential witnesses from the actual class
objects, themselves subsets of the bounded graph pool. -/
def quotientEdgeF (R : Formula 4) : Formula 3 :=
  .ex (.ex (.ex (.ex
    ((pairF 4 3 2).and
      ((Formula.mem 1 3).and ((Formula.mem 0 2).and (R.rename (vec4 1 0 5 6))))))))

theorem realize_quotientEdgeF (hX : Tr X) (hP : Pairs X)
    (R : Formula 4) (p K U : Elem X) :
    realize Mem (quotientEdgeF R) (vec3 p K U) ↔
      ∃ a b f g : Elem X, p.val = ZFSet.pair a.val b.val ∧
        Mem f a ∧ Mem g b ∧ realize Mem R (vec4 f g K U) := by
  simp only [quotientEdgeF,realize,realize_pairF hX hP,realize_rename,map_vec4_local]
  rfl

/-- Separate the actual quotient relation from the internal product Q × Q. -/
theorem quotient_relation (hX : Tr X) (hP : Pairs X) (hSep : Sep X)
    (R : Formula 4) (Q prod K U : Elem X) (hprod : prod.val = ZFSet.prod Q.val Q.val) :
    ∃ S : Elem X, S.val ⊆ prod.val ∧
      ∀ a b : Elem X, Mem a Q → Mem b Q →
        (ZFSet.pair a.val b.val ∈ S.val ↔
          ∃ f g : Elem X, Mem f a ∧ Mem g b ∧ realize Mem R (vec4 f g K U)) := by
  obtain ⟨S,hS⟩ := hSep (quotientEdgeF R) (vec2 K U) prod
  refine ⟨S,fun z hz => ((hS ⟨z,hX hz S.property⟩).1 hz).1,?_⟩
  intro a b ha hb
  have hp : ZFSet.pair a.val b.val ∈ prod.val :=
    hprod ▸ ZFSet.pair_mem_prod.mpr ⟨ha,hb⟩
  let p : Elem X := ⟨_,hX hp prod.property⟩
  change Mem p S ↔ _
  rw [hS]
  change (Mem p prod ∧ realize Mem (quotientEdgeF R) (vec3 p K U)) ↔ _
  rw [realize_quotientEdgeF hX hP]
  constructor
  · rintro ⟨_,a',b',f,g,he,hf,hg,hr⟩
    have h := ZFSet.pair_inj.mp he
    exact ⟨f,g,(Subtype.ext h.1 : a = a') ▸ hf,(Subtype.ext h.2 : b = b') ▸ hg,hr⟩
  · rintro ⟨f,g,hf,hg,hr⟩
    exact ⟨hp,a,b,f,g,rfl,hf,hg,hr⟩

end QuotientObjects

section Transport

variable {X : Set ZFSet.{u}} {A : Type v}
variable {R : A → A → Prop}

/-- Interpret the actual coded quotient as precisely the downwards-closed
bounded part of the class ultrapower, with well-foundedness and
extensionality proved from that interpretation. -/
theorem quotient_transport (hX : Tr X) (B Q S K U : Elem X)
    (E L : Formula 4)
    (hQ : ∀ q : Elem X, Mem q Q ↔
      ∃ f : Elem X, Mem f B ∧ realize Mem (classF E) (vec5 q f B K U))
    (hS : ∀ a b : Elem X, Mem a Q → Mem b Q →
      (ZFSet.pair a.val b.val ∈ S.val ↔
        ∃ f g : Elem X, Mem f a ∧ Mem g b ∧ realize Mem L (vec4 f g K U)))
    (value : {g : Elem X // Mem g B} → A)
    (hE : ∀ f g, realize Mem E (vec4 f.val g.val K U) ↔ value f = value g)
    (hL : ∀ f g, realize Mem L (vec4 f.val g.val K U) ↔ R (value f) (value g))
    (wf : WellFounded R) (ext : Ambient.Extensional R)
    (down : ∀ {a b}, R a b → b ∈ Set.range value → a ∈ Set.range value)
    (hSep : Sep X) :
    ∃ e : {q : Elem X // Mem q Q} → A,
      Function.Injective e ∧ Set.range e = Set.range value ∧
      (∀ a b, ZFSet.pair a.val.val b.val.val ∈ S.val ↔ R (e a) (e b)) ∧
      WellFounded (fun a b : {q : Elem X // Mem q Q} =>
        ZFSet.pair a.val.val b.val.val ∈ S.val) ∧
      Ambient.Extensional (fun a b : {q : Elem X // Mem q Q} =>
        ZFSet.pair a.val.val b.val.val ∈ S.val) ∧
      (∀ q f, Mem f q.val ↔ ∃ h : Mem f B, value ⟨f,h⟩ = e q) := by
  classical
  let rep (q : {q : Elem X // Mem q Q}) : {g : Elem X // Mem g B} :=
    ⟨Classical.choose ((hQ _).1 q.property), (Classical.choose_spec ((hQ _).1 q.property)).1⟩
  let e := value ∘ rep
  have code (q : {q : Elem X // Mem q Q}) (f : Elem X) :
      Mem f q.val ↔ ∃ h : Mem f B, value ⟨f,h⟩ = e q := by
    have spec := (realize_classF E _ _ _ _ _).1 (Classical.choose_spec ((hQ _).1 q.property)).2 f
    change (Mem f q.val ↔ Mem f B ∧ realize Mem E (vec4 f (rep q).val K U)) at spec
    constructor
    · intro h
      exact ⟨(spec.1 h).1,(hE ⟨f,(spec.1 h).1⟩ (rep q)).1 (spec.1 h).2⟩
    · rintro ⟨h,he⟩
      exact spec.2 ⟨h,(hE ⟨f,h⟩ (rep q)).2 he⟩
  have ei : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    apply ext_val hX
    intro f
    rw [code,code,h]
  have er : Set.range e = Set.range value := by
    ext a
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨rep q,rfl⟩
    · rintro ⟨f,rfl⟩
      obtain ⟨q,hq⟩ := hSep E (vec3 f.val K U) B
      have hclass : realize Mem (classF E) (vec5 q f.val B K U) := by
        apply (realize_classF E _ _ _ _ _).2
        intro a
        exact hq a
      let q' : {q : Elem X // Mem q Q} := ⟨q,(hQ q).2 ⟨f.val,f.property,hclass⟩⟩
      have hfq : Mem f.val q :=
        ((realize_classF E _ _ _ _ _).1 hclass f.val).2 ⟨f.property,(hE f f).2 rfl⟩
      have he := (code q' f.val).1 hfq
      obtain ⟨_,hf⟩ := he
      exact ⟨q',hf.symm⟩
  have em (a b : {q : Elem X // Mem q Q}) :
      ZFSet.pair a.val.val b.val.val ∈ S.val ↔ R (e a) (e b) := by
    rw [hS _ _ a.property b.property]
    constructor
    · rintro ⟨f,g,hf,hg,hL'⟩
      obtain ⟨hfb,ef⟩ := (code a f).1 hf
      obtain ⟨hgb,eg⟩ := (code b g).1 hg
      exact ef ▸ eg ▸ (hL ⟨f,hfb⟩ ⟨g,hgb⟩).1 hL'
    · intro h
      exact ⟨(rep a).val,(rep b).val,(code a _).2 ⟨(rep a).property,rfl⟩,
        (code b _).2 ⟨(rep b).property,rfl⟩,(hL (rep a) (rep b)).2 h⟩
  refine ⟨e,ei,er,em,Subrelation.wf (fun {a b} h => (em a b).1 h) (InvImage.wf e wf),?_,code⟩
  intro a b h
  apply ei
  apply ext
  intro z
  constructor
  · intro hza
    have hz := down hza (er ▸ (show e a ∈ Set.range e from ⟨a,rfl⟩))
    rw [← er] at hz
    obtain ⟨x,rfl⟩ := hz
    exact (em x b).1 ((h x).1 ((em x a).2 hza))
  · intro hzb
    have hz := down hzb (er ▸ (show e b ∈ Set.range e from ⟨b,rfl⟩))
    rw [← er] at hz
    obtain ⟨x,rfl⟩ := hz
    exact (em x a).1 ((h x).2 ((em x b).2 hzb))

/-- Uniqueness comparison with an external transitive class collapse.
This theorem compares values, not just the two carrier order types. -/
theorem unique_on_downwards_slice {Q : Type*} (j : Q → A) (c : A → ZFSet.{u})
    (localCollapse : Q → ZFSet.{u}) (wf : WellFounded R)
    (down : ∀ {a b}, R a (j b) → ∃ q, j q = a)
    (c_rec : ∀ a z, z ∈ c a ↔ ∃ b, R b a ∧ c b = z)
    (cLocal : ∀ a z, z ∈ localCollapse a ↔ ∃ b, R (j b) (j a) ∧ localCollapse b = z) :
    ∀ q, localCollapse q = c (j q) := by
  have wf' := InvImage.wf j wf
  intro q
  refine wf'.induction (C := fun q => localCollapse q = c (j q)) q ?_
  intro a ih
  apply ZFSet.ext
  intro z
  rw [cLocal,c_rec]
  constructor
  · rintro ⟨b,h,he⟩
    exact ⟨j b,h,(ih b h).symm.trans he⟩
  · rintro ⟨b,h,he⟩
    obtain ⟨q,hq⟩ := down h
    have h' : R (j q) (j a) := hq.symm ▸ h
    exact ⟨q,h',(ih q h').trans (hq.symm ▸ he)⟩

end Transport

section Measure

variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}

local notation "X" => (Set.ofPred (InW V (acceptable H) F))
local notation "W₀" => WType V (acceptable H) F
local notation "D" => groundData O

private abbrev trueMem : W₀ → W₀ → Prop := @Mem X

noncomputable def decode_bounded (K t g : W₀)
    (indexes : ∀ i : ZFSet.{u}, i ∈ K.val ↔ ∃ j, idx j = i)
    (hg : ZFSet.IsFunc K.val t.val g.val) : IFun D := by
  classical
  let vals (i : I) : ∃! y : ZFSet.{u}, ZFSet.pair (idx i) y ∈ g.val :=
    hg.2 _ ((indexes _).2 ⟨i,rfl⟩)
  have hv (i : I) : ZFSet.pair (idx i) (Classical.choose (vals i)) ∈ g.val :=
    (Classical.choose_spec (vals i)).1
  let f (i : I) : W₀ := ⟨Classical.choose (vals i),
    transitive t.property (ZFSet.pair_mem_prod.mp (hg.1 (hv i))).2⟩
  refine ⟨f,g,?_⟩
  funext i x
  apply propext
  exact ⟨fun h => h.symm ▸ hv i,fun h =>
    Subtype.ext ((Classical.choose_spec (vals i)).2 x.val h)⟩

theorem decode_bounded_spec (K t g : W₀)
    (indexes : ∀ i : ZFSet.{u}, i ∈ K.val ↔ ∃ j, idx j = i)
    (hg : ZFSet.IsFunc K.val t.val g.val) (i : I) (x : W₀) :
    ZFSet.pair (idx i) x.val ∈ g.val ↔ x = (decode_bounded (O := O) K t g indexes hg).val i := by
  unfold decode_bounded
  exact ⟨fun h => Subtype.ext ((Classical.choose_spec (hg.2 _ ((indexes _).2 ⟨i,rfl⟩))).2 _ h),
    fun h => h.symm ▸ (Classical.choose_spec (hg.2 _ ((indexes _).2 ⟨i,rfl⟩))).1⟩

theorem decode_bounded_range (K t g : W₀)
    (indexes : ∀ i : ZFSet.{u}, i ∈ K.val ↔ ∃ j, idx j = i)
    (hg : ZFSet.IsFunc K.val t.val g.val) (i : I) :
    WMem ((decode_bounded (O := O) K t g indexes hg).val i) t :=
  (ZFSet.pair_mem_prod.mp (hg.1 ((decode_bounded_spec K t g indexes hg i
    ((decode_bounded (O := O) K t g indexes hg).val i)).2 rfl))).2

/-- At index i compare the values of the two exact graphs f and g. -/
def indexCompareF (kind : Bool) : Formula 3 :=
  .ex (.ex ((pairInF 2 1 3).and
    ((pairInF 2 0 4).and (binaryFormula kind 1 0))))

/-- A trace of the pointwise comparison belongs to the actual measure.
The two parameters are the true index set and actual W measure. -/
def measureCompareF (kind : Bool) : Formula 4 :=
  .ex ((Formula.mem 0 4).and
    ((compareFormula (pairInF 1 0 2) kind).rename (vec4 2 1 0 3)))

theorem realize_indexCompareF (hP : Pairs X) (kind : Bool) (i f g : W₀) :
    realize (trueMem (V := V) (H := H) (F := F)) (indexCompareF kind) (vec3 i f g) ↔
      ∃ a b : W₀, ZFSet.pair i.val a.val ∈ f.val ∧
        ZFSet.pair i.val b.val ∈ g.val ∧ comparison WMem kind a b := by
  simp only [indexCompareF,realize,realize_pairInF actual_tr hP,realize_binary]
  rfl

theorem realize_measureCompareF (hP : Pairs X) (kind : Bool) (f g K U : W₀) :
    realize (trueMem (V := V) (H := H) (F := F)) (measureCompareF kind) (vec4 f g K U) ↔
      ∃ S : W₀, WMem S U ∧
        ∀ i : W₀, WMem i K → ∀ a b : W₀,
          ZFSet.pair i.val a.val ∈ f.val → ZFSet.pair i.val b.val ∈ g.val →
          (WMem i S ↔ comparison WMem kind a b) := by
  simp only [measureCompareF,realize,realize_rename,map_vec4_local,realize_compare]
  apply exists_congr
  intro S
  apply and_congr_right'
  change (∀ i : W₀, WMem i K → ∀ a b : W₀,
    applicationAt (trueMem (V := V) (H := H) (F := F)) (pairInF 1 0 2) f i a ∧
    applicationAt (trueMem (V := V) (H := H) (F := F)) (pairInF 1 0 2) g i b →
    (WMem i S ↔ comparison WMem kind a b)) ↔ _
  have app (r i y : W₀) :
      applicationAt (trueMem (V := V) (H := H) (F := F)) (pairInF 1 0 2) r i y ↔
        ZFSet.pair i.val y.val ∈ r.val :=
    realize_pairInF actual_tr hP 1 0 2 (vec3 y i r)
  simp only [app,and_imp]

theorem measureCompare_exact (hP : Pairs X) (hSep : Sep X)
    (K t U : W₀) (indexes : ∀ i : ZFSet.{u}, i ∈ K.val ↔ ∃ j, idx j = i)
    (U' : InternalU D)
    (same : ∀ s : W₀, WMem s U ↔
      U'.Large (fun i => idx i ∈ s.val) ∧ s.val ⊆ K.val)
    (kind : Bool) (f g : W₀)
    (hf : ZFSet.IsFunc K.val t.val f.val) (hg : ZFSet.IsFunc K.val t.val g.val) :
    realize (trueMem (V := V) (H := H) (F := F)) (measureCompareF kind) (vec4 f g K U) ↔
      U'.Large (fun i => comparison WMem kind
        ((decode_bounded (O := O) K t f indexes hf).val i)
        ((decode_bounded (O := O) K t g indexes hg).val i)) := by
  let fi := decode_bounded (O := O) K t f indexes hf
  let gi := decode_bounded (O := O) K t g indexes hg
  let ii (j : I) : W₀ := ⟨idx j,transitive K.property ((indexes _).2 ⟨j,rfl⟩)⟩
  have ix (p : W₀) (hp : WMem p K) : ∃ j, ii j = p := by
    obtain ⟨j,hj⟩ := (indexes p.val).1 hp
    exact ⟨j,Subtype.ext hj⟩
  have hi (j : I) : WMem (ii j) K := (indexes _).2 ⟨j,rfl⟩
  have fSpec (j : I) (a : W₀) : ZFSet.pair (ii j).val a.val ∈ f.val ↔ a = fi.val j :=
    decode_bounded_spec K t f indexes hf j a
  have gSpec (j : I) (b : W₀) : ZFSet.pair (ii j).val b.val ∈ g.val ↔ b = gi.val j :=
    decode_bounded_spec K t g indexes hg j b
  rw [realize_measureCompareF hP]
  constructor
  · rintro ⟨S,hSU,hS⟩
    have trace : (fun i => idx i ∈ S.val) =
        (fun i => comparison WMem kind (fi.val i) (gi.val i)) := by
      funext j
      exact propext (hS _ (hi j) _ _ ((fSpec j _).2 rfl) ((gSpec j _).2 rfl))
    rw [← trace]
    exact ((same S).1 hSU).1
  · intro h
    obtain ⟨S,hS⟩ := hSep (indexCompareF kind) (vec2 f g) K
    have trace (j : I) : WMem (ii j) S ↔ comparison WMem kind (fi.val j) (gi.val j) := by
      rw [show WMem (ii j) S ↔ WMem (ii j) K ∧
        realize (trueMem (V := V) (H := H) (F := F)) (indexCompareF kind) (vec3 (ii j) f g)
          from hS (ii j),realize_indexCompareF hP]
      constructor
      · rintro ⟨_,a,b,ha,hb,hab⟩
        exact (fSpec j a).1 ha ▸ (gSpec j b).1 hb ▸ hab
      · intro hr
        exact ⟨hi j,_,_,(fSpec j _).2 rfl,(gSpec j _).2 rfl,hr⟩
    have trEq : (fun j => idx j ∈ S.val) =
        (fun i => comparison WMem kind (fi.val i) (gi.val i)) :=
      funext fun j => propext (trace j)
    have hSU : WMem S U := (same S).2
      ⟨by rw [trEq]; exact h, fun s hs => ((hS ⟨s,transitive S.property hs⟩).1 hs).1⟩
    refine ⟨S,hSU,?_⟩
    intro i hi a b ha hb
    obtain ⟨j,rfl⟩ := ix i hi
    exact (fSpec j a).1 ha ▸ (gSpec j b).1 hb ▸ trace j

end Measure

section ActualQuotient

variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}

local notation "X" => (Set.ofPred (InW V (acceptable H) F))
local notation "W₀" => WType V (acceptable H) F
local notation "D" => groundData O

/-- W-set of bounded classes and its W-coded membership relation. The
quotient maps onto exactly the predecessor-closed slice of the class
ultrapower; the code is produced using ZF operations from the original
measure and the bound. -/
theorem actual_bounded_quotient (hPairs : Pairs X) (hSep : Sep X) (hRep : Repl X)
    (products : ∀ a b : W₀, ∃ p : W₀, p.val = ZFSet.prod a.val b.val)
    (powers : ∀ a : W₀, ∃ p : W₀, ∀ g : W₀, WMem g p ↔ g.val ⊆ a.val)
    (K t a₀ U : W₀) (h₀ : WMem a₀ t) (ht : t.val.IsTransitive)
    (indexes : ∀ i : ZFSet.{u}, i ∈ K.val ↔ ∃ j, idx j = i)
    (C : BaseClosure D WMem) (U' : InternalU D)
    (same : ∀ s : W₀, WMem s U ↔ U'.Large (fun i => idx i ∈ s.val) ∧ s.val ⊆ K.val)
    (wf : WellFounded (ultraMem C U')) (hex : Ambient.Extensional (ultraMem C U')) :
    ∃ Q S : W₀, S.val ⊆ ZFSet.prod Q.val Q.val ∧
      ∃ e : {q : W₀ // WMem q Q} → InternalUltrapower C U',
        Function.Injective e ∧ (∀ x, x ∈ Set.range e ↔ InSlice C U' t x) ∧
        (∀ a b, ZFSet.pair a.val.val b.val.val ∈ S.val ↔ ultraMem C U' (e a) (e b)) ∧
        WellFounded (fun a b : {q : W₀ // WMem q Q} =>
          ZFSet.pair a.val.val b.val.val ∈ S.val) ∧
        Ambient.Extensional (fun a b : {q : W₀ // WMem q Q} =>
          ZFSet.pair a.val.val b.val.val ∈ S.val) ∧
        ∀ q (a : W₀), WMem a t →
          ((∃ f : W₀, WMem f q.val ∧ ∀ i : W₀, WMem i K → ZFSet.pair i.val a.val ∈ f.val) ↔
            e q = classOf C U' (IFun.constant D a)) := by
  obtain ⟨p,hp⟩ := products K t
  obtain ⟨power,hpower⟩ := powers p
  obtain ⟨B,hB⟩ := graph_pool actual_tr hPairs hSep K t p power hp hpower
  let E := measureCompareF false
  let L := measureCompareF true
  obtain ⟨Q,hQ⟩ := quotient_object actual_tr hSep hRep E B K U
  obtain ⟨pQ,hpQ⟩ := products Q Q
  obtain ⟨S,hsub,hS⟩ := quotient_relation actual_tr hPairs hSep L Q pQ K U hpQ
  let rep (f : {g : W₀ // WMem g B}) : IFun D :=
    decode_bounded (O := O) K t f.val indexes ((hB f.val).1 f.property)
  let value (f : {g : W₀ // WMem g B}) := classOf C U' (rep f)
  have hE (f g : {g : W₀ // WMem g B}) :
      realize (trueMem (V := V) (H := H) (F := F)) E (vec4 f.val g.val K U) ↔ value f = value g := by
    have h := measureCompare_exact hPairs hSep K t U indexes U' same false f.val g.val
      ((hB f.val).1 f.property) ((hB g.val).1 g.property)
    change _ ↔ classOf C U' (rep f) = classOf C U' (rep g)
    exact h.trans ⟨fun h => @Quotient.sound _ (internalSetoid C U') (rep f) (rep g) h,
      fun h => @Quotient.exact _ (internalSetoid C U') (rep f) (rep g) h⟩
  have hL (f g : {g : W₀ // WMem g B}) :
      realize (trueMem (V := V) (H := H) (F := F)) L (vec4 f.val g.val K U) ↔
        ultraMem C U' (value f) (value g) :=
    measureCompare_exact hPairs hSep K t U indexes U' same true f.val g.val
      ((hB f.val).1 f.property) ((hB g.val).1 g.property)
  have hrange (x : InternalUltrapower C U') : x ∈ Set.range value ↔ InSlice C U' t x := by
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨rep g,rfl,decode_bounded_range K t g.val indexes ((hB _).1 g.property)⟩
    · rintro ⟨f,rfl,hf⟩
      obtain ⟨g,hgf,hg⟩ := exact_bounded_graph hSep K t p hp indexes f hf
      let b : {g : W₀ // WMem g B} := ⟨g,(hB g).2 hgf⟩
      have hrep : rep b = f := by
        apply Subtype.ext
        funext i
        exact ((decode_bounded_spec K t g indexes hgf i (f.val i)).1
          ((hg _).2 ⟨i,rfl⟩)).symm
      exact ⟨b,congrArg (classOf C U') hrep⟩
  have down {a b : InternalUltrapower C U'} (hab : ultraMem C U' a b)
      (hb : b ∈ Set.range value) : a ∈ Set.range value :=
    (hrange a).2 (inSlice_downwards hPairs hSep C U' t a₀ h₀ ht ((hrange b).1 hb) hab)
  obtain ⟨e,ei,er,em,ewf,eex,ecode⟩ :=
    quotient_transport actual_tr B Q S K U E L hQ hS value hE hL wf hex down hSep
  refine ⟨Q,S,hpQ ▸ hsub,e,ei,fun x => er ▸ hrange x,em,ewf,eex,?_⟩
  intro q a ha
  constructor
  · rintro ⟨f,hfq,hf⟩
    obtain ⟨hb,he⟩ := (ecode q f).1 hfq
    let b : {g : W₀ // WMem g B} := ⟨f,hb⟩
    have hbConst : rep b = IFun.constant D a := by
      apply Subtype.ext
      funext i
      let i' : W₀ := ⟨idx i,transitive K.property ((indexes _).2 ⟨i,rfl⟩)⟩
      exact ((decode_bounded_spec K t f indexes ((hB _).1 hb) i a).1
        (hf i' ((indexes _).2 ⟨i,rfl⟩))).symm
    exact he.symm.trans (congrArg (classOf C U') hbConst)
  · intro he
    obtain ⟨f,hf,hspec⟩ := exact_bounded_graph hSep K t p hp indexes
      (IFun.constant D a) (fun _ => ha)
    let b : {g : W₀ // WMem g B} := ⟨f,(hB f).2 hf⟩
    have hbConst : rep b = IFun.constant D a := by
      apply Subtype.ext
      funext i
      exact ((decode_bounded_spec K t f indexes hf i a).1 ((hspec _).2 ⟨i,rfl⟩)).symm
    refine ⟨f,(ecode q f).2 ⟨b.property,(congrArg (classOf C U') hbConst).trans he.symm⟩,?_⟩
    intro i hi
    obtain ⟨k,hk⟩ := (indexes i.val).1 hi
    exact (hspec _).2 ⟨k,congrArg (fun j => ZFSet.pair j a.val) hk.symm⟩

end ActualQuotient

section Restriction

variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}

local notation "X" => (Set.ofPred (InW V (acceptable H) F))
local notation "W₀" => WType V (acceptable H) F
local notation "D" => groundData O

/-- Standard set-sized well-founded-recursion instance for a transitive
model. The result is the internal graph of the rank recursion on Q.
Neither an ultrapower graph nor a restriction of the diagonal is assumed. -/
def SetRecursion (M : Set ZFSet.{u}) : Prop :=
  ∀ (Q S : Elem M), S.val ⊆ ZFSet.prod Q.val Q.val →
    WellFounded (fun a b : {q : Elem M // Mem q Q} => ZFSet.pair a.val.val b.val.val ∈ S.val) →
    ∃ G : Elem M, ∃ c : {q : Elem M // Mem q Q} → ZFSet.{u},
      (∀ q z, ZFSet.pair q.val.val z ∈ G.val ↔ z = c q) ∧
      ∀ q z, z ∈ c q ↔
        ∃ p, ZFSet.pair p.val.val q.val.val ∈ S.val ∧ c p = z

/-- The only operation on the collapse used by the replacement instance:
look up the value of the class containing a literal constant graph. -/
def restrictionPairF : Formula 5 :=
  .ex (.ex (.ex
    ((Formula.mem 2 5).and ((Formula.mem 1 2).and
     ((Formula.all ((Formula.mem 0 7).imp (pairInF 0 5 2))).and
      ((pairInF 2 0 7).and (pairF 3 4 0)))))))

theorem realize_restrictionPairF (hP : Pairs X) (p a Q K G : W₀) :
    realize (trueMem (V := V) (H := H) (F := F)) restrictionPairF (vec5 p a Q K G) ↔
      ∃ q f z : W₀, WMem q Q ∧ WMem f q ∧
        (∀ i : W₀, WMem i K → ZFSet.pair i.val a.val ∈ f.val) ∧
        ZFSet.pair q.val z.val ∈ G.val ∧ p.val = ZFSet.pair a.val z.val := by
  simp only [restrictionPairF,realize,realize_all,realize_imp,
    realize_pairInF actual_tr hP,realize_pairF actual_tr hP]
  rfl

/-- Under the set-sized recursion instance, the image of the domain and
its exact restriction graph are admitted W objects. No amenability of
the external class collapse is needed. -/
theorem coded_restriction_from_set_recursion
    (hPairs : Pairs X) (hSep : Sep X) (hRep : Repl X)
    (hRec : SetRecursion X)
    (products : ∀ a b : W₀, ∃ p : W₀, p.val = ZFSet.prod a.val b.val)
    (powers : ∀ a : W₀, ∃ p : W₀, ∀ g : W₀, WMem g p ↔ g.val ⊆ a.val)
    (K t a₀ U d : W₀) (h₀ : WMem a₀ t) (ht : t.val.IsTransitive) (hd : WMem d t)
    (indexes : ∀ i : ZFSet.{u}, i ∈ K.val ↔ ∃ j, idx j = i)
    (C : BaseClosure D WMem) (U' : InternalU D)
    (same : ∀ s : W₀, WMem s U ↔ U'.Large (fun i => idx i ∈ s.val) ∧ s.val ⊆ K.val)
    (wf : WellFounded (ultraMem C U')) (hex : Ambient.Extensional (ultraMem C U'))
    (c : InternalUltrapower C U' → ZFSet.{u})
    (c_rec : ∀ x z, z ∈ c x ↔ ∃ y, ultraMem C U' y x ∧ c y = z) :
    ∃ target graph : W₀,
      target.val = c (classOf C U' (IFun.constant D d)) ∧
      ∀ z, z ∈ graph.val ↔ ∃ a : W₀, WMem a d ∧
        z = ZFSet.pair a.val (c (classOf C U' (IFun.constant D a))) := by
  obtain ⟨Q,S,hS,e,_,er,em,ewf,_,eConst⟩ :=
    actual_bounded_quotient hPairs hSep hRep products powers K t a₀ U h₀ ht indexes C U' same wf hex
  obtain ⟨G,c',hG,hc'⟩ := hRec Q S hS ewf
  have down {a : InternalUltrapower C U'} {b : {q : W₀ // WMem q Q}}
      (hab : ultraMem C U' a (e b)) : ∃ q, e q = a :=
    (er a).2 (inSlice_downwards hPairs hSep C U' t a₀ h₀ ht ((er (e b)).1 ⟨b,rfl⟩) hab)
  have lc (a : {q : W₀ // WMem q Q}) (z : ZFSet.{u}) :
      z ∈ c' a ↔ ∃ b : {q : W₀ // WMem q Q}, ultraMem C U' (e b) (e a) ∧ c' b = z := by
    exact (hc' a z).trans (exists_congr (fun b => (em b a).and Iff.rfl))
  have compare := unique_on_downwards_slice e c c' wf (fun {_ _} => down) c_rec lc
  let dClass (a : W₀) := classOf C U' (IFun.constant D a)
  have hVal (q : {q : W₀ // WMem q Q}) : c' q ∈ X := by
    have h := (hG q (c' q)).2 rfl
    exact transitive (transitive (transitive G.property h)
      (ZFSet.mem_pair.mpr (.inr rfl))) (ZFSet.mem_pair.mpr (.inr rfl))
  have hPairSpec (p a : W₀) (ha : WMem a t) :
      realize (trueMem (V := V) (H := H) (F := F)) restrictionPairF (vec5 p a Q K G) ↔
        p.val = ZFSet.pair a.val (c (dClass a)) := by
    rw [realize_restrictionPairF hPairs]
    constructor
    · rintro ⟨q,f,z,hq,hf,hit,hgraph,h⟩
      let q' : {q : W₀ // WMem q Q} := ⟨q,hq⟩
      have hEq := (eConst q' a ha).1 ⟨f,hf,hit⟩
      have hz := (hG q' z.val).1 hgraph
      rw [hz,compare q',hEq] at h
      exact h
    · intro h
      obtain ⟨q,hq⟩ := (er (dClass a)).2 (inSlice_constant C U' ha)
      obtain ⟨f,hf,hit⟩ := (eConst q a ha).2 hq
      exact ⟨q.val,f,⟨c' q,hVal q⟩,q.property,hf,hit,(hG q _).2 rfl,by
        change p.val = ZFSet.pair a.val (c' q)
        rw [compare q,hq]
        exact h⟩
  have dBound (a : W₀) : WMem a d → WMem a t := fun ha => ht d.val hd ha
  have total (a : W₀) (ha : WMem a d) :
      ∃! p : W₀, realize (trueMem (V := V) (H := H) (F := F))
        restrictionPairF (extend p (extend a (vec3 Q K G))) := by
    obtain ⟨q,hq⟩ := (er (dClass a)).2 (inSlice_constant C U' (dBound a ha))
    let b : W₀ := ⟨c' q,hVal q⟩
    have hb : b.val = c (dClass a) := (compare q).trans (congrArg c hq)
    let single : W₀ := ⟨{a.val},by
      have h := hPairs a a
      rw [ZFSet.pair_eq_singleton] at h
      exact h⟩
    let double : W₀ := ⟨{a.val,b.val},hPairs a b⟩
    let p : W₀ := ⟨ZFSet.pair a.val b.val,hPairs single double⟩
    refine ⟨p,(hPairSpec p a (dBound a ha)).2 (congrArg (ZFSet.pair a.val) hb),?_⟩
    intro p' hp'
    exact Subtype.ext (((hPairSpec p' a (dBound a ha)).1 hp').trans
      (congrArg (ZFSet.pair a.val) hb).symm)
  obtain ⟨graph,hgraph⟩ := hRep restrictionPairF (vec3 Q K G) d total
  obtain ⟨q,hq⟩ := (er (dClass d)).2 (inSlice_constant C U' hd)
  refine ⟨⟨c' q,hVal q⟩,graph,(compare q).trans (congrArg c hq),?_⟩
  intro z
  constructor
  · intro hz
    let p : W₀ := ⟨z,transitive graph.property hz⟩
    obtain ⟨a,ha,hp⟩ := (hgraph p).1 hz
    exact ⟨a,ha,(hPairSpec p a (dBound a ha)).1 hp⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨p,hp,_⟩ := total a ha
    have he := (hPairSpec p a (dBound a ha)).1 hp
    exact he ▸ (hgraph p).2 ⟨a,ha,hp⟩

end Restriction

end KYGroundModel.BoundedUltrapower

#print axioms KYGroundModel.BoundedUltrapower.actual_bounded_quotient
#print axioms KYGroundModel.BoundedUltrapower.unique_on_downwards_slice
#print axioms KYGroundModel.BoundedUltrapower.coded_restriction_from_set_recursion
