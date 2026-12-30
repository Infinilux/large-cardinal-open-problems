import Std

/-!
Enayat–Hamkins, published Remark 3.8 (arXiv v2, Remark 3.6).

The ordered type O is the model's ordinals. In particular it has no external
well-foundedness hypothesis. The sentence and term sorts are internal codes.
Only the formulas to which we apply disquotation form an external inductive type.
-/

namespace OrdinalColouring
open Std

universe u v w z
variable {O : Type u} {C : Type v} {T : Type w} {X : Type z}
variable [LT O] [LE O] [IsLinearOrder O] [LawfulOrderLT O]

def Cofinal (H : O → Prop) := ∀ i, ∃ a, H a ∧ i < a
def Tail (H P : O → Prop) := ∃ i, ∀ a, i < a → H a → P a

variable {H P Q : O → Prop}

omit [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
theorem Tail.map (h : Tail H P) (f : ∀ a, P a → Q a) : Tail H Q := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun a ha haH => f a (hi a ha haH)⟩

omit [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
theorem Tail.realize (h : Tail H P) (hc : Cofinal H) : ∃ a, P a := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨a, ha, hi'⟩ := hc i
  exact ⟨a, hi a hi' ha⟩

omit [IsLinearOrder O] in
theorem above (H : O → Prop) (i : O) : Tail H (fun a => i ≤ a) :=
  ⟨i, fun _ hi _ => le_of_lt hi⟩

theorem Tail.both (h : Tail H P) (k : Tail H Q) : Tail H (fun a => P a ∧ Q a) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  by_cases b : i ≤ j
  · exact ⟨j, fun a ha haH => ⟨hi a (lt_of_le_of_lt b ha) haH, hj a ha haH⟩⟩
  · have b' : j ≤ i := by grind
    exact ⟨i, fun a ha haH => ⟨hi a ha haH, hj a (lt_of_le_of_lt b' ha) haH⟩⟩

/-- `eval a` is satisfaction at the canonical node (V_{a+1}, c=a).
Only codes with scope at most a are read at this node. -/
structure Presentation (O : Type u) (C : Type v) where
  scope : C → O
  eval : O → C → Prop
  definable : (O → Prop) → Prop

variable (A : Presentation O C)

def node (i a : O) : C → Prop := fun s => A.scope s ≤ i ∧ A.eval a s

/-- Separation for first occurrences and first differences. The last
field bounds the first H-occurrences on a fixed set level by Replacement.
All these operations concern model-definable data only. -/
structure Levels (A : Presentation O C) where
  idx : O → O → O
  represents : ∀ i a, i ≤ a → i ≤ idx i a ∧ node A i (idx i a) = node A i a
  least : ∀ i a b, i ≤ a → i ≤ b → node A i a = node A i b → idx i a ≤ b
  first : ∀ i a b, i ≤ a → i ≤ b → node A i a ≠ node A i b →
    ∃ d, d ≤ i ∧ node A d a ≠ node A d b ∧ ∀ m, m < d → node A m a = node A m b
  bound : ∀ H, A.definable H → ∀ i, ∃ B, ∀ a, H a → i ≤ a →
    ∃ c, H c ∧ i ≤ c ∧ c < B ∧ node A i c = node A i a

variable {A} (L : Levels A)

omit [LT O] [LawfulOrderLT O] in
theorem restrict {i j a b : O} (h : j ≤ i) (e : node A i a = node A i b) :
    node A j a = node A j b := by
  funext s
  apply propext
  have es : A.scope s ≤ i ∧ A.eval a s ↔ A.scope s ≤ i ∧ A.eval b s :=
    Iff.of_eq (congrFun e s)
  simp only [node]
  exact ⟨fun p => ⟨p.1, (es.mp ⟨le_trans p.1 h, p.2⟩).2⟩,
         fun p => ⟨p.1, (es.mpr ⟨le_trans p.1 h, p.2⟩).2⟩⟩

omit [LawfulOrderLT O] in
theorem idx_iff {i a b : O} (ha : i ≤ a) (hb : i ≤ b) :
    L.idx i a = L.idx i b ↔ node A i a = node A i b := by
  obtain ⟨ua, ea⟩ := L.represents i a ha
  obtain ⟨ub, eb⟩ := L.represents i b hb
  constructor
  · intro e
    rw [e] at ea
    exact ea.symm.trans eb
  · intro e
    exact le_antisymm (L.least _ _ _ ha ub (e.trans eb.symm))
      (L.least _ _ _ hb ua (e.symm.trans ea.symm))

/-- For a < b, strict lexicographic decrease gives colour 1. Equality gives 0. -/
def drops (a b : O) : Prop :=
  ∃ d, d ≤ a ∧ (∀ m, m < d → node A m a = node A m b) ∧ L.idx d b < L.idx d a

def paint (a b : O) : Prop := (a < b ∧ drops L a b) ∨ (b < a ∧ drops L b a)

omit [IsLinearOrder O] [LawfulOrderLT O] in
theorem symmetric (a b : O) : paint L a b ↔ paint L b a := or_comm

def Homogeneous (H : O → Prop) := ∃ k : Prop, ∀ a b, H a → H b → a < b → (paint L a b ↔ k)

theorem shade {d a b : O} (ab : a < b) (da : d ≤ a)
    (diff : node A d a ≠ node A d b) (pre : ∀ m, m < d → node A m a = node A m b) :
    paint L a b ↔ L.idx d b < L.idx d a := by
  constructor
  · rintro (⟨_, e, ea, he, he'⟩ | ⟨ba, _⟩)
    · by_cases h : e < d
      · have eq := (idx_iff L ea (le_trans ea (le_of_lt ab))).mpr (pre e h)
        grind
      · have ed : e = d := by
          by_cases h' : d < e
          · exact (diff (he d h')).elim
          · grind
        exact ed ▸ he'
    · grind
  · exact fun h => Or.inl ⟨ab, d, da, pre, h⟩


/-- One earlier repetition suffices. A disagreement would give opposite
colours to (c,a) and (a,b) at the same first differing coordinate. -/
theorem stabilizes (hd : A.definable H) (hc : Cofinal H) (hh : Homogeneous L H)
    (i : O) : ∃ a, i ≤ a ∧ H a ∧ ∀ b, a < b → H b → node A i a = node A i b := by
  obtain ⟨k, hk⟩ := hh
  obtain ⟨B, hB⟩ := L.bound H hd i
  obtain ⟨a, ha, ia, Ba⟩ : ∃ a, H a ∧ i ≤ a ∧ B < a := by
    by_cases h : i ≤ B
    · obtain ⟨a, ha, h'⟩ := hc B
      exact ⟨a, ha, le_trans h (le_of_lt h'), h'⟩
    · obtain ⟨a, ha, h'⟩ := hc i
      exact ⟨a, ha, le_of_lt h', by grind⟩
  refine ⟨a, ia, ha, ?_⟩
  intro b ab hb
  have ib := le_trans ia (le_of_lt ab)
  obtain ⟨c, hc', ic, cb, eq⟩ := hB b hb ib
  have ca := lt_trans cb Ba
  apply Classical.byContradiction
  intro ne
  obtain ⟨d, di, diff, pre⟩ := L.first i a b ia ib ne
  have dc := le_trans di ic
  have da := le_trans di ia
  have eqd := restrict di eq
  have diff' : node A d c ≠ node A d a := fun h => diff (h.symm.trans eqd)
  have pre' : ∀ m, m < d → node A m c = node A m a :=
    fun m hm => (restrict (le_trans (le_of_lt hm) di) eq).trans (pre m hm).symm
  have x := (shade L ab da diff pre).symm.trans (hk a b ha hb ab)
  have y := (shade L ca dc diff' pre').symm.trans (hk c a hc' ha ca)
  rw [(idx_iff L dc (le_trans di ib)).mpr eqd] at y
  have z := mt (idx_iff L da (le_trans di ib)).mp diff
  grind

def theory (A : Presentation O C) (H : O → Prop) (s : C) :=
  Tail H (fun a => A.eval a s)

def Coherent (A : Presentation O C) (H : O → Prop) :=
  ∀ i, Tail H (fun a => ∀ s, A.scope s ≤ i → (A.eval a s ↔ theory A H s))

/-- Agreement for every code in one bounded language simultaneously,
including internally finite codes whose length is nonstandard. -/
theorem coherent (hd : A.definable H) (hc : Cofinal H) (hh : Homogeneous L H) :
    Coherent A H := by
  intro i
  obtain ⟨b, _, _, h⟩ := stabilizes L hd hc hh i
  have e : ∀ a, b < a → H a → ∀ s, A.scope s ≤ i → (A.eval b s ↔ A.eval a s) := by
    intro a ba ha s si
    have es : A.scope s ≤ i ∧ A.eval b s ↔ A.scope s ≤ i ∧ A.eval a s :=
      Iff.of_eq (congrFun (h a ba ha) s)
    exact ⟨fun t => (es.mp ⟨si,t⟩).2, fun t => (es.mpr ⟨si,t⟩).2⟩
  refine ⟨b, ?_⟩
  intro a ba ha s si
  rw [← e a ba ha s si]
  constructor
  · exact fun t => ⟨b, fun c bc hc' => (e c bc hc' s si).mp t⟩
  · intro t
    have f : Tail H (fun c => A.eval b s ↔ A.eval c s) :=
      ⟨b, fun c bc hc' => e c bc hc' s si⟩
    obtain ⟨c, h₁, h₂⟩ := (f.both t).realize hc
    exact h₁.mpr h₂


/-- External formulas for the induction over the standard fragment. -/
inductive Formula : Nat → Type where
  | eq {n} : Fin n → Fin n → Formula n
  | mem {n} : Fin n → Fin n → Formula n
  | neg {n} : Formula n → Formula n
  | conj {n} : Formula n → Formula n → Formula n
  | ex {n} : Formula (n+1) → Formula n

def cons {n : Nat} (x : X) (ρ : Fin n → X) : Fin (n+1) → X := Fin.cases x ρ

def denote (R : X → X → Prop) (D : X → Prop) :
    {n : Nat} → Formula n → (Fin n → X) → Prop
  | _, .eq i j, ρ => ρ i = ρ j
  | _, .mem i j, ρ => R (ρ i) (ρ j)
  | _, .neg φ, ρ => ¬denote R D φ ρ
  | _, .conj φ ψ, ρ => denote R D φ ρ ∧ denote R D ψ ρ
  | _, .ex φ, ρ => ∃ x, D x ∧ denote R D φ (cons x ρ)

structure Codes (O : Type u) (C : Type v) (T : Type w) (X : Type z) where
  c : T
  unique : T → C
  ltCode : T → T → C
  val : T → O → O
  rank : X → O
  mem : X → X → Prop
  rel : {n : Nat} → T → Formula n → (Fin n → X) → C
  witnessRank : {n : Nat} → T → Formula (n+1) → (Fin n → X) → T

variable (K : Codes O C T X) (A : Presentation O C) (H : O → Prop) {n : Nat}

def New (t : T) := theory A H (K.unique t) ∧ ∀ δ, Tail H (fun a => δ < K.val t a)

def Less (s t : T) := theory A H (K.ltCode s t)

def Minimal (t : T) := New K A H t ∧ ∀ s, New K A H s → ¬Less K A H s t

def Tr (t : T) (φ : Formula n) (ρ : Fin n → X) := theory A H (K.rel t φ ρ)

def At (t : T) (a : O) (φ : Formula n) (ρ : Fin n → X) :=
  denote K.mem (fun x => K.rank x < K.val t a) φ ρ

/-- Local ZF inputs. `cut ρ` denotes the term codes in V_ρ. Reflection
is for a single predecessor formula with parameters. `minimum` concerns
the set of values in one presentation, never an external descending chain. -/
structure Internal (K : Codes O C T X) (A : Presentation O C) where
  constant : ∀ a, A.scope (K.unique K.c) ≤ a → A.eval a (K.unique K.c) ∧ K.val K.c a = a
  compare : ∀ a s t, A.scope (K.ltCode s t) ≤ a →
    A.eval a (K.unique s) → A.eval a (K.unique t) →
    (A.eval a (K.ltCode s t) ↔ K.val s a < K.val t a)
  cut : O → T → Prop
  reflect : ∀ H, A.definable H → ∃ ρ, cut ρ K.c ∧ ∀ t, cut ρ t →
    (∃ s, New K A H s ∧ Less K A H s t) →
    ∃ s, cut ρ s ∧ New K A H s ∧ Less K A H s t
  bounded : ∀ ρ, ∃ i, (∀ t, cut ρ t → A.scope (K.unique t) ≤ i) ∧
    ∀ s t, cut ρ s → cut ρ t → A.scope (K.ltCode s t) ≤ i
  minimum : ∀ H, A.definable H → ∀ ρ a, cut ρ K.c → New K A H K.c →
    (∀ t, cut ρ t → New K A H t → A.eval a (K.unique t)) →
    ∃ t, cut ρ t ∧ New K A H t ∧
      ∀ s, cut ρ s → New K A H s → ¬K.val s a < K.val t a
  relativize : ∀ {n} t a (φ : Formula n) (ρ : Fin n → X), A.scope (K.rel t φ ρ) ≤ a →
    A.eval a (K.unique t) → (∀ j, K.rank (ρ j) < K.val t a) →
    (A.eval a (K.rel t φ ρ) ↔ At K t a φ ρ)
  boundedInstances : ∀ {n} t (φ : Formula (n+1)) (ρ : Fin n → X) δ,
    ∃ i, ∀ x, K.rank x ≤ δ → A.scope (K.rel t φ (cons x ρ)) ≤ i
  leastRank : ∀ {n} t a (φ : Formula (n+1)) (ρ : Fin n → X),
    A.scope (K.unique (K.witnessRank t φ ρ)) ≤ a →
    A.eval a (K.unique t) → (∀ j, K.rank (ρ j) < K.val t a) → At K t a (.ex φ) ρ →
    A.eval a (K.unique (K.witnessRank t φ ρ)) ∧
    ∃ x, K.rank x < K.val t a ∧ At K t a φ (cons x ρ) ∧
      K.val (K.witnessRank t φ ρ) a = K.rank x
  /-- A definable relation on (parameters, formula code, assignment)
  can be read by a unary formula on a tuple packing the parameters and
  the code, with that very tuple as the single assigned value. -/
  represents : ∀ H, A.definable H → ∀ t, ∃ θ : Formula 1, ∃ pack : Formula 1 → X,
    ∀ φ, denote K.mem (fun _ => True) θ (fun _ => pack φ) ↔
      Tr K A H t φ (fun _ => pack φ)

variable {K A H} (I : Internal K A)
include I

theorem new_c : New K A H K.c := by
  constructor
  · exact (above H _).map (fun a ha => (I.constant a ha).1)
  · intro δ
    have d : Tail H (fun a => δ < a) := ⟨δ, fun _ h _ => h⟩
    exact (d.both (above H _)).map (fun a ha => (I.constant a ha.2).2.symm ▸ ha.1)

theorem minimal_exists (hd : A.definable H) (hc : Cofinal H) (co : Coherent A H) :
    ∃ t, Minimal K A H t := by
  obtain ⟨ρ, ck, closed⟩ := I.reflect H hd
  obtain ⟨i, ui, li⟩ := I.bounded ρ
  obtain ⟨a, read, ia⟩ := ((co i).both (above H i)).realize hc
  have atA : ∀ t, I.cut ρ t → New K A H t → A.eval a (K.unique t) :=
    fun t ht hn => (read _ (ui t ht)).mpr hn.1
  obtain ⟨t, ht, nt, minA⟩ := I.minimum H hd ρ a ck (new_c I) atA
  refine ⟨t, nt, ?_⟩
  intro s ns st
  obtain ⟨r, hr, nr, rt⟩ := closed t ht ⟨s, ns, st⟩
  have si := li r t hr ht
  exact minA r hr nr ((I.compare a r t (le_trans si ia) (atA r hr nr) (atA t ht nt)).mp
    ((read _ si).mpr rt))


omit I in
theorem env_bound (i : O) (ρ : Fin n → X) : ∃ δ, ∀ j, K.rank (ρ j) ≤ δ := by
  induction n with
  | zero => exact ⟨i, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨δ, hδ⟩ := ih (fun j => ρ j.succ)
    obtain ⟨γ, h₀, h₁⟩ : ∃ γ, K.rank (ρ 0) ≤ γ ∧ δ ≤ γ := by
      by_cases h : K.rank (ρ 0) ≤ δ
      · exact ⟨δ, h, le_refl _⟩
      · exact ⟨_, le_refl _, by grind⟩
    refine ⟨γ, ?_⟩
    intro j
    exact Fin.cases h₀ (fun k => le_trans (hδ k) h₁) j

variable {t : T}

omit I in
theorem ready (nt : New K A H t) (ρ : Fin n → X) :
    Tail H (fun a => A.eval a (K.unique t) ∧ ∀ j, K.rank (ρ j) < K.val t a) := by
  obtain ⟨δ, hδ⟩ := env_bound (K := K) (A.scope (K.unique t)) ρ
  exact nt.1.both ((nt.2 δ).map (fun _ h j => lt_of_le_of_lt (hδ j) h))

theorem agreement (co : Coherent A H) (nt : New K A H t) (φ : Formula n) (ρ : Fin n → X) :
    Tail H (fun a => Tr K A H t φ ρ ↔ At K t a φ ρ) := by
  let i := A.scope (K.rel t φ ρ)
  refine (((co i).both (above H i)).both (ready nt ρ)).map ?_
  rintro a ⟨⟨read, ia⟩, ht, hρ⟩
  exact (read _ (le_refl i)).symm.trans (I.relativize t a φ ρ ia ht hρ)

/-- The lower term chooses a rank, never a witness uniformly across nodes. -/
theorem below (co : Coherent A H) (nt : New K A H t) {φ : Formula (n+1)} {ρ : Fin n → X}
    (he : Tr K A H t (.ex φ) ρ) :
    ∃ d, theory A H (K.unique d) ∧ Less K A H d t ∧
      Tail H (fun a => ∃ x, K.rank x < K.val t a ∧ At K t a φ (cons x ρ) ∧
                          K.val d a = K.rank x) := by
  let d := K.witnessRank t φ ρ
  have h := (((agreement I co nt (.ex φ) ρ).both (ready nt ρ)).both
    (above H (A.scope (K.unique d)))).both (above H (A.scope (K.ltCode d t)))
  have k : Tail H (fun a => A.eval a (K.unique d) ∧ A.eval a (K.ltCode d t) ∧
      ∃ x, K.rank x < K.val t a ∧ At K t a φ (cons x ρ) ∧ K.val d a = K.rank x) := by
    refine h.map ?_
    rintro a ⟨⟨⟨e, ht, hρ⟩, u⟩, v⟩
    obtain ⟨hd, x, hx, hp, eq⟩ := I.leastRank t a φ ρ u ht hρ (e.mp he)
    exact ⟨hd, (I.compare a d t v hd ht).mpr (eq.symm ▸ hx), x, hx, hp, eq⟩
  exact ⟨d, k.map (fun _ h => h.1), k.map (fun _ h => h.2.1), k.map (fun _ h => h.2.2)⟩


/-- If d were eventually above each old ordinal, it would be a smaller
new term. Fix a failed bound *before* taking a node deciding all instances
of rank at most that bound. This order of quantifiers is essential. -/
theorem old_witness (co : Coherent A H) (mt : Minimal K A H t)
    {φ : Formula (n+1)} {ρ : Fin n → X} (he : Tr K A H t (.ex φ) ρ) :
    ∃ x, Tr K A H t φ (cons x ρ) := by
  obtain ⟨d, ud, dt, h⟩ := below I co mt.1 he
  apply Classical.byContradiction
  intro no
  refine mt.2 d ⟨ud, ?_⟩ dt
  intro δ
  obtain ⟨i, lim⟩ := I.boundedInstances t φ ρ δ
  refine (((h.both (ready mt.1 ρ)).both (co i)).both (above H i)).map ?_
  rintro a ⟨⟨⟨⟨x, hx, sat, eq⟩, ht, hρ⟩, read⟩, ia⟩
  by_cases ha : δ < K.val d a
  · exact ha
  · have xd : K.rank x ≤ δ := by grind
    have env : ∀ j, K.rank (cons x ρ j) < K.val t a :=
      fun j => Fin.cases hx (fun k => hρ k) j
    have good := I.relativize t a φ (cons x ρ) (le_trans (lim x xd) ia) ht env
    exact (no ⟨x, (read _ (lim x xd)).mp (good.mpr sat)⟩).elim

theorem existential (hc : Cofinal H) (co : Coherent A H) (mt : Minimal K A H t)
    (φ : Formula (n+1)) (ρ : Fin n → X) :
    Tr K A H t (.ex φ) ρ ↔ ∃ x, Tr K A H t φ (cons x ρ) := by
  refine ⟨old_witness I co mt, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨a, ⟨e, f⟩, r⟩ := (((agreement I co mt.1 (.ex φ) ρ).both
    (agreement I co mt.1 φ (cons x ρ))).both (mt.1.2 (K.rank x))).realize hc
  exact e.mpr ⟨x, r, f.mp hx⟩

theorem disquotation (hc : Cofinal H) (co : Coherent A H) (mt : Minimal K A H t)
    (φ : Formula n) (ρ : Fin n → X) :
    Tr K A H t φ ρ ↔ denote K.mem (fun _ => True) φ ρ := by
  induction φ with
  | eq i j =>
    obtain ⟨a,e⟩ := (agreement I co mt.1 (.eq i j) ρ).realize hc
    exact e
  | mem i j =>
    obtain ⟨a,e⟩ := (agreement I co mt.1 (.mem i j) ρ).realize hc
    exact e
  | neg φ ih =>
    obtain ⟨a,e,f⟩ := ((agreement I co mt.1 (.neg φ) ρ).both
      (agreement I co mt.1 φ ρ)).realize hc
    exact e.trans (not_congr (f.symm.trans (ih ρ)))
  | conj φ ψ ih jh =>
    obtain ⟨a,e,f,g⟩ := ((agreement I co mt.1 (.conj φ ψ) ρ).both
      ((agreement I co mt.1 φ ρ).both (agreement I co mt.1 ψ ρ))).realize hc
    exact e.trans (and_congr (f.symm.trans (ih ρ)) (g.symm.trans (jh ρ)))
  | ex φ ih =>
    rw [existential I hc co mt, denote]
    exact exists_congr (fun x => (ih (cons x ρ)).trans (and_iff_right trivial).symm)

/-- Apply the purported definition to the code of its own negation
paired with its parameters. The induction used only standard formulas. -/
theorem remark38 (L : Levels A) (hd : A.definable H) (hc : Cofinal H) :
    ¬Homogeneous L H := by
  intro hh
  have co := coherent L hd hc hh
  obtain ⟨t, mt⟩ := minimal_exists I hd hc co
  obtain ⟨θ, pack, h⟩ := I.represents H hd t
  have bad := (h (.neg θ)).trans (disquotation I hc co mt (.neg θ) (fun _ => pack (.neg θ)))
  exact iff_not_self bad

omit I in
noncomputable def colour (L : Levels A) (a b : O) : Bool := by
  classical
  exact if paint L a b then true else false

omit I [IsLinearOrder O] [LawfulOrderLT O] in
theorem colour_symm (L : Levels A) (a b : O) : colour L a b = colour L b a := by
  have p := symmetric L a b
  by_cases h : paint L a b
  · simp [colour, h, p.mp h]
  · simp [colour, h, mt p.mpr h]

omit I in
/-- No freedom in the indexing data can change the colouring. -/
theorem canonical (L L' : Levels A) : colour L = colour L' := by
  have e : ∀ i a, i ≤ a → L.idx i a = L'.idx i a := by
    intro i a h
    obtain ⟨hi, ei⟩ := L.represents i a h
    obtain ⟨hj, ej⟩ := L'.represents i a h
    exact le_antisymm (L.least _ _ _ h hj ej.symm) (L'.least _ _ _ h hi ei.symm)
  have mono : ∀ a b, a < b → (drops L a b ↔ drops L' a b) := by
    intro a b ab
    apply exists_congr
    intro d
    apply and_congr_right
    intro da
    rw [e d a da, e d b (le_trans da (le_of_lt ab))]
  funext a b
  have p : paint L a b ↔ paint L' a b :=
    or_congr (and_congr_right (mono a b)) (and_congr_right (mono b a))
  by_cases h : paint L a b
  · simp [colour, h, p.mp h]
  · simp [colour, h, mt p.mpr h]

/-- Every unbounded definable class sees both Boolean values. -/
theorem both_colours (L : Levels A) (hd : A.definable H)
    (hu : ¬∃ i, ∀ a, H a → a ≤ i) (k : Bool) :
    ∃ a b, H a ∧ H b ∧ a < b ∧ colour L a b = k := by
  have hc : Cofinal H := by
    intro i
    apply Classical.byContradiction
    intro no
    refine hu ⟨i, ?_⟩
    intro a ha
    have h : ¬i < a := fun h => no ⟨a, ha, h⟩
    grind
  apply Classical.byContradiction
  intro no
  refine remark38 I L hd hc ⟨k = false, ?_⟩
  intro a b ha hb ab
  have h : colour L a b ≠ k := fun e => no ⟨a,b,ha,hb,ab,e⟩
  unfold colour at h
  cases k <;> split at h <;> simp_all

#print axioms stabilizes
#print axioms coherent
#print axioms minimal_exists
#print axioms old_witness
#print axioms disquotation
#print axioms remark38
#print axioms canonical
#print axioms both_colours

end OrdinalColouring
