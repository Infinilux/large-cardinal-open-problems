import Std

/-!
Friedman–Gitman–Müller, Question 2. Only the two steps needed for
SC(SC(V)) ⊊ SC(V) are considered. All forcing data are interpreted in
the corresponding ground. A stronger condition extends a weaker one.
-/

namespace StableCore

universe u v w

structure Forcing where
  Cond : Type u
  ext : Cond → Cond → Prop

structure Auto (P : Forcing) where
  act : P.Cond → P.Cond
  invol : ∀ p, act (act p) = p
  preserves : ∀ p q, P.ext p q → P.ext (act p) (act q)

/-- An explicit involution and a common extension. This is stronger
than the usual weak homogeneity condition and suffices here. -/
structure Move (P : Forcing) (p q : P.Cond) where
  π : Auto P
  r : P.Cond
  left : P.ext r (π.act p)
  right : P.ext r q

def Mixer (P : Forcing) := ∀ p q, Move P p q

def trivial : Forcing.{u} where
  Cond := PUnit
  ext _ _ := True

def trivialMixer : Mixer trivial.{u} :=
  fun p _ => ⟨⟨id, fun _ => rfl, fun _ _ h => h⟩, p, True.intro, True.intro⟩

def full {J : Type v} (F : J → Forcing.{u}) : Forcing.{max u v} where
  Cond := ∀ j, (F j).Cond
  ext r p := ∀ j, (F j).ext (r j) (p j)

def fullMixer {J : Type v} (F : J → Forcing.{u}) (f : ∀ j, Mixer (F j)) :
    Mixer (full F) := by
  intro p q
  let m := fun j => f j (p j) (q j)
  exact {
    π := {
      act := fun s j => (m j).π.act (s j)
      invol := fun s => funext (fun j => (m j).π.invol (s j))
      preserves := fun s t h j => (m j).π.preserves (s j) (t j) (h j) }
    r := fun j => (m j).r
    left := fun j => (m j).left
    right := fun j => (m j).right }

/-- The domains of partial maps are finite for Cohen forcing and of
size below the specified regular bound for the collapse. -/
structure Supports (D : Type u) where
  small : (D → Prop) → Prop
  union : ∀ S T, small S → small T → small (fun d => S d ∨ T d)

def finite (D : Type u) : Supports D where
  small S := ∃ l : List D, ∀ d, S d → d ∈ l
  union := by
    rintro S T ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ++ t, ?_⟩
    intro d h
    exact List.mem_append.mpr (h.imp (hs d) (ht d))

variable {D : Type u} {V : Type v}

def dom (p : D → Option V) (d : D) : Prop := p d ≠ none

def maps (S : Supports D) (V : Type v) : Forcing.{max u v} where
  Cond := {p : D → Option V // S.small (dom p)}
  ext r p := ∀ d y, p.val d = some y → r.val d = some y

def cohen := maps (finite Nat) Bool

/-- Swap the two values at a coordinate of common definition. -/
noncomputable def flip (x y : Option V) (z : V) : V := by
  classical
  exact match x, y with
    | some a, some b => if z = a then b else if z = b then a else z
    | _, _ => z

theorem flip_twice (x y : Option V) (z : V) : flip x y (flip x y z) = z := by
  cases x <;> cases y <;> simp [flip] <;> grind

variable (S : Supports D)

noncomputable def twist (p q : (maps S V).Cond) : Auto (maps S V) where
  act s := ⟨fun d => (s.val d).map (flip (p.val d) (q.val d)), by
    have eq : dom (fun d => (s.val d).map (flip (p.val d) (q.val d))) = dom s.val := by
      funext d
      simp [dom]
    rw [eq]
    exact s.property⟩
  invol := by
    intro s
    apply Subtype.ext
    funext d
    change ((s.val d).map _).map _ = s.val d
    cases s.val d <;> simp [flip_twice]
  preserves := by
    intro r s h d y e
    change (s.val d).map _ = some y at e
    change (r.val d).map _ = some y
    cases hx : s.val d with
    | none => simp [hx] at e
    | some z =>
      rw [h d z hx]
      rw [hx] at e
      exact e


def join (p q : D → Option V) (d : D) : Option V :=
  match q d with
  | some y => some y
  | none => p d

theorem dom_join (p q : D → Option V) : dom (join p q) = fun d => dom p d ∨ dom q d := by
  funext d
  cases h : q d <;> simp [dom, join, h]

/-- Where both original maps are defined, twisting p produces exactly
the value of q. The union has small support and extends both maps. -/
noncomputable def mapsMixer (V : Type v) : Mixer (maps S V) := by
  intro p q
  refine ⟨twist S p q, ⟨join p.val q.val, ?_⟩, ?_, ?_⟩
  · rw [dom_join]
    exact S.union _ _ p.property q.property
  · intro d y h
    change (p.val d).map (flip (p.val d) (q.val d)) = some y at h
    change join p.val q.val d = some y
    cases hp : p.val d <;> cases hq : q.val d <;> simp [join, hp, hq, flip] at h ⊢ <;> exact h
  · intro d y h
    change join p.val q.val d = some y
    simp [join, h]

/-- Theorem 3.1 uses a set of coordinates and full support. Membership
in the coded generic selects the trivial factor. The remaining coordinates
are the partial-map presentations of the collapses. -/
structure Pattern where
  J : Type u
  bit : J → Bool
  domType : J → Type u
  values : J → Type u
  support : ∀ j, Supports (domType j)

def factor (B : Pattern) (j : B.J) : Forcing :=
  if B.bit j then trivial else maps (B.support j) (B.values j)

def coding (B : Pattern) := full (factor B)

noncomputable def codingMixer (B : Pattern) : Mixer (coding B) := by
  apply fullMixer
  intro j
  unfold factor
  split
  · exact trivialMixer
  · exact mapsMixer _ _


/-- The Cohen real separates the two inner models. -/
def opposes (x : Nat → Bool) (p : cohen.Cond) := ∃ i, p.val i = some (!(x i))

def Dense (P : Forcing) (E : P.Cond → Prop) := ∀ p, ∃ q, P.ext q p ∧ E q

theorem fresh (l : List Nat) : ∃ i, i ∉ l := by
  have h : ∃ i, ∀ j, j ∈ l → j < i := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨i, hi⟩ := ih
      refine ⟨i+a+1, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with h | h
      · omega
      · have := hi j h
        omega
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun e => Nat.lt_irrefl i (hi i e)⟩

theorem dense_opposes (x : Nat → Bool) : Dense cohen (opposes x) := by
  intro p
  obtain ⟨l, hl⟩ := p.property
  obtain ⟨i, hi⟩ := fresh l
  let r := fun j => if j = i then some (!(x i)) else p.val j
  refine ⟨⟨r, ?_⟩, ?_, i, ?_⟩
  · refine ⟨i::l, ?_⟩
    intro j h
    by_cases hj : j = i
    · exact List.mem_cons.mpr (Or.inl hj)
    · have d : dom p.val j := by simpa [dom, r, hj] using h
      exact List.mem_cons.mpr (Or.inr (hl j d))
  · intro j b h
    change r j = some b
    have ne : j ≠ i := by
      intro e
      subst j
      exact hi (hl i (by simp [dom, h]))
    simp [r, ne, h]
  · change r i = _
    simp [r]

abbrev World (X : Type w) := X → Prop

variable {X : Type w} {L W U : World X} {r : X}

structure CohenReal (L : World X) (r : X) where
  bits : X → Nat → Bool
  ground : (cohen.Cond → Prop) → Prop
  inGround : ∀ x, L x → ground (opposes (bits x))
  generic : ∀ E, ground E → Dense cohen E →
    ∃ p, E p ∧ ∀ i b, p.val i = some b → bits r i = b

theorem real_new (G : CohenReal L r) : ¬L r := by
  intro h
  obtain ⟨p, ⟨i, hi⟩, read⟩ := G.generic _ (G.inGround r h) (dense_opposes _)
  have ne := read i _ hi
  cases e : G.bits r i <;> simp [e] at ne


/-- Forcing theorem and coding facts for one extension. Each description
is a ground formula with ordinal parameters and a bound. Its bit statements
are invariant under automorphisms fixing the check names. The separation
field uses the poset and its forcing relation as ground parameters. -/
structure Extension (P : Forcing.{u}) (base hod : World X) where
  Ordinal : Type w
  Description : Type w
  inside : Description → Ordinal → Prop
  holds : Description → Ordinal → Prop
  forces : Description → Ordinal → Bool → P.Cond → Prop
  truth : ∀ d i, inside d i → holds d i → ∃ p, forces d i true p
  falsity : ∀ d i, inside d i → ¬holds d i → ∃ p, forces d i false p
  invariant : ∀ d i p (π : Auto P), forces d i true p → forces d i true (π.act p)
  strengthen : ∀ d i b p q, P.ext q p → forces d i b p → forces d i b q
  consistent : ∀ d i p, forces d i true p → forces d i false p → False
  old : (Ordinal → Prop) → Prop
  separation : ∀ d, old (fun i => inside d i ∧ ∃ p, forces d i true p)
  rooted : (Ordinal → Prop) → X → Prop
  hodCode : ∀ x, hod x → ∃ d, rooted (fun i => inside d i ∧ holds d i) x
  collapse : ∀ A x, old A → rooted A x → base x

variable {P : Forcing} {B H : World X}

theorem no_conflict (E : Extension P B H) (f : Mixer P) {d : E.Description}
    {i : E.Ordinal} {p q : P.Cond} (hp : E.forces d i true p) (hq : E.forces d i false q) :
    False := by
  let m := f p q
  have hp' := E.invariant d i p m.π hp
  exact E.consistent d i m.r
    (E.strengthen d i true _ _ m.left hp') (E.strengthen d i false _ _ m.right hq)

theorem old_code (E : Extension P B H) (f : Mixer P) (d : E.Description) :
    E.old (fun i => E.inside d i ∧ E.holds d i) := by
  have eq : (fun i => E.inside d i ∧ E.holds d i) =
      (fun i => E.inside d i ∧ ∃ p, E.forces d i true p) := by
    funext i
    apply propext
    refine and_congr_right (fun hi => ⟨E.truth d i hi, ?_⟩)
    rintro ⟨p, hp⟩
    apply Classical.byContradiction
    intro h
    obtain ⟨q, hq⟩ := E.falsity d i hi h
    exact no_conflict E f hp hq
  rw [eq]
  exact E.separation d

def Sub (A B : World X) := ∀ x, A x → B x

def Strict (A B : World X) := Sub A B ∧ ∃ x, B x ∧ ¬A x

/-- The upper bound is the ground itself. No ordinal definition of P
in the ground is needed for separation. -/
theorem hod_sub_ground (E : Extension P B H) (f : Mixer P) : Sub H B := by
  intro x hx
  obtain ⟨d, hd⟩ := E.hodCode x hx
  exact E.collapse _ x (old_code E f d) hd

/-- Standard inclusions for the underlying universes. The operator
`sc` recomputes the predicate in its argument at each application. -/
structure Operations (X : Type w) where
  sc : World X → World X
  hod : World X → World X
  slice : World X → World X
  inner : World X → Prop
  coreInner : ∀ M, inner M → inner (sc M)
  coreHod : ∀ M, inner M → Sub (sc M) (hod M)
  sliceCore : ∀ M, inner M → Sub (slice M) (sc M)

variable (A : Operations X)

/-- Constructibility absoluteness and the Cohen extension W = L[r]. -/
structure First (A : Operations X) (L W : World X) (r : X) where
  real : CohenReal L r
  extension : Extension cohen L (A.hod W)
  inner : A.inner W
  ground : ∀ M, A.inner M → Sub L M
  generated : ∀ M, A.inner M → M r → Sub W M
  mem : W r

/-- The input from FGM Theorem 3.1 (one fixed slice) includes the
particular full-support forcing used there and recovery of the real.
There is no upper bound on the stable core among the fields. -/
structure Second (A : Operations X) (W U : World X) (r : X) where
  pattern : Pattern.{u}
  extension : Extension (coding pattern) W (A.hod U)
  inner : A.inner U
  recovered : A.slice U r

variable {A}

theorem first_core (F : First A L W r) : A.sc W = L := by
  have upper := hod_sub_ground F.extension (mapsMixer (finite Nat) Bool)
  have lower := F.ground _ (A.coreInner _ F.inner)
  funext x
  exact propext ⟨fun h => upper x (A.coreHod W F.inner x h), lower x⟩

theorem second_core (F : First A L W r) (G : Second A W U r) : A.sc U = W := by
  have upper := hod_sub_ground G.extension (codingMixer G.pattern)
  have mem := A.sliceCore U G.inner r G.recovered
  have lower := F.generated _ (A.coreInner _ G.inner) mem
  funext x
  exact propext ⟨fun h => upper x (A.coreHod U G.inner x h), lower x⟩

/-- Question 2, with the witness to strictness retained. -/
theorem question2 (F : First A L W r) (G : Second A W U r) :
    A.sc U = W ∧ A.sc (A.sc U) = L ∧ Strict (A.sc (A.sc U)) (A.sc U) := by
  rw [second_core F G, first_core F]
  exact ⟨rfl, rfl, F.ground W F.inner, r, F.mem, real_new F.real⟩

#print axioms mapsMixer
#print axioms codingMixer
#print axioms real_new
#print axioms hod_sub_ground
#print axioms first_core
#print axioms second_core
#print axioms question2

end StableCore
