import Goldberg.Basis
/- Quotient coverage, a common restriction, and the reflected intersection argument. -/
set_option autoImplicit false

namespace Goldberg

universe u v w
variable {S : Type u} {T : Type v}
variable {L : Basis S} {F : Basis T}

def meet {I : Type w} (f : I → Event T) : Event T := fun x => ∀ i, f i x

/-- An elementary map restricted to the sorts used in §§2–4. The fields are
explicit transfer assumptions, not an assertion that ZF proves their existence.
The only existential reflection needed here concerns a failure of closure. -/
structure Transfer (L : Basis S) (F : Basis T) where
  ev : Event S → Event T
  idx : L.Q → F.Q
  family : (L.Q → Event S) → (F.Q → Event T)
  pred : (L.Q → Prop) → (F.Q → Prop)
  cls : ∀ A, idx (L.cls A) = F.cls (ev A)
  emptyImage : ev (fun _ => False) = (fun _ => False)
  truth : ∀ (A : Event S) (P : Prop) y, ev (fun _ => True) y →
    (ev (fun s => P ↔ A s) y ↔ (P ↔ ev A y))
  agree : ∀ (C A B : Event S), (∀ x, C x → (A x ↔ B x)) →
    ∀ y, ev C y → (ev A y ↔ ev B y)
  eval : ∀ f q, family f (idx q) = ev (f q)
  inter : ∀ f, ev (meet f) = meet (family f)
  mem : ∀ d q, pred d (idx q) ↔ d q
  reflect : ∀ d, (∃ f : F.Q → Event T,
      (∀ i, pred d (F.cls (f i))) ∧ ¬ pred d (F.cls (meet f))) →
    ∃ g : L.Q → Event S, (∀ i, d (L.cls (g i))) ∧ ¬ d (L.cls (meet g))

/-- In the application e is π on the small code, b and b' are the two
enumerations of the quotient. Only surjectivity of the upper one is needed. -/
theorem coverage {Z : Type w} {W : Type u} {Q : Type u} {P : Type v}
    (j : Q → P) (e : W → Z) (b : W → Q) (b' : Z → P)
    (he : Onto e) (hb : Onto b') (comm : ∀ y, j (b y) = b' (e y)) : Onto j := by
  intro p
  obtain ⟨z,rfl⟩ := hb p
  obtain ⟨y,rfl⟩ := he z
  exact ⟨b y,comm y⟩

def fiber {F : Basis T} (r : F.Q → Event T) (x : T) : Event T :=
  fun y => ∀ q, r q y ↔ r q x

structure Split (F : Basis T) where
  K : Event T
  basic : F.basic K
  r : F.Q → Event T
  rep : ∀ q, F.cls (r q) = q
  positive : ∀ x, K x → F.Pos (fiber (F := F) r x)

namespace Transfer
variable (p : Transfer L F) {K : Event T}

def Common (K : Event T) := ∀ C, L.basic C → Sub K (p.ev C)

def read (x : T) (q : L.Q) := ∃ A, L.cls A = q ∧ p.ev A x

theorem read_cls (h : p.Common K) {x : T} (hx : K x) (A : Event S) :
    p.read x (L.cls A) ↔ p.ev A x := by
  refine ⟨?_,fun ha => ⟨A,rfl,ha⟩⟩
  rintro ⟨B,e,hb⟩
  obtain ⟨C,hC,hc⟩ := L.eq_cls.mp e
  exact (p.agree C B A hc x (h C hC x hx)).mp hb

/-- The shared restriction defines a representative without choosing one
member of each class. -/
def sectionAt (K : Event T) (q : F.Q) : Event T :=
  fun x => K x ∧ ∃ A, p.idx (L.cls A) = q ∧ p.ev A x

theorem section_eval (sur : Onto p.idx) {x : T} (hx : K x)
    (q : F.Q) : p.sectionAt K q x ↔ p.pred (p.read x) q := by
  constructor
  · rintro ⟨_,A,rfl,ha⟩
    exact (p.mem _ _).mpr ⟨A,rfl,ha⟩
  · intro hq
    obtain ⟨i,rfl⟩ := sur q
    obtain ⟨A,rfl,ha⟩ := (p.mem _ _).mp hq
    exact ⟨hx,A,rfl,ha⟩

theorem representative (sur : Onto p.idx) (h : p.Common K) (hk : F.basic K)
    (q : F.Q) : F.cls (p.sectionAt K q) = q := by
  obtain ⟨i,rfl⟩ := sur q
  obtain ⟨A,rfl⟩ := L.repr i
  refine Eq.trans (F.eq_cls.mpr ?_) (p.cls A).symm
  refine ⟨K,hk,fun x hx => ?_⟩
  exact (p.section_eval sur hx _).trans ((p.mem _ _).trans (p.read_cls h hx A))

/-- Closure of the derived predicate under intersections indexed by the
entire quotient. The preimage of the bad family need not be selected. -/
theorem complete (sur : Onto p.idx) (h : p.Common K) {x : T} (hx : K x)
    (logic : EM) (f : F.Q → Event T)
    (hf : ∀ i, p.pred (p.read x) (F.cls (f i))) :
    p.pred (p.read x) (F.cls (meet f)) := by
  rcases logic (p.pred (p.read x) (F.cls (meet f))) with ok | bad
  · exact ok
  obtain ⟨g,hg,hn⟩ := p.reflect (p.read x) ⟨f,hf,bad⟩
  apply False.elim
  apply hn
  apply (p.read_cls h hx _).mpr
  rw [p.inter]
  intro q
  obtain ⟨i,rfl⟩ := sur q
  rw [p.eval]
  exact (p.read_cls h hx _).mp (hg i)

/-- Intersect the representatives that contain x and the complements of the
others. Form the family by a predicate, without a choice operation. -/
def matching {F : Basis T} (r : F.Q → Event T) (x : T) (q : F.Q) : Event T :=
  fun y => r q y ↔ r q x

theorem contains_iff (sur : Onto p.idx) (h : p.Common K) (hk : F.basic K)
    {x : T} (hx : K x) (q : F.Q) :
    p.pred (p.read x) (F.cls (matching (F := F) (p.sectionAt K) x q)) := by
  obtain ⟨i,rfl⟩ := sur q
  obtain ⟨A,rfl⟩ := L.repr i
  -- Encode the truth value at x using a constant event on the source.
  let B : Event S := fun s => p.ev A x ↔ A s
  have evalA : ∀ y, K y → (p.sectionAt K (p.idx (L.cls A)) y ↔ p.ev A y) :=
    fun y hy => (p.section_eval sur hy _).trans ((p.mem _ _).trans (p.read_cls h hy _))
  have eb : ∀ y, K y → (p.ev B y ↔ (p.ev A x ↔ p.ev A y)) := by
    intro y hy
    exact p.truth A (p.ev A x) y (h _ L.top y hy)
  have e : F.cls (matching (F := F) (p.sectionAt K) x (p.idx (L.cls A))) =
      p.idx (L.cls B) := by
    rw [p.cls B]
    apply F.eq_cls.mpr
    refine ⟨K,hk,fun y hy => ?_⟩
    unfold matching
    rw [evalA y hy,evalA x hx,eb y hy]
    exact ⟨Iff.symm,Iff.symm⟩
  rw [e]
  exact (p.mem _ _).mpr ((p.read_cls h hx _).mpr ((eb x hx).mpr Iff.rfl))

theorem positive (sur : Onto p.idx) (h : p.Common K) (hk : F.basic K)
    (logic : EM) (x : T) (hx : K x) :
    F.Pos (fiber (F := F) (p.sectionAt K) x) := by
  have hd := p.complete sur h hx logic (matching (F := F) (p.sectionAt K) x)
    (p.contains_iff sur h hk hx)
  let B := fiber (F := F) (p.sectionAt K) x
  change p.pred (p.read x) (F.cls B) at hd
  have hn : ¬ p.pred (p.read x) (F.cls (fun _ => False)) := by
    have e := p.cls (fun _ => False)
    rw [p.emptyImage] at e
    rw [← e, p.mem, p.read_cls h hx, p.emptyImage]
    exact fun f => f
  intro C hC
  rcases logic (∃ y, C y ∧ B y) with ok | bad
  · exact ok
  have e : F.cls B = F.cls (fun _ => False) :=
    F.eq_cls.mpr ⟨C,hC,fun y hy =>
      ⟨fun b => bad ⟨y,hy,b⟩,fun f => False.elim f⟩⟩
  rw [e] at hd
  exact False.elim (hn hd)

def split (sur : Onto p.idx) (h : p.Common K) (hk : F.basic K) (logic : EM) :
    Split F :=
  ⟨K,hk,p.sectionAt K,p.representative sur h hk,p.positive sur h hk logic⟩

end Transfer
end Goldberg
