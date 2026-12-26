import Goldberg.YesMeta
/- Common ω-club lemma on an ordinal with bounded increasing ω-sequences.
This module uses actual sequences indexed by Nat, independently of the
model-internal index ω in Question.lean. -/
set_option autoImplicit false
namespace Goldberg
universe u v w
variable {O : Type u} {I : Type v}

structure Height (O : Type u) where
  lt : O → O → Prop
  zero : O
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  compare : ∀ a b, lt a b ∨ a = b ∨ lt b a
  above : ∀ a, ∃ b, lt a b
  least : ∀ P : Event O, (∃ x, P x) → {x // P x ∧ ∀ y, P y → ¬ lt y x}
  limit : ∀ s : Nat → O, (∀ n, lt (s n) (s (n+1))) →
    ∃ b, (∀ n, lt (s n) b) ∧ ∀ a, lt a b → ∃ n, lt a (s n)

namespace Height
variable (d : Height O)

def CofOmega (b : O) := ∃ s : Nat → O,
  (∀ n, d.lt (s n) (s (n+1))) ∧ (∀ n, d.lt (s n) b) ∧
    ∀ a, d.lt a b → ∃ n, d.lt a (s n)

structure Club (C : Event O) : Prop where
  unbounded : ∀ a, ∃ b, d.lt a b ∧ C b
  closed : ∀ b, d.CofOmega b → (∀ a, d.lt a b → ∃ c, d.lt a c ∧ d.lt c b ∧ C c) → C b

def Small (I : Type v) := ∀ f : I → O, ∃ b, ∀ i, d.lt (f i) b

theorem above_both (a b : O) : ∃ c, d.lt a c ∧ d.lt b c := by
  rcases d.compare a b with h | rfl | h
  · obtain ⟨c,hc⟩ := d.above b
    exact ⟨c,d.trans h hc,hc⟩
  · obtain ⟨c,hc⟩ := d.above a
    exact ⟨c,hc,hc⟩
  · obtain ⟨c,hc⟩ := d.above a
    exact ⟨c,hc,d.trans h hc⟩

/-- The function of common bounds is built by taking ordinal minima. -/
theorem intersection (small : d.Small I) (C : I → Event O)
    (clubs : ∀ i, d.Club (C i)) : d.Club (fun a => ∀ i, C i a) := by
  constructor
  · intro a
    let nxt := fun (b : O) (i : I) =>
      d.least (fun c => d.lt b c ∧ C i c) ((clubs i).unbounded b)
    let bound := fun b c => d.lt b c ∧ ∀ i, d.lt (nxt b i).val c
    have ex (b : O) : ∃ c, bound b c := by
      obtain ⟨y,hy⟩ := small (fun i => (nxt b i).val)
      obtain ⟨c,hc,k⟩ := d.above_both b y
      exact ⟨c,hc,fun i => d.trans (hy i) k⟩
    let step := fun b => d.least (bound b) (ex b)
    let s : Nat → O := Nat.rec a (fun _ b => (step b).val)
    have inc (n : Nat) : d.lt (s n) (s (n+1)) := (step (s n)).property.1.1
    obtain ⟨b,up,cof⟩ := d.limit s inc
    refine ⟨b,up 0,fun i => (clubs i).closed b ⟨s,inc,up,cof⟩ ?_⟩
    intro y hy
    obtain ⟨n,hn⟩ := cof y hy
    have h := (nxt (s n) i).property.1
    have k : d.lt (nxt (s n) i).val (s (n+1)) := (step (s n)).property.1.2 i
    exact ⟨_,d.trans hn h.1,d.trans k (up (n+1)),h.2⟩
  · intro b hb cof i
    apply (clubs i).closed b hb
    intro a ha
    obtain ⟨c,u,v,hc⟩ := cof a ha
    exact ⟨c,u,v,hc i⟩

theorem pair {C D : Event O} (hc : d.Club C) (hd : d.Club D) :
    d.Club (fun x => C x ∧ D x) := by
  have sm : d.Small Bool := by
    intro f
    obtain ⟨b,h,k⟩ := d.above_both (f false) (f true)
    exact ⟨b,fun i => by cases i <;> assumption⟩
  let U := fun (i : Bool) => if i then D else C
  have e : (fun x => C x ∧ D x) = (fun x => ∀ i, U i x) := by
    funext x
    exact propext ⟨fun h i => by cases i; exact h.1; exact h.2,
      fun h => ⟨h false,h true⟩⟩
  rw [e]
  exact d.intersection sm U (fun i => by cases i <;> assumption)

/-- Either convention for countable subsets. If ordered is true the range
must have an increasing enumeration. -/
def Countable (ordered : Prop) := {A : Event O // ∃ f : Nat → O,
  (∀ i j, f i = f j → i = j) ∧ (ordered → ∀ i j, i < j → d.lt (f i) (f j)) ∧
  ∀ x, A x ↔ ∃ n, f n = x}

variable (ordered : Prop)
def samples (C : Event O) (a : d.Countable ordered) := Sub a.val C

theorem has_sample {C : Event O} (hc : d.Club C) :
    ∃ a, d.samples ordered C a := by
  let step := fun b => d.least (fun c => d.lt b c ∧ C c) (hc.unbounded b)
  let s : Nat → O := Nat.rec (step d.zero).val (fun _ b => (step b).val)
  have inc (n : Nat) : d.lt (s n) (s (n+1)) := (step (s n)).property.1.1
  have mono (i j : Nat) (h : i < j) : d.lt (s i) (s j) := by
    induction j with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with eq | lt
      · exact eq ▸ inc j
      · exact d.trans (ih lt) (inc j)
  have inj (i j : Nat) (h : s i = s j) : i = j := by
    rcases Nat.lt_trichotomy i j with l | e | g
    · exact False.elim (d.irrefl (s j) (h ▸ mono i j l))
    · exact e
    · exact False.elim (d.irrefl (s j) (h ▸ mono j i g))
  refine ⟨⟨fun x => ∃ n, s n = x,s,inj,fun _ => mono,fun _ => Iff.rfl⟩,?_⟩
  rintro _ ⟨n,rfl⟩
  cases n with
  | zero => exact (step d.zero).property.1.2
  | succ n => exact (step (s n)).property.1.2

def basis : Basis (d.Countable ordered) where
  basic A := ∃ C, d.Club C ∧ d.samples ordered C = A
  top := by
    refine ⟨fun _ => True,⟨fun a => ?_,fun _ _ _ => trivial⟩,?_⟩
    · obtain ⟨b,h⟩ := d.above a
      exact ⟨b,h,trivial⟩
    · exact funext fun _ => propext ⟨fun _ => trivial, fun _ _ _ => trivial⟩
  nonempty := by
    rintro _ ⟨C,hc,rfl⟩
    exact d.has_sample ordered hc
  inter := by
    rintro _ _ ⟨C,hc,rfl⟩ ⟨D,hd,rfl⟩
    refine ⟨_,d.pair hc hd,funext fun a => propext ?_⟩
    exact ⟨fun h => ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩,
      fun h x hx => ⟨h.1 x hx,h.2 x hx⟩⟩

/-- A small family of images cofinal among the source basic sets suffices.
This checks the common-club construction before the quotient proof. -/
theorem atomic_from_images {S : Type w} {L : Basis S}
    (p : Transfer L (d.basis ordered)) (sur : Onto p.idx) (logic : EM)
    (small : d.Small I) (C : I → Event O) (clubs : ∀ i, d.Club (C i))
    (images : ∀ A, L.basic A → ∃ i, Sub (d.samples ordered (C i)) (p.ev A)) :
    FilterAtomic (d.basis ordered).filter ∧ Nonempty (Powerset (d.basis ordered)) := by
  let K := d.samples ordered (fun x => ∀ i, C i x)
  have hk : (d.basis ordered).basic K := ⟨_,d.intersection small C clubs,rfl⟩
  have common : p.Common K := by
    intro A ha
    obtain ⟨i,hi⟩ := images A ha
    exact fun a h => hi a (fun x hx => h x hx i)
  let s := p.split sur common hk logic
  exact ⟨s.filter_atomic logic,⟨s.powerset logic⟩⟩

end Height
end Goldberg
