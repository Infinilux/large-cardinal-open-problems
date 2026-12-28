import Std

/-!
# Bergman's Question 5.1: the two-element meet band is Tarski-prime among bands.

This proof works for arbitrary nonempty carriers, with no finiteness, unit,
commutativity or cancellation assumptions on the factors.
-/

set_option autoImplicit false

namespace PrimeBand

universe u v w

/-- A band is an associative idempotent semigroup. -/
structure Band (X : Type u) where
  mul : X → X → X
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  idem : ∀ x, mul x x = x

def boolBand : Band Bool where
  mul := (· && ·)
  assoc := by intro x y z; cases x <;> rfl
  idem := by intro x; cases x <;> rfl

def Band.prod {X : Type u} {Y : Type v} (A : Band X) (B : Band Y) :
    Band (X × Y) where
  mul x y := (A.mul x.1 y.1, B.mul x.2 y.2)
  assoc := by intro x y z; simp [A.assoc, B.assoc]
  idem := by intro x; simp [A.idem, B.idem]

/-- An isomorphism of bands, with an explicit inverse. -/
structure BandIso {X : Type u} {Y : Type v} (A : Band X) (B : Band Y) where
  toFun : X → Y
  invFun : Y → X
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

theorem BandIso.injective {X : Type u} {Y : Type v} {A : Band X} {B : Band Y}
    (e : BandIso A B) : Function.Injective e.toFun := by
  intro x y h
  simpa only [e.left_inv] using congrArg e.invFun h

/-- The two-point band is a direct factor of A. -/
def HasTwoFactor {X : Type u} (A : Band X) : Prop :=
  ∃ (F : Type u) (B : Band F), Nonempty F ∧ Nonempty (BandIso A (boolBand.prod B))

/-- Agreement of both multiplication actions implies equality in a band. -/
theorem action_ext {X : Type u} (A : Band X) {x y : X}
    (hl : ∀ z, A.mul x z = A.mul y z)
    (hr : ∀ z, A.mul z x = A.mul z y) : x = y := by
  calc
    x = A.mul x x := (A.idem x).symm
    _ = A.mul x y := hr x
    _ = A.mul y y := hl y
    _ = y := A.idem y

/-- Each fixed point has itself and exactly one other preimage. -/
def TwoFibers {X : Type u} (a : X → X) : Prop :=
  ∀ x, a x = x →
    ∃ y, y ≠ x ∧ a y = x ∧ ∀ z, a z = x → z = x ∨ z = y

def Fixed {X : Type u} (a : X → X) := {x : X // a x = x}

def fixedBand {X : Type u} (A : Band X) (a : X → X)
    (am : ∀ s t, a (A.mul s t) = A.mul (a s) (a t)) : Band (Fixed a) where
  mul x y := ⟨A.mul x.val y.val, by rw [am, x.property, y.property]⟩
  assoc := by intro x y z; apply Subtype.ext; exact A.assoc _ _ _
  idem := by intro x; apply Subtype.ext; exact A.idem _

/-- Reconstruction from a two-point retraction with the distinguished fixed-point bit. -/
theorem factor_of_projection {X : Type u} (A : Band X) [Nonempty X]
    (a : X → X) (tag : X → Bool)
    (ai : ∀ x, a (a x) = a x)
    (am : ∀ s t, a (A.mul s t) = A.mul (a s) (a t))
    (tm : ∀ s t, tag (A.mul s t) = (tag s && tag t))
    (tf : ∀ s, tag s = false ↔ a s = s)
    (fib : TwoFibers a) : HasTwoFactor A := by
  let B := fixedBand A a am
  let f : X → Bool × Fixed a := fun s => (tag s, ⟨a s, ai s⟩)
  have finj : Function.Injective f := by
    intro s t eq
    have htag : tag s = tag t := congrArg Prod.fst eq
    have ha : a s = a t := congrArg (fun p : Bool × Fixed a => p.2.val) eq
    cases hs : tag s
    · have sf := (tf s).mp hs
      have ht : tag t = false := htag.symm.trans hs
      have tf' := (tf t).mp ht
      exact sf.symm.trans (ha.trans tf')
    · have st : a s ≠ s := by
        intro h
        have hh := (tf s).mpr h
        simp [hs] at hh
      have ht : tag t = true := htag.symm.trans hs
      have tt : a t ≠ t := by
        intro h
        have hh := (tf t).mpr h
        simp [ht] at hh
      obtain ⟨y, _, _, all⟩ := fib (a s) (ai s)
      have sy : s = y := (all s rfl).resolve_left (Ne.symm st)
      have ty : t = y := (all t ha.symm).resolve_left (by
        intro h
        apply tt
        exact ha.symm.trans h.symm)
      exact sy.trans ty.symm
  have fsur : Function.Surjective f := by
    rintro ⟨b, x⟩
    cases b
    · refine ⟨x.val, ?_⟩
      apply Prod.ext
      · exact (tf x.val).mpr x.property
      · apply Subtype.ext
        exact x.property
    · obtain ⟨y, hy, hay, _⟩ := fib x.val x.property
      have hyTag : tag y = true := by
        cases h : tag y
        · have hfix := (tf y).mp h
          exact False.elim (hy (hfix.symm.trans hay))
        · rfl
      refine ⟨y, ?_⟩
      apply Prod.ext
      · exact hyTag
      · apply Subtype.ext
        exact hay
  let g : Bool × Fixed a → X := fun z => Classical.choose (fsur z)
  have gr : ∀ z, f (g z) = z := fun z => Classical.choose_spec (fsur z)
  have gl : ∀ x, g (f x) = x := fun x => finj (gr (f x))
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine ⟨Fixed a, B, ⟨⟨a x, ai x⟩⟩, ⟨?_⟩⟩
  exact {
    toFun := f
    invFun := g
    left_inv := gl
    right_inv := gr
    map_mul := by
      intro s t
      apply Prod.ext
      · exact tm s t
      · apply Subtype.ext
        exact am s t
  }

/-- A transported collapse has a fixed-point bit and exactly two preimages per fixed point. -/
theorem collapse_data {X : Type u} {Y : Type v} (A : Band X) (U : Band Y)
    (e : BandIso A (boolBand.prod U)) :
    let sig := fun x => e.invFun (false, (e.toFun x).2)
    let phi := fun x => (e.toFun x).1
    (∀ x, sig (sig x) = sig x) ∧
    (∀ x y, sig (A.mul x y) = A.mul (sig x) (sig y)) ∧
    (∀ x y, A.mul (sig x) y = A.mul x (sig y)) ∧
    (∀ x y, A.mul x (sig y) = sig (A.mul x y)) ∧
    (∀ x y, phi (A.mul x y) = (phi x && phi y)) ∧
    (∀ x, phi x = false ↔ sig x = x) ∧
    TwoFibers sig := by
  dsimp only
  have hs : ∀ x, e.toFun (e.invFun (false, (e.toFun x).2)) =
      (false, (e.toFun x).2) := fun x => e.right_inv _
  have hf : ∀ x, (e.toFun x).1 = false ↔ e.invFun (false, (e.toFun x).2) = x := by
    intro x
    constructor
    · intro h; apply e.injective; rw [hs]
      apply Prod.ext
      · exact h.symm
      · rfl
    · intro h
      have h' := congrArg (fun z => (e.toFun z).1) h
      simpa only [e.right_inv] using h'.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, hf, ?_⟩
  · intro x
    apply e.injective
    simp only [e.right_inv]
  · intro x y
    apply e.injective
    simp only [e.map_mul, e.right_inv]
    rfl
  · intro x y
    apply e.injective
    rw [e.map_mul, e.map_mul, hs, hs]
    simp [Band.prod, boolBand]
  · intro x y
    apply e.injective
    rw [e.map_mul, hs, hs, e.map_mul]
    simp [Band.prod, boolBand]
  · intro x y
    rw [e.map_mul]
    rfl
  · intro x hfix
    let y := e.invFun (true, (e.toFun x).2)
    have xfalse := (hf x).mpr hfix
    have ytrue : (e.toFun y).1 = true := by simp [y, e.right_inv]
    have yne : y ≠ x := by
      intro h
      rw [h, xfalse] at ytrue
      contradiction
    refine ⟨y, yne, ?_, ?_⟩
    · dsimp [y]
      simpa only [e.right_inv] using hfix
    · intro z hz
      have second : (e.toFun z).2 = (e.toFun x).2 := by
        have h' := congrArg (fun z => (e.toFun z).2) hz
        simpa only [e.right_inv] using h'
      cases h : (e.toFun z).1
      · apply Or.inl
        apply e.injective
        exact Prod.ext (h.trans xfalse.symm) second
      · apply Or.inr
        apply e.injective
        change e.toFun z = e.toFun (e.invFun (true, (e.toFun x).2))
        rw [e.right_inv]
        exact Prod.ext h second

/-- Main result: E = {false,true} under meet is Tarski-prime among all bands. -/
theorem tarski_prime {S : Type u} {T : Type v} {U : Type w}
    (A : Band S) (B : Band T) (C : Band U)
    [Nonempty S] [Nonempty T] [Nonempty U]
    (e : BandIso (A.prod B) (boolBand.prod C)) :
    HasTwoFactor A ∨ HasTwoFactor B := by
  let sig := fun x => e.invFun (false, (e.toFun x).2)
  let phi := fun x => (e.toFun x).1
  have hd := collapse_data (A.prod B) C e
  change (∀ x, sig (sig x) = sig x) ∧
    (∀ x y, sig ((A.prod B).mul x y) = (A.prod B).mul (sig x) (sig y)) ∧
    (∀ x y, (A.prod B).mul (sig x) y = (A.prod B).mul x (sig y)) ∧
    (∀ x y, (A.prod B).mul x (sig y) = sig ((A.prod B).mul x y)) ∧
    (∀ x y, phi ((A.prod B).mul x y) = (phi x && phi y)) ∧
    (∀ x, phi x = false ↔ sig x = x) ∧ TwoFibers sig at hd
  obtain ⟨si, sm, sc, _, pm, pf, sf⟩ := hd
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  obtain ⟨t0⟩ := (inferInstance : Nonempty T)
  let a : S → S := fun s => (sig (s,t0)).1
  let b : T → T := fun t => (sig (s0,t)).2
  have first : ∀ s t, (sig (s,t)).1 = a s := by
    intro s t
    apply action_ext A
    · intro z
      have h1 := congrArg Prod.fst (sc (s,t) (z,t0))
      have h2 := congrArg Prod.fst (sc (s,t0) (z,t0))
      exact h1.trans h2.symm
    · intro z
      have h1 := congrArg Prod.fst (sc (z,t0) (s,t))
      have h2 := congrArg Prod.fst (sc (z,t0) (s,t0))
      exact h1.symm.trans h2
  have second : ∀ s t, (sig (s,t)).2 = b t := by
    intro s t
    apply action_ext B
    · intro z
      have h1 := congrArg Prod.snd (sc (s,t) (s0,z))
      have h2 := congrArg Prod.snd (sc (s0,t) (s0,z))
      exact h1.trans h2.symm
    · intro z
      have h1 := congrArg Prod.snd (sc (s0,z) (s,t))
      have h2 := congrArg Prod.snd (sc (s0,z) (s0,t))
      exact h1.symm.trans h2
  have split : ∀ s t, sig (s,t) = (a s, b t) := fun s t =>
    Prod.ext (first s t) (second s t)
  have ai : ∀ s, a (a s) = a s := by
    intro s
    have h := si (s,t0)
    rw [split s t0, split (a s) (b t0)] at h
    have hh : (a (a s), b (b t0)).1 = (a s, b t0).1 := congrArg Prod.fst h
    exact hh
  have bi : ∀ t, b (b t) = b t := by
    intro t
    have h := si (s0,t)
    rw [split s0 t, split (a s0) (b t)] at h
    have hh : (a (a s0), b (b t)).2 = (a s0, b t).2 := congrArg Prod.snd h
    exact hh
  have am : ∀ s z, a (A.mul s z) = A.mul (a s) (a z) := by
    intro s z
    have h := sm (s,t0) (z,t0)
    change sig (A.mul s z, B.mul t0 t0) = (A.prod B).mul (sig (s,t0)) (sig (z,t0)) at h
    rw [split, split, split] at h
    exact congrArg Prod.fst h
  have bm : ∀ t z, b (B.mul t z) = B.mul (b t) (b z) := by
    intro t z
    have h := sm (s0,t) (s0,z)
    change sig (A.mul s0 s0, B.mul t z) = (A.prod B).mul (sig (s0,t)) (sig (s0,z)) at h
    rw [split, split, split] at h
    exact congrArg Prod.snd h
  classical
  by_cases aid : ∀ s, a s = s
  · -- a is the identity; the entire two-point fiber lies in T.
    apply Or.inr
    let tag : T → Bool := fun t => phi (s0,t)
    apply factor_of_projection B b tag bi bm
    · intro t z
      have h := pm (s0,t) (s0,z)
      change phi (A.mul s0 s0, B.mul t z) = (tag t && tag z) at h
      rw [A.idem] at h
      exact h
    · intro t
      change phi (s0,t) = false ↔ b t = t
      rw [pf, split, aid]
      exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
    · intro y hy
      have hfix : sig (s0,y) = (s0,y) := by rw [split, aid, hy]
      obtain ⟨z, hne, hz, all⟩ := sf (s0,y) hfix
      rcases z with ⟨s,t⟩
      rw [split, aid] at hz
      have hs : s = s0 := congrArg Prod.fst hz
      have ht : b t = y := congrArg Prod.snd hz
      subst s
      refine ⟨t, ?_, ht, ?_⟩
      · intro eq; exact hne (Prod.ext rfl eq)
      · intro q hq
        have hp : sig (s0,q) = (s0,y) := by rw [split, aid, hq]
        rcases all (s0,q) hp with h | h
        · exact Or.inl (congrArg Prod.snd h)
        · exact Or.inr (congrArg Prod.snd h)
  · -- a is not the identity, so the two points it supplies exhaust every product fiber.
    have hn : ∃ s, a s ≠ s := by
      by_cases hex : ∃ s, a s ≠ s
      · exact hex
      · exfalso
        apply aid
        intro x
        by_cases hx : a x = x
        · exact hx
        · exact False.elim (hex ⟨x, hx⟩)
    obtain ⟨s, hs⟩ := hn
    have bid : ∀ t, b t = t := by
      intro t
      have hfix : sig (a s,b t) = (a s,b t) := by rw [split, ai, bi]
      obtain ⟨z, _, _, all⟩ := sf (a s,b t) hfix
      have hsPre : sig (s,b t) = (a s,b t) := by rw [split, bi]
      have hnot : (s,b t) ≠ (a s,b t) := by
        intro h; exact hs (congrArg Prod.fst h).symm
      have hz : (s,b t) = z := (all (s,b t) hsPre).resolve_left hnot
      have htPre : sig (a s,t) = (a s,b t) := by rw [split, ai]
      rcases all (a s,t) htPre with h | h
      · exact (congrArg Prod.snd h).symm
      · have hc : (a s,t) = (s,b t) := h.trans hz.symm
        exact False.elim (hs (congrArg Prod.fst hc))
    apply Or.inl
    let tag : S → Bool := fun s => phi (s,t0)
    apply factor_of_projection A a tag ai am
    · intro s z
      have h := pm (s,t0) (z,t0)
      change phi (A.mul s z, B.mul t0 t0) = (tag s && tag z) at h
      rw [B.idem] at h
      exact h
    · intro s
      change phi (s,t0) = false ↔ a s = s
      rw [pf, split, bid]
      exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
    · intro x hx
      have hfix : sig (x,t0) = (x,t0) := by rw [split, hx, bid]
      obtain ⟨z, hne, hz, all⟩ := sf (x,t0) hfix
      rcases z with ⟨s,t⟩
      rw [split, bid] at hz
      have hs' : a s = x := congrArg Prod.fst hz
      have ht : t = t0 := congrArg Prod.snd hz
      subst t
      refine ⟨s, ?_, hs', ?_⟩
      · intro eq; exact hne (Prod.ext eq rfl)
      · intro q hq
        have hp : sig (q,t0) = (x,t0) := by rw [split, bid, hq]
        rcases all (q,t0) hp with h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr (congrArg Prod.fst h)

#print axioms tarski_prime

end PrimeBand
