import Cores.Grouping

/-!
# Tsaprounis 6.6, super n-huge branch, §§4–5

Only the two steps specific to preservation without losing a degree.
The finite lifts, internal nice names, ordinary ultrapower and closure
theorems, and trace evaluation by the prefix lift are background inputs.
-/

namespace SuperHuge
open Std Diagonal Ultrahuge
universe u
variable {I T X F Z P : Type u} [LT I] [LE P] [IsPreorder P]

/-- Z indexes the dense requirements in the last target interval.
An internal nice name has an ordinal index below j((2^θ)^V), with a
ground representative on X. Encode the representative by one subset
of θ using a ground pairing X × θ → θ. Only old functions are coded. -/
structure Last (I T X F Z P : Type u) [LT I] [LE P] where
  B : Blocks I T F
  pair : X → T → T
  unpair : T → X × T
  inv : ∀ x t, unpair (pair x t) = (x,t)
  name : Z → X → F
  distinguish : ∀ z w, name z = name w → z = w
  old : ∀ z, ∃ f : F, ∀ t, B.encode f t =
    B.encode (name z (unpair t).1) (unpair t).2
  bits : I → T → Bool
  cohen : ∀ f : F, (∀ p, B.valid p → ∃ q, B.valid q ∧ Ext q p ∧
      ∃ i, ∀ t, q i t = some (B.encode f t)) →
    ∃ q : I → T → Option Bool, (∀ i t b, q i t = some b → bits i t = b) ∧
      ∃ i, ∀ t, q i t = some (B.encode f t)
  wf : WellFounded (α := I) (· < ·)
  linear : ∀ i j : I, i = j ∨ i < j ∨ j < i
  first : I
  initial : Closed I P
  D : Z → P → Prop
  dense : ∀ z, Dense (D z)
  any : Z
  master : P

variable (L : Last I T X F Z P)
include L

omit [IsPreorder P] in
theorem count_names : ∃ code : Z → F, Function.Injective code := by
  refine ⟨fun z => (L.old z).choose,?_⟩
  intro z w h
  dsimp only at h
  apply L.distinguish
  funext x
  have e : L.B.encode (L.name z x) = L.B.encode (L.name w x) := by
    funext t
    have a := (L.old z).choose_spec (L.pair x t)
    have b := (L.old w).choose_spec (L.pair x t)
    rw [L.inv] at a b
    rw [← a,← b,h]
  exact (L.B.inverse _).symm.trans ((congrArg L.B.decode e).trans (L.B.inverse _))

omit [IsPreorder P] in
/-- External enumeration length θ⁺, regardless of ground GCH.
This is not an assertion about W's own cardinal arithmetic. -/
theorem count_after_collapse : ∃ enum : I → Z, ∀ z, ∃ i, enum i = z := by
  classical
  obtain ⟨c,inj⟩ := count_names L
  obtain ⟨e,onto⟩ := blocks L.B L.bits L.cohen
  refine ⟨fun i => if h : ∃ z, c z = e i then h.choose else L.any,?_⟩
  intro z
  obtain ⟨i,hi⟩ := onto (c z)
  have q : ∃ w, c w = e i := ⟨z,hi.symm⟩
  exact ⟨i,by dsimp only; rw [dite_eq_left q]; exact inj (q.choose_spec.trans hi)⟩

theorem final_interval : ∃ H, H L.master ∧ Generic L.D H := by
  obtain ⟨e,onto⟩ := count_after_collapse L
  apply grouped L.wf L.linear L.first L.initial L.D (fun z (_ : PUnit.{u+1}) => z)
    e (fun z => ⟨z,⟨⟩,rfl⟩) onto _ L.master
  intro z p
  obtain ⟨q,hq,h⟩ := L.dense z p
  exact ⟨q,hq,fun _ => ⟨q,h,le_refl _⟩⟩

end SuperHuge

namespace SuperHuge
open Std Classical
universe u
variable {O X : Type u} [LT O] [LE O] [IsLinearOrder O] [LawfulOrderLT O]

/-- A comparison of the two ordinal readings of the same representatives.
Every predecessor on the left has one. -/
theorem compare (wf : WellFounded (α := O) (· < ·)) {a b : O}
    {F : Type u} (p q : F → O) (cover : ∀ x, x < a → ∃ f, p f = x)
    (bound : ∀ f, q f < b) (order : ∀ f g, p f < p g → q f < q g) : a ≤ b := by
  have point (x : O) (hx : x < a) (f : F) (e : p f = x) : x ≤ q f := by
    induction x using wf.induction generalizing f with
    | h x ih =>
      apply Classical.byContradiction
      intro e₀
      have no : q f < x := by grind
      obtain ⟨g,hg⟩ := cover _ (lt_trans no hx)
      have h₁ := ih _ no (lt_trans no hx) g hg
      have h₂ := order g f (by rw [hg,e]; exact no)
      grind
  apply Classical.byContradiction
  intro h
  have bad : b < a := by grind
  obtain ⟨f,hf⟩ := cover b bad
  have := point _ bad f hf
  have := bound f
  grind

/-- X is the index set of the final fine measure. j is the set-stage ordinal map, J the full ultrapower.
The two evaluations only need to agree on order tests on bounded
functions, by the definition of the derived measure and Łoś. -/
structure Readings (O X : Type u) [LT O] [LE O] where
  wf : WellFounded (α := O) (· < ·)
  zero : O
  κ : O
  θ : O
  positive : zero < κ
  j : O → O
  J : O → O
  old : (X → O) → O
  full : (X → O) → O
  cut : O → X → O
  /-- Order type of the image seed intersected with j(ξ). -/
  seedCut : O → O
  seed : ∀ ξ, ξ < θ → seedCut ξ = ξ
  /-- Elementarity on the clipped order-type function. -/
  transfer : ∀ a ξ, κ ≤ a → a < θ → ξ < θ →
    old (fun x => if cut ξ x < a then cut ξ x else zero) =
      if seedCut ξ < j a then seedCut ξ else zero
  oldBound : ∀ a, κ ≤ a → a < θ → ∀ f, (∀ x, f x < a) → old f < j a
  fullBound : ∀ a, κ ≤ a → a < θ → ∀ f, (∀ x, f x < a) → full f < J a
  represents : ∀ a, κ ≤ a → a < θ → ∀ y, y < J a → ∃ f, (∀ x, f x < a) ∧ full f = y
  order : ∀ a, κ ≤ a → a < θ → ∀ f g, (∀ x, f x < a) → (∀ x, g x < a) →
    (full f < full g ↔ old f < old g)

variable (D : Readings O X)
theorem recover_image {a : O} (lo : D.κ ≤ a) (hi : a < D.θ) (room : D.j a ≤ D.θ) :
    D.J a = D.j a := by
  let F := {f : X → O // ∀ x, f x < a}
  let p := fun f : F => D.full f.val
  let q := fun f : F => D.old f.val
  have ord := fun f g : F => D.order a lo hi f.val g.val f.property g.property
  apply le_antisymm
  · refine compare D.wf p q ?_ (fun f => D.oldBound a lo hi _ f.property)
      (fun f g => (ord f g).mp)
    intro y hy
    obtain ⟨f,hf,e⟩ := D.represents a lo hi y hy
    exact ⟨⟨f,hf⟩,e⟩
  · refine compare D.wf q p ?_ (fun f => D.fullBound a lo hi _ f.property)
      (fun f g => (ord f g).mpr)
    intro ξ hξ
    have lt := lt_of_lt_of_le hξ room
    let g := fun x => if D.cut ξ x < a then D.cut ξ x else D.zero
    have bounded (x) : g x < a := by
      unfold g
      split
      · assumption
      · exact lt_of_lt_of_le D.positive lo
    refine ⟨⟨g,bounded⟩,?_⟩
    change D.old g = ξ
    unfold g
    rw [D.transfer a ξ lo hi lt,D.seed ξ lt,ite_eq_left hξ]

def orbit (j : O → O) (κ : O) : Nat → O
  | 0 => κ
  | i+1 => j (orbit j κ i)

/-- No assumption about J(θ), and no extra critical iterate. -/
theorem recover_orbit (n : Nat) (endpt : orbit D.j D.κ n = D.θ)
    (strict : ∀ i, i < n → orbit D.j D.κ i < orbit D.j D.κ (i+1)) :
    ∀ i, i ≤ n → orbit D.J D.κ i = orbit D.j D.κ i := by
  have mono (i k : Nat) (ik : i ≤ k) (kn : k ≤ n) :
      orbit D.j D.κ i ≤ orbit D.j D.κ k := by
    induction ik with
    | refl => exact le_refl _
    | @step k _ ih => exact le_trans (ih (by omega)) (le_of_lt (strict k kn))
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    change D.J (orbit D.J D.κ i) = D.j (orbit D.j D.κ i)
    rw [ih (by omega)]
    have top : D.j (orbit D.j D.κ i) ≤ D.θ :=
      endpt ▸ mono (i+1) n hi (Nat.le_refl n)
    exact recover_image D (mono 0 i (Nat.zero_le i) (by omega))
      (lt_of_lt_of_le (strict i hi) top) top

open Ultrahuge Diagonal
variable {V : Type u} (A : Universe O V)

def ClosedAt (Q : V → Prop) (θ : O) :=
  ∀ s : {i : O // i < θ} → V, (∀ i, Q (s i)) → Q (A.seq θ s)

def Witness (κ b : O) (n : Nat) :=
  ∃ (E : V → V) (Q : V → Prop) (J : O → O),
    A.elementary E Q ∧ (∀ x y, Q y → A.mem x y → Q x) ∧
    (∀ a, E (A.ord a) = A.ord (J a)) ∧
    (∀ a, a < κ → J a = a) ∧ b < J κ ∧ ClosedAt A Q (orbit J κ n)

variable {I T F Y Z P : Type u} [LT I] [LE P] [IsPreorder P]

/-- The prefix and ordinary normal-fine ultrapower lemmas yield closure
at the *old* θ. The problem is to identify θ as the new n-th iterate. -/
theorem preserve (L : Last I T X F Z P) {κ b : O} {n : Nat} (hn : 1 ≤ n)
    (lift : ∀ H, H L.master → Generic L.D H →
      ∃ (D : Readings O Y) (E : V → V) (Q : V → Prop),
        D.κ = κ ∧ b < D.j κ ∧ orbit D.j κ n = D.θ ∧
        (∀ i, i < n → orbit D.j κ i < orbit D.j κ (i+1)) ∧
        A.elementary E Q ∧ (∀ x y, Q y → A.mem x y → Q x) ∧
        (∀ a, E (A.ord a) = A.ord (D.J a)) ∧
        (∀ a, a < κ → D.J a = a) ∧ ClosedAt A Q D.θ) :
    Witness A κ b n := by
  obtain ⟨H,master,generic⟩ := final_interval L
  obtain ⟨d,E,Q,rfl,hb,ht,hs,el,tr,ord,crit,cl⟩ := lift H master generic
  have he := recover_orbit d n ht hs
  refine ⟨E,Q,d.J,el,tr,ord,crit,?_,?_⟩
  · have e : d.J d.κ = d.j d.κ := he 1 hn
    rwa [e]
  · rwa [he n (Nat.le_refl _),ht]

end SuperHuge
