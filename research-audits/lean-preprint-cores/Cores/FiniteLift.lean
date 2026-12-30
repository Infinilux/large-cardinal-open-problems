import Cores.Correct
import Cores.Ultrahuge

/-! # Cai–Tsaprounis 3.17, ultrastrong branch
The old target t = j κ can lie below the requested length.
We move the source cutoff through successive critical images until
the final source quotient fits under the current target cutoff.
-/
namespace FiniteLift
open Std
universe u

variable {O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]

structure Orbit (O : Type u) [LT O] where
  κ : O
  μ : O
  j : O → O
  gap : κ < μ
  first : κ < j κ
  mono : ∀ {a b}, a < b → j a < j b
  /-- Regularity, ω-continuity and Kunen at the putative fixed point. -/
  bounded : ∀ s : Nat → O, s 0 = κ → (∀ n, s n < s (n+1)) → (∀ n, s n < μ) →
    ∃ l, κ < l ∧ l < μ ∧ ∀ b, l < b ↔ ∃ c, c < b ∧ ∀ n, s n < c
  continuous : ∀ s : Nat → O, ∀ l, (∀ n, s n < s (n+1)) → (∀ n, j (s n) = s (n+1)) →
    (∀ b, l < b ↔ ∃ c, c < b ∧ ∀ n, s n < c) → j l = l
  kunen : ∀ l, κ < l → l < μ → j l ≠ l

variable (A : Orbit O)
def σ : Nat → O
  | 0 => A.κ
  | n+1 => A.j (σ n)

omit [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
theorem step (n) : σ A n < σ A (n+1) := by
  induction n with
  | zero => exact A.first
  | succ n ih => exact A.mono ih

omit [LE O] [IsLinearOrder O] [LawfulOrderLT O] in
theorem crossing : ∃ n, ¬ σ A n < A.μ := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨l,lo,hi,h⟩ := A.bounded _ rfl (step A)
    (fun n => Classical.byContradiction (fun e => bad ⟨n,e⟩))
  exact A.kunen l lo hi (A.continuous _ _ (step A) (fun _ => rfl) h)

theorem first_crossing : ∃ n, (∀ m, m ≤ n → σ A m < A.μ) ∧
    A.μ ≤ σ A (n+1) ∧ σ A (n+1) < A.j A.μ := by
  obtain ⟨k,hk⟩ := crossing A
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => exact False.elim (hk A.gap)
    | succ n =>
      by_cases h : ∀ m, m ≤ n → σ A m < A.μ
      · exact ⟨n,h,by grind,A.mono (h _ (Nat.le_refl _))⟩
      · apply Classical.byContradiction
        intro fail
        exact h fun m hm => Classical.byContradiction fun e => fail (ih m (by omega) e)

/-- Abstract set-forcing facts for an actual quotient stage. Cutoffs
a and b refer to source stages, so target endpoints are j a and j b.
The intermediate object w records generics already chosen and a lift.
The extension by a generic through a specified master is existential. -/
structure Chain (A : Orbit O) where
  cutoff : O → Prop
  iterated : ∀ i, σ A i < A.μ → cutoff (σ A i)
  finalCut : cutoff A.μ
  W : Type u
  P : Type u
  stronger : P → P → Prop
  lifted : O → W → Prop
  start : ∃ w, lifted A.κ w
  K : O → O → W → P → Prop
  image : W → P → P
  quotient : O → O → W → P → Prop
  valid : ∀ a b w, lifted a w → cutoff b → a < b → b ≤ A.μ → b ≤ A.j a →
    ∀ p, K a b w p → quotient a b w (image w p)
  directed : ∀ a b w, lifted a w → cutoff b → a < b → b ≤ A.μ → b ≤ A.j a →
    ∀ p q, K a b w p → K a b w q →
      ∃ s, K a b w s ∧ stronger s p ∧ stronger s q
  preserves : ∀ w s p, stronger s p → stronger (image w s) (image w p)
  small : O → (P → Prop) → Prop
  size : ∀ a b w, lifted a w → cutoff b → a < b → b ≤ A.μ → b ≤ A.j a →
    small b (K a b w)
  imageSize : ∀ a b S (f : P → P), a ≤ b → small a S → small b (fun y => ∃ x, S x ∧ f x = y)
  closed : ∀ a b w D, lifted a w → cutoff b → a < b → b ≤ A.μ →
    (∀ p, D p → quotient a b w p) → small (A.j a) D →
    (∀ p q, D p → D q → ∃ s, D s ∧ stronger s p ∧ stronger s q) →
    ∃ m, quotient a b w m ∧ ∀ p, D p → stronger m p
  extend : ∀ a b w m, lifted a w → cutoff b → a < b → b ≤ A.μ → b ≤ A.j a →
    quotient a b w m → (∀ p, K a b w p → stronger m (image w p)) → ∃ z, lifted b z

variable {A} (C : Chain A)
omit [IsLinearOrder O] [LawfulOrderLT O] in
theorem advance {a b w} (hw : C.lifted a w) (cut : C.cutoff b) (lt : a < b) (end' : b ≤ A.μ)
    (room : b ≤ A.j a) : ∃ z, C.lifted b z := by
  let D := fun y => ∃ x, C.K a b w x ∧ C.image w x = y
  have valid : ∀ p, D p → C.quotient a b w p := by
    rintro _ ⟨x,hx,rfl⟩
    exact C.valid a b w hw cut lt end' room x hx
  have size := C.imageSize _ _ _ (C.image w) room (C.size a b w hw cut lt end' room)
  have dir : ∀ p q, D p → D q → ∃ s, D s ∧ C.stronger s p ∧ C.stronger s q := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    obtain ⟨s,hs,hsx,hsy⟩ := C.directed _ _ _ hw cut lt end' room _ _ hx hy
    exact ⟨_,⟨s,hs,rfl⟩,C.preserves _ _ _ hsx,C.preserves _ _ _ hsy⟩
  obtain ⟨m,hm,h⟩ := C.closed _ _ _ D hw cut lt end' valid size dir
  exact C.extend _ _ _ m hw cut lt end' room hm (fun p hp => h _ ⟨p,hp,rfl⟩)

theorem finite_chain : ∃ w, C.lifted A.μ w := by
  obtain ⟨n,h,room,_⟩ := first_crossing A
  have all (m) (hm : m ≤ n) : ∃ w, C.lifted (σ A m) w := by
    induction m with
    | zero => exact C.start
    | succ m ih =>
      obtain ⟨w,hw⟩ := ih (by omega)
      exact advance C hw (C.iterated _ (h _ hm)) (step _ m) (le_of_lt (h _ hm)) (le_refl _)
  obtain ⟨w,hw⟩ := all n (Nat.le_refl _)
  exact advance C hw C.finalCut (h _ (Nat.le_refl _)) (le_refl _) room

/-- Weak homogeneity is applied to an existential sentence with
ordinal parameters. No prescribed lift is required to work for every
generic extension. -/
structure Homogeneous where
  pos : C.P → Prop
  neg : C.P → Prop
  autom : (C.P → C.P) → Prop
  weak : ∀ p q, ∃ f, autom f ∧ ∃ s, C.stronger s (f p) ∧ C.stronger s q
  invariant : ∀ f, autom f → ∀ p, pos p → pos (f p)
  consistent : ∀ p q s, pos p → neg q → C.stronger s p → C.stronger s q → False
  truth : ∀ w, C.lifted A.μ w → ∃ p, pos p
  available : Prop
  failure : ¬ available → ∃ q, neg q

theorem every_generic (H : Homogeneous C) : H.available := by
  obtain ⟨w,hw⟩ := finite_chain C
  obtain ⟨p,hp⟩ := H.truth w hw
  apply Classical.byContradiction
  intro hn
  obtain ⟨q,hq⟩ := H.failure hn
  obtain ⟨f,hf,s,h₁,h₂⟩ := H.weak p q
  exact H.consistent _ _ _ (H.invariant _ hf _ hp) hq h₁ h₂

end FiniteLift

namespace FiniteLift
open Std Ultrahuge
universe u
variable {O : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]
variable {D C V : Type u} {T : Trace PUnit.{u+1} D C} {mem : V → V → Prop}
variable {U : Collapse T mem} {A : Orbit O}

/-- Only the rank generator remains in this specialization. D = V_μ
and C = V_ρ. A countable list of domain tests belongs to H_{μ⁺},
and the target support list belongs to H_{ρ⁺}. The full functions
used in a putative ill-founded descent can have arbitrary ranks. -/
structure Derived (A : Orbit O) (U : Collapse T mem) where
  wf : WellFounded mem
  K : Factor U
  rank : O → V → Prop
  cone : V → Prop
  trans : ∀ x y, cone y → mem x y → cone x
  onto : ∀ y, cone y → ∃ x, Old U x ∧ K.k x = y
  rankIn : ∀ x, rank (A.j A.μ) x → cone x
  ord : O → V
  injective : Function.Injective ord
  ordIn : ∀ a, a ≤ A.j A.μ → cone (ord a)
  monotone : ∀ a b, a ≤ b → ∀ x, rank a x → rank b x
  J : O → O
  fixed : ∀ a, a < A.κ → A.j a = a
  /-- The set lift and the chosen master generics need agree with
  the desired ordinal images only at κ, μ and below κ. Other ordinal
  values can come from a different embedding in the actual generic. -/
  e : O → O
  le : ∀ a, a ≤ A.μ → e a ≤ A.j A.μ
  crit : e A.κ = A.j A.κ
  top : e A.μ = A.j A.μ
  below : ∀ a, a < A.κ → e a = a
  const : ∀ a, a ≤ A.μ → Old U (ord (J a)) ∧ K.k (ord (J a)) = ord (e a)

def Conclusion (B : Derived A U) (l : O) :=
    WellFounded (El T mem) ∧
    (∀ a, a < A.κ → B.J a = a) ∧ B.J A.κ = A.j A.κ ∧
    B.J A.μ = A.j A.μ ∧ ∀ x, B.rank (B.J l) x → InQ U x

theorem rank_extender (B : Derived A U) {l} (hl : l ≤ A.μ) : Conclusion B l := by
  have fix := fix_cone B.K B.wf B.cone B.trans B.onto
  have eq (a) (h : a ≤ A.μ) : B.J a = B.e a := by
    obtain ⟨ho,he⟩ := B.const a h
    obtain ⟨h₁,h₂⟩ := fix _ (B.ordIn _ (B.le a h))
    exact B.injective (B.K.inj _ _ ho h₁ (he.trans h₂.symm))
  refine ⟨wellFounded T mem B.wf,fun a h => (eq _ (le_of_lt (lt_trans h A.gap))).trans
    (B.below _ h),(eq _ (le_of_lt A.gap)).trans B.crit,(eq _ (le_refl _)).trans B.top,?_⟩
  intro x hx
  rw [eq _ hl] at hx
  exact old_in U (fix _ (B.rankIn _ (B.monotone _ _ (B.le _ hl) x hx))).1

/-- The same final witness has both the required rank and a correct
target. There is no premise or conclusion that t exceeds l. -/
theorem ultrastrong {S : Correct.Syntax O} {G : Correct.Ground O} (P : Correct.Forcing S G)
    (codes : Correct.Codes P) (chain : Chain A) (hom : Homogeneous chain)
    (derived : hom.available → Nonempty (Derived A U))
    {n : Nat} (hn : 1 ≤ n) (target : Correct.Eligible G n (A.j A.κ))
    (l : O) (hl : l ≤ A.μ) :
    ∃ B : Derived A U, Conclusion B l ∧ Correct.CorrectAt S n (B.J A.κ) := by
  obtain ⟨B⟩ := derived (every_generic chain hom)
  have h := rank_extender B hl
  exact ⟨B,h,by rw [h.2.2.1]; exact Correct.preservation P codes n hn _ target⟩

end FiniteLift
