import Cores.Ultrahuge

/-!
# Grouped requirements with two distinct closure hypotheses

I has order type θ⁺, T has order type θ. A enumerates the rank
generators internally, and may be much larger than I externally.
Only the canonical recursion for each fixed f is required to be
in the target. No external sequence closure at length A is used.
-/
namespace Ultrahuge
open Std Diagonal
universe u
variable {I T F A Z P : Type u} [LT I] [LT A] [LE P] [IsPreorder P]

def CanTake (D : A → P → Prop) (p : P) (i : A)
    (s : ∀ j, j < i → P) (q : P) :=
  q ≤ p ∧ (∀ j hj, q ≤ s j hj) ∧ D i q

structure Internal (D : A → P → Prop) where
  wf : WellFounded (α := A) (· < ·)
  full : (A → P) → Prop
  part : ∀ i : A, (∀ j, j < i → P) → Prop
  restrict : ∀ s, full s → ∀ i, part i (fun j _ => s j)
  choose : P → ∀ i : A, (∀ j, j < i → P) → P
  selects : ∀ p i s, part i s → (∃ q, CanTake D p i s q) → CanTake D p i s (choose p i s)
  /-- Closure under a definable recursion with the target's own
  well-order, parameters p and the one group D in the target. -/
  recIn : ∀ p, full (wf.fix (choose p))
  initial : ∀ p i s, part i s → (∀ j hj, s j hj ≤ p) →
    (∀ j k hj hk, j < k → s k hk ≤ s j hj) →
    ∃ q : P, q ≤ p ∧ ∀ j hj, q ≤ s j hj
  final : ∀ p s, full s → (∀ i, s i ≤ p) → (∀ i j, i < j → s j ≤ s i) →
    ∃ q : P, q ≤ p ∧ ∀ i, q ≤ s i

theorem one_group (D : A → P → Prop) (M : Internal D) (h : ∀ i, Dense (D i)) :
    Dense (fun q => ∀ i, Meets (D i) q) := by
  intro p
  let s := M.wf.fix (M.choose p)
  have full : M.full s := M.recIn p
  have good (i) : CanTake D p i (fun j _ => s j) (s i) := by
    induction i using M.wf.induction with
    | h i ih =>
      have old := M.restrict s full i
      have below := fun j hj => (ih j hj).1
      have desc := fun j k (hj : j < i) (hk : k < i) (lt : j < k) => (ih k hk).2.1 j lt
      obtain ⟨x,hx,limit⟩ := M.initial p i _ old below desc
      obtain ⟨y,hy,hit⟩ := h i x
      have e : s i = M.choose p i (fun j _ => s j) := WellFounded.fix_eq _ _ _
      rw [e]
      exact M.selects p i _ old ⟨y,le_trans hy hx,fun j hj => le_trans hy (limit j hj),hit⟩
  obtain ⟨q,hq,lim⟩ := M.final p s full (fun i => (good i).1)
    (fun i j lt => (good j).2.1 i lt)
  exact ⟨q,hq,fun i => ⟨s i,(good i).2.2,lim i⟩⟩

/-- The Cohen dense sets mention only old codes. The old function
parameter is the group index, not a code for an individual dense set. -/
structure Tail (I T F A Z P : Type u) [LT I] [LT A] [LE P] where
  B : Blocks I T F
  g : I → T → Bool
  generic : ∀ f : F, (∀ p, B.valid p → ∃ q, B.valid q ∧ Ext q p ∧
    ∃ i, ∀ t, q i t = some (B.encode f t)) →
    ∃ q : I → T → Option Bool, (∀ i t b, q i t = some b → g i t = b) ∧
      ∃ i, ∀ t, q i t = some (B.encode f t)
  wf : WellFounded (α := I) (· < ·)
  linear : ∀ i j : I, i = j ∨ i < j ∨ j < i
  first : I
  shortIn : ∀ i : I, (∀ j, j < i → P) → Prop
  external : ∀ i s, shortIn i s
  initial : ∀ i p s, shortIn i s → (∀ j hj, s j hj ≤ p) →
    (∀ j k hj hk, j < k → s k hk ≤ s j hj) →
    ∃ q : P, q ≤ p ∧ ∀ j hj, q ≤ s j hj
  D : Z → P → Prop
  dense : ∀ z, Dense (D z)
  code : F → A → Z
  covers : ∀ z, ∃ f a, code f a = z
  inside : ∀ f, Internal (fun a => D (code f a))
  master : P

variable (L : Tail I T F A Z P)

theorem master_filter : ∃ H, H L.master ∧ Generic L.D H := by
  obtain ⟨enum,onto⟩ := blocks L.B L.g L.generic
  have closed : Closed I P := fun i p s => L.initial i p s (L.external i s)
  exact grouped L.wf L.linear L.first closed L.D L.code enum L.covers onto
    (fun f => one_group _ (L.inside f) (fun a => L.dense _)) L.master

end Ultrahuge

namespace Ultrahuge
open Std Diagonal
universe u
variable {O V : Type u} [LE O] [LT O] [IsLinearOrder O] [LawfulOrderLT O]

/-- Interpretation in the final universe. The class map is represented
on all set codes. The closure clause uses functions on the actual
ordinal index type below θ. -/
structure Universe (O V : Type u) [LT O] where
  mem : V → V → Prop
  wf : WellFounded mem
  ord : O → V
  rank : O → V → Prop
  seq : ∀ θ, ({i : O // i < θ} → V) → V
  elementary : (V → V) → (V → Prop) → Prop

def AtDegree (A : Universe O V) (κ l : O) :=
  ∃ (E : V → V) (Q : V → Prop) (J : O → O),
    A.elementary E Q ∧ (∀ x y, Q y → A.mem x y → Q x) ∧
    (∀ a, E (A.ord a) = A.ord (J a)) ∧
    (∀ a, a < κ → J a = a) ∧ l < J κ ∧
    (∀ x, A.rank (J l) x → Q x) ∧
    ∀ s : {i : O // i < J κ} → V, (∀ i, Q (s i)) → Q (A.seq (J κ) s)

/-- Use the ordinary well-founded collapse and Łoś only after
establishing well-foundedness. The agreement of J with the short
map on small ordinals is not part of this input. -/
structure Derived (A : Universe O V) (κ l θ : O) where
  X : Type u
  D : Type u
  C : Type u
  T : Trace X D C
  U : WellFounded (El T A.mem) → Collapse T A.mem
  aux : ∀ h, Lift (U h) {i : O // i < θ} O
  align : ∀ h, (aux h).κ = κ ∧ (aux h).requested = l ∧ (aux h).θ = θ ∧
    (aux h).ordinal = A.ord ∧ (aux h).rank = A.rank
  code : ∀ h s, (aux h).packing.inside s → InQ (U h) (A.seq θ s)
  point : C
  los : ∀ h, A.elementary (fun x => (U h).val ⟨point,fun _ _ => x⟩) (InQ (U h))
  constants : ∀ h a, (U h).val ⟨point,fun _ _ => A.ord a⟩ = A.ord ((aux h).J a)

variable {A : Universe O V} {κ l θ : O}

theorem degree (B : Derived A κ l θ) : AtDegree A κ l := by
  have hw := wellFounded B.T A.mem A.wf
  obtain ⟨_,small,crit,large,rank,seq⟩ := recover A.wf (B.aux hw)
  obtain ⟨ek,el,et,_,er⟩ := B.align hw
  rw [ek] at small crit large
  rw [el] at large rank
  rw [et] at crit
  rw [er] at rank
  refine ⟨_,_,_,B.los hw,?_,B.constants hw,small,large,rank,?_⟩
  · rintro x _ ⟨r,rfl⟩ hx
    obtain ⟨z,_,e⟩ := (B.U hw).onto_mem _ _ hx
    exact ⟨z,e⟩
  · rw [crit]
    exact fun s h => B.code hw s (seq s h)

variable {I T F R Z P : Type u} [LT I] [LT R] [LE P] [IsPreorder P]

/-- For one requested length, start with the actual forcing data.
The last input is the set lift followed by the mixed-seed trace,
factor and collapse interfaces for a generic through the master. -/
theorem preserve (L : Tail I T F R Z P)
    (set_lift : ∀ H, H L.master → Generic L.D H → ∃ θ, Nonempty (Derived A κ l θ)) :
    ∃ H, H L.master ∧ Generic L.D H ∧ AtDegree A κ l := by
  obtain ⟨H,hm,hg⟩ := master_filter L
  obtain ⟨_,⟨B⟩⟩ := set_lift H hm hg
  exact ⟨H,hm,hg,degree B⟩

end Ultrahuge
