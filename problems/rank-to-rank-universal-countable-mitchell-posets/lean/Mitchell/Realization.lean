import Mitchell.Coding
import Mitchell.Separation

/-! # The induced order theorem -/
namespace Mitchell
universe u v

variable {X : Type u} [Rank X] {P : Type v} {r : P → P → Prop}

/-- The level of first movement is specified. In V_λ, fixing V_κ
pointwise while moving it to a higher level pins down the critical point. -/
def AtLevel (g : X → X) (n : Nat) : Prop :=
  Fixed g n ∧ L[n] ∈ᵣ g L[n]

def RankMap (g : X → X) : Prop := Good g ∧ ∃ n, AtLevel g n

theorem unique_level {f : X → X} {n m} (h : AtLevel f n) (k : AtLevel f m) :
    n = m := by
  rcases Nat.lt_trichotomy n m with e|e|e
  · have hn := h.2
    rw [k.1 _ (below e)] at hn
    exact False.elim (Rank.irr _ hn)
  · exact e
  · have hm := k.2
    rw [h.1 _ (below e)] at hm
    exact False.elim (Rank.irr _ hm)

/-- All maps use the same ambient rank. We retain both membership
descriptions and, separately, literal application witnesses for edges. -/
structure Realizes (r : P → P → Prop) (F : P → X → X) : Prop where
  valid (s) : RankMap (F s)
  distinct : Function.Injective (fun s => Ext (F s))
  different {s t n} : AtLevel (F s) n → AtLevel (F t) n → s = t
  order (s t) : InUlt (F t) (Ext (F s)) ↔ r s t
  graphs (s t) : InUlt (F t) (Graph (F s)) ↔ r s t
  read (s t) : Readable (F t) (F s) ↔ r s t
  factor (s t) : r s t → ∃ k, Good k ∧ F s = F t ⋆ k

open Slots

noncomputable def family (j : X → X) (c : P → Nat) (r : P → P → Prop) (s : P) :=
  anchor j (slots c r s) (pin c s)

namespace Start
variable {j : X → X} (hj : Start j) {c : P → Nat}
include hj

theorem family_good (c : P → Nat) (r : P → P → Prop) (s : P) :
    Good (family j c r s) := hj.anchorGood _ _

theorem family_at (c : P → Nat) (r : P → P → Prop) (s : P) :
    AtLevel (family j c r s) (mark (pin c s)) := hj.critical (pin_out c r s)

theorem family_factor (hc : Function.Injective c) (hr : Strict r) {s t : P} (h : r s t) :
    ∃ k, Good k ∧ family j c r s = family j c r t ⋆ k :=
  hj.literal (pin_mem c r t) (fun _ => Iff.rfl) (contained hc hr h) (pin c s)

theorem family_reflect (hc : Function.Injective c) {s t : P}
    (he : Readable (family j c r t) (family j c r s)) : r s t := by
  by_cases h : r s t
  · exact h
  by_cases hn : s = t
  · subst t
    exact False.elim (hj.diagonal _ (cofinal c r s) he)
  · exact False.elim (hj.separated _ _ (private_slots hc hn h) he)

theorem realizes (hc : Function.Injective c) (hr : Strict r) :
    Realizes r (family j c r) := by
  have uniq {s t n} (hs : AtLevel (family j c r s) n) (ht : AtLevel (family j c r t) n) :
      s = t := by
    have e := (unique_level (hj.family_at c r s) hs).trans (unique_level ht (hj.family_at c r t))
    apply pin_inj hc
    exact mark_inj e
  have pos {s t} (h : r s t) :
      Below (family j c r s) (family j c r t) ∧
      InUlt (family j c r t) (Graph (family j c r s)) := by
    obtain ⟨k, hk, eq⟩ := hj.family_factor hc hr h
    rw [eq]
    exact image_below (hj.family_good c r t).toMap hk.toElementary
  exact {
    valid := fun s => ⟨hj.family_good c r s, _, hj.family_at c r s⟩
    distinct := by
      intro s t h
      have e : family j c r s = family j c r t := ext_injective h
      exact uniq (hj.family_at c r s) (by rw [← e]; exact hj.family_at c r s)
    different := uniq
    order := fun s t =>
      ⟨fun h => hj.family_reflect hc (read_ext (hj.family_good c r t).toElementary h),
       fun h => (pos h).1⟩
    graphs := fun s t =>
      ⟨fun h => hj.family_reflect hc (read_graph (hj.family_good c r t).toElementary h),
       fun h => (pos h).2⟩
    read := fun s t =>
      ⟨hj.family_reflect hc, fun h => read_ext (hj.family_good c r t).toElementary (pos h).1⟩
    factor := fun _ _ => hj.family_factor hc hr
  }

end Start

/-- Main theorem. Countability includes finite and empty types.
No global order laws for the ambient membership relation are used. -/
theorem universal {j : X → X} (hj : Start j) (hc : AtMostCountable P) (hr : Strict r) :
    ∃ F : P → X → X, Realizes r F := by
  obtain ⟨c, h⟩ := hc
  exact ⟨family j c r, hj.realizes h hr⟩

/-- Expanded conclusion for the bounded extender system. -/
theorem induced_mitchell {j : X → X} (hj : Start j) (hc : AtMostCountable P)
    (hr : Strict r) :
    ∃ F : P → X → X, (∀ s, RankMap (F s)) ∧
      Function.Injective (fun s => Ext (F s)) ∧
      ∀ s t, InUlt (F t) (Ext (F s)) ↔ r s t := by
  obtain ⟨F, h⟩ := universal hj hc hr
  exact ⟨F, h.valid, h.distinct, h.order⟩

end Mitchell
