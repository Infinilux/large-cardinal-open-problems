import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.FinCases

namespace BouquetPCF

/-- Finite graph property: properness and a color occurring exactly once
in every nonempty open neighborhood. -/
structure ProperConflictFree {V C : Type*} (G : SimpleGraph V) (color : V → C) : Prop where
  proper : ∀ a b, G.Adj a b → color a ≠ color b
  witness : ∀ a, (∃ b, G.Adj a b) → ∃ b, G.Adj a b ∧
    ∀ c, G.Adj a c → color c=color b → c=b

theorem two_neighbors_different {V C : Type*} {G : SimpleGraph V} {color : V → C}
    (h : ProperConflictFree G color) {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hn : a≠b)
    (hall : ∀ x, G.Adj v x → x=a ∨ x=b) : color a≠color b := by
  intro he
  obtain ⟨x,hx,hu⟩ := h.witness v ⟨a,ha⟩
  rcases hall x hx with e | e
  · subst x
    exact hn (hu b hb he.symm).symm
  · subst x
    exact hn (hu a ha he)

inductive Vertex (m : Nat)
  | hub
  | petal (i : Fin m) (j : Fin 4)
  deriving DecidableEq

open Vertex

def edge : Vertex m → Vertex m → Prop
  | .hub,.hub => False
  | .hub,.petal _ j | .petal _ j,.hub => j=0 ∨ j=3
  | .petal i a,.petal j b => i=j ∧ (a.val+1=b.val ∨ b.val+1=a.val)

def graph (m : Nat) : SimpleGraph (Vertex m) where
  Adj := edge
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> simp only [edge] at h ⊢
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by
    intro a h
    cases a <;> simp [edge] at h⟩

def previous (i : Fin m) (j : Fin 4) : Vertex m :=
  if h : j.val=0 then .hub else .petal i ⟨j.val-1,by omega⟩

def following (i : Fin m) (j : Fin 4) : Vertex m :=
  if h : j.val=3 then .hub else .petal i ⟨j.val+1,by have := j.isLt; omega⟩

theorem adjacent_petal (i : Fin m) (j : Fin 4) (v : Vertex m) :
    (graph m).Adj (.petal i j) v ↔ v=previous i j ∨ v=following i j := by
  cases v with
  | hub =>
    fin_cases j <;> simp [graph,edge,previous,following]
  | petal q k =>
    fin_cases j <;> fin_cases k <;>
      simp [graph,edge,previous,following,eq_comm]

theorem neighbors_ne (i : Fin m) (j : Fin 4) : previous i j≠following i j := by
  fin_cases j <;> simp [previous,following]

private theorem four_colors_last {a b c x y : Fin 4} :
    a≠b → a≠c → b≠c → x≠a → x≠b → x≠c → y≠a → y≠b → y≠c → x=y := by
  have h : ∀ a b c x y : Fin 4,
      a≠b → a≠c → b≠c → x≠a → x≠b → x≠c → y≠a → y≠b → y≠c → x=y := by decide
  exact h a b c x y

/-- In any PCF 4-coloring of a petal, the two neighbors of the hub
from this petal would have to have equal colors. -/
theorem four_forces_pair {color : Vertex m → Fin 4}
    (h : ProperConflictFree (graph m) color) (i : Fin m) :
    color (.petal i 0)=color (.petal i 3) := by
  have hp (j : Fin 4) : color (previous i j) ≠ color (following i j) := by
    apply two_neighbors_different h
      ((adjacent_petal i j _).mpr (.inl rfl))
      ((adjacent_petal i j _).mpr (.inr rfl)) (neighbors_ne i j)
    exact fun x => (adjacent_petal i j x).mp
  have e01 : color (petal i 0) ≠ color (petal i 1) := h.proper _ _ ⟨rfl,.inl rfl⟩
  have e12 : color (petal i 1) ≠ color (petal i 2) := h.proper _ _ ⟨rfl,.inl rfl⟩
  have e23 : color (petal i 2) ≠ color (petal i 3) := h.proper _ _ ⟨rfl,.inl rfl⟩
  have eh0 : color hub ≠ color (petal i 0) := h.proper _ _ (.inl rfl)
  have eh3 : color hub ≠ color (petal i 3) := h.proper _ _ (.inr rfl)
  have eh1 : color hub ≠ color (petal i 1) := hp 0
  have eh2 : color hub ≠ color (petal i 2) := Ne.symm (hp 3)
  have e02 : color (petal i 0) ≠ color (petal i 2) := hp 1
  have e13 : color (petal i 1) ≠ color (petal i 3) := hp 2
  exact four_colors_last eh1 eh2 e12 (Ne.symm eh0) e01 e02
    (Ne.symm eh3) (Ne.symm e13) (Ne.symm e23)

theorem no_pcf_four (hm : 0<m) :
    ¬∃ color : Vertex m → Fin 4, ProperConflictFree (graph m) color := by
  rintro ⟨color,h⟩
  have hne : ∃ b : Vertex m, (graph m).Adj hub b :=
    ⟨.petal ⟨0,hm⟩ 0,.inl rfl⟩
  obtain ⟨x,hx,hu⟩ := h.witness hub hne
  cases x with
  | hub => exact hx
  | petal i j =>
    change j=0 ∨ j=3 at hx
    rcases hx with e|e
    · subst j
      have hh := hu (.petal i 3) (.inr rfl) (four_forces_pair h i).symm
      cases hh
    · subst j
      have hh := hu (.petal i 0) (.inl rfl) (four_forces_pair h i)
      cases hh

def colorFive : Vertex m → Fin 5
  | .hub => 0
  | .petal i j =>
    if i.val=0 then ⟨j.val+1,by omega⟩
    else if j=0 then 2 else if j=1 then 1 else if j=2 then 4 else 3

private theorem five_nonhub (i : Fin m) (j : Fin 4) :
    colorFive (.petal i j) ≠ 0 := by
  by_cases hi : i.val=0 <;> fin_cases j <;> simp [colorFive,hi]

private theorem five_same_petal (i : Fin m) :
    Function.Injective (fun j : Fin 4 => colorFive (.petal i j)) := by
  intro j k
  by_cases hi : i.val=0 <;> fin_cases j <;> fin_cases k <;> simp [colorFive,hi]

private theorem five_neighbor_colors (i : Fin m) (j : Fin 4) :
    colorFive (previous i j) ≠ colorFive (following i j) := by
  by_cases hi : i.val=0 <;> fin_cases j <;>
    simp [previous,following,colorFive,hi]

private theorem hub_five_witness (hm : 0<m) :
    ∃ b : Vertex m, (graph m).Adj hub b ∧ ∀ c,
      (graph m).Adj hub c → colorFive c=colorFive b → c=b := by
  let i0 : Fin m := ⟨0,hm⟩
  refine ⟨.petal i0 0,.inl rfl,?_⟩
  intro c hc hColor
  cases c with
  | hub => exact False.elim hc
  | petal i j =>
    change j=0 ∨ j=3 at hc
    have h0 : colorFive (.petal i0 0) = 1 := by simp [colorFive,i0]
    rw [h0] at hColor
    rcases hc with e|e
    · subst j
      by_cases hi : i.val=0
      · have he : i=i0 := Fin.ext hi
        rw [he]
      · simp [colorFive,hi] at hColor
    · subst j
      by_cases hi : i.val=0 <;> simp [colorFive,hi] at hColor

theorem pcf_five (hm : 0<m) : ProperConflictFree (graph m) (colorFive : Vertex m → Fin 5) := by
  constructor
  · intro a b he
    cases a with
    | hub =>
      cases b with
      | hub => exact False.elim he
      | petal j k => exact Ne.symm (five_nonhub j k)
    | petal i j =>
      cases b with
      | hub => exact five_nonhub i j
      | petal q k =>
        obtain ⟨hiq,hedge⟩ := he
        subst q
        intro heq
        have hk := five_same_petal i heq
        rw [hk] at hedge
        omega
  · intro a _
    cases a with
    | hub => exact hub_five_witness hm
    | petal i j =>
      refine ⟨previous i j,(adjacent_petal i j _).mpr (.inl rfl),?_⟩
      intro c hc hColor
      rcases (adjacent_petal i j c).mp hc with e|e
      · exact e
      · subst c
        exact (five_neighbor_colors i j hColor.symm).elim

/-- Every nonempty 5-cycle bouquet requires exactly five PCF colors. -/
theorem bouquet_exact_five (hm : 0<m) :
    (∃ color : Vertex m → Fin 5, ProperConflictFree (graph m) color) ∧
    ¬ (∃ color : Vertex m → Fin 4, ProperConflictFree (graph m) color) :=
  ⟨⟨colorFive,pcf_five hm⟩,no_pcf_four hm⟩


/-- Relabeling by an injection preserves both properness and the unique
neighbor witnessing a color. -/
theorem injective_recoloring {V C D : Type*} {G : SimpleGraph V} {color : V → C}
    (h : ProperConflictFree G color) (e : C → D) (he : Function.Injective e) :
    ProperConflictFree G (fun v => e (color v)) := by
  constructor
  · intro x y hv hc
    exact h.proper x y hv (he hc)
  · intro x hx
    obtain ⟨y,hy,hw⟩ := h.witness x hx
    exact ⟨y,hy,fun z hz hh => hw z hz (he hh)⟩

/-- Exact chromatic threshold for the entire positive-petal family. -/
theorem bouquet_pcf_iff (hm : 0<m) (k : Nat) :
    (∃ color : Vertex m → Fin k, ProperConflictFree (graph m) color) ↔ 5≤k := by
  constructor
  · rintro ⟨c,hc⟩
    by_contra h
    have hk : k≤4 := by omega
    exact no_pcf_four hm
      ⟨_,injective_recoloring hc (Fin.castLE hk) (fun _ _ h => Fin.ext (congrArg (fun z : Fin 4 => z.val) h))⟩
  · intro hk
    exact ⟨_,injective_recoloring (pcf_five hm) (Fin.castLE hk)
      (fun _ _ h => Fin.ext (congrArg (fun z : Fin k => z.val) h))⟩

#print axioms bouquet_pcf_iff
#print axioms bouquet_exact_five

end BouquetPCF
