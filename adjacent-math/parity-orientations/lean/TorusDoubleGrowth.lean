import TorusDoubleParity

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates
open Insertion

def CutGood (a : Nat) (e t : List Vertex) : Prop :=
  Avoid (side a) false t ∧ Avoid (side a) true e ∧ BeforeCounts (side a) e

def OrderedHoles (q : Nat) (h : Vertex) (l : List Vertex) : Prop :=
  TwoHoleOrder q evenHole h l ∧ l.head? = some evenRoot ∧ Legal (Adj q) evenPattern [] l

theorem tagged_two_holes {q : Nat} {a b : Vertex} {e t : List Vertex}
    (h : TwoHoleOrder q a b (e++t)) (u : Sum Vertex Slot) :
    u ∈ e.map Sum.inl ++ newPart ++ t.map Sum.inl ↔
      Bounded q u ∧ u ≠ .inl a ∧ u ≠ .inl b := by
  cases u with
  | inl v =>
    have he := h.2 v
    simp only [List.mem_append] at he
    simpa [Bounded,newPart,List.mem_append,List.mem_map] using he
  | inr z =>
    obtain ⟨b,r⟩ := z
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with rfl | rfl | rfl <;> cases b <;> simp [Bounded,newPart,block,List.mem_map]

theorem extend_two_holes {q a : Nat} {x y : Vertex} {e t : List Vertex}
    (ha : a+1 < q) (h : TwoHoleOrder q x y (e ++ t)) :
    TwoHoleOrder (q+2) (relocate a (.inl x)) (relocate a (.inl y)) (extendOrder a e t) := by
  refine ⟨map_nodup _ (relocate_injective a) (tags_nodup h.1),?_⟩
  intro v
  unfold extendOrder
  rw [List.mem_map,relocate_range ha]
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hh := (tagged_two_holes h u).mp hu
    exact ⟨⟨u,hh.1,rfl⟩,fun he => hh.2.1 (relocate_injective a he),fun he => hh.2.2 (relocate_injective a he)⟩
  · rintro ⟨⟨u,hu,rfl⟩,hn₁,hn₂⟩
    exact ⟨u,(tagged_two_holes h u).mpr
      ⟨hu,fun he => hn₁ (congrArg _ he), fun he => hn₂ (congrArg _ he)⟩,rfl⟩

theorem extend_ordered_holes {q a : Nat} {h : Vertex} {e t : List Vertex}
    (hq : 3 ≤ q) (ha : a+1 < q) (hcut : CutGood a e t) (ho : OrderedHoles q h (e++t)) :
    OrderedHoles (q+2) (relocate a (.inl h)) (extendOrder a e t) := by
  have h0 : relocate a (.inl evenHole) = evenHole := rfl
  have h1 : relocate a (.inl evenRoot) = evenRoot := rfl
  have hne : e ≠ [] := by
    intro he
    have hb := hcut.2.2 (false,0)
    simp [he] at hb
  have hhead : e.head? = some evenRoot := by
    cases e with
    | nil => contradiction
    | cons x e => exact ho.2.1
  have hf := extend_two_holes ha ho.1
  rw [h0] at hf
  refine ⟨hf,?_,?_⟩
  · rw [extend_split]
    cases e with
    | nil => contradiction
    | cons x e =>
      have hx : x = evenRoot := Option.some.inj hhead
      subst x
      simp [newEarly,h1]
  · refine torus_insert_step hq ha ?_ ?_ ?_ ?_ hcut.1 hcut.2.1 hcut.2.2 ho.2.2
    · exact fun x hx => ((ho.1.2 x).mp (List.mem_append_left t hx)).1
    · exact fun x hx => ((ho.1.2 x).mp (List.mem_append_right e hx)).1
    · intro x _
      have he : relocate a (.inl x) = evenRoot ↔ x = evenRoot :=
        ⟨fun hh => Sum.inl.inj (relocate_injective a (hh.trans h1.symm)),fun hh => hh ▸ h1⟩
      rw [Bool.eq_iff_iff]
      simp [evenPattern,he]
    · rintro ⟨b,r⟩
      cases b <;> simp [evenPattern,evenRoot,relocate]

theorem ordered_holes_dual {q : Nat} {h : Vertex} {l : List Vertex}
    (ho : OrderedHoles q h l) : Dual (Adj q) l := by
  cases l with
  | nil => exact .nil
  | cons v t =>
    have hhead := ho.2.1
    simp only [List.head?_cons,Option.some.injEq] at hhead
    subst v
    apply dual_from_legal_head ho.2.2
    intro x hx
    have hnd := (List.nodup_cons.mp ho.1.1).1
    have hh : x ≠ evenRoot := fun he => hnd (he ▸ hx)
    simpa [evenPattern] using hh

theorem relocate_right_preserves_left_side {a b : Nat} (hab : b+1 < a) (v : Vertex) :
    side b (relocate a (.inl v)) = side b v := by
  obtain ⟨i,r⟩ := v
  by_cases hi : i≤a
  · simp [relocate,hi]
  · have h₁ : i ≠ b := by omega
    have h₂ : i ≠ b+1 := by omega
    have h₃ : i+2 ≠ b := by omega
    have h₄ : i+2 ≠ b+1 := by omega
    simp [relocate,hi,side,h₁,h₂,h₃,h₄]

theorem inserted_right_has_no_left_side {a b : Nat} (hab : b+1 < a) (z : Slot) :
    side b (relocate a (.inr z)) = none := by
  obtain ⟨s,r⟩ := z
  cases s
  · change (if a+1 = b then _ else if a+1 = b+1 then _ else none) = none
    simp only [show a+1 ≠ b by omega, show a+1 ≠ b+1 by omega, ite_false]
  · change (if a+2 = b then _ else if a+2 = b+1 then _ else none) = none
    simp only [show a+2 ≠ b by omega, show a+2 ≠ b+1 by omega, ite_false]

def Nested (a b : Nat) (l : List Vertex) : Prop :=
  ∃ e m t, l = (e++m)++t ∧ CutGood a e (m++t) ∧ CutGood b (e++m) t

/-- Insertion at the right-hand cut preserves a disjoint earlier cut,
as well as a reusable cut between the old right A and newly inserted X. -/
theorem grow_nested {a b : Nat} (hab : a+1 < b) {e m t : List Vertex}
    (hL : CutGood a e (m++t)) (hR : CutGood b (e++m) t) :
    Nested a b (extendOrder b (e++m) t) := by
  have hR' := repeat_insertion hR.1 hR.2.1 hR.2.2
  refine ⟨newEarly b e,newEarly b m,newLate b t,?_,?_,?_⟩
  · simpa [newEarly,List.map_append] using extend_split b (e++m) t
  · refine ⟨?_,?_,?_⟩
    · intro v hv r
      rcases List.mem_append.mp hv with hh | hh
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hh
        rw [relocate_right_preserves_left_side hab]
        exact hL.1 w (List.mem_append_left _ hw) r
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hh
        rcases List.mem_append.mp hu with hx | hx
        · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
          simp [inserted_right_has_no_left_side hab]
        · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
          rw [relocate_right_preserves_left_side hab]
          exact hL.1 w (List.mem_append_right _ hw) r
    · intro v hv r
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      rw [relocate_right_preserves_left_side hab]
      exact hL.2.1 w hw r
    · intro z
      unfold newEarly
      rw [List.countP_map, ← hL.2.2 z]
      apply List.countP_congr
      intro v _
      simp only [Function.comp_apply, relocate_right_preserves_left_side hab]
  · simpa [CutGood,newEarly,List.map_append] using hR'

#print axioms extend_ordered_holes
#print axioms grow_nested
end ParityOrientation.TorusCoordinates
