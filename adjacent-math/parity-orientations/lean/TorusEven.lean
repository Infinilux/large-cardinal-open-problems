import TorusRotation

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates
open Insertion

def HoleOrder (q : Nat) (hole : Vertex) (l : List Vertex) : Prop :=
  l.Nodup ∧ ∀ v : Vertex, v ∈ l ↔ v.1 < q ∧ v ≠ hole

theorem tags_one_hole {q : Nat} {h : Vertex} {early late : List Vertex}
    (ho : HoleOrder q h (early ++ late)) (v : Sum Vertex Slot) :
    v ∈ early.map Sum.inl ++ newPart ++ late.map Sum.inl ↔
      Bounded q v ∧ v ≠ .inl h := by
  cases v with
  | inl v =>
    have he := ho.2 v
    simp only [List.mem_append] at he
    simpa [Bounded,newPart,List.mem_append,List.mem_map] using he
  | inr z =>
    obtain ⟨b,r⟩ := z
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with rfl | rfl | rfl <;> cases b <;> simp [Bounded,newPart,block,List.mem_map]

theorem extend_hole {q a : Nat} {h : Vertex} {early late : List Vertex}
    (ha : a+1 < q) (ho : HoleOrder q h (early ++ late)) :
    HoleOrder (q+2) (relocate a (.inl h)) (extendOrder a early late) := by
  refine ⟨map_nodup _ (relocate_injective a) (tags_nodup ho.1), ?_⟩
  intro v
  unfold extendOrder
  rw [List.mem_map, relocate_range ha]
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hh := (tags_one_hole ho u).mp hu
    exact ⟨⟨u,hh.1,rfl⟩, fun he => hh.2 (relocate_injective a he)⟩
  · rintro ⟨⟨u,hu,rfl⟩,hne⟩
    exact ⟨u,(tags_one_hole ho _).mpr ⟨hu,fun he => hne (congrArg _ he)⟩,rfl⟩

def evenHole : Vertex := (0,0)
def evenRoot : Vertex := (0,1)
def evenPattern (v : Vertex) : Bool := v != evenRoot

theorem evenPattern_preserved (v : Vertex) :
    evenPattern (relocate 1 (.inl v)) = evenPattern v := by
  have hh : relocate 1 (Sum.inl evenRoot) = evenRoot := rfl
  have he : relocate 1 (Sum.inl v) = evenRoot ↔ v = evenRoot := by
    constructor
    · intro h
      exact Sum.inl.inj (relocate_injective 1 (h.trans hh.symm))
    · intro h
      subst v; exact hh
  rw [Bool.eq_iff_iff]
  simp [evenPattern,he]

def EvenStep (q : Nat) : Prop :=
  ∃ early late, HoleOrder q evenHole (early ++ late) ∧
    Avoid (side 1) false late ∧ Avoid (side 1) true early ∧ BeforeCounts (side 1) early ∧
    early.head? = some evenRoot ∧ Legal (Adj q) evenPattern [] (early ++ late)

theorem baseEven : EvenStep 4 := by
  obtain ⟨e,t,hh,hA,hB,he⟩ := evenDeleted_split1
  have hhead : (e ++ t).head? = some evenRoot := by rw [← hh]; decide +kernel
  have hne : e ≠ [] := by
    intro he0
    have hbad := he (false,0)
    simp [he0] at hbad
  have hE : e.head? = some evenRoot := by
    cases e with
    | nil => contradiction
    | cons a e => exact hhead
  refine ⟨e,t,?_,hA,hB,he,hE,?_⟩
  · rw [← hh]
    refine ⟨by decide +kernel,?_⟩
    intro v
    have hb := evenDeleted_perm.mem_iff (a := v)
    simpa [residual,List.mem_filter,mem_vertices,code,evenHole] using hb
  · rw [← hh]
    exact check_gives_legal (by decide +kernel)

theorem even_step {q : Nat} (hq : 4 ≤ q) (h : EvenStep q) : EvenStep (q+2) := by
  obtain ⟨early,late,hfull,hA,hB,he,hhead,hl⟩ := h
  have hab := repeat_insertion hA hB he
  have hf := extend_hole (a := 1) (by omega) hfull
  refine ⟨newEarly 1 early,newLate 1 late,?_,hab.1,hab.2.1,hab.2.2,?_,?_⟩
  · rw [← extend_split]
    exact hf
  · simp [newEarly, hhead]
    rfl
  · rw [← extend_split]
    refine torus_insert_step (by omega) (by omega) ?_ ?_ ?_ ?_ hA hB he hl
    · exact fun x hx => ((hfull.2 x).mp (List.mem_append_left late hx)).1
    · exact fun x hx => ((hfull.2 x).mp (List.mem_append_right early hx)).1
    · intro x _
      exact evenPattern_preserved x
    · rintro ⟨b,r⟩
      cases b <;> simp [evenPattern, evenRoot, relocate]

theorem dual_from_legal_head {A : Type} {adj : A → A → Bool} {p : A → Bool}
    {v : A} {l : List A} (h : Legal adj p [] (v::l)) (hp : ∀ x ∈ l, p x = true) :
    Dual adj (v::l) := by
  have w (r : List A) (hr : Legal adj p [] (v::r.reverse))
      (hp' : ∀ x ∈ r.reverse, p x = true) : Dual adj (v::r.reverse) := by
    induction r with
    | nil => exact .singleton v
    | cons a r ih =>
      rw [List.reverse_cons, ← List.cons_append] at hr ⊢
      obtain ⟨hl,hq⟩ := legal_snoc.mp hr
      have ha := hp' a (by simp [List.reverse_cons])
      have hq' : (v::r.reverse).countP (adj a) % 2 = 1 := by
        rw [List.append_nil,List.countP_reverse,ha] at hq
        exact beq_iff_eq.mp hq
      exact Dual.append (ih hl (fun x hx => hp' x (by simp [List.reverse_cons,hx])))
        (by simp) hq'
  simpa using w l.reverse (by simpa using h) (by simpa using hp)

/-- At every even size q≥4 there is a dual-critical order after deleting
vertex (0,0). This is the residual graph needed by the even-q route. -/
theorem even_residual_dual (n : Nat) :
    ∃ l, HoleOrder (4+2*n) evenHole l ∧ Dual (Adj (4+2*n)) l := by
  have hs : EvenStep (4+2*n) := by
    induction n with
    | zero => exact baseEven
    | succ n ih =>
      have h := even_step (by omega) ih
      rwa [show 4+2*n+2 = 4+2*(n+1) by omega] at h
  obtain ⟨e,t,hfull,_,_,_,hhead,hl⟩ := hs
  cases e with
  | nil => simp at hhead
  | cons v e =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst v
    refine ⟨(evenRoot::e)++t,hfull,dual_from_legal_head hl ?_⟩
    intro x hx
    have hnd : evenRoot ∉ e++t := (List.nodup_cons.mp hfull.1).1
    have hh : x ≠ evenRoot := fun he => hnd (he ▸ hx)
    simpa [evenPattern] using hh

#print axioms even_residual_dual
end ParityOrientation.TorusCoordinates
