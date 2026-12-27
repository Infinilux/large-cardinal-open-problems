import TorusCoordinates

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates

open Insertion

theorem legal_map_on {A B : Type} (f : A → B) {R : A → A → Bool} {S : B → B → Bool}
    {p : A → Bool} {p' : B → Bool} {ok : A → Prop} {prev l : List A}
    (hadj : ∀ x y, ok x → ok y → S (f x) (f y) = R x y)
    (hpp : ∀ x, ok x → p' (f x) = p x)
    (hb₁ : ∀ x ∈ prev, ok x) (hb₂ : ∀ x ∈ l, ok x)
    (h : Legal R p prev l) :
    Legal S p' (prev.map f) (l.map f) := by
  induction l generalizing prev with
  | nil => trivial
  | cons x l ih =>
    have hx := hb₂ x (List.mem_cons_self)
    have hc : (prev.map f).countP (S (f x)) = prev.countP (R x) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro y hy
      exact Bool.eq_iff_iff.mp (hadj x y hx (hb₁ y hy))
    refine ⟨?_, ih (prev := x :: prev) ?_ (fun y hy => hb₂ y (List.mem_cons_of_mem x hy)) h.2⟩
    · rw [hc, hpp x hx]
      exact h.1
    · intro y hy
      rcases List.mem_cons.mp hy with he | he
      · subst y; exact hx
      · exact hb₁ y he

def extendOrder (a : Nat) (early late : List Vertex) : List Vertex :=
  (early.map Sum.inl ++ newPart ++ late.map Sum.inl).map (relocate a)

/-- One genuine C₃ □ C_q to C₃ □ C_(q+2) insertion step, allowing
deleted vertices away from the two complete columns. -/
theorem torus_insert_step {q a : Nat} (hq : 3 ≤ q) (ha : a+1 < q)
    {early late : List Vertex} {p p' : Vertex → Bool}
    (hb₁ : ∀ x ∈ early, x.1 < q) (hb₂ : ∀ x ∈ late, x.1 < q)
    (hp₁ : ∀ x, x.1 < q → p' (relocate a (.inl x)) = p x)
    (hp₂ : ∀ z, p' (relocate a (.inr z)) = true)
    (hA : Avoid (side a) false late) (hB : Avoid (side a) true early)
    (he : BeforeCounts (side a) early) (h : Legal (Adj q) p [] (early ++ late)) :
    Legal (Adj (q+2)) p' [] (extendOrder a early late) := by
  have hl := insert_two_columns (Adj q) (side a) p (cut_is_edge q a) hA hB he h
  refine legal_map_on (relocate a) (ok := Bounded q) (adjacency_relocate q a hq ha)
    ?_ (by simp) ?_ hl
  · intro x hx
    cases x with
    | inl v => exact hp₁ v hx
    | inr z => exact hp₂ z
  · intro x hx
    simp only [List.mem_append, List.mem_map, newPart] at hx
    rcases hx with (⟨v,hv,rfl⟩ | ⟨z,_,rfl⟩) | ⟨v,hv,rfl⟩
    · exact hb₁ v hv
    · trivial
    · exact hb₂ v hv

theorem relocate_injective (a : Nat) : Function.Injective (relocate a) := by
  intro u v h
  cases u <;> cases v
  all_goals
    rename_i x y
    obtain ⟨i,r⟩ := x
    obtain ⟨j,s⟩ := y
  · have hr := congrArg Prod.snd h
    change r = s at hr
    have hc := congrArg Prod.fst h
    have hi : i = j := by
      change (if i ≤ a then i else i+2) = (if j ≤ a then j else j+2) at hc
      split at hc <;> split at hc <;> omega
    subst j; subst s; rfl
  · have hc := congrArg Prod.fst h
    cases j <;>
      simp only [relocate, Bool.false_eq_true, ite_false, ite_true] at hc <;>
      split at hc <;> omega
  · have hc := congrArg Prod.fst h
    cases i <;>
      simp only [relocate, Bool.false_eq_true, ite_false, ite_true] at hc <;>
      split at hc <;> omega
  · have hr := congrArg Prod.snd h
    change r = s at hr
    subst s
    have hc := congrArg Prod.fst h
    cases i <;> cases j <;> simp [relocate] at hc ⊢

theorem relocate_range {q a : Nat} (ha : a+1 < q) (v : Vertex) :
    v.1 < q+2 ↔ ∃ u, Bounded q u ∧ relocate a u = v := by
  obtain ⟨i,r⟩ := v
  constructor
  · intro h
    change i < q+2 at h
    if h₁ : i ≤ a then
      exact ⟨Sum.inl (i,r), by change i<q; omega, by simp [relocate,h₁]⟩
    else if h₂ : i = a+1 then
      exact ⟨Sum.inr (false,r),trivial,by simp [relocate,h₂]⟩
    else if h₃ : i = a+2 then
      exact ⟨Sum.inr (true,r),trivial,by simp [relocate,h₃]⟩
    else
      have h₄ : ¬ i-2 ≤ a := by omega
      exact ⟨Sum.inl (i-2,r), by change i-2<q; omega, by simp [relocate,h₄]; omega⟩
  · rintro ⟨u,hu,hh⟩
    rw [← hh]
    rcases u with ⟨j,s⟩ | ⟨b,s⟩
    · change j < q at hu
      change (if j≤a then j else j+2) < q+2
      split <;> omega
    · cases b <;> simp [relocate] <;> omega

#print axioms torus_insert_step
#print axioms relocate_range
end ParityOrientation.TorusCoordinates
