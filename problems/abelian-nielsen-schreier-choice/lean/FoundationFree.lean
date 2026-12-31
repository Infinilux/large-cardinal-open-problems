import AbelianChoice

namespace AbelianChoice
universe u v w
set_option autoImplicit false

private theorem list_minimum {α : Type u} (f : α → Int) {l : List α} (h : l ≠ []) :
    ∃ x, x ∈ l ∧ ∀ y, y ∈ l → f x ≤ f y := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons a l ih =>
    cases l with
    | nil =>
      refine ⟨a,List.mem_cons_self,fun y hy => ?_⟩
      obtain rfl := List.mem_singleton.mp hy
      exact Int.le_refl _
    | cons b l =>
      obtain ⟨x,hx,hxmin⟩ := ih (by simp)
      by_cases hxa : f x ≤ f a
      · refine ⟨x,List.mem_cons_of_mem a hx,fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with h | h
        · exact h ▸ hxa
        · exact hxmin y h
      · refine ⟨a,List.mem_cons_self,fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with h | h
        · exact h ▸ Int.le_refl _
        · exact Int.le_trans (Int.le_of_lt (Int.not_le.mp hxa)) (hxmin y h)

private theorem filter_strict {α : Type u} (p : α → Bool) (l : List α)
    (x : α) (hx : x ∈ l) (hp : p x = false) :
    (l.filter p).length < l.length := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a l ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst a
      have hle := List.length_filter_le p l
      simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false, List.length_cons]
      omega
    · have hlt := ih h
      cases ha : p a
      · simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false, List.length_cons]
        omega
      · simp only [List.filter_cons, ha, ite_true, List.length_cons]
        omega

section Minima

variable {I : Type u} {X : I → Type v} [DecidableEq I] [DecidableEq (Sigma X)]
  {B : Type w} {m : I → Int} (A : FreeCoordinates (X := X) m B)

def FreeCoordinates.FiniteStep (i : I) (x : X i) : Prop :=
  ∃ z, A.Lift i z ∧ ∀ y : X i, z.coeff ⟨i,x⟩ % m i ≤ z.coeff ⟨i,y⟩ % m i

/-- 余数最小的点组成非空真子集，对应的无重复枚举严格缩短。 -/
theorem FreeCoordinates.finite_step (i : I) (l : List (X i)) (hn : l.Nodup)
    (hall : ∀ x, x ∈ l) (hm : m i = l.length) (h2 : 2 ≤ m i) :
    ∃ r : List (X i), r.Nodup ∧ r.length < l.length ∧
      (∃ x, x ∈ r) ∧ ∀ x, x ∈ r ↔ A.FiniteStep i x := by
  have hlen : l ≠ [] := by
    intro he
    rw [he] at hm
    simp at hm
    omega
  have hN : Nonempty (X i) := by
    cases l with
    | nil => exact False.elim (hlen rfl)
    | cons x _ => exact ⟨x⟩
  obtain ⟨z,hz⟩ := A.lift_exists i hN
  let f := fun x : X i => z.coeff ⟨i,x⟩ % m i
  obtain ⟨a,_,hmin⟩ := list_minimum f hlen
  let p := fun x => decide (f x = f a)
  have hcharacter : ∀ x, x ∈ l.filter p ↔ A.FiniteStep i x := by
    intro x
    simp only [List.mem_filter, p, decide_eq_true_eq, hall x, true_and]
    constructor
    · intro h
      refine ⟨z,hz,fun y => ?_⟩
      change f x ≤ f y
      rw [h]
      exact hmin y (hall y)
    · rintro ⟨z',hz',hx⟩
      have he : z' = z := A.lift_unique (by omega) hz' hz
      subst z'
      exact Int.le_antisymm (hx a) (hmin x (hall x))
  refine ⟨l.filter p, ?_, ?_, ⟨a, by simp [p, hall]⟩, hcharacter⟩
  · exact hn.sublist List.filter_sublist
  · apply Nat.lt_of_le_of_ne (List.length_filter_le p _)
    intro he
    have hallp : ∀ x, p x = true := by
      intro x
      cases hp : p x
      · have hlt : (l.filter p).length < l.length :=
          filter_strict p l x (hall x) hp
        exact False.elim ((Nat.ne_of_lt hlt) he)
      · rfl
    exact A.finite_residues_nonconstant i z hz l hn hall hm h2
      ⟨f a,fun x => of_decide_eq_true (hallp x)⟩

end Minima
section UniqueRecursion

variable {Y : Type u} {S : Type v}
  (member : S → Y → Prop) (next : S → S → Prop)

def Singleton (s : S) (y : Y) : Prop :=
  member s y ∧ ∀ x, member s x → x = y

inductive Take : S → Y → Prop where
  | leaf {s y} : Singleton member s y → Take s y
  | step {s t y} : next s t → Take t y → Take s y

theorem take_mem (hsub : ∀ s t, next s t → ∀ x, member t x → member s x)
    {s : S} {x : Y} (h : Take member next s x) : member s x := by
  induction h with
  | leaf hs => exact hs.1
  | step he _ ih => exact hsub _ _ he _ ih

theorem take_unique
    (hdet : ∀ s t u, next s t → next s u → t = u)
    (hexcl : ∀ s t x, Singleton member s x → next s t → False)
    {s : S} {x y : Y} (hx : Take member next s x) (hy : Take member next s y) :
    x = y := by
  induction hx generalizing y with
  | leaf hs =>
    cases hy with
    | leaf ht => exact (hs.2 _ ht.1).symm
    | step he _ => exact False.elim (hexcl _ _ _ hs he)
  | step he _ ih =>
    cases hy with
    | leaf ht => exact False.elim (hexcl _ _ _ ht he)
    | step hf hg =>
      have h := hdet _ _ _ he hf
      cases h
      exact ih hg

/-- 有限非单点块按大小严格递降；无限块先取一个有限非空子集。 -/
theorem take_total (finiteCard : S → Nat → Prop)
    (hfinite : ∀ s n, finiteCard s n →
      (∃ x, Singleton member s x) ∨ ∃ t k, next s t ∧ finiteCard t k ∧ k < n)
    (hall : ∀ s, (∃ n, finiteCard s n) ∨ ∃ t n, next s t ∧ finiteCard t n) :
    ∀ s, ∃ x, Take member next s x := by
  have hrec : ∀ n s, finiteCard s n → ∃ x, Take member next s x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s hs
      rcases hfinite s n hs with hl | hr
      · obtain ⟨x,hx⟩ := hl
        exact ⟨x, .leaf hx⟩
      · obtain ⟨t,k,he,ht,hk⟩ := hr
        obtain ⟨x,hx⟩ := ih k hk t ht
        exact ⟨x, .step he hx⟩
  intro s
  rcases hall s with hf | hi
  · obtain ⟨n,hn⟩ := hf
    exact hrec n s hn
  · obtain ⟨t,n,he,hn⟩ := hi
    obtain ⟨x,hx⟩ := hrec n t hn
    exact ⟨x, .step he hx⟩

end UniqueRecursion
end AbelianChoice
