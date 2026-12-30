import Cores.Modal
namespace Modal
open Classical Form

/-- An enumeration of all predicates supported on a list. -/
def choices : List Form → List (Form → Prop)
  | [] => [fun _ => False]
  | a :: l => choices l ++ (choices l).map (fun p x => x = a ∨ p x)

theorem choices_length (s) : (choices s).length = 2 ^ s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [choices,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem choices_full (s : List Form) (p : Form → Prop) (h : ∀ a, p a → a ∈ s) :
    p ∈ choices s := by
  induction s generalizing p with
  | nil =>
    have e : p = fun _ => False := by
      funext a
      exact propext ⟨fun ha => List.not_mem_nil (h a ha),False.elim⟩
    rw [e]
    exact List.mem_singleton_self _
  | cons a s ih =>
    let q := fun x => x ≠ a ∧ p x
    have hq := ih q (fun x hx => (List.mem_cons.mp (h x hx.2)).resolve_left hx.1)
    rw [choices,List.mem_append]
    by_cases ha : p a
    · exact .inr (List.mem_map.mpr ⟨q,hq,by funext x; apply propext; unfold q; grind⟩)
    · exact .inl (ih _ fun x hx => (List.mem_cons.mp (h x hx)).resolve_left (fun eq => ha (eq ▸ hx)))

def cross {α β : Type} (l : List α) (m : List β) :=
  l.flatMap (fun x => m.map (fun y => (x,y)))

theorem cross_length {α β : Type} (l : List α) (m : List β) :
    (cross l m).length = l.length * m.length := by
  induction l with
  | nil => simp [cross]
  | cons x l ih =>
    simp only [cross,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul] at *
    omega

theorem cross_mem {α β : Type} {l : List α} {m : List β} {x y} (h : x ∈ l) (k : y ∈ m) :
    (x,y) ∈ cross l m :=
  List.mem_flatMap.mpr ⟨x,h,List.mem_map.mpr ⟨y,k,rfl⟩⟩

noncomputable def valid {α : Type} (p : α → Prop) (l : List α) : List {x // p x} :=
  l.filterMap (fun x => if h : p x then some ⟨x,h⟩ else none)

theorem valid_mem {α : Type} {p : α → Prop} {l : List α} (x : {x // p x}) (hx : x.val ∈ l) :
    x ∈ valid p l := by
  refine List.mem_filterMap.mpr ⟨x.val,hx,?_⟩
  simp only [dite_eq_left x.property]

variable (A : Input) (r : Prop)
noncomputable def types : List (Ty A r) :=
  valid (Good A r) ((cross (choices A.S) (choices A.B)).map (fun t => ⟨t.1,t.2⟩))

theorem types_bound : (types A r).length ≤ 2 ^ (A.S.length + A.B.length) := by
  unfold types valid
  apply Nat.le_trans (List.length_filterMap_le _ _)
  rw [List.length_map,cross_length,choices_length,choices_length,Nat.pow_add]
  exact Nat.le_refl _

theorem types_full (t : Ty A r) : t ∈ types A r := by
  apply valid_mem
  exact List.mem_map.mpr ⟨_,cross_mem (choices_full _ _ t.property.1)
    (choices_full _ _ t.property.2.1),rfl⟩

variable {A r}

def extendsP (s t : Ty A r) :=
  (∀ a, s.val.t (box a) → t.val.t (box a)) ∧ (∀ a, s.val.d a → t.val.d a)
def ok (s t : Ty A r) := extendsP s t ∧ ∀ a, s.val.t (box a) → t.val.t a
def higher (s t : Ty A r) := extendsP s t ∧ ¬extendsP t s

theorem extendsP.trans {s t z : Ty A r} (h : extendsP s t) (g : extendsP t z) :
    extendsP s z := ⟨fun a v => g.1 a (h.1 a v),fun a v => g.2 a (h.2 a v)⟩

theorem ok.trans {s t z : Ty A r} (h : ok s t) (g : ok t z) :
    ok s z := ⟨h.1.trans g.1,fun a v => g.2 _ (h.1.1 a v)⟩

def need (s : Ty A r) (a : Form) := ¬s.val.t (box a) ∧ (r → s.val.t a)
def witness (s t : Ty A r) (a : Form) :=
  ok s t ∧ higher s t ∧ ¬ t.val.t a ∧ (if r then t.val.d a else t.val.t (box a))

def positive (t : Ty A r) (i : Form × Bool) :=
  if i.2 then t.val.d i.1 else t.val.t (box i.1)

noncomputable def weight (l : List (Form × Bool)) (t : Ty A r) : Nat :=
  (l.filter (fun i => decide (positive t i))).length

theorem weight_mono {s t : Ty A r} (h : extendsP s t) (l : List (Form × Bool)) :
    weight l s ≤ weight l t ∧
    (weight l s = weight l t → ∀ a, a ∈ l → positive t a → positive s a) := by
  have p (a : Form × Bool) : positive s a → positive t a := by
    unfold positive; split
    · exact h.2 _
    · exact h.1 _
  induction l with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons a l ih =>
    have step (t : Ty A r) : weight (a::l) t =
        if positive t a then weight l t + 1 else weight l t := by
      by_cases e : positive t a <;> simp [weight,e]
    rw [step,step]
    have h1 := ih.1
    have h2 := p a
    constructor
    · split <;> split <;> grind
    · intro eq b hb hp
      rcases List.mem_cons.mp hb with rfl | hb
      · grind
      · exact ih.2 (by split at eq <;> split at eq <;> grind) b hb hp

noncomputable def budget (s : Ty A r) :=
  let l := cross A.B [false,true]
  l.length - weight l s

theorem budget_max (s : Ty A r) : budget s ≤ A.B.length*2 := by
  unfold budget
  dsimp only
  rw [cross_length]
  simp

theorem progress {s t : Ty A r} (h : higher s t) : budget t < budget s := by
  let l := cross A.B [false,true]
  obtain ⟨le,back⟩ := weight_mono h.1 l
  have ne : weight l s ≠ weight l t := by
    intro eq
    apply h.2
    constructor
    · intro a ha
      exact back eq (a,false) (cross_mem ((A.exactB _).mpr (t.property.1 _ ha)) (by simp)) ha
    · intro a ha
      exact back eq (a,true) (cross_mem (t.property.2.1 a ha) (by simp)) ha
  have bound : weight l t ≤ l.length := List.length_filter_le _ _
  change l.length - weight l t < l.length - weight l s
  omega
end Modal
