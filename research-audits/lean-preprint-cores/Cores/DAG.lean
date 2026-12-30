import Cores.Uniform

/-! # Charging distinct subformulas to the shared DAG
A formula already in the pool has zero cost. Bounds below are deliberately
loose. The exponent, including the stages, is linear in the input size.
-/
namespace Modal
open Form Classical

def uniq {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then uniq xs else x :: uniq xs

theorem mem_unique {α : Type} [DecidableEq α] {x : α} {l : List α} :
    x ∈ uniq l ↔ x ∈ l := by
  induction l with
  | nil => simp [uniq]
  | cons a l ih =>
    rw [uniq]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem nodup_unique {α : Type} [DecidableEq α] (l : List α) : (uniq l).Nodup := by
  induction l with
  | nil => simp [uniq]
  | cons a l ih =>
    rw [uniq]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun h => by have := mem_unique.mp h; contradiction,ih⟩

def dag (a : Form) := (uniq (parts a)).length

def boxes (S : List Form) : List Form :=
  S.filterMap (fun b => match b with | box a => some a | _ => none)

theorem box_mem {S a} : a ∈ boxes S ↔ box a ∈ S := by
  unfold boxes
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨b,h,e⟩
    cases b <;> simp at e
    rwa [e] at h
  · exact fun h => ⟨_,h,rfl⟩

def input (φ : Form) (K : List Nat) (h : ∀ p, p ∈ K → Sig φ p) : Input where
  goal := φ
  S := uniq (parts φ)
  exactS _ := mem_unique
  B := boxes (uniq (parts φ))
  exactB _ := box_mem
  sizeB := List.length_filterMap_le _ _
  keep := uniq K
  sizeK := by
    have nodup : ((uniq K).map atom).Nodup := by
      have aux (l : List Nat) (hl : l.Nodup) : (l.map atom).Nodup := by
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.nodup_cons] at hl
          simp [ih hl.2,hl.1]
      exact aux _ (nodup_unique _)
    rw [← List.length_map (f := atom)]
    apply nodup.length_le_of_subset
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact mem_unique.mpr (h p (mem_unique.mp hp))
  kept := fun p hp => h p (mem_unique.mp hp)

def Adds (pool : List Form) (a : Form) (n : Nat) :=
  ∃ l : List Form, l.length ≤ n ∧ ∀ z, z ∈ parts a → z ∈ pool ∨ z ∈ l

namespace Adds
variable {pool : List Form} {a b : Form} {n m : Nat}
theorem weaken (h : Adds pool a n) (e : n ≤ m) : Adds pool a m := by
  obtain ⟨l,h₁,h₂⟩ := h
  exact ⟨l,Nat.le_trans h₁ e,h₂⟩

theorem free (h : ∀ z, z ∈ parts a → z ∈ pool) : Adds pool a 0 :=
  ⟨[],Nat.zero_le _,fun z hz => .inl (h z hz)⟩

theorem leaf (h : parts a = [a]) : Adds pool a 1 :=
  ⟨[a],Nat.le_refl _,fun _ hz => .inr (h ▸ hz)⟩

theorem unary (h : Adds pool a n) (eq : parts b = b :: parts a) : Adds pool b (n+1) := by
  obtain ⟨l,hl,hc⟩ := h
  refine ⟨b :: l,by simp; omega,?_⟩
  intro z hz
  rw [eq,List.mem_cons] at hz
  rw [List.mem_cons]
  exact hz.elim (fun e => .inr (.inl e)) (fun hz => (hc z hz).imp_right Or.inr)

theorem neg' (h : Adds pool a n) : Adds pool (neg a) (n+1) := h.unary rfl
theorem box' (h : Adds pool a n) : Adds pool (box a) (n+1) := h.unary rfl
theorem dia' (h : Adds pool a n) : Adds pool (dia a) (n+3) := h.neg'.box'.neg'

theorem join (h : Adds pool a n) (g : Adds pool b m) : Adds pool (conj a b) (n+m+1) := by
  obtain ⟨s,hs,hs'⟩ := h
  obtain ⟨t,ht,ht'⟩ := g
  refine ⟨conj a b :: (s++t),by simp only [List.length_cons,List.length_append]; omega,?_⟩
  intro z hz
  rw [parts,List.mem_cons,List.mem_append] at hz
  rw [List.mem_cons,List.mem_append]
  rcases hz with e|h|h
  · exact .inr (.inl e)
  · exact (hs' z h).imp_right (fun v => .inr (.inl v))
  · exact (ht' z h).imp_right (fun v => .inr (.inr v))

theorem all' {α : Type} {l : List α} {f : α → Form}
    (h : ∀ i, i ∈ l → Adds pool (f i) n) : Adds pool (allF l f) (2+l.length*(n+1)) := by
  induction l with
  | nil =>
    exact (leaf (pool := pool) (a := bot) rfl).neg'.weaken (by simp)
  | cons i l ih =>
    have x := h i (List.mem_cons_self ..)
    have y := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    exact (x.join y).weaken (by rw [List.length_cons,Nat.succ_mul]; omega)

theorem some' {α : Type} {l : List α} {f : α → Form}
    (h : ∀ i, i ∈ l → Adds pool (f i) n) : Adds pool (someF l f) (3+l.length*(n+2)) := by
  exact (all' (f := fun i => neg (f i)) (fun i hi => (h i hi).neg')).neg'.weaken (by rw [show n+1+1 = n+2 from rfl]; omega)

theorem size (h : Adds [] a n) : dag a ≤ n := by
  obtain ⟨s,hs,he⟩ := h
  exact Nat.le_trans ((nodup_unique _).length_le_of_subset (fun z hz =>
    (he z (mem_unique.mp hz)).resolve_left List.not_mem_nil)) hs
end Adds
end Modal
