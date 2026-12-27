import TorusEvenAny

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates

theorem torusDegree {q : Nat} (hq : 4 ≤ q) {l : List Vertex}
    (h : FullOrder q l) {v : Vertex} (hv : v.1 < q) :
    l.countP (Adj q v) = 4 := by
  have h0 : evenHole.1 < q := by simp [evenHole]; omega
  have horigin := (h.2 evenHole).mpr h0
  let r := l.erase evenHole
  have hr : HoleOrder q evenHole r := by
    refine ⟨h.1.erase _,?_⟩
    intro x
    by_cases he : x = evenHole
    · subst x
      simp [r,h.1.not_mem_erase (a := evenHole)]
    · simp [r,List.mem_erase_of_ne he,h.2,he]
  have hdeg := holeDegree hq hr
  have hperm := List.perm_cons_erase horigin
  have hct := hperm.countP_eq (fun x => Adj q x evenHole)
  have hrefl : Adj q evenHole evenHole = false := by
    simp [Adj,evenHole,columnAdjacent]; omega
  rw [List.countP_cons,hrefl] at hct
  have h₁ : l.countP (Adj q evenHole) = 4 := by
    have hs : (fun x => Adj q x evenHole) = Adj q evenHole :=
      funext (fun x => adjSymm q x evenHole)
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hct
    rw [← hs, hct]
    exact hdeg
  have hm := shift_full hv h
  have heqp := perm_of_members hm.1 h.1 (fun x => (hm.2 x).trans (h.2 x).symm)
  have hf := heqp.countP_eq (Adj q v)
  rw [List.countP_map] at hf
  rw [← hf, ← h₁]
  apply List.countP_congr
  intro x hx
  have hcol := (h.2 x).mp hx
  have he := shift_adj hv evenHole x h0 hcol
  rw [shift_origin hv] at he
  exact Bool.eq_iff_iff.mp he

theorem total_extra {A : Type} (adj : A → A → Bool) (prev extra l : List A) :
    total adj (prev ++ extra) l =
      total adj prev l + (l.map (fun v => extra.countP (adj v))).sum := by
  induction l generalizing prev with
  | nil => rfl
  | cons v l ih =>
    simp only [total,List.countP_append, List.map_cons,List.sum_cons]
    rw [← List.cons_append, ih]
    omega

theorem sum_count_single {A : Type} (adj : A → A → Bool) (hs : ∀ x y, adj x y = adj y x)
    (x : A) (l : List A) :
    (l.map (fun y => [x].countP (adj y))).sum = l.countP (adj x) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [List.countP_cons (a := y), List.countP_cons (a := x), List.countP_nil, hs y x]
    omega

theorem sum_map_add {A : Type} (l : List A) (f g : A → Nat) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem twice_total {A : Type} (adj : A → A → Bool) (hs : ∀ x y, adj x y = adj y x)
    (hn : ∀ x, adj x x = false) (l : List A) :
    2 * total adj [] l = (l.map (fun x => l.countP (adj x))).sum := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have he := total_extra adj [] [v] l
    simp only [List.nil_append,sum_count_single adj hs] at he
    simp only [total,List.countP_nil,Nat.zero_add,List.map_cons,List.sum_cons]
    rw [he]
    have he' : ((v :: l).countP (adj v)) = l.countP (adj v) := by simp [hn]
    rw [he']
    have hfun : (fun x => (v::l).countP (adj x)) =
        (fun x => l.countP (adj x) + [v].countP (adj x)) := by
      funext x
      simp [List.countP_cons]
    rw [hfun,sum_map_add,sum_count_single adj hs,← ih]
    omega

theorem torus_loopless {q : Nat} (hq : 4 ≤ q) (x : Vertex) : Adj q x x = false := by
  simp [Adj,columnAdjacent]
  omega

theorem total_torus {q : Nat} (hq : 4 ≤ q) {l : List Vertex} (h : FullOrder q l) :
    total (Adj q) [] l = 6*q := by
  have hd := twice_total (Adj q) (adjSymm q) (torus_loopless hq) l
  have hs : (l.map (fun v => l.countP (Adj q v))).sum = (l.map (fun _ => 4)).sum := by
    congr 1
    apply List.map_congr_left
    intro v hv
    exact torusDegree hq h ((h.2 v).mp hv)
  rw [hs] at hd
  have hc (s : List Vertex) : (s.map (fun _ => 4)).sum = 4*s.length := by
    induction s with
    | nil => rfl
    | cons x s ih => simp [ih]; omega
  rw [hc] at hd
  have hl := (perm_of_members h.1 (vertices_nodup q)
    (fun v => (h.2 v).trans (mem_vertices q v).symm)).length_eq
  rw [vertices_length] at hl
  omega

theorem legalMod {A : Type} {adj : A → A → Bool} {p : A → Bool}
    {prev l : List A} (h : Legal adj p prev l) :
    total adj prev l % 2 = l.countP p % 2 := by
  induction l generalizing prev with
  | nil => rfl
  | cons v l ih =>
    have hv := h.1
    have ht := ih h.2
    simp only [total, List.countP_cons]
    cases hv' : p v
    · have hh : prev.countP (adj v) % 2 ≠ 1 := by
        intro h1
        simp [hv',h1] at hv
      simp only [Bool.false_eq_true,ite_false]
      omega
    · have hh : prev.countP (adj v) % 2 = 1 := by
        rw [hv'] at hv
        exact beq_iff_eq.mp hv
      simp only [ite_true]
      omega

def EvenPair (q : Nat) (p : Vertex → Bool) : Prop :=
  ∃ x y : Vertex, x.1 < q ∧ y.1 < q ∧ x ≠ y ∧ p x = false ∧ p y = false

theorem two_even_endpoints {q : Nat} (hq : 4 ≤ q) {l : List Vertex}
    {p : Vertex → Bool} (hf : FullOrder q l) (hl : Legal (Adj q) p [] l) :
    EvenPair q p := by
  have hlen := (perm_of_members hf.1 (vertices_nodup q)
    (fun v => (hf.2 v).trans (mem_vertices q v).symm)).length_eq
  rw [vertices_length] at hlen
  cases l with
  | nil => simp at hlen; omega
  | cons a tail =>
    have haa := hl.1.symm
    have ha : p a = false := haa
    have hb : a.1 < q := (hf.2 a).mp List.mem_cons_self
    cases hh : tail.reverse with
    | nil =>
      have ht : tail = [] := by simpa using hh
      simp [ht] at hlen
      omega
    | cons b rev =>
      have he : tail = rev.reverse ++ [b] := by
        simpa [List.reverse_cons] using congrArg List.reverse hh
      have hc : b.1 < q := (hf.2 b).mp (by simp [he])
      have hne : a ≠ b := by
        intro heq
        subst b
        exact (List.nodup_cons.mp hf.1).1 (by simp [he])
      refine ⟨a,b,hb,hc,hne,ha,?_⟩
      have hterm : Legal (Adj q) p [] ((a::rev.reverse)++[b]) := by
        simpa [he] using hl
      have hlast := (legal_snoc.mp hterm).2
      rw [List.append_nil,List.countP_reverse] at hlast
      have hdeg := torusDegree hq hf hc
      rw [he, ← List.cons_append, List.countP_append] at hdeg
      simp [torus_loopless hq] at hdeg
      rw [hdeg] at hlast
      exact hlast.symm

/-- Both parity/source/sink restrictions, for all q≥4. -/
theorem torus_necessary {q : Nat} (hq : 4 ≤ q) {l : List Vertex} {p : Vertex → Bool}
    (hf : FullOrder q l) (hl : Legal (Adj q) p [] l) :
    (vertices q).countP p % 2 = 0 ∧ EvenPair q p := by
  have hperm := perm_of_members hf.1 (vertices_nodup q)
    (fun v => (hf.2 v).trans (mem_vertices q v).symm)
  have hm := legalMod hl
  rw [total_torus hq hf,hperm.countP_eq] at hm
  exact ⟨by omega,two_even_endpoints hq hf hl⟩

/-- Full classification on all even tori C₃ □ C_q, q≥4. -/
theorem even_torus_classification (n : Nat) (p : Vertex → Bool) :
    (∃ l, FullOrder (4+2*n) l ∧ Legal (Adj (4+2*n)) p [] l) ↔
      (vertices (4+2*n)).countP p % 2 = 0 ∧ EvenPair (4+2*n) p := by
  constructor
  · rintro ⟨l,hf,hl⟩
    exact torus_necessary (by omega) hf hl
  · rintro ⟨hp,⟨a,_,ha,_,_,hpa,_⟩⟩
    exact even_sufficiency n p hp ⟨a,ha,hpa⟩

#print axioms even_torus_classification
end ParityOrientation.TorusCoordinates
