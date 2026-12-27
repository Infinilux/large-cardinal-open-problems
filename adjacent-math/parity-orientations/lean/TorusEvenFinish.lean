import TorusEven

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates

theorem perm_of_members {A : Type} [DecidableEq A] {l r : List A}
    (hl : l.Nodup) (hr : r.Nodup) (hm : ∀ x : A, x ∈ l ↔ x ∈ r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact .refl _
    | cons y r =>
      exfalso
      exact List.not_mem_nil ((hm y).mpr List.mem_cons_self)
  | cons x l ih =>
    have hx : x ∈ r := (hm x).mp List.mem_cons_self
    have hp := ih (List.nodup_cons.mp hl).2 (hr.erase x) (r := r.erase x) (by
      intro y
      by_cases h : y = x
      · subst y
        simp [(List.nodup_cons.mp hl).1, hr.not_mem_erase (a := x)]
      · simpa only [List.mem_erase_of_ne h, List.mem_cons, h, false_or] using hm y)
    exact (hp.cons x).trans (List.perm_cons_erase hx).symm

theorem vertices_length (q : Nat) : (vertices q).length = 3*q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    unfold vertices at ih ⊢
    rw [List.range_succ,List.flatMap_append,List.length_append, ih]
    simp
    omega

theorem vertices_nodup (q : Nat) : (vertices q).Nodup := by
  induction q with
  | zero => exact List.nodup_nil
  | succ q ih =>
    change ((List.range (q+1)).flatMap _).Nodup
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    refine List.nodup_append.mpr ⟨ih,map_nodup (fun x : Fin 3 => (q,x))
      (fun _ _ h => congrArg Prod.snd h) (List.nodup_finRange 3),?_⟩
    intro a ha b hb he
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
    subst a
    have hh : (q,r) ∈ vertices q := ha
    exact (Nat.lt_irrefl q) ((mem_vertices q _).mp hh)

theorem holeOrder_perm {q : Nat} {l : List Vertex} {h : Vertex} (ho : HoleOrder q h l) :
    l.Perm ((vertices q).erase h) := by
  apply perm_of_members ho.1 ((vertices_nodup q).erase h)
  intro v
  rw [ho.2]
  by_cases hh : v = h
  · subst v
    simp [(vertices_nodup q).not_mem_erase (a := h)]
  · simp [List.mem_erase_of_ne hh, mem_vertices,hh]

theorem dual_total_mod2 {A : Type} {adj : A → A → Bool} {l : List A} (h : Dual adj l) :
    total adj [] l % 2 = (l.length-1)%2 := by
  induction h with
  | nil => rfl
  | singleton x => rfl
  | @append l v h hne hc ih =>
    have hp : 0 < l.length := by cases l <;> simp_all
    simp only [List.length_append,List.length_cons,List.length_nil]
    rw [total_snoc,List.append_nil,List.countP_reverse]
    omega

def holeNeighbors (q : Nat) : List Vertex :=
  [(0,1), (0,2), (1,0), (q-1,0)]

theorem holeNeighbors_spec {q : Nat} (hq : 4 ≤ q) {v : Vertex} (hv : v.1 < q) :
    Adj q v evenHole = true ↔ v ∈ holeNeighbors q := by
  obtain ⟨i,r⟩ := v
  change i < q at hv
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with rfl | rfl | rfl <;>
    simp [Adj,evenHole,columnAdjacent,holeNeighbors] <;> omega

theorem holeNeighbors_nodup {q : Nat} (hq : 4 ≤ q) : (holeNeighbors q).Nodup := by
  simp [holeNeighbors]
  omega

theorem holeDegree {q : Nat} (hq : 4 ≤ q) {l : List Vertex}
    (ho : HoleOrder q evenHole l) : l.countP (fun x => Adj q x evenHole) = 4 := by
  rw [List.countP_eq_length_filter]
  have hp : (l.filter (fun x => Adj q x evenHole)).Perm (holeNeighbors q) := by
    apply perm_of_members ((ho.1 : List.Pairwise (· ≠ ·) l).filter _) (holeNeighbors_nodup hq)
    intro v
    rw [List.mem_filter,ho.2]
    constructor
    · intro h
      exact (holeNeighbors_spec hq h.1.1).mp h.2
    · intro h
      have hh : v.1 < q ∧ v ≠ evenHole := by
        simp [holeNeighbors] at h
        rcases h with rfl | rfl | rfl | rfl <;> simp [evenHole] <;> omega
      exact ⟨hh,(holeNeighbors_spec hq hh.1).mpr h⟩
  exact hp.length_eq

theorem prependFull {q : Nat} {h : Vertex} (hq : h.1 < q) {l : List Vertex}
    (ho : HoleOrder q h l) : FullOrder q (h::l) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hx => (ho.2 h).mp hx |>.2 rfl, ho.1⟩,?_⟩
  intro v
  rw [List.mem_cons,ho.2]
  by_cases hh : v = h <;> simp [hh,hq]

/-- Sufficiency at every even q≥4 for any target parity whose odd set is
even and whose chosen even vertex is (0,0). -/
theorem even_with_even_origin (n : Nat) (p : Vertex → Bool)
    (hp : (vertices (4+2*n)).countP p % 2 = 0) (hhole : p evenHole = false) :
    ∃ l, FullOrder (4+2*n) l ∧ Legal (Adj (4+2*n)) p [] l := by
  let q := 4+2*n
  have hq : 4 ≤ q := by omega
  obtain ⟨l,ho,hd⟩ := even_residual_dual n
  have hperm := holeOrder_perm ho
  have hh₀ : evenHole.1 < q := by simp [evenHole]; omega
  have hf := prependFull hh₀ ho
  have hfperm := perm_of_members hf.1 (vertices_nodup q) (fun v => (hf.2 v).trans (mem_vertices _ _).symm)
  have hlen := hperm.length_eq
  rw [List.length_erase_of_mem ((mem_vertices q _).mpr hh₀), vertices_length] at hlen
  have htot := dual_total_mod2 hd
  have htot₀ : total (Adj q) [] l % 2 = 0 := by
    dsimp [q] at hlen htot ⊢
    omega
  have hc := hfperm.countP_eq p
  simp only [List.countP_cons, hhole, Bool.false_eq_true, ite_false, Nat.add_zero] at hc
  have h0 : l.countP p % 2 = 0 := by rw [hc]; exact hp
  have hf' := holeDegree hq ho
  have htoggle := count_toggle (Adj q) evenHole p l
  rw [hf'] at htoggle
  have ht : l.countP (toggled (Adj q) evenHole p) % 2 = total (Adj q) [] l % 2 := by omega
  obtain ⟨o,hop,hol⟩ := hd.flexible (adjSymm q) _ ht
  have hoo : HoleOrder q evenHole o :=
    ⟨hop.nodup_iff.mpr ho.1, fun v => hop.mem_iff.trans (ho.2 v)⟩
  exact ⟨evenHole :: o, prependFull hh₀ hoo, ⟨by simp [hhole], legal_prepend_adjust hol⟩⟩

#print axioms even_with_even_origin
end ParityOrientation.TorusCoordinates
