import TorusBaseCases
import TorusStep

set_option autoImplicit false
namespace ParityOrientation.TorusCoordinates

open Insertion

def FullOrder (q : Nat) (l : List Vertex) : Prop :=
  l.Nodup ∧ ∀ v : Vertex, v ∈ l ↔ v.1 < q

theorem map_nodup {A B : Type} (f : A → B) (hf : Function.Injective f)
    {l : List A} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    refine List.nodup_cons.mpr ⟨?_, ih (List.nodup_cons.mp h).2⟩
    intro hbad
    obtain ⟨y,hy,hxy⟩ := List.mem_map.mp hbad
    have he := hf hxy
    subst y
    exact (List.nodup_cons.mp h).1 hy

theorem tags_nodup {early late : List Vertex}
    (hd : (early ++ late).Nodup) :
    (early.map Sum.inl ++ newPart ++ late.map Sum.inl).Nodup := by
  obtain ⟨he, ht, hs⟩ := List.nodup_append.mp hd
  rw [List.append_assoc, List.nodup_append, List.nodup_append]
  have hn : block.Nodup := by decide +kernel
  refine ⟨map_nodup Sum.inl (fun _ _ h => Sum.inl.inj h) he,
    ⟨map_nodup Sum.inr (fun _ _ h => Sum.inr.inj h) hn,
      map_nodup Sum.inl (fun _ _ h => Sum.inl.inj h) ht, ?_⟩, ?_⟩
  · intro x hx y hy heq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hy
    contradiction
  · intro x hx y hy heq
    obtain ⟨x,hxold,rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
      contradiction
    · obtain ⟨y,hyold,rfl⟩ := List.mem_map.mp hy
      exact hs x hxold y hyold (Sum.inl.inj heq)

theorem tags_bounded {q : Nat} {early late : List Vertex}
    (h : FullOrder q (early ++ late)) (v : Sum Vertex Slot) :
    v ∈ early.map Sum.inl ++ newPart ++ late.map Sum.inl ↔ Bounded q v := by
  cases v with
  | inl v =>
    have he := h.2 v
    simp only [List.mem_append] at he
    simpa [Bounded, newPart, List.mem_append, List.mem_map] using he
  | inr z =>
    obtain ⟨b,r⟩ := z
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with rfl | rfl | rfl <;> cases b <;> simp [Bounded,newPart,block,List.mem_map]

theorem extend_full {q a : Nat} {early late : List Vertex}
    (ha : a+1 < q) (h : FullOrder q (early ++ late)) :
    FullOrder (q+2) (extendOrder a early late) := by
  unfold extendOrder
  refine ⟨map_nodup _ (relocate_injective a) (tags_nodup h.1), ?_⟩
  intro v
  rw [List.mem_map, relocate_range ha]
  simp only [tags_bounded h]

theorem avoidColumns (a : Nat) (b : Bool) (l : List Vertex) :
    Avoid (side a) b l ↔ ∀ v ∈ l, v.1 ≠ (if b then a+1 else a) := by
  cases b
  · constructor
    · intro h v hv hv'
      exact h v hv v.2 (by simp [side, hv'])
    · intro h v hv r
      have hh : v.1 ≠ a := h v hv
      simp [side, hh]
  · constructor
    · intro h v hv hv'
      exact h v hv v.2 (by simp [side, hv', Nat.succ_ne_self])
    · intro h v hv r
      have hh : v.1 ≠ a+1 := h v hv
      simp [side, hh]

def newEarly (a : Nat) (early : List Vertex) : List Vertex :=
  early.map (fun v => relocate a (.inl v))

def newLate (a : Nat) (late : List Vertex) : List Vertex :=
  (newPart ++ late.map Sum.inl).map (relocate a)

theorem extend_split (a : Nat) (early late : List Vertex) :
    extendOrder a early late = newEarly a early ++ newLate a late := by
  simp [extendOrder, newEarly, newLate, List.map_append, List.map_map, Function.comp_def,
    List.append_assoc]

theorem side_mapped_old {a : Nat} {v : Vertex} (hv : v.1 ≠ a+1) :
    side a (relocate a (.inl v)) = side a v := by
  obtain ⟨i,r⟩ := v
  change i ≠ a+1 at hv
  by_cases hh : i ≤ a
  · simp [relocate,hh]
  · have h₁ : i ≠ a := by omega
    have h₂ : i+2 ≠ a := by omega
    have h₃ : i+2 ≠ a+1 := by omega
    simp [relocate,hh,side,h₁,h₂,h₃,hv]

theorem repeat_insertion {a : Nat} {early late : List Vertex}
    (hA : Avoid (side a) false late) (hB : Avoid (side a) true early)
    (he : BeforeCounts (side a) early) :
    Avoid (side a) false (newLate a late) ∧ Avoid (side a) true (newEarly a early) ∧
      BeforeCounts (side a) (newEarly a early) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [avoidColumns]
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    rcases List.mem_append.mp hu with hh | hh
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
      obtain ⟨b,r⟩ := z
      cases b <;> simp [relocate] <;> omega
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hh
      have hj := (avoidColumns _ _ _).mp hA w hw
      change w.1 ≠ a at hj
      change (if w.1 ≤ a then w.1 else w.1+2) ≠ a
      split <;> omega
  · rw [avoidColumns]
    intro v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    change (if u.1 ≤ a then u.1 else u.1+2) ≠ a+1
    split <;> omega
  · intro z
    unfold newEarly
    rw [List.countP_map, ← he z]
    apply List.countP_congr
    intro x hx
    have hg := (avoidColumns _ _ _).mp hB x hx
    simp [side_mapped_old hg]

/-- All vertices in column zero require even indegree; all others odd. -/
def cliquePattern (v : Vertex) : Bool := v.1 != 0

def CliqueStep (q : Nat) : Prop :=
  ∃ early late, FullOrder q (early ++ late) ∧
    Avoid (side 2) false late ∧ Avoid (side 2) true early ∧ BeforeCounts (side 2) early ∧
    Legal (Adj q) cliquePattern [] (early ++ late)

theorem clique_step {q : Nat} (hq : 4 ≤ q) (h : CliqueStep q) : CliqueStep (q+2) := by
  obtain ⟨early,late,hfull,hA,hB,he,hl⟩ := h
  have hab := repeat_insertion hA hB he
  have hf := extend_full (a := 2) (by omega) hfull
  refine ⟨newEarly 2 early,newLate 2 late,?_,hab.1,hab.2.1,hab.2.2,?_⟩
  · rwa [← extend_split]
  · rw [← extend_split]
    refine torus_insert_step (by omega) (by omega) ?_ ?_ ?_ ?_ hA hB he hl
    · exact fun x hx => (hfull.2 x).mp (List.mem_append_left late hx)
    · exact fun x hx => (hfull.2 x).mp (List.mem_append_right early hx)
    · intro x _
      unfold cliquePattern
      simp only [relocate]
      split
      · rfl
      · simp; omega
    · rintro ⟨b,r⟩
      cases b <;> simp [cliquePattern, relocate]

theorem mem_vertices (q : Nat) (v : Vertex) : v ∈ vertices q ↔ v.1 < q := by
  obtain ⟨i,r⟩ := v
  simp [vertices,List.mem_flatMap,List.mem_map]

theorem baseClique : CliqueStep 5 := by
  obtain ⟨e,t,hh,hA,hB,he⟩ := oddClique_split2
  refine ⟨e,t,?_,hA,hB,he,?_⟩
  · rw [← hh]
    refine ⟨by decide +kernel,?_⟩
    intro v
    have h := oddClique_perm.mem_iff (a := v)
    simpa [residual, mem_vertices] using h
  · rw [← hh]
    exact oddClique_parity

/-- The clique of three even vertices forming an entire column has an
acyclic parity orientation for every odd torus size q≥5. The chosen
column is 0; applying a cyclic column relabeling gives other columns. -/
theorem odd_clique_all (n : Nat) :
    ∃ l, FullOrder (5+2*n) l ∧ Legal (Adj (5+2*n)) cliquePattern [] l := by
  have hs : CliqueStep (5+2*n) := by
    induction n with
    | zero => exact baseClique
    | succ n ih =>
      have h := clique_step (by omega) ih
      rwa [show 5+2*n+2 = 5+2*(n+1) by omega] at h
  obtain ⟨e,t,hfull,_,_,_,hl⟩ := hs
  exact ⟨e++t,hfull,hl⟩

#print axioms odd_clique_all
end ParityOrientation.TorusCoordinates
