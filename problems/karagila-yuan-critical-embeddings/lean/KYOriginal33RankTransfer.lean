import KYFiniteRowObstruction

/-!
Transport used by the rank-segment version of the selector-orbit obstruction.
For transitive source and target sets, the finite row tests transfer along an
elementary map between their induced relations. No whole-universe extension
of the map is used.
-/
namespace KYGroundModel.FiniteRowTransfer
open KaragilaYuan.InternalLos GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 650000

universe u
variable {A : Type u} {R : A → A → Prop} {D N : A → Prop}

theorem edge_mem_coordinates (hD : Transitive R D) {f a b : A} (hf : D f)
    (h : Edge R f a b) : D a ∧ D b := by
  obtain ⟨p,hp,hpair⟩ := h
  exact pair_members hD (hD hp hf) hpair

theorem choice_in_transitive_iff (hD : Transitive R D) (d w : Subtype D) :
    Choice (On R) d w ↔ Choice R d.val w.val := by
  constructor
  · rintro ⟨entries,total,uniq⟩
    refine ⟨?_,?_,?_⟩
    · intro p hp
      let p' : Subtype D := ⟨p,hD hp w.property⟩
      obtain ⟨i,b,y,hi,hb,hy⟩ := entries p' hp
      exact ⟨i.val,b.val,y.val,(pair_subtype_iff hD p' i y).1 hi,
        (edge_subtype_iff hD d i b).1 hb,hy⟩
    · intro i b hb
      obtain ⟨hi,hBD⟩ := edge_mem_coordinates hD d.property hb
      let i' : Subtype D := ⟨i,hi⟩
      let b' : Subtype D := ⟨b,hBD⟩
      obtain ⟨y,hy,hEy⟩ := total i' b' ((edge_subtype_iff hD d i' b').2 hb)
      exact ⟨y.val,hy,(edge_subtype_iff hD w i' y).1 hEy⟩
    · intro i x y hx hy
      obtain ⟨hi,hXD⟩ := edge_mem_coordinates hD w.property hx
      have hYD := (edge_mem_coordinates hD w.property hy).2
      exact congrArg Subtype.val (uniq ⟨i,hi⟩ ⟨x,hXD⟩ ⟨y,hYD⟩
        ((edge_subtype_iff hD w ⟨i,hi⟩ ⟨x,hXD⟩).2 hx)
        ((edge_subtype_iff hD w ⟨i,hi⟩ ⟨y,hYD⟩).2 hy))
  · rintro ⟨entries,total,uniq⟩
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨i,b,y,hi,hb,hy⟩ := entries p.val hp
      obtain ⟨hID,hYD⟩ := pair_members hD p.property hi
      have hBD := (edge_mem_coordinates hD d.property hb).2
      let i' : Subtype D := ⟨i,hID⟩
      let b' : Subtype D := ⟨b,hBD⟩
      let y' : Subtype D := ⟨y,hYD⟩
      exact ⟨i',b',y',(pair_subtype_iff hD p i' y').2 hi,
        (edge_subtype_iff hD d i' b').2 hb,hy⟩
    · intro i b hb
      obtain ⟨y,hy,hEy⟩ := total i.val b.val ((edge_subtype_iff hD d i b).1 hb)
      let y' : Subtype D := ⟨y,hD hy b.property⟩
      exact ⟨y',hy,(edge_subtype_iff hD w i y').2 hEy⟩
    · intro i x y hx hy
      exact Subtype.ext (uniq i.val x.val y.val ((edge_subtype_iff hD w i x).1 hx)
        ((edge_subtype_iff hD w i y).1 hy))

theorem test_restrict_to_transitive (hD : Transitive R D) (t : Test)
    (ρ : Fin t.arity → Subtype D) (h : t.holds R (Subtype.val ∘ ρ)) :
    t.holds (On R) ρ := by
  cases t with
  | mem => exact h
  | ordinal =>
    exact ⟨fun x y hx hy => h.1 x.val y.val hx hy,
      fun x y hx hy => (h.2 x.val y.val hx hy).imp id (fun e => e.imp Subtype.ext id)⟩
  | subset => exact fun x hx => h x.val hx
  | cofinal =>
    intro x hx
    obtain ⟨y,hy,hxy⟩ := h x.val hx
    exact ⟨⟨y,hD hy (ρ 0).property⟩,hy,hxy.imp id Subtype.ext⟩
  | functional =>
    intro i x y hx hy
    exact Subtype.ext (h i.val x.val y.val
      ((edge_subtype_iff hD (ρ 0) i x).1 hx) ((edge_subtype_iff hD (ρ 0) i y).1 hy))
  | rows =>
    intro x hx
    obtain ⟨d,hd,hDom,hFun,hNo⟩ := h x.val hx
    let d' : Subtype D := ⟨d,(edge_mem_coordinates hD (ρ 1).property hd).2⟩
    refine ⟨d',(edge_subtype_iff hD (ρ 1) x d').2 hd,?_,?_,?_⟩
    · intro i b hb
      exact hDom i.val b.val ((edge_subtype_iff hD d' i b).1 hb)
    · intro n i j hi hj
      exact Subtype.ext (hFun n.val i.val j.val ((edge_subtype_iff hD d' n i).1 hi)
        ((edge_subtype_iff hD d' n j).1 hj))
    · rintro ⟨w,hw⟩
      exact hNo ⟨w.val,(choice_in_transitive_iff hD d' w).1 hw⟩
  | selector =>
    intro x hx
    obtain ⟨d,b,y,hd,hb,hy,h⟩ := h x.val hx
    let d' : Subtype D := ⟨d,(edge_mem_coordinates hD (ρ 1).property hd).2⟩
    let b' : Subtype D := ⟨b,(edge_mem_coordinates hD d'.property hb).2⟩
    let y' : Subtype D := ⟨y,hD h b'.property⟩
    exact ⟨d',b',y',(edge_subtype_iff hD (ρ 1) x d').2 hd,
      (edge_subtype_iff hD d' (ρ 3) b').2 hb,(edge_subtype_iff hD (ρ 2) x y').2 hy,h⟩
  | tail =>
    intro i hi hb
    obtain ⟨y,hy,hy'⟩ := h i.val hi (hb.imp id (congrArg Subtype.val))
    let y' : Subtype D := ⟨y,(edge_mem_coordinates hD (ρ 0).property hy).2⟩
    exact ⟨y',(edge_subtype_iff hD (ρ 0) i y').2 hy,(edge_subtype_iff hD (ρ 1) i y').2 hy'⟩

theorem rank_transfer (hD : Transitive R D) {e : Subtype D → Subtype N}
    (hE : Preserves (On R) (On R) e) (t : Test) (ρ : Fin t.arity → Subtype D)
    (h : t.holds R (Subtype.val ∘ ρ)) :
    t.holds (On R) (e ∘ ρ) :=
  transfer hE t ρ (test_restrict_to_transitive hD t ρ h)

#print axioms test_restrict_to_transitive
#print axioms rank_transfer
end KYGroundModel.FiniteRowTransfer
