import StarLong

open SimpleGraph Set
open scoped Classical Sym2
namespace ThreeStarFactorization
noncomputable section

theorem row_port_of_common {r s : Row} (h : r≠s) {u : Point}
    (hr : u ∈ centres r) (hs : u ∈ centres s) : port r s = u := by
  have hne : (Sum.inr r : Vertex) ≠ .inr s := Sum.inr_injective.ne h
  have hlt := (tree_connected (.inr r) (.inr s)).one_lt_dist_of_ne_of_not_adj hne (row_row_not_adj _ _)
  have h1 : T.dist (.inr r) (.inl u) = 1 := dist_eq_one_iff_adj.mpr ((row_point_adj _ _).mpr hr)
  have h2 : T.dist (.inl u) (.inr s) = 1 := dist_eq_one_iff_adj.mpr ((point_row_adj _ _).mpr hs)
  have hle := tree_connected.dist_triangle (u:=.inr r) (v:=.inl u) (w:=.inr s)
  have he : toward (.inr r) (.inr s) = .inl u := toward_eq ⟨(row_point_adj _ _).mpr hr,by omega⟩
  exact Sum.inl_injective ((port_spec h).1.symm.trans he)

theorem chooseCentre_surjective (r s : Row) (h : r≠s) : Function.Surjective (chooseCentre r s h) := by
  intro a
  let b := (awayBool s r h.symm).symm
      (if rowCode r < rowCode s then awayBool r s h a else !(awayBool r s h a))
  refine ⟨b,?_⟩
  apply (awayBool r s h).injective
  by_cases hl : rowCode r < rowCode s <;> simp [chooseCentre,b,hl]

theorem has_other_centre {r : Row} {a : Point} (_ha : a ∈ centres r) : ∃ x ∈ centres r, x ≠ a := by
  by_contra! hn
  have hsub : centres r ⊆ {a} := fun x hx => Finset.mem_singleton.mpr (hn x hx)
  have hl := Finset.card_le_card hsub
  rw [three_centres,Finset.card_singleton] at hl
  omega

theorem infinitely_many_old_leaves (r : Row) (a : Point) (ha : a ∈ centres r) :
    {d : Demand | d.val.1=r ∧ centre d=a}.Infinite := by
  obtain ⟨u,hu,hua⟩ := has_other_centre ha
  let s (n : ℕ) : Row := rowAt u 0 (r.2.2+n+1)
  have hs (n : ℕ) : r ≠ s n := by
    intro h; have hh := congrArg (fun t : Row => t.2.2) h
    change r.2.2 = r.2.2+n+1 at hh; omega
  let A (n : ℕ) : Away r (s n) := ⟨a,ha,by rw [row_port_of_common (hs n) hu (rowAt_incident _ _ _)]; exact hua.symm⟩
  let b (n : ℕ) : Away (s n) r := (chooseCentre_surjective _ _ (hs n) (A n)).choose
  let f (n : ℕ) : Demand := mkDemand r (s n) (hs n) (b n)
  have hf (n : ℕ) : centre (f n) = a := by
    change centre (mkDemand r (s n) (hs n) (b n)) = a
    rw [mkDemand_centre,(chooseCentre_surjective _ _ (hs n) (A n)).choose_spec]
  have hlast (n : ℕ) : lastRow (f n) = s n := mkDemand_last _ _ _ _
  have hinj : Function.Injective f := by
    intro n m h
    have he := congrArg lastRow h
    rw [hlast,hlast] at he
    have hh := congrArg (fun t : Row => t.2.2) he
    change r.2.2+n+1 = r.2.2+m+1 at hh; omega
  exact ((Set.infinite_range_iff hinj).mpr inferInstance).mono (by rintro d ⟨n,rfl⟩; exact ⟨rfl,hf n⟩)

/-- A row farther along a path from the fixed leaf has the indicated
near port. This is the second route property required for short shifts. -/
theorem port_of_last (d : Demand) : toward (.inr d.val.1) (.inl d.val.2) = .inl (port d.val.1 (lastRow d)) := by
  have hs := nextRow_spec (x:=d.val.2) (v:=.inr d.val.1) (by simp)
  have hstep := (toward_step (u:=.inl d.val.2) (v:=.inr d.val.1) (by simp)).2
  rw [hs.1] at hstep
  change T.dist (.inr (lastRow d)) (.inr d.val.1)+1 = T.dist (.inl d.val.2) (.inr d.val.1) at hstep
  have hne : (Sum.inl d.val.2 : Vertex) ≠ toward (.inr (lastRow d)) (.inr d.val.1) := by
    rw [(port_spec (last_ne d).symm).1]
    exact Sum.inl_injective.ne (leafAway d).property.2
  have haway := away_step (Sum.inr_injective.ne (last_ne d).symm)
    ((row_point_adj _ _).mpr (leafAway d).property.1) hne
  exact haway.2.2.trans (port_spec (last_ne d)).1

theorem centre_moves_away (d : Demand) :
    T.dist (.inl (centre d)) (.inl d.val.2) = T.dist (.inr d.val.1) (.inl d.val.2)+1 := by
  have he := away_step (u:=.inr d.val.1) (v:=.inl d.val.2) (w:=.inl (centre d))
    (by simp) ((row_point_adj _ _).mpr (centre_mem d))
    (by rw [port_of_last d]; exact Sum.inl_injective.ne (centre_ne_port d))
  exact he.1

#print axioms infinitely_many_old_leaves
#print axioms centre_moves_away
end
end ThreeStarFactorization
