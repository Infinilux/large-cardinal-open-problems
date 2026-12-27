import GridFanLowerBound

namespace PlanarScramble.GridFan.Padding

/-- Base vertices followed by p new degree-one vertices attached to the hub. -/
abbrev PVertex (k p : Nat) := Vertex k ⊕ Fin p

/-- Base edges followed by the p new leaf edges, with hub last. -/
abbrev PEdge (k p : Nat) := Edge k ⊕ Fin p

def pSrc : PEdge k p → PVertex k p
  | .inl e => .inl e.src
  | .inr t => .inr t

def pDst : PEdge k p → PVertex k p
  | .inl e => .inl e.dst
  | .inr _ => .inl .hub

theorem padded_no_loops (e : PEdge k p) : pSrc e ≠ pDst e := by
  cases e with
  | inl e =>
    intro h
    have h' := Sum.inl.inj h
    exact no_loops e.src ⟨e, .inl ⟨rfl, h'.symm⟩⟩
  | inr t => simp [pSrc, pDst]

theorem padded_edge_unique {e f : PEdge k p}
    (h : (pSrc e = pSrc f ∧ pDst e = pDst f) ∨ (pSrc e = pDst f ∧ pDst e = pSrc f)) : e = f := by
  rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;>
    cases e <;> cases f <;> simp [pSrc, pDst] at hs hd ⊢
  all_goals first | assumption | exact edge_unique (.inl ⟨hs, hd⟩) | exact edge_unique (.inr ⟨hs, hd⟩)

def pVertices (k p : Nat) : List (PVertex k p) :=
  (vertices k).map Sum.inl ++ (List.finRange p).map Sum.inr

theorem vertices_padded (k p : Nat) :
    (pVertices k p).Nodup ∧ (∀ v : PVertex k p, v ∈ pVertices k p) ∧
    (pVertices k p).length = 2*k^3+1+p := by
  refine ⟨?_, ?_, by simp [pVertices, vertices_length]⟩
  · refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun h h' => h (Sum.inl.inj h')) (vertices_nodup k))
    · exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun h h' => h (Sum.inr.inj h')) (List.nodup_finRange p))
    · intro v hv w hw h
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hw
      cases h
  · intro v
    cases v with
    | inl u =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨u, vertices_exhaustive u, rfl⟩)
    | inr t =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩)

def basePart : α ⊕ β → Option α
  | .inl a => some a
  | .inr _ => none

/-- An original egg has exactly the original base vertices after padding. -/
def eggPoints (E : Egg k q) : PVertex k p → Prop
  | .inl v => E.points v
  | .inr _ => False

inductive PWithin (S : PVertex k p → Prop) : PVertex k p → PVertex k p → Prop
  | refl {u} : S u → PWithin S u u
  | forward (e : PEdge k p) {u} : PWithin S u (pSrc e) → S (pDst e) → PWithin S u (pDst e)
  | backward (e : PEdge k p) {u} : PWithin S u (pDst e) → S (pSrc e) → PWithin S u (pSrc e)

theorem egg_connected_padded (E : Egg k q) {u v : PVertex k p}
    (hu : eggPoints E u) (hv : eggPoints E v) : PWithin (eggPoints E) u v := by
  cases u with
  | inr a => exact False.elim hu
  | inl a =>
    cases v with
    | inr b => exact False.elim hv
    | inl b =>
      have h := E.connected a b hu hv
      clear hu hv
      induction h with
      | refl hp => exact .refl hp
      | tail _ ha hp ih =>
        obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ha
        · exact .forward (.inl e) ih hp
        · exact .backward (.inl e) ih hp

theorem egg_nonempty_padded (E : Egg k q) (hq : 0 < q) : ∃ v : PVertex k p, eggPoints E v := by
  have he : 0 < E.cols.length := Nat.lt_of_lt_of_le hq E.card
  cases h : E.cols with
  | nil => simp [h] at he
  | cons c cs =>
    have hc : c ∈ E.cols := by rw [h]; exact List.mem_cons_self
    exact ⟨.inl (.grid E.block (top c) c), E.top_present c hc⟩

inductive PReach (D : List (PEdge k p)) : PVertex k p → PVertex k p → Prop
  | refl (u) : PReach D u u
  | forward (e : PEdge k p) {u} : PReach D u (pSrc e) → e ∉ D → PReach D u (pDst e)
  | backward (e : PEdge k p) {u} : PReach D u (pDst e) → e ∉ D → PReach D u (pSrc e)

theorem lift_base_reach (D : List (PEdge k p)) (h : Reach (D.filterMap basePart) u v) :
    PReach D (.inl u) (.inl v) := by
  have hr (e : Edge k) (he : e ∉ D.filterMap basePart) : Sum.inl e ∉ D :=
    fun h => he (List.mem_filterMap.mpr ⟨.inl e, h, rfl⟩)
  induction h with
  | refl u => exact .refl _
  | forward e _ he ih => exact .forward (.inl e) ih (hr e he)
  | backward e _ he ih => exact .backward (.inl e) ih (hr e he)

theorem padded_hitting_lower (H : List (PVertex k p)) (hhalf : 2*q ≤ k+1)
    (hit : ∀ E : Egg k q, ∃ v, v ∈ H ∧ eggPoints E v) : k*q ≤ H.length := by
  apply Nat.le_trans _ (List.length_filterMap_le basePart H)
  apply hitting_lower _ hhalf
  intro E
  obtain ⟨v, hm, he⟩ := hit E
  cases v with
  | inr t => exact False.elim he
  | inl v => exact ⟨v, List.mem_filterMap.mpr ⟨.inl v, hm, rfl⟩, he⟩

theorem padded_cut_lower (E F : Egg k q) (D : List (PEdge k p))
    (sep : ∀ u v, eggPoints E u → eggPoints F v → ¬ PReach D u v) : k*q ≤ D.length := by
  apply Nat.le_trans _ (List.length_filterMap_le basePart D)
  apply deletion_lower E F
  intro u v hu hv hr
  exact sep (.inl u) (.inl v) hu hv (lift_base_reach D hr)

def threshold (k : Nat) : Nat := 2*k^3+1

theorem threshold_step (k : Nat) : threshold k < threshold (k+1) := by
  unfold threshold
  have hp : k^3 < (k+1)^3 := Nat.pow_lt_pow_left (by omega) (by decide)
  omega

/-- Choose k by exact cubic thresholds, without any rounding assumptions. -/
theorem exists_grid_dimension (N : Nat) (hn : 17 ≤ N) :
    ∃ k, 2 ≤ k ∧ threshold k ≤ N ∧ N < threshold (k+1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hN : 17 ≤ N
    · obtain ⟨k, hk, hl, hu⟩ := ih hN
      by_cases hh : N+1 < threshold (k+1)
      · exact ⟨k, hk, by omega, hh⟩
      · have he : N+1 = threshold (k+1) := by omega
        have ht := threshold_step (k+1)
        exact ⟨k+1, by omega, by omega, by omega⟩
    · have he : N+1 = 17 := by omega
      rw [he]
      exact ⟨2, by decide, by decide, by decide⟩

/-- An integer reformulation of the uniform asymptotic lower bound:
the guaranteed order (M) obeys (N² ≤ 365 M³). -/
theorem explicit_order_bound (k N : Nat) (hk : 2 ≤ k)
    (hu : N < threshold (k+1)) : N^2 ≤ 365 * (k*((k+1)/2))^3 := by
  let M := k*((k+1)/2)
  have hN : N ≤ 2*(k+1)^3 := by unfold threshold at hu; omega
  have h₁ : 4*N ≤ 27*k^3 := calc
    4*N ≤ 4*(2*(k+1)^3) := Nat.mul_le_mul_left _ hN
    _ = (2*(k+1))^3 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    _ ≤ (3*k)^3 := Nat.pow_le_pow_left (by omega) _
    _ = 27*k^3 := by rw [Nat.mul_pow]
  have h₂ : k^2 ≤ 2*M := by
    have hq : k ≤ 2*((k+1)/2) := by omega
    have h := Nat.mul_le_mul_left k hq
    simpa [M, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_assoc] using h
  have hcross : 16*N^2 ≤ 5840*M^3 := calc
    16*N^2 = (4*N)^2 := by rw [Nat.mul_pow]
    _ ≤ (27*k^3)^2 := Nat.pow_le_pow_left h₁ 2
    _ = 729*(k^2)^3 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ 729*(2*M)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 3)
    _ = 5832*M^3 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    _ ≤ 5840*M^3 := Nat.mul_le_mul_right _ (by decide)
  apply Nat.le_of_mul_le_mul_left (c := 16) _ (by decide)
  rw [← Nat.mul_assoc]
  exact hcross

theorem lower_bound_all_sizes (N : Nat) (hn : 17 ≤ N) :
    ∃ k p, 2 ≤ k ∧
      ((pVertices k p).Nodup ∧ (∀ v : PVertex k p, v ∈ pVertices k p) ∧
        (pVertices k p).length = N) ∧
      let q := (k+1)/2
      N^2 ≤ 365*(k*q)^3 ∧
      (∀ H : List (PVertex k p),
        (∀ E : Egg k q, ∃ v, v ∈ H ∧ eggPoints E v) → k*q ≤ H.length) ∧
      (∀ (E F : Egg k q) (D : List (PEdge k p)),
        (∀ u v, eggPoints E u → eggPoints F v → ¬ PReach D u v) → k*q ≤ D.length) := by
  obtain ⟨k, hk, hl, hu⟩ := exists_grid_dimension N hn
  let p := N - threshold k
  refine ⟨k, p, hk, ?_, explicit_order_bound k N hk hu, ?_, ?_⟩
  · obtain ⟨ha, hb, hc⟩ := vertices_padded k p
    exact ⟨ha, hb, hc.trans (Nat.add_sub_of_le hl)⟩
  · intro H h
    exact padded_hitting_lower H (by omega) h
  · exact padded_cut_lower

#print axioms lower_bound_all_sizes
#print axioms egg_connected_padded
#print axioms padded_edge_unique

end PlanarScramble.GridFan.Padding
