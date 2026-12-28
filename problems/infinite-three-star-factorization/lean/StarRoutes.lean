import StarTree

open SimpleGraph Set
open scoped Classical
namespace ThreeStarFactorization
noncomputable section

def Step (u v w : Vertex) : Prop := T.Adj u w ∧ T.dist w v + 1 = T.dist u v

theorem step_exists {u v : Vertex} (h : u ≠ v) : ∃ w, Step u v w := by
  obtain ⟨p,hp⟩ := (tree_connected u v).exists_walk_length_eq_dist
  have hn : ¬p.Nil := by
    intro hh
    exact h (hh.eq)
  have hadj := p.adj_snd hn
  have hle := T.dist_le p.tail
  have hlen := p.length_tail_add_one hn
  have htr := tree_connected.dist_triangle (u := u) (v := p.snd) (w := v)
  rw [dist_eq_one_iff_adj.mpr hadj] at htr
  exact ⟨p.snd,hadj,by omega⟩

theorem step_unique {u v z w : Vertex} (hz : Step u v z) (hw : Step u v w) : z=w := by
  obtain ⟨p,hp⟩ := (tree_connected z v).exists_walk_length_eq_dist
  obtain ⟨q,hq⟩ := (tree_connected w v).exists_walk_length_eq_dist
  have hplen : (p.cons hz.1).length = T.dist u v := by simpa [hp] using hz.2
  have hqlen : (q.cons hw.1).length = T.dist u v := by simpa [hq] using hw.2
  have he : p.cons hz.1 = q.cons hw.1 := Subtype.mk.inj
    ((tree_acyclic.subsingleton_path u v).elim
      ⟨_, (p.cons hz.1).isPath_of_length_eq_dist hplen⟩
      ⟨_, (q.cons hw.1).isPath_of_length_eq_dist hqlen⟩)
  simpa only [Walk.snd_cons] using congrArg Walk.snd he

def toward (u v : Vertex) : Vertex := if h : u≠v then (step_exists h).choose else u

theorem toward_step {u v : Vertex} (h : u≠v) : Step u v (toward u v) := by
  unfold toward
  rw [dite_eq_left h]
  exact (step_exists h).choose_spec

theorem toward_eq {u v w : Vertex} (h : Step u v w) : toward u v = w := by
  have hn : u ≠ v := by
    intro e; subst v; simp [Step] at h
  exact step_unique (toward_step hn) h

theorem away_step {u v w : Vertex} (huv : u ≠ v) (hu : T.Adj u w)
    (hw : w ≠ toward u v) :
    T.dist w v = T.dist u v + 1 ∧ toward w v = u ∧ toward v w = toward v u := by
  have hd : T.dist w v = T.dist u v + 1 := by
    rcases incidence_tree.dist_eq_dist_add_one_of_adj v hu with h | h
    · have hs : Step u v w := ⟨hu,by rw [dist_comm (G := T) (u := w) (v := v), dist_comm (G := T) (u := u) (v := v)]; omega⟩
      exact (hw (toward_eq hs).symm).elim
    · rwa [dist_comm (G := T) (u := w) (v := v),dist_comm (G := T) (u := u) (v := v)]
  have hwu : toward w v = u := toward_eq ⟨hu.symm,hd.symm⟩
  have hvu := toward_step huv.symm
  have hvud := hvu.2
  have htr := tree_connected.dist_triangle (u := toward v u) (v := u) (w := w)
  rw [dist_eq_one_iff_adj.mpr hu] at htr
  have htr' := tree_connected.dist_triangle (u := v) (v := toward v u) (w := w)
  rw [dist_eq_one_iff_adj.mpr hvu.1,dist_comm (G := T) (u := v) (v := w),hd,dist_comm (G := T) (u := u) (v := v)] at htr'
  have he : T.dist (toward v u) w + 1 = T.dist v w := by
    rw [dist_comm (G := T) (u := v) (v := w),hd,dist_comm (G := T) (u := u) (v := v)]
    exact by omega
  exact ⟨hd,hwu,(toward_eq ⟨hvu.1,he⟩)⟩

/-- Taking opposite endpoints of two rows, away from their connecting
path, gives a long pair. Its first and last rows are precisely these rows. -/
def port (r s : Row) : Point :=
  (toward (.inr r) (.inr s)).elim id (fun _ => [])

theorem port_spec {r s : Row} (h : r≠s) :
    toward (.inr r) (.inr s) = .inl (port r s) ∧ port r s ∈ centres r := by
  have hs := toward_step (Sum.inr_injective.ne h : (Sum.inr r : Vertex) ≠ .inr s)
  cases he : toward (.inr r) (.inr s) with
  | inl x =>
      unfold port
      rw [he]
      rw [he] at hs
      exact ⟨rfl,hs.1⟩
  | inr q => exact (row_row_not_adj r q (he ▸ hs.1)).elim

abbrev Away (r s : Row) := {x : Point // x ∈ centres r ∧ x ≠ port r s}

instance (r s : Row) : Fintype (Away r s) := Fintype.ofFinset (p := {x : Point | x ∈ centres r ∧ x ≠ port r s}) ((centres r).erase (port r s)) (by
  intro x; simp [and_comm])

theorem away_card {r s : Row} (h : r≠s) : Fintype.card (Away r s) = 2 := by
  have hc := (port_spec h).2
  rw [Fintype.card_of_subtype ((centres r).erase (port r s)) (by intro x; simp [and_comm])]
  simp [Finset.card_erase_of_mem hc,three_centres]

def awayBool (r s : Row) (h : r≠s) : Away r s ≃ Bool :=
  (Fintype.equivOfCardEq (by rw [away_card h,Fintype.card_bool]))

def nextRow (x : Point) (v : Vertex) : Row :=
  (toward (.inl x) v).elim (fun _ => ([],0,0)) id

theorem nextRow_spec {x : Point} {v : Vertex} (h : (Sum.inl x : Vertex) ≠ v) :
    toward (.inl x) v = .inr (nextRow x v) ∧ x ∈ centres (nextRow x v) := by
  have hs := toward_step h
  cases he : toward (.inl x) v with
  | inr r =>
      unfold nextRow
      rw [he]
      rw [he] at hs
      exact ⟨rfl,hs.1⟩
  | inl y => exact (point_point_not_adj x y (he ▸ hs.1)).elim

theorem away_not_in_other {r s : Row} (h : r≠s) (a : Away r s) : a.val ∉ centres s := by
  have htr := away_step (Sum.inr_injective.ne h) (row_point_adj _ _ |>.mpr a.property.1)
    (by rw [(port_spec h).1]; exact Sum.inl_injective.ne a.property.2)
  intro ha
  have hd : T.dist (.inl a.val) (.inr s) = 1 := dist_eq_one_iff_adj.mpr (point_row_adj _ _ |>.mpr ha)
  have hr : 0 < T.dist (.inr r) (.inr s) := tree_connected.pos_dist_of_ne (Sum.inr_injective.ne h)
  omega

theorem two_away_route {r s : Row} (h : r≠s) (a : Away r s) (b : Away s r) :
    a.val ≠ b.val ∧ (∀ q : Row, ¬(a.val ∈ centres q ∧ b.val ∈ centres q)) ∧
    nextRow a.val (.inl b.val) = r ∧ nextRow b.val (.inl a.val) = s := by
  let ra : Vertex := .inr r
  let sb : Vertex := .inr s
  let av : Vertex := .inl a.val
  let bv : Vertex := .inl b.val
  have hrs : ra≠sb := Sum.inr_injective.ne h
  have ha := away_step hrs (row_point_adj _ _ |>.mpr a.property.1)
    (by rw [(port_spec h).1]; exact Sum.inl_injective.ne a.property.2)
  have hba : bv ≠ toward sb av := by
    rw [ha.2.2]
    rw [(port_spec h.symm).1]
    exact Sum.inl_injective.ne b.property.2
  have hsa : sb ≠ av := by simp [sb,av]
  have hab := away_step hsa (row_point_adj _ _ |>.mpr b.property.1) hba
  have hd : T.dist av bv = T.dist ra sb+2 := by
    rw [dist_comm (G := T) (u := av) (v := bv),hab.1,dist_comm (G := T) (u := sb) (v := av),ha.1]
  have hpos : 0 < T.dist ra sb := tree_connected.pos_dist_of_ne hrs
  have hne : a.val ≠ b.val := by
    intro he; have hz : T.dist av bv=0 := by simp [av,bv,he]
    omega
  refine ⟨hne,?_,?_,?_⟩
  · intro q hq
    have h1 : T.dist av (.inr q) = 1 := dist_eq_one_iff_adj.mpr (point_row_adj _ _ |>.mpr hq.1)
    have h2 : T.dist (.inr q) bv = 1 := dist_eq_one_iff_adj.mpr (row_point_adj _ _ |>.mpr hq.2)
    have ht := tree_connected.dist_triangle (u:=av) (v:=.inr q) (w:=bv)
    omega
  · unfold nextRow
    rw [hab.2.2,ha.2.1]
    rfl
  · unfold nextRow
    rw [hab.2.1]
    rfl

#print axioms step_unique
#print axioms two_away_route
end
end ThreeStarFactorization
