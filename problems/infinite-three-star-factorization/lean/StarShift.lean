import StarMultiplicity

open SimpleGraph Set
open scoped Sym2 Classical
namespace ThreeStarFactorization
noncomputable section

instance : Countable (Sym2 Point) := Sym2.mk_surjective.countable

def shortCode : ShortEdge ↪ ℕ := (nonempty_embedding_nat ShortEdge).some

def ends (e : ShortEdge) : Point × Point := (Sym2.mk_surjective e.val.val).choose

def fixed (e : ShortEdge) : Point := (ends e).1

def start (e : ShortEdge) : Point := (ends e).2

theorem ends_pair (e : ShortEdge) : s(start e,fixed e) = e.val.val :=
  Sym2.eq_swap.trans (Sym2.mk_surjective e.val.val).choose_spec

theorem start_ne_fixed (e : ShortEdge) : start e ≠ fixed e := by
  intro h
  apply e.val.property
  rw [← ends_pair e,Sym2.mk_isDiag_iff]
  exact h

abbrev State (e : ShortEdge) := {x : Point // x ≠ fixed e}

def startState (e : ShortEdge) : State e := ⟨start e,start_ne_fixed e⟩

/-- Choose a child row of the assigned colour, away from the fixed leaf.
Its last index is different from the forbidden row's last index. -/
def rayRow (e : ShortEdge) (x : State e) : Row :=
  rowAt x.val (shortCode e) ((nextRow x.val (.inl (fixed e))).2.2+1)

theorem rayRow_mem (e : ShortEdge) (x : State e) : x.val ∈ centres (rayRow e x) := rowAt_incident _ _ _

theorem rayRow_ne_next (e : ShortEdge) (x : State e) : rayRow e x ≠ nextRow x.val (.inl (fixed e)) := by
  intro he; have hh := congrArg (fun r : Row => r.2.2) he
  change (nextRow x.val (.inl (fixed e))).2.2+1 = _ at hh
  omega

theorem rayRow_route (e : ShortEdge) (x : State e) :
    T.dist (.inr (rayRow e x)) (.inl (fixed e)) = T.dist (.inl x.val) (.inl (fixed e))+1 := by
  have h := away_step (Sum.inl_injective.ne x.property) ((point_row_adj _ _).mpr (rayRow_mem e x))
    (by rw [(nextRow_spec (Sum.inl_injective.ne x.property)).1]; exact Sum.inr_injective.ne (rayRow_ne_next e x))
  exact h.1

theorem fixed_not_rayRow (e : ShortEdge) (x : State e) : fixed e ∉ centres (rayRow e x) := by
  intro h
  have hd : T.dist (.inr (rayRow e x)) (.inl (fixed e))=1 := dist_eq_one_iff_adj.mpr ((row_point_adj _ _).mpr h)
  have hp := tree_connected.pos_dist_of_ne (Sum.inl_injective.ne x.property : (Sum.inl x.val : Vertex) ≠ .inl (fixed e))
  have hr := rayRow_route e x
  omega

def rayAt (e : ShortEdge) (x : State e) : Demand := ⟨(rayRow e x,fixed e),fixed_not_rayRow e x⟩

def advance (e : ShortEdge) (x : State e) : State e := ⟨centre (rayAt e x),centre_ne_leaf _⟩

def state (e : ShortEdge) : ℕ → State e
  | 0 => startState e
  | n+1 => advance e (state e n)

theorem advance_distance (e : ShortEdge) (x : State e) :
    T.dist (.inl (advance e x).val) (.inl (fixed e)) = T.dist (.inl x.val) (.inl (fixed e))+2 := by
  have h := centre_moves_away (rayAt e x)
  change T.dist (.inl (advance e x).val) (.inl (fixed e)) =
    T.dist (.inr (rayRow e x)) (.inl (fixed e))+1 at h
  rw [h,rayRow_route]

theorem state_distance (e : ShortEdge) (n : ℕ) :
    T.dist (.inl (state e n).val) (.inl (fixed e)) = T.dist (.inl (start e)) (.inl (fixed e))+2*n := by
  induction n with
  | zero => simp [state,startState]
  | succ n ih => rw [state,advance_distance,ih]; omega

def rayDemand (p : ShortEdge × ℕ) : Demand := rayAt p.1 (state p.1 p.2)

theorem ray_colour (p : ShortEdge × ℕ) : (rayDemand p).val.1.2.1 = shortCode p.1 := rfl

theorem ray_distance (p : ShortEdge × ℕ) : T.dist (.inr (rayDemand p).val.1) (.inl (fixed p.1)) =
    T.dist (.inl (start p.1)) (.inl (fixed p.1))+2*p.2+1 := by
  change T.dist (.inr (rayRow p.1 (state p.1 p.2))) (.inl (fixed p.1)) = _
  rw [rayRow_route,state_distance]

/-- The rays use different rows, even across different short edges. -/
theorem ray_rows_injective : Function.Injective (fun p : ShortEdge × ℕ => (rayDemand p).val.1) := by
  rintro ⟨e,n⟩ ⟨e',m⟩ he
  have hc := congrArg (fun r : Row => r.2.1) he
  change shortCode e = shortCode e' at hc
  have hee := shortCode.injective hc
  subst e'
  have h := congrArg (fun r : Row => T.dist (.inr r) (.inl (fixed e))) he
  change T.dist (.inr (rayDemand (e,n)).val.1) (.inl (fixed e)) =
    T.dist (.inr (rayDemand (e,m)).val.1) (.inl (fixed e)) at h
  have h1 := ray_distance (e,n)
  have h2 := ray_distance (e,m)
  change T.dist (.inr (rayDemand (e,n)).val.1) (.inl (fixed e)) =
    T.dist (.inl (start e)) (.inl (fixed e))+2*n+1 at h1
  change T.dist (.inr (rayDemand (e,m)).val.1) (.inl (fixed e)) =
    T.dist (.inl (start e)) (.inl (fixed e))+2*m+1 at h2
  exact Prod.ext rfl (by omega)

theorem ray_injective : Function.Injective rayDemand := fun _ _ h =>
  ray_rows_injective (congrArg (fun d : Demand => d.val.1) h)

def rayNew (p : ShortEdge × ℕ) : Edge :=
  ⟨s((state p.1 p.2).val,fixed p.1),Sym2.mk_isDiag_iff.not.mpr (state p.1 p.2).property⟩

theorem rayNew_zero (e : ShortEdge) : rayNew (e,0) = e.val := Subtype.ext (ends_pair e)

theorem rayNew_succ (e : ShortEdge) (n : ℕ) : rayNew (e,n+1) = (A0 (rayDemand (e,n))).val := rfl

def Selected (d : Demand) : Prop := ∃ p, rayDemand p = d

def newCentre (d : Demand) : Point :=
  if h : Selected d then (state h.choose.1 h.choose.2).val else centre d

theorem newCentre_at_ray (p : ShortEdge × ℕ) : newCentre (rayDemand p) = (state p.1 p.2).val := by
  have h : Selected (rayDemand p) := ⟨p,rfl⟩
  unfold newCentre
  rw [dite_eq_left h,ray_injective h.choose_spec]

theorem unchanged_newCentre {d : Demand} (hd : ¬ Selected d) : newCentre d = centre d := by simp [newCentre,hd]

theorem newCentre_mem (d : Demand) : newCentre d ∈ centres d.val.1 := by
  by_cases h : Selected d
  · obtain ⟨p,rfl⟩ := h
    rw [newCentre_at_ray]
    exact rayRow_mem _ _
  · rw [unchanged_newCentre h]
    exact centre_mem _

theorem newCentre_ne_leaf (d : Demand) : newCentre d ≠ d.val.2 := fun h =>
  d.property (h ▸ newCentre_mem d)

def A1 (d : Demand) : Edge := ⟨s(newCentre d,d.val.2),Sym2.mk_isDiag_iff.not.mpr (newCentre_ne_leaf d)⟩

theorem A1_at_ray (p : ShortEdge × ℕ) : A1 (rayDemand p) = rayNew p := by
  apply Subtype.ext
  change s(newCentre (rayDemand p),(rayDemand p).val.2) = _
  rw [newCentre_at_ray]; rfl

theorem A1_unchanged {d : Demand} (h : ¬Selected d) : A1 d = (A0 d).val := by
  apply Subtype.ext
  change s(newCentre d,d.val.2) = s(centre d,d.val.2)
  rw [unchanged_newCentre h]

theorem old_not_short (d : Demand) : ¬ IsShort (A0 d).val.val := (A0 d).property

theorem A0_edge_injective : Function.Injective (fun d : Demand => (A0 d).val) :=
  fun _ _ h => A0_injective (Subtype.ext h)

theorem rayNew_injective : Function.Injective rayNew := by
  rintro ⟨e,n⟩ ⟨g,m⟩ h
  cases n <;> cases m
  · rw [rayNew_zero,rayNew_zero] at h
    exact Prod.ext (Subtype.ext h) rfl
  · rw [rayNew_zero,rayNew_succ] at h
    exact (old_not_short _ (h ▸ e.property)).elim
  · rw [rayNew_succ,rayNew_zero] at h
    exact (old_not_short _ (h.symm ▸ g.property)).elim
  · rw [rayNew_succ,rayNew_succ] at h
    have he := ray_injective (A0_edge_injective h)
    have hp := Prod.mk.inj he
    exact Prod.ext hp.1 (congrArg Nat.succ hp.2)

theorem A1_injective : Function.Injective A1 := by
  intro d e he
  by_cases hd : Selected d
  · obtain ⟨p,rfl⟩ := hd
    by_cases hh : Selected e
    · obtain ⟨q,rfl⟩ := hh
      rw [A1_at_ray,A1_at_ray] at he
      rw [rayNew_injective he]
    · rw [A1_at_ray,A1_unchanged hh] at he
      rcases p with ⟨f,n⟩
      cases n with
      | zero =>
          rw [rayNew_zero] at he
          exact (old_not_short e (he ▸ f.property)).elim
      | succ n =>
          rw [rayNew_succ] at he
          exact (hh ⟨(f,n),A0_edge_injective he⟩).elim
  · by_cases hh : Selected e
    · obtain ⟨q,rfl⟩ := hh
      rw [A1_unchanged hd,A1_at_ray] at he
      rcases q with ⟨f,n⟩
      cases n with
      | zero =>
          rw [rayNew_zero] at he
          exact (old_not_short d (he.symm ▸ f.property)).elim
      | succ n =>
          rw [rayNew_succ] at he
          exact (hd ⟨(f,n),(A0_edge_injective he).symm⟩).elim
    · rw [A1_unchanged hd,A1_unchanged hh] at he
      exact A0_edge_injective he

theorem A1_surjective : Function.Surjective A1 := by
  intro e
  by_cases h : IsShort e.val
  · let f : ShortEdge := ⟨e,h⟩
    exact ⟨rayDemand (f,0),(A1_at_ray _).trans (rayNew_zero f)⟩
  · obtain ⟨d,hd⟩ := A0_surjective ⟨e,h⟩
    have hh : (A0 d).val = e := congrArg Subtype.val hd
    by_cases hs : Selected d
    · obtain ⟨⟨f,n⟩,rfl⟩ := hs
      exact ⟨rayDemand (f,n+1),(A1_at_ray _).trans ((rayNew_succ f n).trans hh)⟩
    · exact ⟨d,(A1_unchanged hs).trans hh⟩

theorem selected_unique_per_row {d e : Demand} (hd : Selected d) (he : Selected e) (hr : d.val.1=e.val.1) : d=e := by
  obtain ⟨p,rfl⟩ := hd
  obtain ⟨q,rfl⟩ := he
  rw [ray_rows_injective hr]

theorem selected_finite_per_row (r : Row) : {d : Demand | d.val.1=r ∧ Selected d}.Finite := by
  by_cases h : ∃ d : Demand, d.val.1=r ∧ Selected d
  · obtain ⟨d,hr,hd⟩ := h
    apply (Set.finite_singleton d).subset
    intro e he
    exact Set.mem_singleton_iff.mpr (selected_unique_per_row he.2 hd (he.1.trans hr.symm))
  · have he : {d : Demand | d.val.1=r ∧ Selected d} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun d hd => h ⟨d,hd⟩)
    rw [he]; exact Set.finite_empty

theorem infinite_new_leaves (r : Row) (a : Point) (ha : a ∈ centres r) :
    {d : Demand | d.val.1=r ∧ newCentre d=a}.Infinite := by
  have h := (infinitely_many_old_leaves r a ha).sdiff (selected_finite_per_row r)
  apply h.mono
  intro d hd
  obtain ⟨ho,hn⟩ := hd
  have hs : ¬Selected d := fun hs => hn ⟨ho.1,hs⟩
  exact ⟨ho.1,(unchanged_newCentre hs).trans ho.2⟩

#print axioms A1_injective
#print axioms A1_surjective
#print axioms infinite_new_leaves
end
end ThreeStarFactorization
