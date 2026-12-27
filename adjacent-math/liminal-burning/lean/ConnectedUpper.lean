import LiminalSemantics

namespace LiminalBurning

variable {V : Type u}

inductive Reach (G : Graph V) (root : V) : V → Prop where
  | refl : Reach G root root
  | step {u v} : Reach G root u → G.adj u v → Reach G root v

def Connected (G : Graph V) : Prop := ∀ x y, Reach G x y

theorem connected_cut (G : Graph V) (hc : Connected G) (P : V → Prop)
    (hin : ∃ y, P y) (hout : ∃ x, ¬ P x) :
    ∃ y x, P y ∧ ¬ P x ∧ G.adj y x := by
  classical
  obtain ⟨q,hq⟩ := hin
  obtain ⟨p,hp⟩ := hout
  have h := hc q p
  induction h with
  | refl => exact False.elim (hp hq)
  | @step u v _ he ih =>
    by_cases hu : P u
    · exact ⟨u,v,hu,hp,he⟩
    · exact ih hu

def Progress (G : Graph V) (s : Board V) : Prop :=
  Exhausted s ∨ ∃ u, ¬ Known s u ∧ Spread G s.burned u

private theorem known_after_nonempty_menu (G : Graph V) {s : Board V} {k : Nat}
    (hN : 0 < G.vertices.length) (hk : 0 < k) {m : List V}
    (hm : LegalMenu G k s m) : ∃ x, Known (reveal s m) x := by
  classical
  by_cases h : ∃ x, Known s x
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,(know_reveal _ _ _).mpr (Or.inl hx)⟩
  · have hFull : freshList G s = G.vertices := by
      unfold freshList
      apply List.filter_eq_self.mpr
      intro x _
      simp only [decide_eq_true_eq]
      exact fun hx => h ⟨x,hx⟩
    have hF : 0 < freshCount G s := by
      unfold freshCount
      rwa [hFull]
    have hM : 0 < m.length := by
      rw [hm.2.2]
      omega
    cases he : m with
    | nil => simp [he] at hM
    | cons x l =>
      exact ⟨x,(know_reveal _ _ _).mpr (Or.inr List.mem_cons_self)⟩

/-- The Arsonist can perpetuate a progress certificate after each menu:
    when a fresh vertex remains, some remaining fresh vertex will burn in
    the *next* propagation. Connectivity supplies an edge across the cut. -/
theorem progress_reply (G : Graph V) (hc : Connected G)
    (hN : 0 < G.vertices.length) {k : Nat} (hk : 0 < k) {s : Board V} {m : List V}
    (hm : LegalMenu G k (propagate G s) m) :
    ∃ a, LegalIgnition (prepare G s m) a ∧ Progress G (next G s m a) := by
  classical
  let r := prepare G s m
  by_cases h : Exhausted r
  · obtain ⟨a,ha⟩ := ignition_exists r
    exact ⟨a,ha,Or.inl (fun x => (know_ignite _ _ ha x).mpr (h x))⟩
  · have hU : ∃ x, ¬ Known r x := Classical.not_forall.mp h
    have hV : ∃ x, Known r x := known_after_nonempty_menu G hN hk hm
    obtain ⟨v,u,hv,hu,hEdge⟩ := connected_cut G hc (Known r) hV hU
    by_cases hB : r.burned v
    · obtain ⟨a,ha⟩ := ignition_exists r
      refine ⟨a,ha,Or.inr ⟨u,fun h => hu ((know_ignite _ _ ha u).mp h),?_⟩⟩
      exact Or.inr ⟨v,Or.inl hB,hEdge⟩
    · have ha : LegalIgnition r (some v) := ⟨hv.resolve_left hB,hB⟩
      refine ⟨some v,ha,Or.inr ⟨u,fun h => hu ((know_ignite _ _ ha u).mp h),?_⟩⟩
      exact Or.inr ⟨v,Or.inr rfl,hEdge⟩

theorem progress_exhaust (G : Graph V) (hc : Connected G)
    (hN : 0 < G.vertices.length) {k : Nat} (hk : 0 < k)
    {s : Board V} {t : Nat} (hPr : Progress G s) (hF : freshCount G s ≤ (k+1)*t) :
    Achieve G k Exhausted t s := by
  induction t generalizing s with
  | zero => exact (exhausted_iff (G := G) (s := s)).mpr (by omega)
  | succ t ih =>
    rcases hPr with h | ⟨u,hu,hU⟩
    · exact exhausted_achieve G k _ h
    · intro m hm
      obtain ⟨a,ha,hProgress⟩ := progress_reply G hc hN hk hm
      refine ⟨a,ha,ih hProgress ?_⟩
      have hStrict := fresh_propagate_strict G s hu hU
      have hR := fresh_reveal G k hm
      change freshCount G (prepare G s m) + min k (freshCount G (propagate G s)) =
        freshCount G (propagate G s) at hR
      have hI := fresh_ignite G ha
      change freshCount G (next G s m a) = freshCount G (prepare G s m) at hI
      rw [Nat.mul_succ] at hF
      omega

private theorem initial_propagate_fresh (G : Graph V) :
    freshCount G (propagate G initial) = G.vertices.length := by
  unfold freshCount freshList
  simp [Known,propagate,initial,Spread]

/-- Starting empty, t rounds expose the entire graph if
    |V|+1 ≤ (k+1)t. The first round contributes k and, while necessary,
    every subsequent round contributes k freshly revealed vertices plus
    at least one additional vertex burned by the next propagation. -/
theorem initial_exhaust (G : Graph V) (hc : Connected G) (hN : 0 < G.vertices.length)
    {k t : Nat} (hk : 0 < k) (ht : G.vertices.length+1 ≤ (k+1)*t) :
    Achieve G k Exhausted t initial := by
  cases t with
  | zero => simp at ht
  | succ t =>
    intro m hm
    obtain ⟨a,ha,hP⟩ := progress_reply G hc hN hk hm
    refine ⟨a,ha,progress_exhaust G hc hN hk hP ?_⟩
    have hR := fresh_reveal G k hm
    rw [initial_propagate_fresh] at hR
    change freshCount G (prepare G initial m) + min k G.vertices.length = G.vertices.length at hR
    have hI := fresh_ignite G ha
    change freshCount G (next G initial m a) = freshCount G (prepare G initial m) at hI
    rw [Nat.mul_succ] at ht
    omega

/-- The connected-graph upper bound, for any ordinary schedule burning
    the graph. In particular one can use an optimum ordinary schedule. -/
theorem connected_upper (G : Graph V) (hc : Connected G) (hN : 0 < G.vertices.length)
    {k t : Nat} (hk : 0 < k) (ht : G.vertices.length+1 ≤ (k+1)*t)
    (w : List (Option V)) (hw : ∀ x, ordinaryRun G w (fun _ => False) x) :
    Win G k (t+w.length) := by
  apply achieve_compose (initial_exhaust G hc hN hk ht)
  intro s hs
  exact finish_exhausted G k w hs
    (fun x => ordinary_mono G w (fun _ h => h.elim) x (hw x))

#print axioms connected_upper

end LiminalBurning
