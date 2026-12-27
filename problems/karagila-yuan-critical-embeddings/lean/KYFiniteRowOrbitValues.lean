import KYFiniteRowCriticalPhi

/-! Membership of the orbit graph's values in the target class is
automatic: an active edge reads the value from a translated selector in
the target, and a transitive target contains both pair coordinates. -/

namespace KYGroundModel.FiniteRowTransfer

open KaragilaYuan.InternalLos
open GlobalUltrapowerSentence (successorClosedAt)
open scoped Classical
universe u
variable {A : Type u} {R : A → A → Prop} {N : A → Prop}

theorem NativePair.coordinates {p a b c d : A}
    (h : NativePair R p a b) (h' : NativePair R p c d) : a=c ∧ b=d := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  obtain ⟨v,w,hv,hw,hp'⟩ := h'
  have hsc : R c s := by
    rcases (hp' s).mp ((hp s).mpr (.inl rfl)) with h|h
    · exact h.symm ▸ (hv c).mpr rfl
    · exact h.symm ▸ (hw c).mpr (.inl rfl)
  have hc : a=c := ((hs c).mp hsc).symm
  subst c
  refine ⟨rfl,?_⟩
  have hbt : R b t := (ht b).mpr (.inr rfl)
  have hdw : R d w := (hw d).mpr (.inr rfl)
  rcases (hp' t).mp ((hp t).mpr (.inr rfl)) with ht'|ht'
  · have hba := (hv b).mp (ht' ▸ hbt)
    have hda : d=a := by
      rcases (hp w).mp ((hp' w).mpr (.inr rfl)) with hws|hwt
      · exact (hs d).mp (hws ▸ hdw)
      · exact ((ht d).mp (hwt ▸ hdw)).elim id (fun hdb => hdb.trans hba)
    exact hba.trans hda.symm
  · rcases (hw b).mp (ht' ▸ hbt) with hba|hbd
    · rcases (ht d).mp (ht'.symm ▸ hdw) with hda|hdb
      · exact hba.trans hda.symm
      · exact hdb.symm
    · exact hbd

theorem GraphOn.edge_index {i w n y : A} (h : GraphOn R i w)
    (hE : Edge R w n y) : R n i := by
  obtain ⟨p,hp,hn⟩ := hE
  obtain ⟨j,z,hj,hz⟩ := h.entries p hp
  exact (hn.coordinates hz).1.symm ▸ hj

/-- A forcing-side exact orbit graph. No hypothesis says that its
values lie in the target, that it is a choice graph, or that active
branches agree with the base selector. -/
structure RawBoundedOrbit (R : A → A → Prop) (N : A → Prop) (e : A → Subtype N)
    (a κ ω w : A) (η : Subtype N) (f : Index R ω → A) : Prop where
  graph : GraphOn R ω w
  active : ∀ (i : Index R ω) y, Edge R w i.val y →
    ∃ g b : A, Functional R g ∧ Tail R (f i) g a b ∧
      R b κ ∧ Edge R (e g).val η.val y

theorem RawBoundedOrbit.toBounded {e : A → Subtype N} {a κ ω w : A} {η : Subtype N}
    {f : Index R ω → A} (tN : Transitive R N) (G : RawBoundedOrbit R N e a κ ω w η f) :
    BoundedOrbit R N e a κ ω w η f := by
  refine ⟨G.graph,?_,G.active⟩
  intro i y h
  obtain ⟨g,_,_,_,_,p,hp,hedge⟩ := G.active ⟨i,G.graph.edge_index h⟩ y h
  exact (pair_members tN (tN hp (e g).property) hedge).2

theorem not_literal_successorClosed_of_raw_orbits {n : ℕ} (κ k u i : Fin n) (ρ : Fin n → A)
    (M : ZFSyntax.WModelOfZF R) {e : A → Subtype (Range R (ρ k) (ρ u))}
    (tN : Transitive R (Range R (ρ k) (ρ u))) (h : Preserves R (On R) e)
    {a c : A} {f : Index R (ρ i) → A}
    (hcrit : LiteralCritical R _ e (ρ κ))
    (hκ : NativeOrdinal R (ρ κ)) (hi : R (ρ i) (ρ κ))
    (hsub : Subset R a (ρ κ)) (hco : Cofinal R a (ρ κ))
    (hf : ∀ j, Functional R (f j)) (hc : Functional R c)
    (hs : ∀ j, Selector R a c (f j) j.val)
    (hr : AllRows R a c (ρ i))
    (orbits : ∀ η : Subtype (Range R (ρ k) (ρ u)), R η.val (e a).val →
      (R (ρ κ) η.val ∨ ρ κ=η.val) →
      ∃ w, RawBoundedOrbit R _ e a (ρ κ) (ρ i) w η f) :
    ¬ realize R (successorClosedAt κ k u i) ρ := by
  apply not_literal_successorClosed_of_bounded_orbits κ k u i ρ M tN h hcrit hκ hi
    hsub hco hf hc hs hr
  intro η hη hCritical
  obtain ⟨w,G⟩ := orbits η hη hCritical
  exact ⟨w,G.toBounded tN⟩

#print axioms NativePair.coordinates
#print axioms not_literal_successorClosed_of_raw_orbits
end KYGroundModel.FiniteRowTransfer
