import KYFiniteOrbitAmenability

set_option Elab.async false
set_option maxHeartbeats 1800000

/-! The supported choices in §5 can be collected by Replacement once
the set of all translated selectors is admitted. At the high
coordinate bounded-support tail agreement makes a value uniquely
determined, although no enumeration of the selectors is in W. -/

namespace KYGroundModel.FiniteRowTransfer

open KaragilaYuan.InternalLos GroundHS
open GlobalUltrapowerSentence (diagonalAt)
open scoped Classical
universe u
variable {A : Type u} {R : A → A → Prop} {N : A → Prop}

def DisjointBlocks (R : A → A → Prop) (a c : A) : Prop :=
  ∀ x, R x a → ∀ d, Edge R c x d →
    ∀ i j b b', Edge R d i b → Edge R d j b' → i≠j → ∀ y, R y b → ¬ R y b'

/-- Disjoint Cohen blocks identify the internal label of an orbit
selector. No internal ordering or choice of block elements is used. -/
theorem selector_index_unique {a c f i j : A}
    (hA : ∃ x, R x a) (hc : Functional R c) (hf : Functional R f)
    (disj : DisjointBlocks R a c)
    (hi : Selector R a c f i) (hj : Selector R a c f j) : i=j := by
  by_contra hne
  obtain ⟨x,hx⟩ := hA
  obtain ⟨d,b,y,hd,hb,hy,hmem⟩ := hi x hx
  obtain ⟨d',b',y',hd',hb',hy',hmem'⟩ := hj x hx
  have de := hc x d d' hd hd'
  have ye := hf x y y' hy hy'
  exact disj x hx d hd i j b b' hb (de.symm ▸ hb') hne y hmem (ye.symm ▸ hmem')

/-- The source-owned orbit set and its exact tail property. The
translated selectors need not be enumerated by a W-owned sequence. -/
structure OrbitFamily (R : A → A → Prop) (a c κ ω S : A) (f : Index R ω → A) : Prop where
  base_mem : ∀ i, R (f i) S
  coverage : ∀ u, R u S → ∃ i : Index R ω,
    Functional R u ∧ Selector R a c u i.val ∧ ∃ b, R b κ ∧ Tail R (f i) u a b

theorem OrbitFamily.labelled {a c κ ω S : A} {f : Index R ω → A}
    (O : OrbitFamily R a c κ ω S f) (hA : ∃ x, R x a) (hc : Functional R c)
    (hDisj : DisjointBlocks R a c) :
    ∀ i : Index R ω, ∀ u, R u S → Selector R a c u i.val →
      Functional R u ∧ ∃ b, R b κ ∧ Tail R (f i) u a b := by
  intro i u hu hSel
  obtain ⟨j,hU,hJ,b,hb,hTail⟩ := O.coverage u hu
  have he : i=j := Subtype.ext (selector_index_unique hA hc hU hDisj hSel hJ)
  exact ⟨hU,b,hb,he.symm ▸ hTail⟩

/-- Value, index, orbit set, coordinates, family, high coordinate,
candidate index set, candidate ultrafilter, in that order. -/
def orbitValueFormula : Formula 8 :=
  .ex ((Formula.mem 0 3).and ((selectorAt 4 5 0 2).and
    (.ex ((diagonalAt 8 9 1 0).and (pairMemAt 0 7 2)))))

def DiagonalAgreement (R : A → A → Prop) (e : A → Subtype N) (k u : A) : Prop :=
  ∀ {n : ℕ} (dk du x y : Fin n) (ρ : Fin n → A), ρ dk=k → ρ du=u →
    (realize R (diagonalAt dk du x y) ρ ↔ (e (ρ x)).val=ρ y)

theorem realize_orbitValue {e : A → Subtype N} {k u : A} (hd : DiagonalAgreement R e k u)
    (S a c η i y : A) :
    realize R orbitValueFormula (extend y (extend i (![S,a,c,η,k,u] : Fin 6 → A))) ↔
      ∃ f, R f S ∧ Selector R a c f i ∧ Edge R (e f).val η y := by
  simp only [orbitValueFormula,realize,realize_selector,realize_edge]
  constructor
  · rintro ⟨f,hf,hSel,v,hDiag,hEdge⟩
    have he := (hd 8 9 1 0 (extend v (extend f (extend y (extend i ![S,a,c,η,k,u]))))
      rfl rfl).mp hDiag
    exact ⟨f,hf,hSel,he.symm ▸ hEdge⟩
  · rintro ⟨f,hf,hSel,hEdge⟩
    exact ⟨f,hf,hSel,(e f).val,(hd 8 9 1 0
      (extend (e f).val (extend f (extend y (extend i ![S,a,c,η,k,u])))) rfl rfl).mpr rfl,hEdge⟩

/-- The actual graph belongs to the given arbitrary membership model
and satisfies exactly the raw bounded orbit input of the fixed
negative clause. This is pure internal Replacement, not an external
choice sequence admitted as a hypothesis. -/
theorem rawOrbit_of_admitted_family (M : ZFSyntax.WModelOfZF R) {e : A → Subtype N}
    (tN : Transitive R N) (hPres : Preserves R (On R) e)
    {k u a c κ ω S : A} {f : Index R ω → A}
    (hd : DiagonalAgreement R e k u) (hCrit : LiteralCritical R N e κ)
    (hSub : Subset R a κ) (hA : ∃ x, R x a)
    (hc : Functional R c) (hf : ∀ i, Functional R (f i))
    (hs : ∀ i, Selector R a c (f i) i.val)
    (hDisj : DisjointBlocks R a c) (O : OrbitFamily R a c κ ω S f)
    (η : Subtype N) (hη : R η.val (e a).val) (hHigh : R κ η.val ∨ κ=η.val) :
    ∃ w, RawBoundedOrbit R N e a κ ω w η f := by
  have hηκ : R η.val (e κ).val := (transfer hPres .subset ![a,κ] hSub) η hη
  have ht := hCrit.imageOrdinal.2 η.val hηκ
  have hPick (i : Index R ω) : ∃ v : Subtype N, Edge (On R) (e (f i)) η v := by
    obtain ⟨d,b,v,hd,hb,hv,hv'⟩ := selector hPres (hs i) η hη
    exact ⟨v,hv⟩
  classical
  let pick (i : Index R ω) := Classical.choose (hPick i)
  have hpick (i : Index R ω) : Edge (On R) (e (f i)) η (pick i) :=
    Classical.choose_spec (hPick i)
  have agree (i : Index R ω) (u y : A) (hu : R u S) (hSel : Selector R a c u i.val)
      (hy : Edge R (e u).val η.val y) : y=(pick i).val := by
    obtain ⟨hU,b,hb,hTail⟩ := O.labelled hA hc hDisj i u hu hSel
    have hlt : R (e b).val η.val := (hCrit.fixes b hb).symm ▸
      hHigh.elim (fun h => ht _ _ h hb) (fun he => he ▸ hb)
    obtain ⟨p,hp,hPair⟩ := hy
    let y' : Subtype N := ⟨y,(pair_members tN (tN hp (e u).property) hPair).2⟩
    have hE : Edge (On R) (e u) η y' := (edge_subtype_iff tN (e u) η y').mpr ⟨p,hp,hPair⟩
    exact congrArg Subtype.val ((high_values_eq hPres hη (.inl hlt)
      (hf i) hU hTail (hpick i) hE).symm)
  let p (i : A) : A := if hi : R i ω then (pick ⟨i,hi⟩).val else η.val
  let ρ : Fin 6 → A := ![S,a,c,η.val,k,u]
  have exactValue (i : A) (hi : R i ω) (y : A) :
      realize R orbitValueFormula (extend y (extend i ρ)) ↔ y=p i := by
    rw [realize_orbitValue hd S a c η.val i y]
    simp only [p,dite_eq_left hi]
    constructor
    · rintro ⟨e',he',hs',hValue⟩
      exact agree ⟨i,hi⟩ e' y he' hs' hValue
    · intro h
      let j : Index R ω := ⟨i,hi⟩
      exact ⟨f j,O.base_mem j,hs j,h.symm ▸
        (edge_subtype_iff tN (e (f j)) η (pick j)).mp (hpick j)⟩
  obtain ⟨w,hW,hEdge⟩ := exists_exact_function_graph R M orbitValueFormula ρ ω p exactValue
  refine ⟨w,⟨?_,?_⟩⟩
  · exact ⟨fun r hr => by obtain ⟨i,hi,hp⟩ := (hW r).mp hr; exact ⟨i,p i,hi,hp⟩,
      fun i hi => ⟨p i,(hEdge i (p i)).mpr ⟨hi,rfl⟩⟩,
      fun i y y' hy hy' => ((hEdge i y).mp hy).2.trans ((hEdge i y').mp hy').2.symm⟩
  · intro i y hy
    have hFormula := (exactValue i.val i.property y).mpr ((hEdge i.val y).mp hy).2
    obtain ⟨g,hg,hs',he⟩ := (realize_orbitValue hd S a c η.val i.val y).mp hFormula
    obtain ⟨hG,b,hb,hTail⟩ := O.labelled hA hc hDisj i g hg hs'
    exact ⟨g,b,hG,hTail,hb,he⟩

/-- The exact original negative closure clause fails in the same model.
The high coordinate is obtained from critical movement and cofinality;
each comparison retains its own support bound below κ. -/
theorem not_literal_successorClosed_of_admitted_family {n : ℕ}
    (κ k u i : Fin n) (ρ : Fin n → A) (M : ZFSyntax.WModelOfZF R)
    {e : A → Subtype (Range R (ρ k) (ρ u))}
    (tN : Transitive R (Range R (ρ k) (ρ u))) (h : Preserves R (On R) e)
    {a c S : A} {f : Index R (ρ i) → A}
    (diag : DiagonalAgreement R e (ρ k) (ρ u))
    (hcrit : LiteralCritical R _ e (ρ κ))
    (hκ : NativeOrdinal R (ρ κ)) (hi : R (ρ i) (ρ κ))
    (hsub : Subset R a (ρ κ)) (hco : Cofinal R a (ρ κ))
    (hf : ∀ j, Functional R (f j)) (hc : Functional R c)
    (hs : ∀ j, Selector R a c (f j) j.val) (hr : AllRows R a c (ρ i))
    (hDisj : DisjointBlocks R a c) (O : OrbitFamily R a c (ρ κ) (ρ i) S f) :
    ¬ realize R (GlobalUltrapowerSentence.successorClosedAt κ k u i) ρ := by
  apply not_literal_successorClosed_of_raw_orbits κ k u i ρ M tN h hcrit hκ hi hsub hco hf hc hs hr
  intro η hη hHigh
  obtain ⟨a₁,ha,_⟩ := hco (ρ i) hi
  exact rawOrbit_of_admitted_family M tN h diag hcrit hsub ⟨a₁,ha⟩ hc hf hs hDisj O η hη hHigh

#print axioms rawOrbit_of_admitted_family
#print axioms not_literal_successorClosed_of_admitted_family
end KYGroundModel.FiniteRowTransfer
