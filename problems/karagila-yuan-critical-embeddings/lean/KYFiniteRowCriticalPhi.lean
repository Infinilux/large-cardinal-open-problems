import KYFiniteRowPhiBridge

/-! The literal critical movement determines the high coordinate and
target row. The only forcing-side input left by this negative splice
is the genuine internally indexed guarded orbit graph. -/

namespace KYGroundModel.FiniteRowTransfer

open KaragilaYuan.InternalLos
open GroundDischarge GroundOrbit
open GlobalUltrapowerSentence (criticalAt diagonalAt successorClosedAt)
open scoped Classical
universe u
variable {A : Type u} {R : A → A → Prop} {N : A → Prop}

def TransSet (R : A → A → Prop) (z : A) : Prop :=
  ∀ y x, R y z → R x y → R x z

def NativeOrdinal (R : A → A → Prop) (z : A) : Prop :=
  TransSet R z ∧ ∀ y, R y z → TransSet R y

theorem realize_nativeOrdinal {n} (R : A → A → Prop) (i : Fin n) (ρ : Fin n → A) :
    realize R (CriticalSentenceParts.ordinalAt i) ρ ↔ NativeOrdinal R (ρ i) := by
  rw [CriticalSentenceParts.ordinalAt,realize_relabel]
  exact (realize_vonNeumannOne R _).trans (and_congr Iff.rfl ⟨
    fun h y hy z x hyz hzx => h y z x hy hyz hzx,
    fun h y z x hy hyz hzx => h y hy z x hyz hzx⟩)

structure LiteralCritical (R : A → A → Prop) (N : A → Prop) (e : A → Subtype N)
    (κ : A) : Prop where
  fixes : ∀ b, R b κ → (e b).val=b
  moves : R κ (e κ).val
  imageOrdinal : NativeOrdinal R (e κ).val

theorem literalCritical_of_realize {n} (R : A → A → Prop) (e : A → Subtype N)
    (κ k u : Fin n) (ρ : Fin n → A)
    (diag : ∀ {m} (dK dU x y : Fin m) (σ : Fin m → A), σ dK=ρ k → σ dU=ρ u →
      (realize R (diagonalAt dK dU x y) σ ↔ (e (σ x)).val=σ y))
    (h : realize R (criticalAt κ k u) ρ) :
    LiteralCritical R N e (ρ κ) := by
  have h₁ := (realize_ba R _ _ _).mp h.1
  obtain ⟨y,hOrd,hmem,hDiag⟩ := h.2
  have hy := (diag _ _ _ _ (extend y ρ) rfl rfl).mp hDiag
  exact ⟨fun b hb => (diag _ _ _ _ (extend b ρ) rfl rfl).mp (h₁ b hb),
    hy.symm ▸ hmem,hy.symm ▸ (realize_nativeOrdinal R _ (extend y ρ)).mp hOrd⟩

/-- Each branch comes from a truly prior locally bounded support.
The overlap bound is a member of the internal critical ordinal. -/
structure BoundedOrbit (R : A → A → Prop) (N : A → Prop) (e : A → Subtype N)
    (a κ ω w : A) (η : Subtype N) (f : Index R ω → A) : Prop where
  graph : GraphOn R ω w
  values : ∀ i y, Edge R w i y → N y
  active : ∀ (i : Index R ω) y, Edge R w i.val y →
    ∃ g b : A, Functional R g ∧ Tail R (f i) g a b ∧
      R b κ ∧ Edge R (e g).val η.val y

theorem BoundedOrbit.toLiteral {e : A → Subtype N} {a κ ω w : A} {η : Subtype N}
    {f : Index R ω → A} (G : BoundedOrbit R N e a κ ω w η f)
    (hc : LiteralCritical R N e κ) (hη : R κ η.val ∨ κ=η.val)
    (hηt : TransSet R η.val) :
    LiteralOrbit R N e a ω w η f := by
  refine ⟨G.graph,G.values,?_⟩
  intro i y h
  obtain ⟨g,b,hg,ht,hb,hpair⟩ := G.active i y h
  have he := hc.fixes b hb
  have hl : R b η.val := hη.elim (fun hm => hηt _ _ hm hb) (fun hE => hE ▸ hb)
  exact ⟨g,b,hg,ht,.inl (he.symm ▸ hl),hpair⟩

/-- A high η and the actual target row d are conclusions, not
additional inputs. κ and ω are the literal objects in the same model. -/
theorem not_closed_of_bounded_orbits {e : A → Subtype N}
    (tN : Transitive R N) (h : Preserves R (On R) e)
    {a c κ ω : A} {f : Index R ω → A}
    (crit : LiteralCritical R N e κ) (hκ : NativeOrdinal R κ) (hωκ : R ω κ)
    (hsub : Subset R a κ) (hco : Cofinal R a κ)
    (hf : ∀ i, Functional R (f i)) (hc : Functional R c)
    (hs : ∀ i, Selector R a c (f i) i.val)
    (hr : AllRows R a c ω)
    (orbits : ∀ η : Subtype N, R η.val (e a).val → (R κ η.val ∨ κ=η.val) →
      ∃ w, BoundedOrbit R N e a κ ω w η f) :
    ¬ ClosedAt R N ω := by
  let κ' : Subtype N := ⟨κ,tN crit.moves (e κ).property⟩
  obtain ⟨η,hη,high⟩ := high_from_literal_gap h hco (κ:=κ') crit.moves
  have hs' : Subset (On R) (e a) (e κ) := transfer h .subset ![a,κ] hsub
  have hηκ := hs' η hη
  have hηt := crit.imageOrdinal.2 η.val hηκ
  obtain ⟨w,G⟩ := orbits η hη (high.imp id (congrArg Subtype.val))
  have orbit := G.toLiteral crit (high.imp id (congrArg Subtype.val)) hηt
  obtain ⟨d,hd,_⟩ := rows h hr η hη
  exact not_closed_of_literal_orbit tN h hη ((edge_subtype_iff tN (e c) η d).mp hd)
    (crit.fixes ω hωκ)
    (fun i => crit.fixes i.val (hκ.1 ω i.val hωκ i.property)) hf hc hs hr orbit

theorem not_literal_successorClosed_of_bounded_orbits {n} (κ k u i : Fin n) (ρ : Fin n → A)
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
      ∃ w, BoundedOrbit R _ e a (ρ κ) (ρ i) w η f) :
    ¬ realize R (successorClosedAt κ k u i) ρ :=
  fun hC => not_closed_of_bounded_orbits tN h hcrit hκ hi hsub hco hf hc hs hr orbits
    (literal_successorClosed_gives_closedAt R κ k u i ρ (union_exists_of_zf R M) hC)

#print axioms literalCritical_of_realize
#print axioms not_closed_of_bounded_orbits
#print axioms not_literal_successorClosed_of_bounded_orbits
end KYGroundModel.FiniteRowTransfer
