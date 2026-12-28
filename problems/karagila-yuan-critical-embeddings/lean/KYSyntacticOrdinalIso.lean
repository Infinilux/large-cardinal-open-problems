import KYSyntacticInternalZF

/-! The uniqueness of an ordinal order type is internal. In particular,
it does not require external well-foundedness of the model's ordinals. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge ZFSyntax GroundHS
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

private def movesAt : Formula 2 := .not (pairMemAt 1 0 0)

private theorem realize_movesAt (f x : A) :
    realize R movesAt (extend x (extend f Axioms.emptyEnv)) ↔ ¬ R (pair R M x x) f := by
  simp only [movesAt, realize, realize_pairMemAt_any R M]
  rfl

/-- An internally coded order isomorphism between transitive sets
which are ordered by membership is pointwise the identity. The proof
minimizes the actual internal set of moved points. -/
theorem ordinal_iso_unique {a b f : A} (g : A → A)
    (ha : ∀ x y, R x y → R y a → R x a)
    (hb : ∀ x y, R x y → R y b → R x b)
    (hcod : ∀ x, R x a → R (g x) b)
    (honto : ∀ y, R y b → ∃ x, R x a ∧ g x = y)
    (hgraph : ∀ x y, R x a → (R (pair R M x y) f ↔ y = g x))
    (horder : ∀ x y, R x a → R y a → (R (g x) (g y) ↔ R x y)) :
    (∀ x, R x a → g x = x) ∧ a = b := by
  let moved : Def R (fun x => ¬ R (pair R M x x) f) :=
    ⟨1, movesAt, extend f Axioms.emptyEnv, realize_movesAt R M f⟩
  let bad := sep R M a moved
  have hBad (x : A) : R x bad ↔ R x a ∧ g x ≠ x := by
    rw [mem_sep R M]
    exact ⟨fun ⟨hx,hn⟩ => ⟨hx,fun h => hn ((hgraph _ _ hx).2 h.symm)⟩,
      fun ⟨hx,hn⟩ => ⟨hx,fun hg => hn ((hgraph _ _ hx).1 hg).symm⟩⟩
  have hfix (x : A) (hx : R x a) : g x = x := by
    by_contra hne
    have hneBad : ∃ z, R z bad := ⟨x,(hBad x).2 ⟨hx,hne⟩⟩
    obtain ⟨z,hz,hmin⟩ := (Axioms.realize_axFoundation R).1 (M _ .foundation) bad hneBad
    obtain ⟨hza,hzg⟩ := (hBad z).1 hz
    have lowerFix (t : A) (ht : R t z) : g t = t := by
      by_contra hneT
      exact hmin t ht ((hBad t).2 ⟨ha _ _ ht hza,hneT⟩)
    apply hzg
    apply ext R M
    intro y
    constructor
    · intro hy
      have hyb : R y b := hb _ _ hy (hcod _ hza)
      obtain ⟨t,hta,hty⟩ := honto y hyb
      have htz : R t z := (horder _ _ hta hza).1 (hty.symm ▸ hy)
      have hyT : y=t := hty.symm.trans (lowerFix t htz)
      exact hyT.symm ▸ htz
    · intro hy
      have hyy : R (g y) (g z) := (horder _ _ (ha _ _ hy hza) hza).2 hy
      exact lowerFix y hy ▸ hyy
  refine ⟨hfix,ext R M _ _ (fun y => ⟨fun hy => hfix y hy ▸ hcod y hy,?_⟩)⟩
  intro hy
  obtain ⟨x,hx,hex⟩ := honto y hy
  have hxy : x=y := (hfix x hx).symm.trans hex
  exact hxy ▸ hx

#print axioms ordinal_iso_unique
end KaragilaYuan.SyntacticForcingModel.InternalZF
