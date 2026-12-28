import KYPortableCohenFamilyEval

set_option Elab.async false
set_option maxHeartbeats 2500000

/-! Opposing actual bits imply incompatible Cohen row values even
before choosing a generic through the condition. The bit column
identified by the atomic equality clause is the very same internal
ordinal, by faithfulness of the genuine check names. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax FiniteRowTransfer
open PortableCheck
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def ConditionsFunctional (Q : A) : Prop :=
  ∀ p, R p Q → ∀ a n ξ δ b c, R (tuple R M a n ξ δ b) p →
    R (tuple R M a n ξ δ c) p → b=c

theorem opposing_bits_atom_not_equal
    {Q L top a n one zero ξ ζ x y p δ : A} (Z : Tags (A:=A))
    (ht : R top Q) (htop : ∀ q, R q Q → le R q top)
    (hP : ConditionsFunctional R M Q) (distinct : one≠zero)
    (hx : RowName R M Q L top a n ξ one x) (hy : RowName R M Q L top a n ζ one y)
    (hp : R p Q) (hδ : R δ L)
    (positive : R (tuple R M a n ξ δ one) p) (negative : R (tuple R M a n ζ δ zero) p) :
    ¬ Atom R M Q Z p x y Z.eq := by
  intro hEq
  obtain ⟨ck,hck⟩ := exists_check R M top δ
  have hEntry := (row_entry R M hx p ck).mpr ⟨hp,δ,hδ,positive,hck⟩
  obtain ⟨D,T,hD,hxD,hyD,hT,hE⟩ := hEq
  have hckD := hD x hxD ck ⟨p,hp,hEntry⟩
  have hEqRows := (equality_unfold R M Q D Z hT hxD hyD hp).mp hE
  have hm := hEqRows.1 p hp ck hEntry p hp (fun _ h => h) (fun _ h => h)
  obtain ⟨q,hq,hqp,r,hr,u,hu,hqr,hC⟩ :=
    (membership_unfold R M Q D Z hT hckD hyD hp).mp hm p hp (fun _ h => h)
  obtain ⟨_,δ',hδ',pos,hCheck⟩ := (row_entry R M hy r u).mp hu
  have huD := hD y hyD u ⟨r,hr,hu⟩
  have he : δ=δ' := atom_eq_check R M Z ht htop hck hCheck hq
    ((atom_read R M Q D Z hD hT hckD huD hq
      ((mem_tagSet R M Z Z.eq).mpr (.inl rfl))).mpr hC)
  exact distinct (hP q hq a n ζ δ one zero (he.symm ▸ hqr _ pos) (hqp _ negative))

theorem opposing_bits_all_extensions
    {Q L top a n one zero ξ ζ x y p δ : A} (Z : Tags (A:=A))
    (ht : R top Q) (htop : ∀ q, R q Q → le R q top)
    (hP : ConditionsFunctional R M Q) (distinct : one≠zero)
    (hx : RowName R M Q L top a n ξ one x) (hy : RowName R M Q L top a n ζ one y)
    (hδ : R δ L) (positive : R (tuple R M a n ξ δ one) p)
    (negative : R (tuple R M a n ζ δ zero) p) :
    ∀ q, R q Q → le R q p → ¬ Atom R M Q Z q x y Z.eq :=
  fun _q hq hqp => opposing_bits_atom_not_equal R M Z ht htop hP distinct hx hy
    hq hδ (hqp _ positive) (hqp _ negative)

#print axioms opposing_bits_atom_not_equal
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
