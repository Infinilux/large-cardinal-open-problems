import KYPortableTailAtomStep

/-! Literal arbitrary-model internal atom tables instantiate every
equation of the factor induction. Both sides are actual name queries,
not quotients assumed to agree with one another. -/

set_option Elab.async false
set_option maxHeartbeats 1800000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax
open scoped Classical

universe u v
variable {A : Type u} {X : Type v} [Preorder X]
variable (R : A → A → Prop) (M : WModelOfZF R)

structure LiteralPresentation (Q : A) (X : Type v) [Preorder X] where
  code : X → A
  exactCode : ∀ p, R p Q ↔ ∃ q, code q=p
  order : ∀ p q, p≤q ↔ le R (code p) (code q)

theorem LiteralPresentation.typed {Q : A} (P : LiteralPresentation R Q X) (p : X) :
    R (P.code p) Q :=
  (P.exactCode _).mpr ⟨p,rfl⟩

variable (Q : A) (P : LiteralPresentation R Q X) (Z : Tags (A:=A))

def aEdge (p : X) (a y : A) : Prop := R (pair R M (P.code p) y) a
def aEq (p : X) (a b : A) : Prop := Atom R M Q Z (P.code p) a b Z.eq
def aMem (p : X) (a b : A) : Prop := Atom R M Q Z (P.code p) a b Z.mem

private theorem literal_eqMono {q p : X} {a b : A} (h : q≤p) :
    aEq R M Q P Z p a b → aEq R M Q P Z q a b := by
  obtain ⟨D,hD,ha,hb⟩ := childCover_of_ZF R M Q a b
  obtain ⟨T,hT⟩ := exists_atomic_table R M Q D Z hD
  have hz := (mem_tagSet R M Z Z.eq).mpr (.inl rfl)
  intro hE
  apply (atom_read R M Q D Z hD hT ha hb (P.typed R q) hz).mpr
  exact eq_mono R M Q D Z T hT ha hb (P.typed R p) (P.typed R q) ((P.order q p).mp h)
    ((atom_read R M Q D Z hD hT ha hb (P.typed R p) hz).mp hE)

private theorem literal_eqSymm {p : X} {a b : A} :
    aEq R M Q P Z p a b → aEq R M Q P Z p b a := by
  obtain ⟨D,hD,ha,hb⟩ := childCover_of_ZF R M Q a b
  obtain ⟨T,hT⟩ := exists_atomic_table R M Q D Z hD
  have hz := (mem_tagSet R M Z Z.eq).mpr (.inl rfl)
  intro hE
  exact (atom_read R M Q D Z hD hT hb ha (P.typed R p) hz).mpr
    ((atlas_symmetry R M Q D Z T hT hD a ha b hb (P.code p) (P.typed R p)).1.mp
      ((atom_read R M Q D Z hD hT ha hb (P.typed R p) hz).mp hE))

private theorem literal_memWitness (p : X) (a b : A) :
    aMem R M Q P Z p a b ↔ Reg₁ (Witness (aEdge R M Q P) b (fun q y => aEq R M Q P Z q a y)) p := by
  change Atom R M Q Z (P.code p) a b Z.mem ↔ _
  refine (atom_membership_unfold R M Q Z (childCover_of_ZF R M Q) (a:=a) (b:=b) (P.typed R p)).trans ?_
  rw [reg₁_dense]
  constructor
  · intro h q hq
    obtain ⟨s,hs,hsq,r,hr,y,hry,hsr,he⟩ := h (P.code q) (P.typed R q) ((P.order q p).mp hq)
    obtain ⟨s',rfl⟩ := (P.exactCode s).mp hs
    obtain ⟨r',rfl⟩ := (P.exactCode r).mp hr
    exact ⟨s',(P.order s' q).mpr hsq,r',y,hry,(P.order s' r').mpr hsr,he⟩
  · intro h q hq hqp
    obtain ⟨q',rfl⟩ := (P.exactCode q).mp hq
    obtain ⟨s,hs,r,y,hry,hsr,he⟩ := h q' ((P.order q' p).mpr hqp)
    exact ⟨P.code s,P.typed R s,(P.order s q').mp hs,P.code r,P.typed R r,y,hry,(P.order s r).mp hsr,he⟩

private theorem literal_memRegular (p : X) (a b : A)
    (h : ∀ q≤p, ∃ r≤q, aMem R M Q P Z r a b) : aMem R M Q P Z p a b := by
  apply atom_membership_regular R M Q Z (childCover_of_ZF R M Q) (P.typed R p)
  intro q hq hqp
  obtain ⟨q',rfl⟩ := (P.exactCode q).mp hq
  obtain ⟨r,hr,hm⟩ := h q' ((P.order q' p).mpr hqp)
  exact ⟨P.code r,P.typed R r,(P.order r q').mp hr,hm⟩

private theorem literal_eqWitness (p : X) (a b : A) :
    aEq R M Q P Z p a b ↔
      Neg₁ (fun q => Witness (aEdge R M Q P) a (fun r y => Neg₁ (fun s => aMem R M Q P Z s y b) r) q ∨
        Witness (aEdge R M Q P) b (fun r y => Neg₁ (fun s => aMem R M Q P Z s y a) r) q) p := by
  change Atom R M Q Z (P.code p) a b Z.eq ↔ _
  refine (atom_equality_unfold R M Q Z (childCover_of_ZF R M Q) (a:=a) (b:=b) (P.typed R p)).trans ?_
  constructor
  · rintro ⟨hl,hr⟩ q hqp (⟨r,y,hy,hqr,hNeg⟩|⟨r,y,hy,hqr,hNeg⟩)
    · exact hNeg q le_rfl (hl (P.code r) (P.typed R r) y hy (P.code q) (P.typed R q)
        ((P.order q p).mp hqp) ((P.order q r).mp hqr))
    · exact hNeg q le_rfl (hr (P.code r) (P.typed R r) y hy (P.code q) (P.typed R q)
        ((P.order q p).mp hqp) ((P.order q r).mp hqr))
  · intro nf
    constructor <;> intro r hr y hy q hq hqp hqr <;>
      obtain ⟨r',rfl⟩ := (P.exactCode r).mp hr <;>
      obtain ⟨q',rfl⟩ := (P.exactCode q).mp hq
    · apply literal_memRegular R M Q P Z q' y b
      intro s hsq
      by_contra hn
      exact nf s (hsq.trans ((P.order q' p).mpr hqp))
        (.inl ⟨r',y,hy,hsq.trans ((P.order q' r').mpr hqr),fun t ht he => hn ⟨t,ht,he⟩⟩)
    · apply literal_memRegular R M Q P Z q' y a
      intro s hsq
      by_contra hn
      exact nf s (hsq.trans ((P.order q' p).mpr hqp))
        (.inr ⟨r',y,hy,hsq.trans ((P.order q' r').mpr hqr),fun t ht he => hn ⟨t,ht,he⟩⟩)

def literalKernel : AtomKernel X A where
  edge := aEdge R M Q P
  eq := aEq R M Q P Z
  mem := aMem R M Q P Z
  eqMono := literal_eqMono R M Q P Z
  eqSymm := literal_eqSymm R M Q P Z
  memWitness := literal_memWitness R M Q P Z
  eqWitness := literal_eqWitness R M Q P Z

#print axioms literal_eqWitness
#print axioms literalKernel

end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

