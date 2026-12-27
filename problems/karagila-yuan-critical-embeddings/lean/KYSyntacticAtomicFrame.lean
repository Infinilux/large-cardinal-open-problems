import KYSyntacticAtomicQuery
import KYSyntacticAtomicCongruence
import KYStandardGroundForcing

/-! A genuine atomic frame over an arbitrary ZF model. The language
uses the actual internal code predicates, not ambient names. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open InternalZF InternalTables InternalFoundation
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1800000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def codeLanguage {k : ℕ} (hs : Formula (k+5)) : CodeLanguage (k+4) where
  condition := .mem 0 1
  below := InternalZF.subAt 1 0
  hs := hs
  eqForce := queryAt 0 1 2 3 4 5 6 4
  memForce := queryAt 0 1 2 3 4 5 6 5

def codeValues {k : ℕ} (Q : A) (Z : Tags (A:=A)) (η : Fin k → A) : Fin (k+4) → A :=
  extend Q (extend Z.eq (extend Z.mem (extend Z.rev η)))

theorem code_eq {k} (hs : Formula (k+5)) (Q : A) (Z : Tags (A:=A)) (η : Fin k → A)
    (p : Cond R (codeLanguage hs) (codeValues Q Z η))
    (a b : HSCode R (codeLanguage hs) (codeValues Q Z η)) :
    EqAtom R (codeLanguage hs) (codeValues Q Z η) p a b ↔ Atom R M Q Z p.val a.val b.val Z.eq :=
  realize_queryAt R M 0 1 2 3 4 5 6 4 _ Z rfl rfl rfl

theorem code_mem {k} (hs : Formula (k+5)) (Q : A) (Z : Tags (A:=A)) (η : Fin k → A)
    (p : Cond R (codeLanguage hs) (codeValues Q Z η))
    (a b : HSCode R (codeLanguage hs) (codeValues Q Z η)) :
    MemAtom R (codeLanguage hs) (codeValues Q Z η) p a b ↔ Atom R M Q Z p.val a.val b.val Z.mem :=
  realize_queryAt R M 0 1 2 3 4 5 6 5 _ Z rfl rfl rfl

theorem code_below {k} (hs : Formula (k+5)) (Q : A) (Z : Tags (A:=A)) (η : Fin k → A)
    (p q : Cond R (codeLanguage hs) (codeValues Q Z η)) :
    Extends R (codeLanguage hs) (codeValues Q Z η) p q ↔ le R p.val q.val :=
  realize_subAt R 1 0 _

def ChildCover (Q : A) :=
  ∀ a b, ∃ d, ChildClosed R M Q d ∧ R a d ∧ R b d

theorem childCover_triple {Q : A} (h : ChildCover R M Q) (a b c : A) :
    ∃ d, ChildClosed R M Q d ∧ R a d ∧ R b d ∧ R c d := by
  obtain ⟨d,hd,ha,hb⟩ := h a b
  obtain ⟨e,he,hc,_⟩ := h c c
  exact ⟨union R M d e,childClosed_union R M hd he,(mem_union R M _ _ _).2 (.inl ha),
    (mem_union R M _ _ _).2 (.inl hb),(mem_union R M _ _ _).2 (.inr hc)⟩

theorem childCover_quad {Q : A} (h : ChildCover R M Q) (a b c d : A) :
    ∃ e, ChildClosed R M Q e ∧ R a e ∧ R b e ∧ R c e ∧ R d e := by
  obtain ⟨s,hs,ha,hb⟩ := h a b
  obtain ⟨t,ht,hc,hd⟩ := h c d
  exact ⟨union R M s t,childClosed_union R M hs ht,(mem_union R M _ _ _).2 (.inl ha),
    (mem_union R M _ _ _).2 (.inl hb),(mem_union R M _ _ _).2 (.inr hc),
    (mem_union R M _ _ _).2 (.inr hd)⟩

theorem code_laws {k} (hs : Formula (k+5)) (Q : A) (Z : Tags (A:=A)) (η : Fin k → A)
    (hC : ChildCover R M Q) : CodeLaws R (codeLanguage hs) (codeValues Q Z η) := by
  have eTag := (mem_tagSet R M Z Z.eq).2 (.inl rfl)
  have mTag := (mem_tagSet R M Z Z.mem).2 (.inr (.inl rfl))
  let ee := code_eq R M hs Q Z η
  let mm := code_mem R M hs Q Z η
  let ll := code_below R hs Q Z η
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun p => (ll p p).2 (fun _ h => h)
  · exact fun p q r hp hq => (ll p r).2 (le_trans R ((ll p q).1 hp) ((ll q r).1 hq))
  · intro p q a b hp h
    obtain ⟨d,hd,ha,hb⟩ := hC a.val b.val
    obtain ⟨T,ht⟩ := exists_atomic_table R M Q d Z hd
    exact (ee p a b).2 ((atom_read R M Q d Z hd ht ha hb p.property eTag).2
      (eq_mono R M Q d Z T ht ha hb q.property p.property ((ll p q).1 hp)
        ((atom_read R M Q d Z hd ht ha hb q.property eTag).1 ((ee q a b).1 h))))
  · intro p q a b hp h
    obtain ⟨d,hd,ha,hb⟩ := hC a.val b.val
    obtain ⟨T,ht⟩ := exists_atomic_table R M Q d Z hd
    exact (mm p a b).2 ((atom_read R M Q d Z hd ht ha hb p.property mTag).2
      (mem_mono R M Q d Z T ht ha hb q.property p.property ((ll p q).1 hp)
        ((atom_read R M Q d Z hd ht ha hb q.property mTag).1 ((mm q a b).1 h))))
  · intro p a
    obtain ⟨d,hd,ha,_⟩ := hC a.val a.val
    obtain ⟨T,ht⟩ := exists_atomic_table R M Q d Z hd
    exact (ee p a a).2 ⟨d,T,hd,ha,ha,ht,eq_refl R M Q d Z T ht hd a.val ha p.val p.property⟩
  · intro p a b h
    obtain ⟨d,hd,ha,hb⟩ := hC a.val b.val
    obtain ⟨T,ht⟩ := exists_atomic_table R M Q d Z hd
    have he := (atom_read R M Q d Z hd ht ha hb p.property eTag).1 ((ee p a b).1 h)
    exact (ee p b a).2 ⟨d,T,hd,hb,ha,ht,
      (atlas_symmetry R M Q d Z T ht hd a.val ha b.val hb p.val p.property).1.1 he⟩
  · intro p a b c hab hbc
    obtain ⟨d,hd,ha,hb,hc⟩ := childCover_triple R M hC a.val b.val c.val
    obtain ⟨T,ht⟩ := exists_atomic_table R M Q d Z hd
    have h₁ := (atom_read R M Q d Z hd ht ha hb p.property eTag).1 ((ee p a b).1 hab)
    have h₂ := (atom_read R M Q d Z hd ht hb hc p.property eTag).1 ((ee p b c).1 hbc)
    exact (ee p a c).2 ⟨d,T,hd,ha,hc,ht,
      (atlas_congruence R M Q d Z T ht hd a.val ha b.val hb c.val hc p.val p.property).1 h₁ h₂⟩
  · intro p a a' b b' ha hb hm
    obtain ⟨d,hd,ha₀,ha₁,hb₀,hb₁⟩ := childCover_quad R M hC a.val a'.val b.val b'.val
    obtain ⟨T,ht⟩ := exists_atomic_table R M Q d Z hd
    have e₁ := (atom_read R M Q d Z hd ht ha₀ ha₁ p.property eTag).1 ((ee p a a').1 ha)
    have e₂ := (atom_read R M Q d Z hd ht hb₀ hb₁ p.property eTag).1 ((ee p b b').1 hb)
    have hm' := (atom_read R M Q d Z hd ht ha₀ hb₀ p.property mTag).1 ((mm p a b).1 hm)
    have e₁' := (atlas_symmetry R M Q d Z T ht hd a.val ha₀ a'.val ha₁ p.val p.property).1.1 e₁
    have hl := (atlas_congruence R M Q d Z T ht hd a'.val ha₁ a.val ha₀ b.val hb₀
      p.val p.property).2.1 e₁' hm'
    exact (mm p a' b').2 ⟨d,T,hd,ha₁,hb₁,ht,
      (atlas_congruence R M Q d Z T ht hd a'.val ha₁ b.val hb₀ b'.val hb₁ p.val p.property).2.2.1 hl e₂⟩

#print axioms code_laws
end KaragilaYuan.SyntacticForcingModel.InternalAtomic

