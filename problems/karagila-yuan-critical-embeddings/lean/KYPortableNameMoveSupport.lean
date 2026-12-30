import KYPortableNameMoveExists

set_option Elab.async false
set_option maxHeartbeats 1750000

/-! Transport the actual HS guard along a name move using only the
condition-level conjugacy of the given support groups. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction CanonicalDecoder GroundHS
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def CondCompose (Q Act g h k : A) : Prop :=
  ∀ p q r, R p Q → R q Q → R r Q →
    CondMove R M Act g p q → CondMove R M Act h q r → CondMove R M Act k p r

def ComposeAt (D Q Act g h k z a : A) : Prop :=
  ∀ b, R b D → ∀ c, R c D →
    Moves R M Q Act g z a b → Moves R M Q Act h z b c → Moves R M Q Act k z a c

private def composeFormula {n : ℕ} (D Q Act g h k z a : Fin n) : Formula n :=
  let s (i : Fin n) := i.succ.succ
  Axioms.all (Axioms.imp (.mem 0 D.succ)
    (Axioms.all (Axioms.imp (.mem 0 (s D)) (Axioms.imp
      ((moveQueryAt (s a) 1 (s Q) (s Act) (s g) (s z)).and
       (moveQueryAt 1 0 (s Q) (s Act) (s h) (s z)))
      (moveQueryAt (s a) 0 (s Q) (s Act) (s k) (s z))))))

private theorem realize_compose {n} (D Q Act g h k z a : Fin n) (ρ : Fin n → A) :
    realize R (composeFormula D Q Act g h k z a) ρ ↔
      ComposeAt R M (ρ D) (ρ Q) (ρ Act) (ρ g) (ρ h) (ρ k) (ρ z) (ρ a) := by
  simp only [composeFormula,ComposeAt,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_moveQuery R M,and_imp]
  rfl

theorem moves_compose_bounded (D Q Act g h k z : A)
    (hD : ChildClosed R M Q D) (hCompose : CondCompose R M Q Act g h k) :
    ∀ a, R a D → ComposeAt R M D Q Act g h k z a := by
  apply inductionOn_def R M (child_setWF R M Q D)
    (show InternalZF.Def R (fun a => ¬ ComposeAt R M D Q Act g h k z a) from
      ⟨7,.not (composeFormula 1 2 3 4 5 6 7 0),![D,Q,Act,g,h,k,z],fun a =>
        not_congr (realize_compose R M 1 2 3 4 5 6 7 0 (extend a ![D,Q,Act,g,h,k,z]))⟩)
  intro a ha ih b hb c hc hab hbc
  have ab := (moves_iff_steps R M Q Act g z a b).mp hab
  have bc := (moves_iff_steps R M Q Act h z b c).mp hbc
  apply (moves_iff_steps R M Q Act k z a c).mpr
  constructor
  · intro p a₁ hp ha₁
    obtain ⟨q,b₁,hq,hb₁,hg,hB₁⟩ := ab.1 p a₁ hp ha₁
    obtain ⟨r,c₁,hr,hc₁,hh,hC₁⟩ := bc.1 q b₁ hq hb₁
    have h1 : child R M Q a₁ a := ⟨p,hp,ha₁⟩
    exact ⟨r,c₁,hr,hc₁,hCompose p q r hp hq hr hg hh,
      ih a₁ (hD a ha a₁ h1) h1 b₁ (hD b hb b₁ ⟨q,hq,hb₁⟩)
        c₁ (hD c hc c₁ ⟨r,hr,hc₁⟩) hB₁ hC₁⟩
  · intro r c₁ hr hc₁
    obtain ⟨q,b₁,hq,hb₁,hh,hC₁⟩ := bc.2 r c₁ hr hc₁
    obtain ⟨p,a₁,hp,ha₁,hg,hB₁⟩ := ab.2 q b₁ hq hb₁
    have h1 : child R M Q a₁ a := ⟨p,hp,ha₁⟩
    exact ⟨p,a₁,hp,ha₁,hCompose p q r hp hq hr hg hh,
      ih a₁ (hD a ha a₁ h1) h1 b₁ (hD b hb b₁ ⟨q,hq,hb₁⟩)
        c₁ (hD c hc c₁ ⟨r,hr,hc₁⟩) hB₁ hC₁⟩

theorem moves_compose {Q Act g h k z a b c : A}
    (hCompose : CondCompose R M Q Act g h k)
    (hab : Moves R M Q Act g z a b) (hbc : Moves R M Q Act h z b c) :
    Moves R M Q Act k z a c := by
  obtain ⟨D,hD,ha,hb,hc⟩ := childCover_triple R M (childCover_of_ZF R M Q) a b c
  exact moves_compose_bounded R M D Q Act g h k z hD hCompose a ha b hb c hc hab hbc

private def lineageFormula {n : ℕ} (Q Act g z a b' : Fin n) : Formula n :=
  .ex ((reachAt a.succ 0 Q.succ).and (moveQueryAt 0 b'.succ Q.succ Act.succ g.succ z.succ))

private theorem realize_lineage {n} (Q Act g z a b' : Fin n) (ρ : Fin n → A) :
    realize R (lineageFormula Q Act g z a b') ρ ↔
      ∃ a', RankedReach R M (ρ Q) (ρ a) a' ∧ Moves R M (ρ Q) (ρ Act) (ρ g) (ρ z) a' (ρ b') := by
  simp only [lineageFormula,realize,realize_reachAt_any R M,realize_moveQuery R M]
  rfl

/-- Every descendant of a moved name has a moved predecessor in the
original name's descendants, via an owned child-closed Separation set. -/
theorem moves_descendant {Q Act g z a b b' : A} (h : Moves R M Q Act g z a b)
    (hb' : RankedReach R M Q b b') :
    ∃ a', RankedReach R M Q a a' ∧ Moves R M Q Act g z a' b' := by
  obtain ⟨D,hD,hb,_⟩ := childCover_of_ZF R M Q b b'
  let φ : InternalZF.Def R (fun y => ∃ x, RankedReach R M Q a x ∧ Moves R M Q Act g z x y) :=
    ⟨5,lineageFormula 1 2 3 4 5 0,![Q,Act,g,z,a],fun y =>
      realize_lineage R M 1 2 3 4 5 0 (extend y ![Q,Act,g,z,a])⟩
  let E := InternalZF.sep R M D φ
  have hE : ChildClosed R M Q E := by
    intro y hy v hv
    obtain ⟨hyD,x,hx,hm⟩ := (mem_sep R M D φ y).mp hy
    obtain ⟨q,hq,hqv⟩ := hv
    obtain ⟨p,u,hp,hpu,_,hu⟩ := ((moves_iff_steps R M Q Act g z x y).mp hm).2 q v hq hqv
    exact (mem_sep R M D φ v).mpr
      ⟨hD y hyD v ⟨q,hq,hqv⟩,u,rankedReach_child R M hx ⟨p,hp,hpu⟩,hu⟩
  have hbE := (mem_sep R M D φ b).mpr ⟨hb,a,rankedReach_self R M Q a,h⟩
  exact ((mem_sep R M D φ b').mp (rankedReach_mem_closed R M hb' hbE hE)).2

def ConjugatesSupports (Q G I Inc Act g : A) : Prop :=
  ∀ i, R i I → ∃ j, R j I ∧ ∀ h, R h G → R (pair R M j h) Inc →
    ∃ f k, R f G ∧ R (pair R M i f) Inc ∧
      CondCompose R M Q Act f g k ∧ CondTriangle R M Q Act g h k

theorem uniformSym_exact (a Q G I Inc Act z : A) :
    realize R (uniformSymAt 0 1 2 3 4 5 6) (![a,Q,G,I,Inc,Act,z] : Fin 7 → A) ↔
      ∃ i, R i I ∧ ∀ h, R h G → R (pair R M i h) Inc → Moves R M Q Act h z a a := by
  simp only [uniformSymAt,realize,Axioms.realize_all,Axioms.realize_imp,realize_pairMemAt_any R M,
    realize_moveQuery R M,and_imp]
  rfl

/-- Movement preserves the original hereditary-symmetry guard from
literal condition-level support conjugacy. The target is an actual
moved, well-labelled code, not an ambient forcing name. -/
theorem moves_closedHS {Q G I Inc Act g z a b : A}
    (hConj : ConjugatesSupports R M Q G I Inc Act g)
    (ha : ClosedHS R M a Q G I Inc Act z) (hb : Proper R M Q b)
    (hmove : Moves R M Q Act g z a b) :
    ClosedHS R M b Q G I Inc Act z := by
  apply (closedHS_iff_every_internal_descendant R M b Q G I Inc Act z).mpr
  intro b' hb'
  have hr := (rankedReach_iff_every_owned_closed R M Q b b').mpr hb'
  obtain ⟨a',ha',hm⟩ := moves_descendant R M hmove hr
  have hLocal := (closedHS_iff_every_internal_descendant R M a Q G I Inc Act z).mp ha a'
    ((rankedReach_iff_every_owned_closed R M Q a a').mp ha')
  have hSym : realize R (uniformSymAt 0 1 2 3 4 5 6)
      (![a',Q,G,I,Inc,Act,z] : Fin 7 → A) := hLocal.2
  obtain ⟨i,hi,hI⟩ := (uniformSym_exact R M a' Q G I Inc Act z).mp hSym
  obtain ⟨j,hj,hJ⟩ := hConj i hi
  refine ⟨(realize_labelled R M 0 1 (![b',Q,G,I,Inc,Act,z] : Fin 7 → A)).mpr (hb b' hr),
    (uniformSym_exact R M b' Q G I Inc Act z).mpr ⟨j,hj,?_⟩⟩
  intro h hG hh
  obtain ⟨f,k,hf,hif,hComp,hTri⟩ := hJ h hG hh
  exact moves_triangle R M hTri hm (moves_compose R M hComp (hI f hf hif) hm)

#print axioms moves_closedHS
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
