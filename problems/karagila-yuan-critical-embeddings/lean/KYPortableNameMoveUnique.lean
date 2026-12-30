import KYPortableNameMoveOrbit

set_option Elab.async false
set_option maxHeartbeats 1600000

/-! The literal move query is functional for internally well-labelled
names. Uniqueness is proved by internal definable induction. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction CanonicalDecoder GroundHS
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Labelled (Q a : A) : Prop :=
  ∀ p, R p a → ∃ q b, R q Q ∧ p=pair R M q b

def Proper (Q a : A) : Prop :=
  ∀ b, RankedReach R M Q a b → Labelled R M Q b

theorem realize_labelled {n} (a Q : Fin n) (ρ : Fin n → A) :
    realize R (rootLabelledAt a Q) ρ ↔ Labelled R M (ρ Q) (ρ a) := by
  simp only [rootLabelledAt,Labelled,realize,Axioms.realize_all,Axioms.realize_imp,realize_pairAt_any R M]
  constructor
  · intro h p hp
    obtain ⟨q,hq,b,hb⟩ := h p hp
    exact ⟨q,b,hq,hb⟩
  · intro h p hp
    obtain ⟨q,b,hq,hb⟩ := h p hp
    exact ⟨q,hq,b,hb⟩

theorem realize_proper {n} (a Q : Fin n) (ρ : Fin n → A) :
    realize R (decodesAt a Q) ρ ↔ Proper R M (ρ Q) (ρ a) := by
  simp only [decodesAt,Proper,Axioms.realize_all,Axioms.realize_imp,
    realize_reachAt_any R M,realize_labelled R M]
  rfl

theorem proper_label {Q a : A} (h : Proper R M Q a) : Labelled R M Q a :=
  h a (rankedReach_self R M Q a)

theorem proper_child {Q a b : A} (h : Proper R M Q a) (hb : child R M Q b a) :
    Proper R M Q b := by
  intro c hc
  apply h
  apply (rankedReach_iff_every_owned_closed R M Q a c).mpr
  intro d hd hcl
  exact rankedReach_mem_closed R M hc (hcl a hd b hb) hcl

theorem proper_of_children {Q a : A} (ha : Labelled R M Q a)
    (hChild : ∀ b, child R M Q b a → Proper R M Q b) : Proper R M Q a := by
  intro b hb
  rcases rankedReach_split R M hb with rfl|⟨c,hc,hr⟩
  · exact ha
  · exact hChild c hc b hr

def CondUnique (Q Act g : A) : Prop :=
  ∀ p q q', R p Q → R q Q → R q' Q →
    CondMove R M Act g p q → CondMove R M Act g p q' → q=q'

def UniqueAt (D Q Act g z a : A) : Prop :=
  ∀ b, R b D → ∀ c, R c D →
    Proper R M Q b → Proper R M Q c →
    Moves R M Q Act g z a b → Moves R M Q Act g z a c → b=c

private def uniqueFormula {n : ℕ} (D Q Act g z a : Fin n) : Formula n :=
  let s (i : Fin n) := i.succ.succ
  Axioms.all (Axioms.imp (.mem 0 D.succ)
    (Axioms.all (Axioms.imp (.mem 0 (s D)) (Axioms.imp
      ((decodesAt 1 (s Q)).and ((decodesAt 0 (s Q)).and
        ((moveQueryAt (s a) 1 (s Q) (s Act) (s g) (s z)).and
         (moveQueryAt (s a) 0 (s Q) (s Act) (s g) (s z)))))
      (.eq 1 0)))))

private theorem realize_unique {n} (D Q Act g z a : Fin n) (ρ : Fin n → A) :
    realize R (uniqueFormula D Q Act g z a) ρ ↔ UniqueAt R M (ρ D) (ρ Q) (ρ Act) (ρ g) (ρ z) (ρ a) := by
  simp only [uniqueFormula,UniqueAt,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_moveQuery R M,realize_proper R M,and_imp]
  rfl

theorem moves_unique_bounded (D Q Act g z : A)
    (hD : ChildClosed R M Q D) (hCond : CondUnique R M Q Act g) :
    ∀ a, R a D → UniqueAt R M D Q Act g z a := by
  apply inductionOn_def R M (child_setWF R M Q D)
    (show InternalZF.Def R (fun a => ¬ UniqueAt R M D Q Act g z a) from
      ⟨5,.not (uniqueFormula 1 2 3 4 5 0),![D,Q,Act,g,z],fun a =>
        not_congr (realize_unique R M 1 2 3 4 5 0 (extend a ![D,Q,Act,g,z]))⟩)
  intro a ha ih b hb c hc hB hC hmB hmC
  have incl (b c : A) (hb : R b D) (hc : R c D)
      (hB : Proper R M Q b) (hC : Proper R M Q c)
      (hmB : Moves R M Q Act g z a b) (hmC : Moves R M Q Act g z a c) :
      sub R b c := by
    intro p hp
    obtain ⟨q,x,hq,rfl⟩ := proper_label R M hB p hp
    obtain ⟨r,u,hr,hu,hq',hux⟩ := ((moves_iff_steps R M Q Act g z a b).mp hmB).2 q x hq hp
    obtain ⟨q',y,hqQ,hy,hq'',huy⟩ := ((moves_iff_steps R M Q Act g z a c).mp hmC).1 r u hr hu
    have source : child R M Q u a := ⟨r,hr,hu⟩
    have bChild : child R M Q x b := ⟨q,hq,hp⟩
    have cChild : child R M Q y c := ⟨q',hqQ,hy⟩
    have he := hCond r q q' hr hq hqQ hq' hq''
    have hxy := ih u (hD a ha u source) source
      x (hD b hb x bChild) y (hD c hc y cChild)
      (proper_child R M hB bChild) (proper_child R M hC cChild) hux huy
    exact he.symm ▸ hxy.symm ▸ hy
  exact ext R M b c (fun p => ⟨incl b c hb hc hB hC hmB hmC p,incl c b hc hb hC hB hmC hmB p⟩)

theorem moves_unique {Q Act g z a b c : A} (hCond : CondUnique R M Q Act g)
    (hB : Proper R M Q b) (hC : Proper R M Q c)
    (hmB : Moves R M Q Act g z a b) (hmC : Moves R M Q Act g z a c) :
    b=c := by
  obtain ⟨D,hD,ha,hb,hc⟩ := childCover_triple R M (childCover_of_ZF R M Q) a b c
  exact moves_unique_bounded R M D Q Act g z hD hCond a ha b hb c hc hB hC hmB hmC

#print axioms moves_unique
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
