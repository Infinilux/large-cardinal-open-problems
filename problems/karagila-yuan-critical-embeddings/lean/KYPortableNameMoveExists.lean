import KYPortableNameMoveUnique

set_option Elab.async false
set_option maxHeartbeats 1700000

/-! Actual formation of moved name codes from the literal portable
query. The new root is collected by internal Replacement; the
induction treats every model-owned child without an external rank. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction CanonicalDecoder GroundHS GroundDischarge
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def CondTotal (Q Act g : A) : Prop :=
  ∀ p, R p Q → ∃ q, R q Q ∧ CondMove R M Act g p q

def MoveEntry (Q Act g z x y : A) : Prop :=
  ∃ p a q b, x=pair R M p a ∧ R p Q ∧ R q Q ∧ CondMove R M Act g p q ∧
    Proper R M Q b ∧ Moves R M Q Act g z a b ∧ y=pair R M q b

private def entryFormula {n : ℕ} (Q Act g z x y : Fin n) : Formula n :=
  let s (i : Fin n) := i.succ.succ.succ.succ
  .ex (.ex (.ex (.ex ((pairAt (s x) 3 2).and
    ((Formula.mem 3 (s Q)).and ((Formula.mem 1 (s Q)).and
      ((innerPairAt (s Act) (s g) 3 1).and
        ((decodesAt 0 (s Q)).and ((moveQueryAt 2 0 (s Q) (s Act) (s g) (s z)).and
          (pairAt (s y) 1 0))))))))))

private theorem realize_entry {n} (Q Act g z x y : Fin n) (ρ : Fin n → A) :
    realize R (entryFormula Q Act g z x y) ρ ↔ MoveEntry R M (ρ Q) (ρ Act) (ρ g) (ρ z) (ρ x) (ρ y) := by
  simp only [entryFormula,MoveEntry,realize,realize_pairAt_any R M,realize_condMove R M,
    realize_proper R M,realize_moveQuery R M]
  rfl

theorem moved_entry_unique {Q Act g z x y y' : A}
    (hCond : CondUnique R M Q Act g)
    (hy : MoveEntry R M Q Act g z x y) (hy' : MoveEntry R M Q Act g z x y') : y=y' := by
  obtain ⟨p,a,q,b,hx,hp,hq,hAct,hB,hMove,he⟩ := hy
  obtain ⟨p',a',q',b',hx',hp',hq',hAct',hB',hMove',he'⟩ := hy'
  obtain ⟨rfl,rfl⟩ := pair_inj R M (hx.symm.trans hx')
  exact he.trans ((congrArg₂ (pair R M) (hCond p q q' hp hq hq' hAct hAct')
    (moves_unique R M hCond hB hB' hMove hMove')).trans he'.symm)

def HasMove (Q Act g z a : A) : Prop :=
  Proper R M Q a → ∃ b, Proper R M Q b ∧ Moves R M Q Act g z a b

private def hasMoveFormula {n : ℕ} (Q Act g z a : Fin n) : Formula n :=
  Axioms.imp (decodesAt a Q)
    (.ex ((decodesAt 0 Q.succ).and (moveQueryAt a.succ 0 Q.succ Act.succ g.succ z.succ)))

private theorem realize_hasMove {n} (Q Act g z a : Fin n) (ρ : Fin n → A) :
    realize R (hasMoveFormula Q Act g z a) ρ ↔ HasMove R M (ρ Q) (ρ Act) (ρ g) (ρ z) (ρ a) := by
  simp only [hasMoveFormula,HasMove,Axioms.realize_imp,realize,realize_proper R M,realize_moveQuery R M]
  rfl

/-- The Replacement instance is over the entries of this literal root,
not over an external family of evaluations. -/
theorem moved_root_from_children (Q Act g z a : A)
    (hTotal : CondTotal R M Q Act g) (hUnique : CondUnique R M Q Act g)
    (ha : Labelled R M Q a) (hc : ∀ c, child R M Q c a → HasMove R M Q Act g z c)
    (hcProper : ∀ c, child R M Q c a → Proper R M Q c) :
    ∃ b, Proper R M Q b ∧ Moves R M Q Act g z a b := by
  let φ : Formula 6 := entryFormula 2 3 4 5 1 0
  let ρ : Fin 4 → A := ![Q,Act,g,z]
  have read (x y : A) : realize R φ (extend y (extend x ρ)) ↔ MoveEntry R M Q Act g z x y :=
    realize_entry R M 2 3 4 5 1 0 (extend y (extend x ρ))
  have hrep := (ZFSyntax.realize_axReplacement R φ ρ).mp
    ((ZFSyntax.realize_allClose R _).mp (M _ (.replacement φ)) ρ)
  obtain ⟨b,hb⟩ := hrep a (fun x hx => by
    obtain ⟨p,c,hp,hpc⟩ := ha x hx
    have hChild : child R M Q c a := ⟨p,hp,hpc ▸ hx⟩
    obtain ⟨q,hq,hAct⟩ := hTotal p hp
    obtain ⟨d,hd,hm⟩ := hc c hChild (hcProper c hChild)
    have hentry : MoveEntry R M Q Act g z x (pair R M q d) :=
      ⟨p,c,q,d,hpc,hp,hq,hAct,hd,hm,rfl⟩
    exact ⟨_,(read x _).mpr hentry,fun y hy =>
      moved_entry_unique R M hUnique ((read x y).mp hy) hentry⟩)
  have exactEntries (y : A) : R y b ↔ ∃ p c q d, R (pair R M p c) a ∧ R p Q ∧ R q Q ∧
      CondMove R M Act g p q ∧ Proper R M Q d ∧ Moves R M Q Act g z c d ∧ y=pair R M q d := by
    constructor
    · intro hy
      obtain ⟨x,hx,h⟩ := (hb y).mp hy
      obtain ⟨p,c,q,d,rfl,hp,hq,hAct,hd,hm,he⟩ := (read x y).mp h
      exact ⟨p,c,q,d,hx,hp,hq,hAct,hd,hm,he⟩
    · rintro ⟨p,c,q,d,hpc,hp,hq,hAct,hd,hm,he⟩
      exact (hb y).mpr ⟨_,hpc,(read _ y).mpr ⟨p,c,q,d,rfl,hp,hq,hAct,hd,hm,he⟩⟩
  refine ⟨b,proper_of_children R M ?_ ?_,(moves_iff_steps R M Q Act g z a b).mpr ⟨?_,?_⟩⟩
  · intro y hy
    obtain ⟨_,_,q,d,_,_,hq,_,_,_,he⟩ := (exactEntries y).mp hy
    exact ⟨q,d,hq,he⟩
  · rintro d ⟨q,_,hqd⟩
    obtain ⟨_,_,q',d',_,_,_,_,hd,_,he⟩ := (exactEntries _).mp hqd
    exact (pair_inj R M he).2.symm ▸ hd
  · intro p c hp hpc
    have hChild : child R M Q c a := ⟨p,hp,hpc⟩
    obtain ⟨q,hq,hAct⟩ := hTotal p hp
    obtain ⟨d,hd,hm⟩ := hc c hChild (hcProper c hChild)
    exact ⟨q,d,hq,(exactEntries _).mpr ⟨p,c,q,d,hpc,hp,hq,hAct,hd,hm,rfl⟩,hAct,hm⟩
  · intro q d _ hqd
    obtain ⟨p,c,q',d',hpc,hp,_,hAct,_,hm,he⟩ := (exactEntries _).mp hqd
    obtain ⟨rfl,rfl⟩ := pair_inj R M he
    exact ⟨p,c,hp,hpc,hAct,hm⟩

theorem moves_exists_bounded (D Q Act g z : A)
    (hD : ChildClosed R M Q D) (hTotal : CondTotal R M Q Act g)
    (hUnique : CondUnique R M Q Act g) :
    ∀ a, R a D → HasMove R M Q Act g z a := by
  apply inductionOn_def R M (child_setWF R M Q D)
    (show InternalZF.Def R (fun a => ¬ HasMove R M Q Act g z a) from
      ⟨4,.not (hasMoveFormula 1 2 3 4 0),![Q,Act,g,z],fun a =>
        not_congr (realize_hasMove R M 1 2 3 4 0 (extend a ![Q,Act,g,z]))⟩)
  intro a ha ih h
  exact moved_root_from_children R M Q Act g z a hTotal hUnique (proper_label R M h)
    (fun c hc => ih c (hD a ha c hc) hc) (fun c hc => proper_child R M h hc)

theorem exact_moved_name {Q Act g z a : A} (hTotal : CondTotal R M Q Act g)
    (hUnique : CondUnique R M Q Act g) (h : Proper R M Q a) :
    ∃! b, Proper R M Q b ∧ Moves R M Q Act g z a b := by
  obtain ⟨D,hD,ha,_⟩ := childCover_of_ZF R M Q a a
  obtain ⟨b,hb,hm⟩ := moves_exists_bounded R M D Q Act g z hD hTotal hUnique a ha h
  exact ⟨b,⟨hb,hm⟩,fun c hc => moves_unique R M hUnique hc.1 hb hc.2 hm⟩

#print axioms exact_moved_name
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
