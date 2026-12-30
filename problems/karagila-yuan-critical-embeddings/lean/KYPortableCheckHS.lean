import KYPortableCheckFormation

set_option Elab.async false
set_option maxHeartbeats 1700000

/-! Exact entries and hereditary symmetry of source-model check names.
Only the top condition, not all conditions, is required to be fixed. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge GroundNameAction CanonicalDecoder
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

include M in
theorem check_entries {top x t : A} (h : Check R top x t) (p : A) :
    R p t ↔ ∃ b y, R b x ∧ Check R top b y ∧ p=pair R M top y := by
  obtain ⟨D,G,hG,hx,ht⟩ := h
  refine (hG.rows x hx t ht p).trans ?_
  apply exists_congr
  intro b
  apply exists_congr
  intro y
  apply and_congr_right
  intro hb
  have hbD := hG.transitive hb hx
  refine Iff.and ?_ (nativePair_iff_pair R M p top y)
  constructor
  · intro h
    exact ⟨D,G,hG,hbD,h⟩
  · intro h
    obtain ⟨z,hz⟩ := hG.graph.total b hbD
    have eq := check_unique R M h ⟨D,G,hG,hbD,hz⟩
    exact eq.symm ▸ hz

theorem check_entry_pair {top x t : A} (h : Check R top x t) (p y : A) :
    R (pair R M p y) t ↔ p=top ∧ ∃ b, R b x ∧ Check R top b y := by
  rw [check_entries R M h]
  constructor
  · rintro ⟨b,y',hb,hby,he⟩
    obtain ⟨e,e'⟩ := pair_inj R M he
    exact ⟨e,b,hb,e'.symm ▸ hby⟩
  · rintro ⟨rfl,b,hb,hby⟩
    exact ⟨b,y,hb,hby,rfl⟩

include M in
theorem closed_pool {Q top x t : A} (hx : Check R top x t) :
    ∃ D, ChildClosed R M Q D ∧ R t D ∧
      ∀ y, R y D → ∃ a, Check R top a y := by
  obtain ⟨E,hE,ht,_⟩ := childCover_of_ZF R M Q t t
  let φ : InternalZF.Def R (fun y => ∃ a, Check R top a y) :=
    ⟨1,.ex (checkAt 2 0 1),fun _ => top,fun y => by
      simp only [realize,realize_checkAt R]
      rfl⟩
  let D := InternalZF.sep R M E φ
  have hD (y : A) : R y D ↔ R y E ∧ ∃ a, Check R top a y := mem_sep R M E φ y
  refine ⟨D,?_,(hD t).mpr ⟨ht,x,hx⟩,fun y hy => ((hD y).mp hy).2⟩
  intro y hy z hz
  obtain ⟨hyE,a,ha⟩ := (hD y).mp hy
  refine (hD z).mpr ⟨hE y hyE z hz,?_⟩
  obtain ⟨p,_,hpz⟩ := hz
  obtain ⟨_,b,_,hb⟩ := (check_entry_pair R M ha p z).mp hpz
  exact ⟨b,hb⟩

include M in
theorem check_moves {Q top x t Act g z : A} (hx : Check R top x t)
    (ht : R top Q) (hg : PortableMove.CondMove R M Act g top top) :
    PortableMove.Moves R M Q Act g z t t := by
  obtain ⟨D,hD,hxD,hPool⟩ := closed_pool R M (Q:=Q) hx
  refine inductionOn_def R M (child_setWF R M Q D)
    (show InternalZF.Def R (fun a => ¬ PortableMove.Moves R M Q Act g z a a) from
      ⟨4,.not (moveQueryAt 0 0 1 2 3 4),![Q,Act,g,z],fun a =>
        not_congr (PortableMove.realize_moveQuery R M 0 0 1 2 3 4 (extend a ![Q,Act,g,z]))⟩)
    (fun a ha ih => ?_) t hxD
  obtain ⟨b,hb⟩ := hPool a ha
  apply (PortableMove.moves_iff_steps R M Q Act g z a a).mpr
  constructor <;> intro p c hp hpc <;>
    obtain ⟨e,_,_,_⟩ := (check_entry_pair R M hb p c).mp hpc <;>
    subst p <;> exact ⟨top,c,ht,hpc,hg,ih c (hD a ha c ⟨top,ht,hpc⟩) ⟨top,ht,hpc⟩⟩

include M in
theorem check_closedHS {Q G I C Act z i top x t : A} (hx : Check R top x t)
    (ht : R top Q) (hi : R i I)
    (hTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top) :
    ClosedHS R M t Q G I C Act z := by
  obtain ⟨D,hD,htD,hPool⟩ := closed_pool R M (Q:=Q) hx
  apply (closedHS_iff_every_internal_descendant R M t Q G I C Act z).mpr
  intro y hy
  have hyD := hy D htD hD
  obtain ⟨a,ha⟩ := hPool y hyD
  refine ⟨?_,PortableMove.uniformSym_of_full_group_moves R M y Q G I C Act z i hi
    (fun g hg => check_moves R M ha ht (hTop g hg))⟩
  simp only [rootLabelledAt,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairAt_any R M]
  intro p hp
  obtain ⟨b,y',hb,hname,he⟩ := (check_entries R M ha p).mp hp
  exact ⟨top,ht,y',he⟩

#print axioms check_closedHS
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
