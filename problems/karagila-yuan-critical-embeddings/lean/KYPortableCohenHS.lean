import KYPortableCohenNames
import KYPortableCheckHS

set_option Elab.async false
set_option maxHeartbeats 2400000

/-! Literal transport and supports for the Cohen row and block
constructors. Checking a decoded action code here means reading its
actual condition-pair graph, not assuming a separate action on names. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundHS GroundNameAction CanonicalDecoder
open PortableCheck PortableMove
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

structure RowMove (Q L Act a n one g ξ ξ' : A) : Prop where
  forward : ∀ p, R p Q → ∃ q, R q Q ∧ CondMove R M Act g p q
  backward : ∀ q, R q Q → ∃ p, R p Q ∧ CondMove R M Act g p q
  bits : ∀ p q δ, R p Q → R q Q → R δ L → CondMove R M Act g p q →
    (R (tuple R M a n ξ δ one) p ↔ R (tuple R M a n ξ' δ one) q)

theorem rowName_move {Q L top Act a n one g ξ ξ' x y z : A}
    (hx : RowName R M Q L top a n ξ one x) (hy : RowName R M Q L top a n ξ' one y)
    (action : RowMove R M Q L Act a n one g ξ ξ') (ht : R top Q)
    (fixed : CondMove R M Act g top top) :
    Moves R M Q Act g z x y := by
  apply (moves_iff_steps R M Q Act g z x y).mpr
  constructor
  · intro p c hp hc
    obtain ⟨_,δ,hδ,hBit,hcCheck⟩ := (row_entry R M hx p c).mp hc
    obtain ⟨q,hq,hMove⟩ := action.forward p hp
    have hp' := (action.bits p q δ hp hq hδ hMove).mp hBit
    exact ⟨q,c,hq,(row_entry R M hy q c).mpr ⟨hq,δ,hδ,hp',hcCheck⟩,hMove,
      check_moves R M hcCheck ht fixed⟩
  · intro q c hq hc
    obtain ⟨_,δ,hδ,hBit,hcCheck⟩ := (row_entry R M hy q c).mp hc
    obtain ⟨p,hp,hMove⟩ := action.backward q hq
    have hp' := (action.bits p q δ hp hq hδ hMove).mpr hBit
    exact ⟨p,c,hp,(row_entry R M hx p c).mpr ⟨hp,δ,hδ,hp',hcCheck⟩,hMove,
      check_moves R M hcCheck ht fixed⟩

theorem rowName_closedHS {Q L top G I Inc Act a n one ξ x z i : A}
    (hx : RowName R M Q L top a n ξ one x)
    (ht : R top Q) (hi : R i I) (fixed : ∀ g, R g G → CondMove R M Act g top top)
    (locality : ∀ g, R g G → R (pair R M i g) Inc → RowMove R M Q L Act a n one g ξ ξ) :
    ClosedHS R M x Q G I Inc Act z := by
  apply closedHS_of_children R M
  · refine ⟨?_,?_⟩
    · simp only [rootLabelledAt,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairAt_any R M]
      intro p hp
      obtain ⟨q,δ,y,hq,_,_,_,e⟩ := (hx p).mp hp
      exact ⟨q,hq,y,e⟩
    · simp only [uniformSymAt,realize,Axioms.realize_all,Axioms.realize_imp,realize_pairMemAt_any R M,
        realize_moveQuery R M]
      exact ⟨i,hi,fun g hg => rowName_move R M hx hx (locality g hg.1 hg.2) ht (fixed g hg.1)⟩
  · intro y hy
    obtain ⟨p,_,hp⟩ := hy
    obtain ⟨_,δ,_,_,hy⟩ := (row_entry R M hx p y).mp hp
    exact check_closedHS R M hy ht hi fixed

structure Actions (Q L top G I Inc Act a n one i : A) where
  topCondition : R top Q
  topLargest : ∀ p, R p Q → le R p top
  topFixed : ∀ g, R g G → CondMove R M Act g top top
  supportIn : R i I
  column : ∀ g, R g G → {ξ : A // R ξ L} ≃ {ξ : A // R ξ L}
  moves : ∀ g (hg : R g G) ξ, RowMove R M Q L Act a n one g ξ.val (column g hg ξ).val
  supportFixes : ∀ g (hg : R g G), R (pair R M i g) Inc →
    ∀ ξ, column g hg ξ=ξ

theorem row_closedHS_of_actions {Q L top G I Inc Act a n one i z : A}
    (S : Actions R M Q L top G I Inc Act a n one i)
    (ξ : {x : A // R x L}) {y : A} (hy : RowName R M Q L top a n ξ.val one y) :
    ClosedHS R M y Q G I Inc Act z := by
  refine rowName_closedHS R M hy S.topCondition S.supportIn S.topFixed (fun g hg hI => ?_)
  have h := S.moves g hg ξ
  rwa [S.supportFixes g hg hI ξ] at h

theorem blockName_moves_self {Q L top G I Inc Act a n one i x z : A}
    (S : Actions R M Q L top G I Inc Act a n one i)
    (hx : BlockName R M Q L top a n one x) {g : A} (hg : R g G) :
    Moves R M Q Act g z x x := by
  apply (moves_iff_steps R M Q Act g z x x).mpr
  constructor
  · intro p c _ hpc
    obtain ⟨hp,ξ,hξ,hc⟩ := (block_entry R M hx p c).mp hpc
    subst p
    let η := S.column g hg ⟨ξ,hξ⟩
    obtain ⟨e,he,_⟩ := existsUnique_rowName R M Q L top a n η.val one
    exact ⟨top,e,S.topCondition,(block_entry R M hx top e).mpr ⟨rfl,η.val,η.property,he⟩,
      S.topFixed g hg,rowName_move R M hc he (S.moves g hg ⟨ξ,hξ⟩) S.topCondition (S.topFixed g hg)⟩
  · intro p c _ hpc
    obtain ⟨hp,ξ,hξ,hc⟩ := (block_entry R M hx p c).mp hpc
    subst p
    let η := (S.column g hg).symm ⟨ξ,hξ⟩
    obtain ⟨e,he,_⟩ := existsUnique_rowName R M Q L top a n η.val one
    have h := S.moves g hg η
    have eq : S.column g hg η=⟨ξ,hξ⟩ := (S.column g hg).apply_symm_apply _
    rw [eq] at h
    exact ⟨top,e,S.topCondition,(block_entry R M hx top e).mpr ⟨rfl,η.val,η.property,he⟩,
      S.topFixed g hg,rowName_move R M he hc h S.topCondition (S.topFixed g hg)⟩

theorem block_closedHS_of_actions {Q L top G I Inc Act a n one i x z : A}
    (S : Actions R M Q L top G I Inc Act a n one i)
    (hx : BlockName R M Q L top a n one x) :
    ClosedHS R M x Q G I Inc Act z := by
  apply closedHS_of_children R M
  · refine ⟨?_,uniformSym_of_full_group_moves R M x Q G I Inc Act z i S.supportIn
      (fun g hg => blockName_moves_self R M S hx hg)⟩
    simp only [rootLabelledAt,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairAt_any R M]
    intro p hp
    obtain ⟨_,y,_,_,e⟩ := (hx p).mp hp
    exact ⟨top,S.topCondition,y,e⟩
  · intro y hy
    obtain ⟨p,_,hp⟩ := hy
    obtain ⟨_,ξ,hξ,hy⟩ := (block_entry R M hx p y).mp hp
    exact row_closedHS_of_actions R M S ⟨ξ,hξ⟩ hy

#print axioms row_closedHS_of_actions
#print axioms block_closedHS_of_actions
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
