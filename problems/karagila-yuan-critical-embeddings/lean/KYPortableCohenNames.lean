import KYPortableCheckFormation
import KYPriorEastonConditions

set_option Elab.async false
set_option maxHeartbeats 2400000

/-! Actual Cohen row and block codes in an arbitrary membership model.
The bit is in the actual Easton condition, using exactly the paper's
nested Kuratowski tuple; the attached child is the full internal check
name, not a name for an externally standard ordinal. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableCheck
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

noncomputable def tuple (a n ξ δ b : A) : A :=
  pair R M a (pair R M n (pair R M ξ (pair R M δ b)))

theorem realize_tupleAt {k} (o a n ξ δ b : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonConditions.tupleAt o a n ξ δ b) ρ ↔
      ρ o=tuple R M (ρ a) (ρ n) (ρ ξ) (ρ δ) (ρ b) := by
  simp only [PriorEastonConditions.tupleAt,realize,realize_pairAt_any R M]
  change (∃ p q r : A, ρ o=pair R M (ρ a) p ∧ p=pair R M (ρ n) q ∧
    q=pair R M (ρ ξ) r ∧ r=pair R M (ρ δ) (ρ b)) ↔ _
  constructor
  · rintro ⟨p,q,r,ho,hp,hq,hr⟩
    simpa only [hp,hq,hr,tuple] using ho
  · intro h
    exact ⟨_,_,_,h,rfl,rfl,rfl⟩

theorem realize_hasTupleAt {k} (p a n ξ δ b : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonConditions.hasTupleAt p a n ξ δ b) ρ ↔
      R (tuple R M (ρ a) (ρ n) (ρ ξ) (ρ δ) (ρ b)) (ρ p) := by
  simp only [PriorEastonConditions.hasTupleAt,UltrapowerSentence.boundedEx,
    realize,realize_tupleAt R M]
  change (∃ x, R x (ρ p) ∧ x=tuple R M (ρ a) (ρ n) (ρ ξ) (ρ δ) (ρ b)) ↔ _
  exact ⟨fun ⟨z,hz,e⟩ => e ▸ hz,fun h => ⟨_,h,rfl⟩⟩

def RowCell (Q L top a n ξ one w : A) : Prop :=
  ∃ p δ z, R p Q ∧ R δ L ∧ R (tuple R M a n ξ δ one) p ∧
    Check R top δ z ∧ w=pair R M p z

def rowCellAt {k} (Q L top a n ξ one w : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ.succ
  let cond : Formula (k+3) := (Formula.mem 2 (up Q)).and ((Formula.mem 1 (up L)).and
    ((PriorEastonConditions.hasTupleAt 2 (up a) (up n) (up ξ) 1 (up one)).and
      ((checkAt (up top) 1 0).and (pairAt (up w) 2 0))))
  .ex (.ex (.ex cond))

theorem realize_rowCellAt {k} (Q L top a n ξ one w : Fin k) (ρ : Fin k → A) :
    realize R (rowCellAt Q L top a n ξ one w) ρ ↔
      RowCell R M (ρ Q) (ρ L) (ρ top) (ρ a) (ρ n) (ρ ξ) (ρ one) (ρ w) := by
  simp only [rowCellAt,RowCell,realize,realize_hasTupleAt R M,realize_checkAt R,realize_pairAt_any R M]
  rfl

def RowName (Q L top a n ξ one t : A) : Prop :=
  ∀ w, R w t ↔ RowCell R M Q L top a n ξ one w

def rowNameAt {k} (Q L top a n ξ one t : Fin k) : Formula k :=
  Axioms.all (Axioms.equiv (Formula.mem 0 t.succ)
    (rowCellAt Q.succ L.succ top.succ a.succ n.succ ξ.succ one.succ 0))

theorem realize_rowNameAt {k} (Q L top a n ξ one t : Fin k) (ρ : Fin k → A) :
    realize R (rowNameAt Q L top a n ξ one t) ρ ↔
      RowName R M (ρ Q) (ρ L) (ρ top) (ρ a) (ρ n) (ρ ξ) (ρ one) (ρ t) := by
  simp only [rowNameAt,RowName,Axioms.realize_all,Axioms.realize_equiv,realize,realize_rowCellAt R M]
  rfl

theorem row_entry {Q L top a n ξ one t : A} (h : RowName R M Q L top a n ξ one t)
    (p z : A) :
    R (pair R M p z) t ↔ R p Q ∧ ∃ δ, R δ L ∧
      R (tuple R M a n ξ δ one) p ∧ Check R top δ z := by
  rw [h]
  constructor
  · rintro ⟨p',δ,z',hp',hδ,hbit,hcheck,he⟩
    obtain ⟨hp,hz⟩ := pair_inj R M he
    exact ⟨hp.symm ▸ hp',δ,hδ,hp.symm ▸ hbit,hz.symm ▸ hcheck⟩
  · rintro ⟨hp,δ,hδ,hBit,hz⟩
    exact ⟨p,δ,z,hp,hδ,hBit,hz,rfl⟩

theorem existsUnique_rowName (Q L top a n ξ one : A) :
    ∃! t, RowName R M Q L top a n ξ one t := by
  let φ := checkAt (n:=3) 2 1 0
  let σ : Fin 1 → A := fun _ => top
  have read (x y : A) : realize R φ (extend y (extend x σ)) ↔ Check R top x y :=
    realize_checkAt R 2 1 0 (extend y (extend x σ))
  obtain ⟨U,hU⟩ := (ZFSyntax.realize_axReplacement R φ σ).mp
    ((ZFSyntax.realize_allClose R _).mp (M _ (.replacement φ)) σ) L (by
    intro x _
    exact (existsUnique_congr (read x)).mpr (existsUnique_check R M top x))
  let test : Def R (RowCell R M Q L top a n ξ one) :=
    ⟨7,rowCellAt 1 2 3 4 5 6 7 0,![Q,L,top,a,n,ξ,one],
      fun w => realize_rowCellAt R M 1 2 3 4 5 6 7 0 (extend w ![Q,L,top,a,n,ξ,one])⟩
  let t := InternalZF.sep R M (product R M Q U) test
  have seq (w : A) : R w t ↔ RowCell R M Q L top a n ξ one w := by
    refine (mem_sep R M (product R M Q U) test w).trans ⟨And.right,fun he => ⟨?_,he⟩⟩
    obtain ⟨p,δ,z,hp,hδ,_,hck,e⟩ := he
    exact (mem_product R M Q U w).mpr ⟨p,z,hp,(hU z).mpr ⟨δ,hδ,(read δ z).mpr hck⟩,e⟩
  exact ⟨t,seq,fun u hu => ext R M u t (fun w => (hu w).trans (seq w).symm)⟩

def BlockCell (Q L top a n one w : A) : Prop :=
  ∃ ξ z, R ξ L ∧ RowName R M Q L top a n ξ one z ∧ w=pair R M top z

def blockCellAt {k} (Q L top a n one w : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ
  .ex (.ex ((Formula.mem 1 (up L)).and
    ((rowNameAt (up Q) (up L) (up top) (up a) (up n) 1 (up one) 0).and
      (pairAt (up w) (up top) 0))))

theorem realize_blockCellAt {k} (Q L top a n one w : Fin k) (ρ : Fin k → A) :
    realize R (blockCellAt Q L top a n one w) ρ ↔
      BlockCell R M (ρ Q) (ρ L) (ρ top) (ρ a) (ρ n) (ρ one) (ρ w) := by
  simp only [blockCellAt,BlockCell,realize,realize_rowNameAt R M,realize_pairAt_any R M]
  rfl

def BlockName (Q L top a n one t : A) : Prop :=
  ∀ w, R w t ↔ BlockCell R M Q L top a n one w

def blockNameAt {k} (Q L top a n one t : Fin k) : Formula k :=
  Axioms.all (Axioms.equiv (Formula.mem 0 t.succ)
    (blockCellAt Q.succ L.succ top.succ a.succ n.succ one.succ 0))

theorem realize_blockNameAt {k} (Q L top a n one t : Fin k) (ρ : Fin k → A) :
    realize R (blockNameAt Q L top a n one t) ρ ↔
      BlockName R M (ρ Q) (ρ L) (ρ top) (ρ a) (ρ n) (ρ one) (ρ t) := by
  simp only [blockNameAt,BlockName,Axioms.realize_all,Axioms.realize_equiv,realize,realize_blockCellAt R M]
  rfl

theorem block_entry {Q L top a n one t : A} (h : BlockName R M Q L top a n one t) (p y : A) :
    R (pair R M p y) t ↔ p=top ∧ ∃ ξ, R ξ L ∧ RowName R M Q L top a n ξ one y := by
  rw [h]
  constructor
  · rintro ⟨ξ,z,hξ,hz,e⟩
    obtain ⟨e₁,e₂⟩ := pair_inj R M e
    exact ⟨e₁,ξ,hξ,e₂.symm ▸ hz⟩
  · rintro ⟨rfl,ξ,hξ,hy⟩
    exact ⟨ξ,y,hξ,hy,rfl⟩

theorem existsUnique_blockName (Q L top a n one : A) :
    ∃! t, BlockName R M Q L top a n one t := by
  let φ : Formula 8 := .ex ((rowNameAt 3 4 5 6 7 2 8 0).and (pairAt 1 5 0))
  let σ : Fin 6 → A := ![Q,L,top,a,n,one]
  have read (ξ w : A) : realize R φ (extend w (extend ξ σ)) ↔
      ∃ z, RowName R M Q L top a n ξ one z ∧ w=pair R M top z := by
    simp only [φ,realize,realize_rowNameAt R M,realize_pairAt_any R M]
    rfl
  obtain ⟨t,ht⟩ := (ZFSyntax.realize_axReplacement R φ σ).mp
    ((ZFSyntax.realize_allClose R _).mp (M _ (.replacement φ)) σ) L (by
    intro ξ _
    obtain ⟨z,hz,hUnique⟩ := existsUnique_rowName R M Q L top a n ξ one
    refine ⟨pair R M top z,(read _ _).mpr ⟨z,hz,rfl⟩,?_⟩
    intro w hw
    obtain ⟨z',hz',eq⟩ := (read _ _).mp hw
    exact eq.trans (congrArg (pair R M top) (hUnique z' hz')))
  have h (w : A) : R w t ↔ BlockCell R M Q L top a n one w := by
    refine (ht w).trans ?_
    constructor
    · rintro ⟨ξ,hξ,hw⟩
      obtain ⟨z,hz,e⟩ := (read ξ w).mp hw
      exact ⟨ξ,z,hξ,hz,e⟩
    · rintro ⟨ξ,z,hξ,hz,e⟩
      exact ⟨ξ,hξ,(read ξ w).mpr ⟨z,hz,e⟩⟩
  exact ⟨t,h,fun u hu => ext R M u t (fun w => (hu w).trans (h w).symm)⟩

#print axioms existsUnique_rowName
#print axioms existsUnique_blockName
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
