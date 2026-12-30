import KYPortableCohenEval
import KYPortableSlicePairs

set_option Elab.async false
set_option maxHeartbeats 2600000

/-! The actual literal graph name for the §5 selector
α ↦ c_{α,n,0}. All stages and cutoff pairs are read from their
source sets, and Replacement constructs the graph inside that model. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableCheck PortableMove
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def SelectorPair (Q C top a n zero one v : A) : Prop :=
  ∃ L b r, Edge R C a L ∧ Check R top a b ∧ RowName R M Q L top a n zero one r ∧
    v=PortableSlice.pairName R M top b r

def selectorPairAt {k} (Q C top a n zero one v : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ.succ
  let body : Formula (k+3) := (pairMemAt (up C) (up a) 2).and
    ((checkAt (up top) (up a) 1).and
      ((rowNameAt (up Q) 2 (up top) (up a) (up n) (up zero) (up one) 0).and
        (PortableSlice.pairNameAt (up top) 1 0 (up v))))
  .ex (.ex (.ex body))

theorem realize_selectorPairAt {k} (Q C top a n zero one v : Fin k) (ρ : Fin k → A) :
    realize R (selectorPairAt Q C top a n zero one v) ρ ↔
      SelectorPair R M (ρ Q) (ρ C) (ρ top) (ρ a) (ρ n) (ρ zero) (ρ one) (ρ v) := by
  simp only [selectorPairAt,SelectorPair,realize,realize_edge R,realize_checkAt R,
    realize_rowNameAt R M,PortableSlice.realize_pairNameAt R M]
  rfl

def SelectorEntry (Q C top a n zero one w : A) : Prop :=
  ∃ v, SelectorPair R M Q C top a n zero one v ∧ w=pair R M top v

def selectorEntryAt {k} (Q C top a n zero one w : Fin k) : Formula k :=
  .ex ((selectorPairAt Q.succ C.succ top.succ a.succ n.succ zero.succ one.succ 0).and
    (pairAt w.succ top.succ 0))

theorem realize_selectorEntryAt {k} (Q C top a n zero one w : Fin k) (ρ : Fin k → A) :
    realize R (selectorEntryAt Q C top a n zero one w) ρ ↔
      SelectorEntry R M (ρ Q) (ρ C) (ρ top) (ρ a) (ρ n) (ρ zero) (ρ one) (ρ w) := by
  simp only [selectorEntryAt,SelectorEntry,realize,realize_selectorPairAt R M,realize_pairAt_any R M]
  rfl

def SelectorName (Q C D top n zero one t : A) : Prop :=
  ∀ w, R w t ↔ ∃ a, R a D ∧ SelectorEntry R M Q C top a n zero one w

def selectorNameAt {k} (Q C D top n zero one t : Fin k) : Formula k :=
  let body : Formula (k+1) := .ex ((Formula.mem 0 D.succ.succ).and
    (selectorEntryAt Q.succ.succ C.succ.succ top.succ.succ 0 n.succ.succ zero.succ.succ one.succ.succ 1))
  Axioms.all (Axioms.equiv (Formula.mem 0 t.succ) body)

theorem realize_selectorNameAt {k} (Q C D top n zero one t : Fin k) (ρ : Fin k → A) :
    realize R (selectorNameAt Q C D top n zero one t) ρ ↔
      SelectorName R M (ρ Q) (ρ C) (ρ D) (ρ top) (ρ n) (ρ zero) (ρ one) (ρ t) := by
  simp only [selectorNameAt,SelectorName,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_selectorEntryAt R M]
  rfl

theorem existsUnique_selectorPair (Q C D top n zero one : A) (hC : GraphOn R D C)
    {a : A} (ha : R a D) : ∃! v, SelectorPair R M Q C top a n zero one v := by
  obtain ⟨L,hL⟩ := hC.total a ha
  obtain ⟨b,hb,hbU⟩ := existsUnique_check R M top a
  obtain ⟨r,hr,hrU⟩ := existsUnique_rowName R M Q L top a n zero one
  refine ⟨_,⟨L,b,r,hL,hb,hr,rfl⟩,?_⟩
  rintro v ⟨L',b',r',hL',hb',hr',e⟩
  have hEq := hC.functional a L' L hL' hL
  exact e.trans (congrArg₂ (PortableSlice.pairName R M top) (hbU b' hb') (hrU r' (hEq ▸ hr')))

theorem existsUnique_selectorName (Q C D top n zero one : A) (hC : GraphOn R D C) :
    ∃! t, SelectorName R M Q C D top n zero one t := by
  let φ : Formula 8 := selectorEntryAt 2 3 4 1 5 6 7 0
  let σ : Fin 6 → A := ![Q,C,top,n,zero,one]
  have read (a w : A) : realize R φ (extend w (extend a σ)) ↔
      SelectorEntry R M Q C top a n zero one w :=
    realize_selectorEntryAt R M 2 3 4 1 5 6 7 0 (extend w (extend a σ))
  obtain ⟨t,ht⟩ := (ZFSyntax.realize_axReplacement R φ σ).mp
    ((ZFSyntax.realize_allClose R _).mp (M _ (.replacement φ)) σ) D (by
    intro a ha
    obtain ⟨z,hz,hU⟩ := existsUnique_selectorPair R M Q C D top n zero one hC ha
    refine ⟨pair R M top z,(read a _).mpr ⟨z,hz,rfl⟩,?_⟩
    intro w hw
    obtain ⟨z',hz',he⟩ := (read a w).mp hw
    exact he.trans (congrArg (pair R M top) (hU z' hz')))
  have hName (w : A) : R w t ↔ ∃ a, R a D ∧ SelectorEntry R M Q C top a n zero one w :=
    (ht w).trans (exists_congr (fun a => Iff.rfl.and (read a w)))
  exact ⟨t,hName,fun u hu => ext R M u t (fun w => (hu w).trans (hName w).symm)⟩

theorem selectorName_pair {Q C D top n zero one t : A} (hx : SelectorName R M Q C D top n zero one t)
    (p y : A) :
    R (pair R M p y) t ↔ p=top ∧ ∃ a, R a D ∧ SelectorPair R M Q C top a n zero one y := by
  rw [hx]
  constructor
  · rintro ⟨a,ha,y',hy',he⟩
    obtain ⟨e₁,e₂⟩ := pair_inj R M he
    exact ⟨e₁,a,ha,e₂.symm ▸ hy'⟩
  · rintro ⟨rfl,a,ha,hy⟩
    exact ⟨a,ha,y,hy,rfl⟩

variable (Q C D top G I Inc Act n zero one i : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) :=
  ⟨native_code_laws R M Q G I Inc Act⟩

structure SelectorActions : Type u where
  cutoff : GraphOn R D C
  topCondition : R top Q
  topLargest : ∀ p, R p Q → le R p top
  topFixed : ∀ g, R g G → CondMove R M Act g top top
  supportIn : R i I
  combine : PortableSlice.MeetSupports R M G I Inc
  zeroIn : ∀ a L, Edge R C a L → R zero L
  rows : ∀ a L, Edge R C a L → Actions R M Q L top G I Inc Act a n one i

variable (S : SelectorActions R M Q C D top G I Inc Act n zero one i)

include S in
theorem selectorName_closedHS {t : A} (h : SelectorName R M Q C D top n zero one t) :
    ClosedHS R M t Q G I Inc Act z₀ := by
  apply closedHS_of_children R M
  · refine PortableSlice.localOK_of_rows R M (fun w hw => ?_) ⟨i,S.supportIn,?_⟩
    · obtain ⟨a,_,v,_,e⟩ := (h w).mp hw
      exact ⟨top,S.topCondition,v,e⟩
    · intro g hg hG
      apply (moves_iff_steps R M Q Act g z₀ t t).mpr
      constructor <;> intro p y hp hy <;>
        obtain ⟨e,a,ha,L,b,r,hL,hb,hr,ey⟩ := (selectorName_pair R M h p y).mp hy <;>
        subst p <;> subst y
      all_goals
        have sr := S.rows a L hL
        have hrMove := sr.moves g hg ⟨zero,S.zeroIn a L hL⟩
        rw [sr.supportFixes g hg hG ⟨zero,S.zeroIn a L hL⟩] at hrMove
        exact ⟨top,_,S.topCondition,hy,S.topFixed g hg,
          PortableSlice.pairName_move R M S.topCondition (S.topFixed g hg)
            (check_moves R M hb S.topCondition (S.topFixed g hg))
            (rowName_move R M hr hr hrMove S.topCondition (S.topFixed g hg))⟩
  · intro y hy
    obtain ⟨p,_,hP⟩ := hy
    obtain ⟨_,a,ha,L,b,r,hL,hb,hr,ey⟩ := (selectorName_pair R M h p y).mp hP
    subst y
    have ck := check_closedHS R M (z:=z₀) (C:=Inc) hb S.topCondition S.supportIn S.topFixed
    have row := row_closedHS_of_actions R M (z:=z₀) (S.rows a L hL) ⟨zero,S.zeroIn a L hL⟩ hr
    have op {u v : A} (hu : ClosedHS R M u Q G I Inc Act z₀)
        (hv : ClosedHS R M v Q G I Inc Act z₀) :
        ClosedHS R M (PortableSlice.doubleName R M top u v) Q G I Inc Act z₀ :=
      PortableSlice.doubleName_closedHS R M S.topCondition S.topFixed S.combine hu hv
    exact op (op ck ck) (op ck row)

def literalSelector : A₀ := by
  let t := Classical.choose (existsUnique_selectorName R M Q C D top n zero one S.cutoff).exists
  have ht : SelectorName R M Q C D top n zero one t :=
    Classical.choose_spec (existsUnique_selectorName R M Q C D top n zero one S.cutoff).exists
  exact ⟨t,(realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend t d)).mpr
    (selectorName_closedHS R M Q C D top G I Inc Act n zero one i S ht)⟩

theorem literalSelector_exact :
    SelectorName R M Q C D top n zero one (literalSelector R M Q C D top G I Inc Act n zero one i S).val :=
  Classical.choose_spec (existsUnique_selectorName R M Q C D top n zero one S.cutoff).exists

#print axioms existsUnique_selectorName
#print axioms selectorName_closedHS
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
