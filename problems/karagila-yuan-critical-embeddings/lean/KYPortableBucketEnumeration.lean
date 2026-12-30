import KYPortableBucketLabels

/-! A genuine ordinal-enumeration name for one particular bucket.
Ground Choice labels the owned set of its fixed names; the enumeration
uses precisely this bucket's own stabilizing subgroup, not a global
choice of enumerations in the symmetric target. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableMove PortableCheck
open PortableCohen (existsUnique_graph_root)
open KYGroundModel.PortableMeasure (NamedChoice Graph edge)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Candidates (Q G Inc Act z D n X : A) : Prop :=
  ∀ a, R a X ↔ R a D ∧ Fixed R M Q G Inc Act z n a

theorem exists_candidates (Q G Inc Act z D n : A) :
    ∃ X, Candidates R M Q G Inc Act z D n X := by
  let φ : Def R (Fixed R M Q G Inc Act z n) :=
    ⟨6,fixedAt 1 2 3 4 5 6 0,![Q,G,Inc,Act,z,n],
      fun a => realize_fixedAt R M 1 2 3 4 5 6 0 (extend a ![Q,G,Inc,Act,z,n])⟩
  exact ⟨InternalZF.sep R M D φ,fun a => mem_sep R M D φ a⟩

def EnumItem (top E a w : A) : Prop :=
  ∃ i c, edge R M E a i ∧ Check R top i c ∧ w=pair R M top (PortableSlice.pairName R M top c a)

def enumItemAt {k} (top E a w : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ.succ
  .ex (.ex (.ex ((pairMemAt (up E) (up a) 2).and
    ((checkAt (up top) 2 1).and
      ((PortableSlice.pairNameAt (up top) 1 (up a) 0).and (pairAt (up w) (up top) 0))))))

theorem realize_enumItemAt {k} (top E a w : Fin k) (ρ : Fin k → A) :
    realize R (enumItemAt top E a w) ρ ↔ EnumItem R M (ρ top) (ρ E) (ρ a) (ρ w) := by
  simp only [enumItemAt,EnumItem,realize,realize_pairMemAt_any R M,realize_checkAt R,
    PortableSlice.realize_pairNameAt R M,realize_pairAt_any R M,edge]
  exact ⟨fun ⟨i,c,b,hi,hc,hb,he⟩ => ⟨i,c,hi,hc,he.trans (congrArg (pair R M (ρ top)) hb)⟩,
    fun ⟨i,c,hi,hc,he⟩ => ⟨i,c,_,hi,hc,rfl,he⟩⟩

def EnumerationRoot (top E X t : A) : Prop :=
  ∀ w, R w t ↔ ∃ a, R a X ∧ EnumItem R M top E a w

theorem existsUnique_enumeration_root {X O E : A} (lab : OrdinalLabels R M X O E) (top : A) :
    ∃! t, EnumerationRoot R M top E X t := by
  let φ : Formula 4 := enumItemAt 2 3 1 0
  let ρ : Fin 2 → A := ![top,E]
  have read (a w : A) : realize R φ (extend w (extend a ρ)) ↔ EnumItem R M top E a w :=
    realize_enumItemAt R M 2 3 1 0 (extend w (extend a ρ))
  have uniq (a : A) (ha : R a X) : ∃! w, realize R φ (extend w (extend a ρ)) := by
    obtain ⟨i,_,hi⟩ := lab.graph.total a ha
    obtain ⟨c,hc,hcU⟩ := existsUnique_check R M top i
    refine ⟨_,(read a _).2 ⟨i,c,hi,hc,rfl⟩,?_⟩
    intro w h
    obtain ⟨i',c',hi',hc',he⟩ := (read a w).1 h
    have ei := lab.graph.single a i' i hi' hi
    have ec := hcU c' (ei ▸ hc')
    exact he.trans (congrArg (pair R M top) (congrArg (fun c => PortableSlice.pairName R M top c a) ec))
  obtain ⟨t,ht,_⟩ := existsUnique_graph_root R M φ ρ X uniq
  have hh (w : A) : R w t ↔ ∃ a, R a X ∧ EnumItem R M top E a w :=
    (ht w).trans (exists_congr (fun a => Iff.rfl.and (read a w)))
  exact ⟨t,hh,fun s hs => ext R M s t (fun w => (hs w).trans (hh w).symm)⟩

theorem enumeration_root_entry {top E X t : A} (h : EnumerationRoot R M top E X t) (q w : A) :
    R (pair R M q w) t ↔ q=top ∧ ∃ a i c, R a X ∧ edge R M E a i ∧ Check R top i c ∧
      w=PortableSlice.pairName R M top c a := by
  rw [h]
  constructor
  · rintro ⟨a,ha,i,c,hi,hc,he⟩
    obtain ⟨hq,hw⟩ := pair_inj R M he
    exact ⟨hq,a,i,c,ha,hi,hc,hw⟩
  · rintro ⟨hq,a,i,c,ha,hi,hc,he⟩
    subst q
    exact ⟨a,ha,i,c,hi,hc,congrArg (pair R M top) he⟩

variable (Q G I Inc Act top Ω : A) (S : BucketActions R M Q G I Inc Act top Ω)
local notation "zero" => InternalOmega.zero R M
local notation "V" => nativeValues R M Q G I Inc Act
local notation "H" => HSCode R nativeLanguage V

include S in
theorem enumeration_closedHS {a D n X E t : A}
    (hn : R n Ω) (pool : DescPool R M Q a D) (hA : ClosedHS R M a Q G I Inc Act zero)
    (cands : Candidates R M Q G Inc Act zero D n X)
    (h : EnumerationRoot R M top E X t) : ClosedHS R M t Q G I Inc Act zero := by
  have hnI : R n I := S.index_exact ▸ hn
  have label (u : A) (hu : R u t) : ∃ y, u=pair R M top y :=
    by obtain ⟨a,_,i,c,_,_,he⟩ := (h u).1 hu; exact ⟨PortableSlice.pairName R M top c a,he⟩
  have fix (g : A) (hg : R g G) (hgn : R (pair R M n g) Inc) :
      Moves R M Q Act g zero t t := by
    apply (moves_iff_steps R M Q Act g zero t t).2
    constructor <;> intro p y _ hy <;>
      obtain ⟨ep,a',i,c,ha',_,hc,ey⟩ := (enumeration_root_entry R M h p y).1 hy <;>
      subst p <;> subst y <;>
      exact ⟨top,_,S.topCondition,hy,S.topFixed g hg,PortableSlice.pairName_move R M
        S.topCondition (S.topFixed g hg)
        (check_moves R M (z:=zero) hc S.topCondition (S.topFixed g hg))
        (((cands a').1 ha').2 g hg hgn)⟩
  apply closedHS_of_children R M
  · exact PortableSlice.localOK_of_rows R M (fun u hu => by
      obtain ⟨y,he⟩ := label u hu
      exact ⟨top,S.topCondition,y,he⟩) ⟨n,hnI,fix⟩
  · rintro y ⟨p,_,hy⟩
    obtain ⟨_,a',i,c,ha',_,hc,ey⟩ := (enumeration_root_entry R M h p y).1 hy
    subst y
    have cHS : ClosedHS R M c Q G I Inc Act zero := check_closedHS R M (C:=Inc) (z:=zero) hc S.topCondition hnI S.topFixed
    have aHS := closedHS_of_descendant R M hA ((pool a').1 ((cands a').1 ha').1)
    have op {x y : A} (hx : ClosedHS R M x Q G I Inc Act zero) (hy : ClosedHS R M y Q G I Inc Act zero) :
        ClosedHS R M (PortableSlice.doubleName R M top x y) Q G I Inc Act zero :=
      PortableSlice.doubleName_closedHS R M S.topCondition S.topFixed S.meet hx hy
    exact op (op cHS cHS) (op cHS aHS)

structure BucketEnumData {a : H} (D : BucketSequenceData R M Q G I Inc Act top Ω a)
    (n : {n : A // R n Ω}) where
  candidates : A
  exactCandidates : Candidates R M Q G Inc Act zero D.pool n.val candidates
  ord : A
  labels : A
  ordinalLabels : OrdinalLabels R M candidates ord labels
  code : H
  exactCode : EnumerationRoot R M top labels candidates code.val

include S in
theorem exists_bucket_enumeration (AC : NamedChoice R M) {a : H}
    (D : BucketSequenceData R M Q G I Inc Act top Ω a) (n : {n : A // R n Ω}) :
    Nonempty (BucketEnumData R M Q G I Inc Act top Ω D n) := by
  obtain ⟨X,hX⟩ := exists_candidates R M Q G Inc Act zero D.pool n.val
  obtain ⟨O,E,lab⟩ := labels_from_named_choice R M AC X
  obtain ⟨t,ht,_⟩ := existsUnique_enumeration_root R M lab top
  have read (x : A) : realize R nativeLanguage.hs (extend x V) ↔ ClosedHS R M x Q G I Inc Act zero :=
    realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend x V)
  have adm := enumeration_closedHS R M Q G I Inc Act top Ω S n.property D.exactPool
    ((read a.val).1 a.property) hX ht
  exact ⟨⟨X,hX,O,E,lab,⟨t,(read t).2 adm⟩,ht⟩⟩

#print axioms existsUnique_enumeration_root
#print axioms exists_bucket_enumeration
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket

