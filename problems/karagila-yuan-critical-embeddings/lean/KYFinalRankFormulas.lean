
import KYFinalRankSemantics

/-! The actual choice and row properties used by elementarity. The
only relation in the language is membership. -/
namespace KYFinalRank

open FirstOrder
open scoped FirstOrder

universe u
variable {α : Type*}

abbrev Term (α : Type*) := memLanguage.Term α
abbrev Formula (α : Type*) := memLanguage.Formula α

def sh (t : Term α) : Term (α ⊕ Unit) := t.relabel Sum.inl

def bv : Term (α ⊕ Unit) := .var (.inr ())

noncomputable def all1 (φ : Formula (α ⊕ Unit)) : Formula α := φ.iAlls Unit
noncomputable def ex1 (φ : Formula (α ⊕ Unit)) : Formula α := φ.iExs Unit

theorem sat_all1 {X : Set ZFSet.{u}} (φ : Formula (α ⊕ Unit)) (v : α → X) :
    (all1 φ).Realize v ↔ ∀ x : X, φ.Realize (Sum.elim v (fun _ => x)) := by
  rw [all1,Language.Formula.realize_iAlls]
  constructor
  · intro h x
    exact h (fun _ => x)
  · intro h f
    convert h (f ()) using 1

theorem sat_ex1 {X : Set ZFSet.{u}} (φ : Formula (α ⊕ Unit)) (v : α → X) :
    (ex1 φ).Realize v ↔ ∃ x : X, φ.Realize (Sum.elim v (fun _ => x)) := by
  rw [ex1,Language.Formula.realize_iExs]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f (),?_⟩
    convert h using 1
  · rintro ⟨x,h⟩
    exact ⟨fun _ => x,h⟩

noncomputable def gv (f i y : Term α) : Formula α :=
  KYTailTransfer.graphValue memRel f i y

noncomputable def avail (f i y : Term α) : Formula α :=
  ex1 ((gv (sh f) (sh i) bv) ⊓ (memRel.formula₂ (sh y) bv))

noncomputable def goodEntry (f p : Term α) : Formula α :=
  ex1 (ex1 ((KYTailTransfer.kuratowski memRel (sh (sh p)) (sh bv) bv) ⊓
    avail (sh (sh f)) (sh bv) bv))

noncomputable def typed (f g : Term α) : Formula α :=
  KYTailTransfer.bindTail (memRel.formula₂ bv (sh g)) (goodEntry (sh f) bv)

noncomputable def total (f g : Term α) : Formula α :=
  all1 (KYTailTransfer.bindTail (gv (sh (sh f)) (sh bv) bv)
    (ex1 ((memRel.formula₂ bv (sh bv)) ⊓ gv (sh (sh (sh g))) (sh (sh bv)) bv)))

noncomputable def single (g : Term α) : Formula α :=
  all1 (all1 (KYTailTransfer.bindTail
    ((gv (sh (sh (sh g))) (sh (sh bv)) (sh bv)) ⊓
      (gv (sh (sh (sh g))) (sh (sh bv)) bv))
    ((sh bv).equal bv)))

noncomputable def choiceFormula (f g : Term α) : Formula α :=
  (typed f g) ⊓ ((total f g) ⊓ single g)

theorem actual_choiceFormula {X : Set ZFSet.{u}} (hX : TransitivePart X)
    (f g : Term α) (v : α → X) :
    (choiceFormula f g).Realize v ↔ KYRankGraph.ChoiceFor (f.realize v).val (g.realize v).val := by
  let F := f.realize v
  let G := g.realize v
  have sem :
    (choiceFormula f g).Realize v ↔
      (∀ p : X, p.val ∈ G.val → ∃ i y a : X, p.val=ZFSet.pair i.val y.val ∧
        ZFSet.pair i.val a.val ∈ F.val ∧ y.val ∈ a.val) ∧
      (∀ i a : X, ZFSet.pair i.val a.val ∈ F.val →
        ∃ y : X, y.val ∈ a.val ∧ ZFSet.pair i.val y.val ∈ G.val) ∧
      (∀ i y z : X, ZFSet.pair i.val y.val ∈ G.val ∧ ZFSet.pair i.val z.val ∈ G.val → y=z) := by
    simp only [choiceFormula,typed,goodEntry,total,single,avail,gv,
      KYTailTransfer.realize_bindTail,sat_all1,sat_ex1,
      Language.Formula.realize_inf,Language.Formula.realize_equal,
      realiza_mem,realiza_pair hX,realiza_graph hX,sh,bv,
      Language.Term.realize_var, Language.Term.realize_relabel,
      Function.comp_def,Sum.elim_inl,Sum.elim_inr,F,G]
    aesop
  rw [sem]
  constructor
  · rintro ⟨ht,hc,hu⟩
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨i,y,a,he,ha,hy⟩ := ht ⟨p,hX hp G.property⟩ hp
      exact ⟨i.val,a.val,y.val,ha,hy,he⟩
    · intro i a ha
      obtain ⟨hi,haX⟩ := pairCoordinates_mem hX F.property ha
      obtain ⟨y,hy,hey⟩ := hc ⟨i,hi⟩ ⟨a,haX⟩ ha
      exact ⟨y.val,hy,hey⟩
    · intro i y z hy hz
      obtain ⟨hi,hyX⟩ := pairCoordinates_mem hX G.property hy
      obtain ⟨_,hzX⟩ := pairCoordinates_mem hX G.property hz
      exact congrArg Subtype.val (hu ⟨i,hi⟩ ⟨y,hyX⟩ ⟨z,hzX⟩ ⟨hy,hz⟩)
  · rintro ⟨ht,hc,hu⟩
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨i,a,y,ha,hy,he⟩ := ht _ hp
      obtain ⟨hi,haX⟩ := pairCoordinates_mem hX F.property ha
      exact ⟨⟨i,hi⟩,⟨y,hX hy haX⟩,⟨a,haX⟩,he,ha,hy⟩
    · intro i a ha
      obtain ⟨y,hy,hey⟩ := hc _ _ ha
      exact ⟨⟨y,hX hy a.property⟩,hy,hey⟩
    · rintro i y z ⟨hy,hz⟩
      exact Subtype.ext (hu _ _ _ hy hz)

/-- Only the index domain and single-valuedness are needed at the final
step; existence of a valid choice in every row is supplied by w itself. -/
def RowsOn (I f : ZFSet.{u}) : Prop :=
  (∀ i a, ZFSet.pair i a ∈ f → i ∈ I) ∧
  (∀ i a b, ZFSet.pair i a ∈ f → ZFSet.pair i b ∈ f → a=b)

noncomputable def domainBound (I f : Term α) : Formula α :=
  all1 (KYTailTransfer.bindTail (gv (sh (sh f)) (sh bv) bv)
    (memRel.formula₂ (sh bv) (sh (sh I))))

noncomputable def rowSpec (I f : Term α) : Formula α :=
  (domainBound I f) ⊓ ((single f) ⊓ (ex1 (choiceFormula (sh f) bv)).not)

theorem actual_rowSpec {X : Set ZFSet.{u}} (hX : TransitivePart X)
    (I f : Term α) (v : α → X) :
    (rowSpec I f).Realize v ↔
      RowsOn (I.realize v).val (f.realize v).val ∧
      ¬ ∃ g ∈ X, KYRankGraph.ChoiceFor (f.realize v).val g := by
  let Idx := I.realize v
  let F := f.realize v
  have sem :
      (rowSpec I f).Realize v ↔
        (∀ i a : X, ZFSet.pair i.val a.val ∈ F.val → i.val ∈ Idx.val) ∧
        (∀ i a b : X, ZFSet.pair i.val a.val ∈ F.val ∧ ZFSet.pair i.val b.val ∈ F.val → a=b) ∧
        (¬ ∃ g : X, KYRankGraph.ChoiceFor F.val g.val) := by
    simp only [rowSpec,domainBound,single,gv,
      KYTailTransfer.realize_bindTail,sat_all1,sat_ex1,
      Language.Formula.realize_inf,Language.Formula.realize_equal,Language.Formula.realize_not,
      actual_choiceFormula hX,realiza_mem,realiza_graph hX,sh,bv,
      Language.Term.realize_var, Language.Term.realize_relabel,
      Function.comp_def,Sum.elim_inl,Sum.elim_inr,Idx,F]
  rw [sem]
  constructor
  · rintro ⟨hd,hu,hn⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i a ha
      obtain ⟨hi,haX⟩ := pairCoordinates_mem hX F.property ha
      exact hd ⟨i,hi⟩ ⟨a,haX⟩ ha
    · intro i a b ha hb
      obtain ⟨hi,haX⟩ := pairCoordinates_mem hX F.property ha
      obtain ⟨_,hbX⟩ := pairCoordinates_mem hX F.property hb
      exact congrArg Subtype.val (hu ⟨i,hi⟩ ⟨a,haX⟩ ⟨b,hbX⟩ ⟨ha,hb⟩)
    · rintro ⟨g,hg,h⟩
      exact hn ⟨⟨g,hg⟩,h⟩
  · rintro ⟨⟨hd,hu⟩,hn⟩
    refine ⟨fun i a ha => hd _ _ ha,?_ ,?_⟩
    · rintro i a b ⟨ha,hb⟩
      exact Subtype.ext (hu _ _ _ ha hb)
    · rintro ⟨g,h⟩
      exact hn ⟨g.val,g.property,h⟩

noncomputable def allRows (A C I : Term α) : Formula α :=
  KYTailTransfer.bindTail (memRel.formula₂ bv (sh A))
    (ex1 ((gv (sh (sh C)) (sh bv) bv) ⊓ (rowSpec (sh (sh I)) bv)))

theorem actual_allRows {X : Set ZFSet.{u}} (hX : TransitivePart X)
    (A C I : Term α) (v : α → X) :
    (allRows A C I).Realize v ↔
      ∀ i ∈ (A.realize v).val, ∃ d,
        ZFSet.pair i d ∈ (C.realize v).val ∧ RowsOn (I.realize v).val d ∧
        ¬ ∃ g ∈ X, KYRankGraph.ChoiceFor d g := by
  simp only [allRows,KYTailTransfer.realize_bindTail,sat_ex1,
    Language.Formula.realize_inf,actual_rowSpec hX,gv,realiza_mem,realiza_graph hX,
    sh,bv,Language.Term.realize_var,Language.Term.realize_relabel,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h i hi
    obtain ⟨d,hD,hr,hn⟩ := h ⟨i,hX hi (A.realize v).property⟩ hi
    exact ⟨d.val,hD,hr,hn⟩
  · intro h i hi
    obtain ⟨d,hD,hr,hn⟩ := h i.val hi
    exact ⟨⟨d,(pairCoordinates_mem hX (C.realize v).property hD).2⟩,hD,hr,hn⟩

#print axioms KYFinalRank.actual_choiceFormula
#print axioms KYFinalRank.actual_allRows
end KYFinalRank

