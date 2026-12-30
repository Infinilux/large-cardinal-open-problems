import KYSyntacticInternalOrderType
import KYSyntacticInternalOmega

/-! Internal ordinal arithmetic tools using only coded Foundation and
Separation. No well-foundedness of the ambient membership relation is used. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open InternalOmega (succ mem_succ zero not_mem_zero not_self)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def CodedOrdinal (a : A) : Prop :=
  InternalTransitive R a ∧ ∀ x y, R x a → R y a → x=y ∨ R x y ∨ R y x

include M in
theorem CodedOrdinal.member {a b : A} (ha : CodedOrdinal R a) (hb : R b a) :
    CodedOrdinal R b := by
  have ht := setWF_linear_trans R M (membership_setWF R M a) ha.2
  exact ⟨fun x y hxy hy => ht x y b (ha.1 x y hxy (ha.1 y b hy hb)) (ha.1 y b hy hb) hb hxy hy,
    fun x y hx hy => ha.2 x y (ha.1 x b hx hb) (ha.1 y b hy hb)⟩

theorem CodedOrdinal.succ {a : A} (ha : CodedOrdinal R a) : CodedOrdinal R (InternalOmega.succ R M a) := by
  constructor
  · intro x y hxy hy
    rcases (mem_succ R M _ _).1 hy with rfl|hya
    · exact (mem_succ R M _ _).2 (Or.inr hxy)
    · exact (mem_succ R M _ _).2 (Or.inr (ha.1 _ _ hxy hya))
  · intro x y hx hy
    rcases (mem_succ R M _ _).1 hx with rfl|hxa
    · rcases (mem_succ R M _ _).1 hy with rfl|hya
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hya)
    · rcases (mem_succ R M _ _).1 hy with rfl|hya
      · exact Or.inr (Or.inl hxa)
      · exact ha.2 _ _ hxa hya

private def differenceDef (b : A) : Def R (fun x => ¬ R x b) :=
  ⟨1,.not (.mem 0 1),![b],by intro x; rfl⟩

include M in
theorem CodedOrdinal.first_difference {a b : A} (ha : CodedOrdinal R a)
    (hb : CodedOrdinal R b) (h : ¬ sub R a b) :
    ∃ t, R t a ∧ (∀ x, R x t ↔ R x a ∧ R x b) := by
  classical
  let d := sep R M a (differenceDef R b)
  have hd (x : A) : R x d ↔ R x a ∧ ¬ R x b := mem_sep R M _ _ _
  have hbad : ∃ x, R x a ∧ ¬ R x b := by
    by_contra hn
    exact h (fun x hx => by by_contra hb'; exact hn ⟨x,hx,hb'⟩)
  obtain ⟨t,ht,hmin⟩ := membership_setWF R M a d (fun x hx => ((hd x).1 hx).1)
    (by obtain ⟨x,hx,hb'⟩ := hbad; exact ⟨x,(hd x).2 ⟨hx,hb'⟩⟩)
  have hta : R t a := ((hd t).1 ht).1
  have htb : ¬ R t b := ((hd t).1 ht).2
  refine ⟨t,hta,fun x => ⟨fun hx => ?_,fun ⟨hxa,hxb⟩ => ?_⟩⟩
  · have hxa := ha.1 _ _ hx hta
    exact ⟨hxa,by
      by_contra hxb
      exact hmin x ((hd x).2 ⟨hxa,hxb⟩) hx⟩
  · rcases ha.2 x t hxa hta with rfl|hxt|htx
    · exact (htb hxb).elim
    · exact hxt
    · exact (htb (hb.1 _ _ htx hxb)).elim

include M in
theorem CodedOrdinal.sub_or_sub {a b : A} (ha : CodedOrdinal R a) (hb : CodedOrdinal R b) :
    sub R a b ∨ sub R b a := by
  classical
  by_cases hab : sub R a b
  · exact Or.inl hab
  · apply Or.inr
    by_contra hba
    obtain ⟨x,hxa,hx⟩ := CodedOrdinal.first_difference R M ha hb hab
    obtain ⟨y,hyb,hy⟩ := CodedOrdinal.first_difference R M hb ha hba
    have e := ext R M x y (fun z => (hx z).trans ((and_comm).trans (hy z).symm))
    have hxb : R x b := e.symm ▸ hyb
    have hxx := (hx x).2 ⟨hxa,hxb⟩
    exact InternalOmega.not_self R M x hxx

include M in
theorem CodedOrdinal.eq_or_mem_of_sub {a b : A} (ha : CodedOrdinal R a)
    (hb : CodedOrdinal R b) (h : sub R a b) : a=b ∨ R a b := by
  classical
  by_cases hba : sub R b a
  · exact Or.inl (ext R M a b (fun x => ⟨h x,hba x⟩))
  · obtain ⟨t,htb,ht⟩ := CodedOrdinal.first_difference R M hb ha hba
    have e := ext R M a t (fun x => ⟨fun hx => (ht x).2 ⟨h x hx,hx⟩,
      fun hx => ((ht x).1 hx).2⟩)
    exact Or.inr (e.symm ▸ htb)

include M in
theorem CodedOrdinal.sub_of_not_mem {a b : A} (ha : CodedOrdinal R a)
    (hb : CodedOrdinal R b) (h : ¬ R b a) : sub R a b := by
  rcases CodedOrdinal.sub_or_sub R M ha hb with h'|h'
  · exact h'
  · rcases CodedOrdinal.eq_or_mem_of_sub R M hb ha h' with e|hba
    · exact fun _ hx => e.symm ▸ hx
    · exact (h hba).elim

theorem CodedOrdinal.succ_sub {a b : A} (hb : CodedOrdinal R b) (h : R a b) :
    sub R (InternalOmega.succ R M a) b := by
  intro x hx
  rcases (mem_succ R M _ _).1 hx with rfl|hx'
  · exact h
  · exact hb.1 _ _ hx' h

#print axioms CodedOrdinal.first_difference
#print axioms CodedOrdinal.sub_of_not_mem
end KaragilaYuan.SyntacticForcingModel.InternalZF
