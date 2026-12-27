
import KYFinalRankFormulas

/-! Final model/rank assembly for §5. This module does not claim the
existence of the symmetric generic or the construction of the uniformly
supported sequence. It consumes the actual evaluated graph from that
construction, and derives nonclosure by ordinary elementarity. -/
namespace KYFinalRank

open FirstOrder
open scoped FirstOrder

universe u

def Functional (f : ZFSet.{u}) : Prop :=
  ∀ i a b, ZFSet.pair i a ∈ f → ZFSet.pair i b ∈ f → a=b

theorem actual_single {X : Set ZFSet.{u}} {α : Type*} (hX : TransitivePart X)
    (f : Term α) (v : α → X) :
    (single f).Realize v ↔ Functional (f.realize v).val := by
  simp only [single,gv,KYTailTransfer.realize_bindTail,sat_all1,Language.Formula.realize_inf,
    Language.Formula.realize_equal,realiza_graph hX,sh,bv,
    Language.Term.realize_var,Language.Term.realize_relabel,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h i a b ha hb
    obtain ⟨hi,haX⟩ := pairCoordinates_mem hX (f.realize v).property ha
    obtain ⟨_,hbX⟩ := pairCoordinates_mem hX (f.realize v).property hb
    exact congrArg Subtype.val (h ⟨i,hi⟩ ⟨a,haX⟩ ⟨b,hbX⟩ ⟨ha,hb⟩)
  · rintro h i a b ⟨ha,hb⟩
    exact Subtype.ext (h _ _ _ ha hb)

theorem elementary_functional {X N : Set ZFSet.{u}}
    (hX : TransitivePart X) (hN : TransitivePart N)
    (e : X ↪ₑ[memLanguage] N) (c : X) (hf : Functional c.val) :
    Functional (e c).val := by
  let v : Unit → X := fun _ => c
  let t : Term Unit := .var ()
  have h := (actual_single hX t v).mpr hf
  exact (actual_single hN t (e ∘ v)).mp ((e.map_formula (single t) v).2 h)

/-- Recover all relevant rows in the target by one sentence with three
parameters: the coordinate set, the family graph, and ω. No desired
target no-choice statement is taken as an assumption. -/
theorem elementary_allRows {X N : Set ZFSet.{u}}
    (hX : TransitivePart X) (hN : TransitivePart N) (e : X ↪ₑ[memLanguage] N) (A C I : X)
    (source : ∀ i ∈ A.val, ∃ d, ZFSet.pair i d ∈ C.val ∧ RowsOn I.val d ∧
      ¬ ∃ g ∈ X, KYRankGraph.ChoiceFor d g) :
    ∀ i ∈ (e A).val, ∃ d, ZFSet.pair i d ∈ (e C).val ∧ RowsOn (e I).val d ∧
      ¬ ∃ g ∈ N, KYRankGraph.ChoiceFor d g := by
  let env : Fin 3 → X := ![A,C,I]
  let varA : Term (Fin 3) := .var 0
  let varC : Term (Fin 3) := .var 1
  let varI : Term (Fin 3) := .var 2
  have h := (actual_allRows hX varA varC varI env).mpr source
  exact (actual_allRows hN varA varC varI (e ∘ env)).mp ((e.map_formula _ env).2 h)

noncomputable def ωSet : ZFSet.{u} := Ordinal.omega0.toZFSet

noncomputable def natSet (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

theorem mem_ωSet (a : ZFSet.{u}) : a ∈ ωSet ↔ ∃ n : ℕ, a = natSet n := by
  rw [ωSet,Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hb
    exact ⟨n,rfl⟩
  · rintro ⟨n,rfl⟩
    exact ⟨_,Ordinal.natCast_lt_omega0 n,rfl⟩

theorem natSet_inj : Function.Injective (natSet : ℕ → ZFSet.{u}) := by
  intro n m h
  have hh : (n : Ordinal.{u}) = (m : Ordinal.{u}) := Ordinal.toZFSet_injective h
  exact_mod_cast hh

/-- Exact graph of a sequence, not a metatheoretic enumeration merely
stating that each value exists. -/
def SeqGraph (w : ZFSet.{u}) (f : ℕ → ZFSet.{u}) : Prop :=
  ∀ p, p ∈ w ↔ ∃ n : ℕ, p = ZFSet.pair (natSet n) (f n)

def RelativeCountablyClosed (W N : Set ZFSet.{u}) : Prop :=
  ∀ {w : ZFSet.{u}} {f : ℕ → ZFSet.{u}},
    w ∈ W → SeqGraph w f → (∀ n, f n ∈ N) → w ∈ N

def Chooses (d : ZFSet.{u}) (f : ℕ → ZFSet.{u}) : Prop :=
  ∀ n, ∃ a, ZFSet.pair (natSet n) a ∈ d ∧ f n ∈ a

theorem sequence_is_actual_choice {d w : ZFSet.{u}} {f : ℕ → ZFSet.{u}}
    (hd : RowsOn ωSet d) (hw : SeqGraph w f) (hf : Chooses d f) :
    KYRankGraph.ChoiceFor d w := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨n,rfl⟩ := (hw _).mp hp
    obtain ⟨a,ha,hy⟩ := hf n
    exact ⟨_,a,_,ha,hy,rfl⟩
  · intro i a ha
    obtain ⟨n,rfl⟩ := (mem_ωSet i).mp (hd.1 _ _ ha)
    obtain ⟨b,hb,hy⟩ := hf n
    have he := hd.2 _ _ _ hb ha
    exact ⟨f n,he ▸ hy,(hw _).mpr ⟨n,rfl⟩⟩
  · intro i y z hy hz
    obtain ⟨n,hn⟩ := (hw _).mp hy
    obtain ⟨m,hm⟩ := (hw _).mp hz
    obtain ⟨hi,hy'⟩ := ZFSet.pair_injective hn
    obtain ⟨hj,hz'⟩ := ZFSet.pair_injective hm
    have he := natSet_inj (hi.symm.trans hj)
    simpa only [he] using hy'.trans (he.symm ▸ hz'.symm)

/-- This is the relative nonclosure statement for the actual rank
container V_(κ+1)^W. The old row hypotheses are checked in W and the
model argument promotes them, via the displayed formulas, into N.
The term w is the actual graph of the sequence glued at η. -/
theorem not_closed_of_rank_elementary {κ : Ordinal.{u}} {W N : Set ZFSet.{u}}
    (hW : TransitivePart W) (hN : TransitivePart N)
    (e : rankPart W κ ↪ₑ[memLanguage] N)
    (A C I : rankPart W κ)
    (hOldOmega : I.val = ωSet) (hFixedOmega : (e I).val = I.val)
    (hC : Functional C.val)
    (hOld : ∀ i ∈ A.val, ∃ d, ZFSet.pair i d ∈ C.val ∧ RowsOn ωSet d ∧
      ¬ ∃ g ∈ W, KYRankGraph.ChoiceFor d g)
    (η : N) (hη : η.val ∈ (e A).val)
    (d w : ZFSet.{u}) (hD : ZFSet.pair η.val d ∈ (e C).val)
    (hw : w ∈ W) (f : ℕ → ZFSet.{u}) (hSeq : SeqGraph w f) (hChoose : Chooses d f) :
    ¬ RelativeCountablyClosed W N := by
  have hR := rankPart_trans (κ := κ) hW
  have hOld' : ∀ i ∈ A.val, ∃ d, ZFSet.pair i d ∈ C.val ∧ RowsOn I.val d ∧
      ¬ ∃ g ∈ rankPart W κ, KYRankGraph.ChoiceFor d g := by
    intro i hi
    obtain ⟨d,hd,hr,hn⟩ := hOld i hi
    exact ⟨d,hd,hOldOmega.symm ▸ hr,fun ⟨g,hg,h⟩ => hn ⟨g,hg.1,h⟩⟩
  obtain ⟨d',hd',hr,hn⟩ := elementary_allRows hR hN e A C I hOld' η.val hη
  have he := elementary_functional hR hN e C hC _ _ _ hd' hD
  subst d'
  have hrow : RowsOn ωSet d := (hFixedOmega.trans hOldOmega) ▸ hr
  have hdN : d ∈ N := (pairCoordinates_mem hN (e C).property hD).2
  have hvals (n : ℕ) : f n ∈ N := by
    obtain ⟨a,ha,hy⟩ := hChoose n
    exact hN hy ((pairCoordinates_mem hN hdN ha).2)
  intro hcl
  exact hn ⟨w,hcl hw hSeq hvals,sequence_is_actual_choice hrow hSeq hChoose⟩

/-- If necessary, passing from nonexistence in V_(κ+1)^W back to
nonexistence in W uses the actual rank estimate for a Kuratowski graph. -/
theorem row_noChoice_absolute {κ : Ordinal.{u}} {W : Set ZFSet.{u}}
    (hκ : KYRankGraph.SuccClosed κ) {d : ZFSet.{u}} (hd : d.rank ≤ κ) :
    (¬ ∃ g ∈ W, KYRankGraph.ChoiceFor d g) ↔
      ¬ ∃ g ∈ rankPart W κ, KYRankGraph.ChoiceFor d g := by
  simpa only [rankPart,Set.mem_ofPred_eq,exists_and_left,and_assoc] using
    KYRankGraph.noChoice_iff_rankDomain hκ W d hd

#print axioms KYFinalRank.elementary_allRows
#print axioms KYFinalRank.not_closed_of_rank_elementary
#print axioms KYFinalRank.row_noChoice_absolute
end KYFinalRank

