
import KYFinalRankOrbit

/-! Transport the genuine graph assertion that the canonical f_n selects
a member of block n at every source coordinate. This removes separately
assuming the corresponding choice assertion in the target. -/
namespace KYFinalRank
open FirstOrder
open scoped FirstOrder
universe u

def SelectsAtEveryCoord (A C f idx : ZFSet.{u}) : Prop :=
  ∀ i ∈ A, ∃ d a y, ZFSet.pair i d ∈ C ∧ ZFSet.pair idx a ∈ d ∧
    ZFSet.pair i y ∈ f ∧ y ∈ a

noncomputable def choosesAt {α : Type*} (C f idx i : Term α) : Formula α :=
  ex1 ((gv (sh C) (sh i) bv) ⊓
    ex1 ((gv (sh bv) (sh (sh idx)) bv) ⊓
      ex1 ((gv (sh (sh (sh f))) (sh (sh (sh i))) bv) ⊓ (memRel.formula₂ bv (sh bv)))))

noncomputable def selectorFormula {α : Type*} (A C f idx : Term α) : Formula α :=
  KYTailTransfer.bindTail (memRel.formula₂ bv (sh A))
    (choosesAt (sh C) (sh f) (sh idx) bv)

theorem actual_selector {X : Set ZFSet.{u}} {α : Type*} (hX : TransitivePart X)
    (A C f idx : Term α) (v : α → X) :
    (selectorFormula A C f idx).Realize v ↔
      SelectsAtEveryCoord (A.realize v).val (C.realize v).val (f.realize v).val (idx.realize v).val := by
  simp only [selectorFormula,choosesAt,KYTailTransfer.realize_bindTail,sat_ex1,
    gv,Language.Formula.realize_inf,realiza_mem,realiza_graph hX,sh,bv,
    Language.Term.realize_var,Language.Term.realize_relabel,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h i hi
    obtain ⟨d,hd,a,ha,y,hy,hya⟩ := h ⟨i,hX hi (A.realize v).property⟩ hi
    exact ⟨d.val,a.val,y.val,hd,ha,hy,hya⟩
  · intro h i hi
    obtain ⟨d,a,y,hd,ha,hy,hya⟩ := h i.val hi
    have hdX := (pairCoordinates_mem hX (C.realize v).property hd).2
    have haX := (pairCoordinates_mem hX hdX ha).2
    have hyX := hX hya haX
    exact ⟨⟨d,hdX⟩,hd,⟨a,haX⟩,ha,⟨y,hyX⟩,hy,hya⟩

theorem elementary_actual_selector {X N : Set ZFSet.{u}}
    (hX : TransitivePart X) (hN : TransitivePart N) (e : X ↪ₑ[memLanguage] N)
    (A C f i : X) (h : SelectsAtEveryCoord A.val C.val f.val i.val) :
    SelectsAtEveryCoord (e A).val (e C).val (e f).val (e i).val := by
  let v : Fin 4 → X := ![A,C,f,i]
  let tA : Term (Fin 4) := .var 0
  let tC : Term (Fin 4) := .var 1
  let tf : Term (Fin 4) := .var 2
  let ti : Term (Fin 4) := .var 3
  have hh := (actual_selector hX tA tC tf ti v).mpr h
  exact (actual_selector hN tA tC tf ti (e ∘ v)).mp ((e.map_formula _ v).2 hh)

theorem target_choices_at_high_coord {X N : Set ZFSet.{u}}
    (hX : TransitivePart X) (hN : TransitivePart N) (e : X ↪ₑ[memLanguage] N)
    (A C : X) (f idx : ℕ → X)
    (hC : Functional C.val)
    (hOldChoice : ∀ n, SelectsAtEveryCoord A.val C.val (f n).val (idx n).val)
    (hidx : ∀ n, (e (idx n)).val=natSet n)
    (η : N) (hη : η.val∈(e A).val) (d : ZFSet.{u}) (hd : ZFSet.pair η.val d ∈ (e C).val) :
    ∃ a : ℕ → ZFSet.{u}, (∀ n, ZFSet.pair η.val (a n) ∈ (e (f n)).val) ∧ Chooses d a := by
  have each (n : ℕ) : ∃ y, ZFSet.pair η.val y ∈ (e (f n)).val ∧
      ∃ a, ZFSet.pair (natSet n) a ∈ d ∧ y ∈ a := by
    obtain ⟨d',a,y,hC',ha,hy,hya⟩ :=
      elementary_actual_selector hX hN e A C (f n) (idx n) (hOldChoice n) η.val hη
    have he := elementary_functional hX hN e C hC _ _ _ hC' hd
    exact ⟨y,hy,a,(hidx n) ▸ (he ▸ ha),hya⟩
  choose a hn using each
  exact ⟨a,fun n => (hn n).1,fun n => (hn n).2⟩

/-- The top-level orbit result with the choice condition read from the
canonical source graphs, rather than supplied in the target. -/
theorem not_closed_of_canonical_orbit {P G : Type u} [Preorder P] [Group G] [MulAction G P]
    (V : KYGroundModel.GroundArena P) (H : ℕ → Subgroup G) (Γ : Set P)
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    {κ ζ : Ordinal.{u}} {N : Set ZFSet.{u}}
    (hN : TransitivePart N) (e : rankPart (EvalW V H Γ) κ ↪ₑ[memLanguage] N)
    (A C I : rankPart (EvalW V H Γ) κ) (hI : I.val=ωSet) (hI' : (e I).val=I.val)
    (hC : Functional C.val)
    (hOld : ∀ i ∈ A.val, ∃ d, ZFSet.pair i d ∈ C.val ∧ RowsOn ωSet d ∧
      ¬ ∃ g ∈ EvalW V H Γ, KYRankGraph.ChoiceFor d g)
    (η : N) (hη : η.val ∈ (e A).val) (hηOrd : η.val=ζ.toZFSet) (hhigh : κ≤ζ)
    (d : ZFSet.{u}) (hD : ZFSet.pair η.val d ∈ (e C).val)
    (m : ℕ) (p top : P) (hp : p ∈ Γ) (ht : top ∈ Γ) (htop : ∀ g : G, g • top = top)
    (up : ∀ {q r}, q ∈ Γ → q ≤ r → r ∈ Γ)
    (dir : ∀ {q r}, q ∈ Γ → r ∈ Γ → ∃ s ∈ Γ, s ≤ q ∧ s ≤ r)
    (ord : ∀ (h : H m) (q r : P), (h : G) • q ≤ (h : G) • r ↔ q ≤ r)
    (z : ℕ → KYForcingNames.Name P)
    (hz : ∀ n, KYForcingNames.Name.HS (UniformSupportChoice.ActualNameBridge.acceptable H) (z n))
    (hAdmit : V.admits (orbitSeqName H m p top z))
    (f idx : ℕ → rankPart (EvalW V H Γ) κ)
    (g : ℕ → H m → rankPart (EvalW V H Γ) κ)
    (hF : ∀ n, Functional (f n).val) (hG : ∀ n h, Functional (g n h).val)
    (bounds : ∀ n (h : H m), ∃ (β : Ordinal.{u}) (b : rankPart (EvalW V H Γ) κ),
      β<κ ∧ b.val=β.toZFSet ∧ (e b).val=b.val ∧ AgreeTail (f n).val (g n h).val A.val b.val)
    (hOldChoice : ∀ n, SelectsAtEveryCoord A.val C.val (f n).val (idx n).val)
    (hidx : ∀ n, (e (idx n)).val=natSet n)
    (activeValue : ∀ n (h : H m), (h : G) • p ∈ Γ →
      ZFSet.pair η.val (KYForcingNames.Name.val Γ ((h : G) • z n)) ∈ (e (g n h)).val) :
    ¬ RelativeCountablyClosed (EvalW V H Γ) N := by
  obtain ⟨a,ha,ha'⟩ := target_choices_at_high_coord (rankPart_trans (evalW_trans V H Γ))
    hN e A C f idx hC hOldChoice hidx η hη d hD
  exact not_closed_of_actual_orbit V H Γ hH hnorm hN e A C I hI hI' hC hOld η hη hηOrd hhigh
    d hD m p top hp ht htop up dir ord z hz hAdmit f g hF hG bounds a ha activeValue ha'

#print axioms KYFinalRank.target_choices_at_high_coord
#print axioms KYFinalRank.not_closed_of_canonical_orbit
end KYFinalRank

