
import KYFinalRankTail
import KYActualNameGluing
import GroundChoiceSequences

/-! Final §5 wiring for the actual orbit-union name and the existing
set-coded sequence name. Ground admission and forced-value truth on an
active translated branch are distinguished from hereditary symmetry. -/
namespace KYFinalRank

open FirstOrder KYForcingNames KYForcingNames.Name
open KYGroundModel UniformSupportChoice.ActualNameBridge
open scoped FirstOrder

universe u

variable {P G : Type u} [Preorder P] [Group G] [MulAction G P]

abbrev EvalW (V : GroundArena P) (H : ℕ → Subgroup G) (Γ : Set P) : Set ZFSet.{u} :=
  {x | InW V (acceptable H) Γ x}

omit [Preorder P] in
theorem evalW_trans (V : GroundArena P) (H : ℕ → Subgroup G) (Γ : Set P) :
    TransitivePart (EvalW V H Γ) := by
  intro a b ha hb
  exact KYGroundModel.transitive hb ha

theorem acceptable_upward (H : ℕ → Subgroup G) :
    ∀ K ∈ acceptable H, ∀ L : Subgroup G, K ≤ L → L ∈ acceptable H := by
  rintro K ⟨n,hn⟩ L hL
  exact ⟨n,hn.trans hL⟩

theorem acceptable_conjugation (H : ℕ → Subgroup G) (normal : ∀ n, (H n).Normal) :
    ∀ K ∈ acceptable H, ∀ g : G, K.map (MulAut.conj g).toMonoidHom ∈ acceptable H := by
  rintro K ⟨m,hm⟩ g
  refine ⟨m,?_⟩
  intro x hx
  exact ⟨g⁻¹*x*g,hm ((normal m).conj_mem' x hx g),by
    simp [MulAut.conj_apply,← mul_assoc]⟩

noncomputable def orbitTerms (H : ℕ → Subgroup G) (m : ℕ) (p : P)
    (z : ℕ → Name P) : ℕ → Name P :=
  fun n => Name.glue (H m) (z n) p

noncomputable def orbitSeqName (H : ℕ → Subgroup G) (m : ℕ) (p top : P)
    (z : ℕ → Name P) : Name P :=
  actualSeqName top natSet (orbitTerms H m p z)

theorem orbitSeq_hs (H : ℕ → Subgroup G) (hH : Antitone H)
    (hnorm : ∀ n, (H n).Normal) (m : ℕ) (p top : P) (htop : ∀ g : G, g • top = top)
    (z : ℕ → Name P) (hz : ∀ n, Name.HS (acceptable H) (z n)) :
    Name.HS (acceptable H) (orbitSeqName H m p top z) := by
  apply actualSeqName_hs hH top htop natSet (orbitTerms H m p z)
  · exact ⟨m,fun n g hg => Name.smul_glue (H m) ⟨g,hg⟩ (z n) p⟩
  · intro n
    exact Name.hs_glue (acceptable H) (acceptable_upward H)
      (acceptable_conjugation H hnorm) (H m) ⟨m,le_rfl⟩ (z n) (hz n) p

/-- Realization of the actual sequence graph. Identity of active branch
values can be supplied separately by `actual_high_values_eq`. -/
theorem orbitSeq_val (H : ℕ → Subgroup G) (m : ℕ) (p top : P) (z : ℕ → Name P)
    (Γ : Set P) (hp : p ∈ Γ) (ht : top ∈ Γ)
    (up : ∀ {q r}, q ∈ Γ → q ≤ r → r ∈ Γ)
    (dir : ∀ {q r}, q ∈ Γ → r ∈ Γ → ∃ s ∈ Γ, s ≤ q ∧ s ≤ r)
    (ord : ∀ (h : H m) (q r : P), (h : G) • q ≤ (h : G) • r ↔ q ≤ r)
    (a : ℕ → ZFSet.{u})
    (active : ∀ n (h : H m), (h : G) • p ∈ Γ → Name.val Γ ((h : G) • z n) = a n) :
    SeqGraph (Name.val Γ (orbitSeqName H m p top z)) a := by
  have hv (n : ℕ) : Name.val Γ (orbitTerms H m p z n) = a n :=
    Name.val_glue_of_active (H m) Γ (z n) p hp (a n) up dir ord (active n)
  intro x
  change x ∈ Name.val Γ (actualSeqName top natSet (orbitTerms H m p z)) ↔ _
  rw [actualSeqName_val_exact ht natSet]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,by simpa only [hv n] using h.symm⟩
  · rintro ⟨n,h⟩
    exact ⟨n,by simpa only [hv n] using h.symm⟩

/-- §5 assembled from the actual translated branch *pair membership*,
not an assumed equality of the branch values or an assumed W sequence.
A possibly different bound β for each n and each orbit branch suffices. -/
theorem not_closed_of_actual_orbit
    (V : GroundArena P) (H : ℕ → Subgroup G) (Γ : Set P) (hH : Antitone H)
    (hnorm : ∀ n, (H n).Normal) {κ ζ : Ordinal.{u}} {N : Set ZFSet.{u}}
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
    (z : ℕ → Name P) (hz : ∀ n, Name.HS (acceptable H) (z n))
    (hAdmit : V.admits (orbitSeqName H m p top z))
    (f : ℕ → rankPart (EvalW V H Γ) κ) (g : ℕ → H m → rankPart (EvalW V H Γ) κ)
    (hF : ∀ n, Functional (f n).val) (hG : ∀ n h, Functional (g n h).val)
    (bounds : ∀ n (h : H m), ∃ (β : Ordinal.{u}) (b : rankPart (EvalW V H Γ) κ),
      β<κ ∧ b.val=β.toZFSet ∧ (e b).val=b.val ∧ AgreeTail (f n).val (g n h).val A.val b.val)
    (a : ℕ → ZFSet.{u}) (ha : ∀ n, ZFSet.pair η.val (a n) ∈ (e (f n)).val)
    (activeValue : ∀ n (h : H m), (h : G) • p ∈ Γ →
      ZFSet.pair η.val (Name.val Γ ((h : G) • z n)) ∈ (e (g n h)).val)
    (hChoose : Chooses d a) :
    ¬ RelativeCountablyClosed (EvalW V H Γ) N := by
  have hW := evalW_trans V H Γ
  have active (n : ℕ) (h : H m) (hx : (h : G) • p ∈ Γ) :
      Name.val Γ ((h : G) • z n) = a n := by
    obtain ⟨β,b,hβ,hb,hfix,hT⟩ := bounds n h
    exact actual_high_values_eq hW hN e (f n) (g n h) A b η hβ hhigh hb hηOrd hfix hη
      (hF n) (hG n h) hT _ _ (activeValue n h hx) (ha n)
  let w := Name.val Γ (orbitSeqName H m p top z)
  have hw : w ∈ EvalW V H Γ :=
    ⟨orbitSeqName H m p top z,hAdmit,orbitSeq_hs H hH hnorm m p top htop z hz,rfl⟩
  have hSeq : SeqGraph w a := orbitSeq_val H m p top z Γ hp ht up dir ord a active
  exact not_closed_of_rank_elementary hW hN e A C I hI hI' hC hOld η hη d w hD hw a hSeq hChoose

#print axioms KYFinalRank.orbitSeq_hs
#print axioms KYFinalRank.orbitSeq_val
#print axioms KYFinalRank.not_closed_of_actual_orbit
end KYFinalRank

