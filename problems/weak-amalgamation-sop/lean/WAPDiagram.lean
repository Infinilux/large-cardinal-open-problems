import WAPNative

open FirstOrder FirstOrder.Language Set Function
open scoped FirstOrder Classical
namespace HiddenClique
noncomputable section

/-- A finite index set of all visible atoms and hidden tests relevant to
an injective tuple of n points. Higher arity hidden tests cannot be
true on such a finite set without repeated entries. -/
abbrev Test (n : ℕ) := (Fin n ⊕ (Fin 3 × Fin n × Fin n)) ⊕ (Σ k : Fin (n+1), Fin k.val → Fin n)
abbrev Pattern (n : ℕ) := Test n → Bool

def testFormula {n : ℕ} : Test n → V.Formula (Fin n)
  | .inl (.inl i) => uF i
  | .inl (.inr (j,i,k)) => if j=0 then gF i k else if j=1 then sF i k else tF i k
  | .inr ⟨k,s⟩ => (certF k.val true).relabel s

def pattern {M : Type} [V.Structure M] {n : ℕ} (v : Fin n→M) : Pattern n := fun t => decide ((testFormula t).Realize v)

def diagFormula {n : ℕ} (p : Pattern n) : V.Formula (Fin n) := injF _ ⊓ Formula.iInf (fun t => signed (p t) (testFormula t))

theorem diag_real {M : Type} [V.Structure M] {n : ℕ} (p : Pattern n) (v : Fin n→M) :
    (diagFormula p).Realize v ↔ Function.Injective v ∧ pattern v=p := by
  rw [diagFormula,Formula.realize_inf,injF_real,Formula.realize_iInf]
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext t
    apply Bool.eq_iff_iff.mpr
    exact (by simpa [pattern] using (signed_real (p t) (testFormula t) v).mp (h t))
  · intro h t
    apply (signed_real _ _ _).mpr
    have he := congrFun h t
    simpa [pattern] using Bool.eq_iff_iff.mp he

/-- Two tuples with identical finite pattern agree on every one of the
actual finite tests. -/
theorem test_agree {M N : Type} [V.Structure M] [V.Structure N] {n : ℕ} {a : Fin n→M} {b : Fin n→N}
    (h : pattern a=pattern b) (t : Test n) : (testFormula t).Realize a ↔ (testFormula t).Realize b := by
  simpa [pattern] using Bool.eq_iff_iff.mp (congrFun h t)

/-- Equal finite patterns in H give a genuine global visible
first-order automorphism taking one tuple to the other. -/
theorem H_pattern_auto {n : ℕ} (a b : Fin n ↪ ℕ) (hp : pattern a=pattern b) :
    ∃ g : ℕ ≃[V] ℕ, ∀ i, g (a i)=b i := by
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair a b a.injective b.injective
  have hv : VisiblePres H H f (range a) := by
    constructor
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      rw [hf i,hf j]
      simpa [testFormula,gF_real] using test_agree hp (.inl (.inr (0,i,j)))
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      rw [hf i,hf j]
      simpa [testFormula,sF_real] using test_agree hp (.inl (.inr (1,i,j)))
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      rw [hf i,hf j]
      simpa [testFormula,tF_real] using test_agree hp (.inl (.inr (2,i,j)))
    · rintro _ ⟨i,rfl⟩
      rw [hf i]
      simpa [testFormula,uF_real] using test_agree hp (.inl (.inl i))
  have hP : Pres H H f (range a) := by
    refine ⟨hv,?_⟩
    intro R hR
    have hfin := (Set.finite_range a).subset hR
    let D := hfin.toFinset
    let r := enumeration D
    have hrr : range r=R := (enumeration_range _).trans hfin.coe_toFinset
    have hcard : D.card=R.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
    by_cases hn : 3≤D.card
    · have hle : D.card≤n := by rw [hcard]; exact (Set.ncard_le_ncard hR (Set.finite_range a)).trans_eq (by simp [Set.ncard_range_of_injective a.injective])
      have hpre (i : Fin D.card) : ∃ j, a j=r i := hR (hrr ▸ mem_range_self i)
      choose s hs using hpre
      let k : Fin (n+1) := ⟨D.card,Nat.lt_succ_of_le hle⟩
      let r' := r.trans f.toEmbedding
      have ha : a ∘ s = (r : Fin D.card→ℕ) := funext hs
      have hb : b ∘ s = (r' : Fin D.card→ℕ) := funext (fun i => by change b (s i)=f (r i); rw [←hf (s i),hs i])
      have hh := test_agree hp (.inr ⟨k,s⟩)
      change ((certF D.card true).relabel s).Realize a ↔ ((certF D.card true).relabel s).Realize b at hh
      rw [Formula.realize_relabel,Formula.realize_relabel,ha,hb,H_hidden_formula hn r,H_hidden_formula hn r'] at hh
      have hrf : range r'=f '' R := by rw [←hrr]; ext x; simp [r',range_comp]
      rwa [hrr,hrf] at hh
    · apply iff_of_false
      · intro h; exact hn (hcard ▸ (H_valid.support _ h).2.1)
      · intro h
        have hh := (H_valid.support _ h).2.1
        rw [Set.ncard_image_of_injective _ f.injective,←hcard] at hh
        exact hn hh
  let D := Finset.univ.image a
  have hD : (↑D : Set ℕ)=range a := by ext x; simp [D]
  obtain ⟨g,hg,he⟩ := PartialIso.homogeneous D f (hD.symm ▸ hP)
  exact ⟨nativeEquiv H H g hg.toVisiblePres,fun i => (he (a i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).trans (hf i)⟩

/-- Every visible formula is constant on an injective finite-pattern
class in H. -/
theorem H_pattern_type {n : ℕ} (a b : Fin n ↪ ℕ) (hp : pattern a=pattern b) (φ : V.Formula (Fin n)) :
    φ.Realize a ↔ φ.Realize b := by
  obtain ⟨g,hg⟩ := H_pattern_auto a b hp
  have he : (g : ℕ→ℕ) ∘ a=b := funext hg
  rw [←he]
  exact (StrongHomClass.realize_formula g φ).symm

/-- Universal closure over a finite free-variable type. -/
def allSentence {α : Type} [Finite α] (φ : V.Formula α) : V.Sentence := Formula.iAlls α (φ.relabel Sum.inr)

theorem allSentence_real {M α : Type} [V.Structure M] [Finite α] (φ : V.Formula α) :
    M ⊨ allSentence φ ↔ ∀ v : α→M, φ.Realize v := by
  simp [allSentence,Sentence.Realize,Formula.realize_iAlls,Formula.realize_relabel,Function.comp_def]

/-- The finite collection of realized injective diagrams in H. -/
def Realized (n : ℕ) := {p : Pattern n // ∃ a : Fin n ↪ ℕ, pattern a=p}
instance (n : ℕ) : Finite (Realized n) := inferInstanceAs (Finite {p : Pattern n // ∃ a : Fin n ↪ ℕ, pattern a=p})

def coverSentence (n : ℕ) : V.Sentence := allSentence ((injF (Fin n)).imp (Formula.iSup (fun p : Realized n => diagFormula p.val)))

theorem cover_H (n : ℕ) : ℕ ⊨ coverSentence n := by
  rw [coverSentence,allSentence_real]
  intro v
  rw [Formula.realize_imp,injF_real,Formula.realize_iSup]
  intro hv
  let p : Realized n := ⟨pattern v,⟨⟨v,hv⟩,rfl⟩⟩
  exact ⟨p,(diag_real _ _).mpr ⟨hv,rfl⟩⟩

/-- All models of the actual complete theory realize only the finitely
many diagrams already realized by H. -/
theorem model_pattern {M : Type} [V.Structure M] [M ⊨ V.completeTheory ℕ] {n : ℕ} (a : Fin n ↪ M) :
    ∃ b : Fin n ↪ ℕ, pattern a=pattern b := by
  have h : M ⊨ coverSentence n := Theory.realize_sentence_of_mem (V.completeTheory ℕ) (cover_H n)
  rw [coverSentence,allSentence_real] at h
  specialize h (a : Fin n→M)
  rw [Formula.realize_imp,injF_real,Formula.realize_iSup] at h
  obtain ⟨p,hp⟩ := h a.injective
  obtain ⟨b,hb⟩ := p.property
  exact ⟨b,((diag_real _ _).mp hp).2.trans hb.symm⟩

/-- The finite diagram isolates the complete actual first-order type in
ALL models of Th(H), by transferring a true first-order sentence. -/
theorem diagram_isolates {M : Type} [V.Structure M] [M ⊨ V.completeTheory ℕ] {n : ℕ}
    (a : Fin n ↪ ℕ) (b : Fin n ↪ M) (hp : pattern a=pattern b) (φ : V.Formula (Fin n)) :
    φ.Realize a ↔ φ.Realize b := by
  have hb : (diagFormula (pattern a)).Realize b := (diag_real _ _).mpr ⟨b.injective,hp.symm⟩
  have transfer (ψ : V.Formula (Fin n)) (ha : ψ.Realize a) : ψ.Realize b := by
    have hs : ℕ ⊨ allSentence ((diagFormula (pattern a)).imp ψ) := by
      rw [allSentence_real]
      intro v
      rw [Formula.realize_imp,diag_real]
      rintro ⟨hv,he⟩
      exact (H_pattern_type a ⟨v,hv⟩ he.symm ψ).mp ha
    have ht : M ⊨ allSentence ((diagFormula (pattern a)).imp ψ) := Theory.realize_sentence_of_mem (V.completeTheory ℕ) hs
    rw [allSentence_real] at ht
    exact (Formula.realize_imp.mp (ht b)) hb
  constructor
  · exact transfer φ
  · intro h
    by_contra hn
    exact (Formula.realize_not.mp (transfer φ.not (Formula.realize_not.mpr hn))) h

/-- Matching finite patterns in arbitrary models gives identical truth
values of every native visible FO formula. -/
theorem same_pattern_type {M N : Type} [V.Structure M] [V.Structure N] [M ⊨ V.completeTheory ℕ]
    [N ⊨ V.completeTheory ℕ] {n : ℕ} (a : Fin n ↪ M) (b : Fin n ↪ N)
    (hp : pattern a=pattern b) (φ : V.Formula (Fin n)) : φ.Realize a ↔ φ.Realize b := by
  obtain ⟨c,hc⟩ := model_pattern a
  exact (diagram_isolates c a hc.symm φ).symm.trans (diagram_isolates c b (hc.symm.trans hp) φ)

#print axioms H_pattern_auto
#print axioms model_pattern
#print axioms diagram_isolates
end
end HiddenClique
