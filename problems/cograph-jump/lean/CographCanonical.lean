import CographDirect

open Set Function SimpleGraph FirstOrder FirstOrder.Language
open scoped FirstOrder Classical
namespace CographJump
noncomputable section

/-- The finite essential patterns with distinct roots and an existential
vertex. Quotient by rooted isomorphism to avoid duplicate codes. -/
def EssentialPat (r : ℕ) := {T : Pat r // Injective T.root ∧ ¬Surjective T.root ∧ T.Essential}

def essentialSetoid (r : ℕ) : Setoid (EssentialPat r) where
  r x y := x.val.Sub y.val ∧ y.val.Sub x.val
  iseqv := ⟨fun x => ⟨Pat.sub_refl x.val,Pat.sub_refl x.val⟩,fun h => ⟨h.2,h.1⟩,
    fun h h' => ⟨Pat.realizes_comp h.1 h'.1,Pat.realizes_comp h'.2 h.2⟩⟩

/-- Mutual induced embeddability is exactly rooted isomorphism for these
finite templates. Thus the quotient truly selects one relation per
root-order-preserving graph isomorphism class. -/
theorem mutual_iff_iso {r : ℕ} (T U : Pat r) :
    (T.Sub U ∧ U.Sub T) ↔ ∃ e : Fin T.n ≃ Fin U.n,
      (∀ x y,U.G.Adj (e x) (e y) ↔ T.G.Adj x y) ∧ ∀ i,e (T.root i)=U.root i := by
  constructor
  · rintro ⟨⟨e,he,hr⟩,⟨f,hf,hfr⟩⟩
    have hn : T.n=U.n := le_antisymm
      (by simpa using Fintype.card_le_of_injective e e.injective)
      (by simpa using Fintype.card_le_of_injective f f.injective)
    have hb : Bijective e := (Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective,by simpa using hn⟩
    exact ⟨Equiv.ofBijective e hb,he,hr⟩
  · rintro ⟨e,he,hr⟩
    refine ⟨⟨e.toEmbedding,he,hr⟩,e.symm.toEmbedding,?_,?_⟩
    · intro x y
      have h := he (e.symm x) (e.symm y)
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
      exact h.symm
    · intro i
      change e.symm (U.root i)=T.root i
      rw [←hr,Equiv.symm_apply_apply]

abbrev KL : Language := ⟨fun _ => Empty,fun r => GRel r ⊕ Quotient (essentialSetoid r)⟩

@[instance_reducible] def canonicalStructure {A : Type} (G : SimpleGraph A) : KL.Structure A where
  funMap := fun {_} f => f.elim
  RelMap := fun R a => match R with
    | .inl .edge => G.Adj (a 0) (a 1)
    | .inr q => Quotient.liftOn q (fun T => ¬T.val.Realizes G a) (fun T U h => by
      apply propext
      exact not_congr ⟨Pat.realizes_comp h.2,Pat.realizes_comp h.1⟩)

def toCanonical : JL →ᴸ KL where
  onFunction := fun _ f => f.elim
  onRelation := fun _ R => match R with
    | .edge => .inl .edge
    | .nonembed T hi hn he => .inr (Quotient.mk _ ⟨T,hi,hn,he⟩)

theorem expansion_canonical {A : Type} (G : SimpleGraph A) :
    @LHom.IsExpansionOn JL KL toCanonical A (jumpStructure G) (canonicalStructure G) := by
  let _ : JL.Structure A := jumpStructure G
  let _ : KL.Structure A := canonicalStructure G
  refine {map_onFunction:=fun {_} f => f.elim,map_onRelation:=?_}
  intro n R v
  cases R <;> rfl

/-- Native language maps preserve quantifier-free syntax. -/
theorem qf_onBounded {L L' : Language.{0,0}} (f : L→ᴸ L') {α : Type} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsQF) : (f.onBoundedFormula φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ hi hj => exact hi.imp hj

/-- The quotient family (no duplicate isomorphic patterns) still gives
the complete jump, in actual native quantifier-free syntax. -/
theorem canonical_jump {r : ℕ} (s : SigmaOne GL r) :
    ∃ φ : KL.Formula (Fin r), φ.IsQF ∧ ∀ (A : Type) (G : SimpleGraph A), P4Free G →
      ∀ a : Fin r→A,
      @Formula.Realize KL A (canonicalStructure G) (Fin r) φ a ↔
        ¬ @SigmaOne.Realize GL r A (graphStructure G) s a := by
  obtain ⟨φ,hφ,hr⟩ := jump_quantifier_free s
  refine ⟨toCanonical.onFormula φ,qf_onBounded toCanonical hφ,?_⟩
  intro A G hp a
  let _ : JL.Structure A := jumpStructure G
  let _ : KL.Structure A := canonicalStructure G
  let : toCanonical.IsExpansionOn A := expansion_canonical G
  exact (toCanonical.realize_onFormula φ (v:=a)).trans (hr A G hp a)

/-- Every canonical added predicate is still the complement of a
native existential diagram, as required by the source. -/
theorem canonical_pi1 {A : Type} {r : ℕ} (G : SimpleGraph A)
    (q : Quotient (essentialSetoid r)) :
    ∃ s : SigmaOne GL r, ∀ a : Fin r→A,
    @Structure.RelMap KL A (canonicalStructure G) r (.inr q) a ↔
      ¬ @SigmaOne.Realize GL r A (graphStructure G) s a := by
  induction q using Quotient.inductionOn with
  | _ T =>
    exact ⟨patternSigma T.val,fun a=>not_congr (patternSigma_real T.val G a).symm⟩

/-- The same Π-inf-1 definition works uniformly across all structures:
the selection of a rooted pattern representative is independent of G. -/
theorem canonical_pi1_uniform {r : ℕ} (q : Quotient (essentialSetoid r)) :
    ∃ s : SigmaOne GL r, ∀ (A : Type) (G : SimpleGraph A) (a : Fin r→A),
    @Structure.RelMap KL A (canonicalStructure G) r (.inr q) a ↔
      ¬ @SigmaOne.Realize GL r A (graphStructure G) s a := by
  induction q using Quotient.inductionOn with
  | _ T =>
    exact ⟨patternSigma T.val,fun A G a=>not_congr (patternSigma_real T.val G a).symm⟩

/-- Any finite family has a uniform arity bound. -/
theorem finite_family_bounded (New : ℕ→Type) [Finite (Σ n,New n)] :
    ∃ r : ℕ, ∀ n,New n→n≤r := by
  let _ : Fintype (Σ n,New n) := Fintype.ofFinite _
  exact ⟨Finset.univ.sup Sigma.fst,fun n R => Finset.le_sup (f:=Sigma.fst) (Finset.mem_univ ⟨n,R⟩)⟩

/-- Every canonical symbol is named by a root-order class of finite
graph codes, hence the complete expansion is countable. -/
theorem canonical_language_countable : Countable KL.Symbols := by
  let f : JL.Symbols→KL.Symbols := fun s => match s with
    | .inl ⟨_,h⟩ => h.elim
    | .inr ⟨n,R⟩ => .inr ⟨n,toCanonical.onRelation R⟩
  have hf : Surjective f := by
    rintro (⟨_,h⟩|⟨n,R|q⟩)
    · exact h.elim
    · cases R; exact ⟨.inr ⟨2,JRel.edge⟩,rfl⟩
    · induction q using Quotient.inductionOn with
      | _ T => exact ⟨.inr ⟨n,JRel.nonembed T.val T.property.1 T.property.2.1 T.property.2.2⟩,rfl⟩
  let : Countable JL.Symbols := countable_jump_language
  exact hf.countable

/-- The complete original Q3.10 affirmative construction, for all
cographs (in particular the countably infinite graphs in the source):
a countable canonical language with genuinely Π-inf-1 added atoms,
and an actual Σ-inf-1 replacement for every Π-inf-1 graph formula. -/
theorem question310 (r : ℕ) (s : SigmaOne GL r) : ∃ q : SigmaOne KL r,
    ∀ (A : Type) (G : SimpleGraph A), P4Free G → ∀ a : Fin r→A,
      @SigmaOne.Realize KL r A (canonicalStructure G) q a ↔
        ¬ @SigmaOne.Realize GL r A (graphStructure G) s a := by
  obtain ⟨φ,hφ,hr⟩ := canonical_jump s
  refine ⟨SigmaOne.single φ hφ,fun A G hp a => ?_⟩
  let _ : KL.Structure A := canonicalStructure G
  change (SigmaOne.single φ hφ).Realize a ↔ _
  rw [SigmaOne.realize_single,←hr A G hp a]
  exact ⟨fun ⟨b,hb⟩=>by have h : b=default := Subsingleton.elim _ _; subst b; exact hb,fun h=>⟨default,h⟩⟩

#print axioms mutual_iff_iso
#print axioms canonical_language_countable
#print axioms canonical_pi1_uniform
#print axioms finite_family_bounded
#print axioms question310
#print axioms no_bounded_jump
#print axioms Pat.essential_bounded
#print axioms Pat.essential_direct
end
end CographJump
