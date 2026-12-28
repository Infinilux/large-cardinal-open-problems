import KYPortableBoundedGroundUltraQuotient

/-! For a transitive internal bound B, the actual chart's image is
transitive in the global reduced membership relation. A predecessor
uses its own value where it lies in B and the upper representative
elsewhere; bounded Separation creates the actual modified graph. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax UltrapowerSentence
open KYGroundModel.PortableMeasure (CompleteMeasure NamedChoice Graph)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

private def replaceOutsideF : Formula 4 :=
  .ex (.ex ((pairAt 2 1 0).and (Axioms.disj (pairMemAt 3 1 0)
    ((Formula.not (boundedEx 5 (pairMemAt 4 2 0))).and (pairMemAt 4 1 0)))))

private theorem realize_replaceOutsideF (G F B i y : A) :
    realize R replaceOutsideF (extend (pair R M i y) ![G,F,B]) ↔
      ordEdge R M G i y ∨ (¬ ∃ v, R v B ∧ ordEdge R M G i v) ∧ ordEdge R M F i y := by
  simp only [replaceOutsideF,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,
    Axioms.realize_disj,realize_model_boundedEx R]
  change (∃ a b, pair R M i y=pair R M a b ∧
      (ordEdge R M G a b ∨ (¬ ∃ v, R v B ∧ ordEdge R M G a v) ∧ ordEdge R M F a b)) ↔ _
  exact ⟨by rintro ⟨a,b,he,h⟩; obtain ⟨rfl,rfl⟩ := pair_inj R M he; exact h,
    fun h => ⟨i,y,rfl,h⟩⟩

theorem bounded_patch {K B : A} (g f : Representative R M K)
    (hf : ∀ i, R (f.val i) B) :
    ∃ b : Representative R M K, ∀ i,
      b.val i=(if R (g.val i) B then g.val i else f.val i) ∧ R (b.val i) B := by
  obtain ⟨G,hG⟩ := g.property
  obtain ⟨F,hF⟩ := f.property
  let v (i : Index R K) := if R (g.val i) B then g.val i else f.val i
  have bv (i : Index R K) : R (v i) B := by
    by_cases hi : R (g.val i) B
    · simpa only [v,ite_eq_left hi] using hi
    · simpa only [v,ite_eq_right hi] using hf i
  let ψ : Def R (fun z => realize R replaceOutsideF (extend z ![G,F,B])) :=
    ⟨3,replaceOutsideF,![G,F,B],fun z => Iff.rfl⟩
  let T := sep R M (product R M K B) ψ
  have read (z : A) : R z T ↔ R z (product R M K B) ∧
      realize R replaceOutsideF (extend z ![G,F,B]) := mem_sep R M _ _ _
  have edge_exact (i : Index R K) (y : A) :
      realize R replaceOutsideF (extend (pair R M i.val y) ![G,F,B]) ↔
        y=g.val i ∨ ¬ R (g.val i) B ∧ y=f.val i := by
    rw [realize_replaceOutsideF R M]
    simp only [graphCode_edges R M K hG i,graphCode_edges R M K hF i]
    have e : (∃ v, R v B ∧ v=g.val i) ↔ R (g.val i) B :=
      ⟨fun ⟨_,h,rfl⟩ => h,fun h => ⟨_,h,rfl⟩⟩
    rw [e]
  have hV (i : Index R K) (y : A) (hy : R y B) :
      realize R replaceOutsideF (extend (pair R M i.val y) ![G,F,B]) ↔ y=v i := by
    rw [edge_exact]
    by_cases hi : R (g.val i) B
    · simp only [v,ite_eq_left hi,hi,not_true_eq_false,false_and,or_false]
    · simp only [v,ite_eq_right hi,hi,not_false_eq_true,true_and]
      exact ⟨fun h => h.elim (fun e => (hi (e ▸ hy)).elim) id,.inr⟩
  refine ⟨⟨v,T,?_⟩,fun i => ⟨rfl,bv i⟩⟩
  intro z
  refine (read z).trans ⟨?_,?_⟩
  · rintro ⟨hprod,hφ⟩
    obtain ⟨i,y,hi,hy,rfl⟩ := (mem_product R M K B z).1 hprod
    exact ⟨⟨i,hi⟩,y,rfl,(hV ⟨i,hi⟩ y hy).1 hφ⟩
  · rintro ⟨i,y,rfl,rfl⟩
    exact ⟨(pair_mem_product R M K B _ _).2 ⟨i.property,bv i⟩,(hV i _ (bv i)).2 rfl⟩

variable {K U B : A} (hU : CompleteMeasure R M K U)

theorem bounded_predecessor (hB : InternalTransitive R B) (g f : Representative R M K)
    (hf : ∀ i, R (f.val i) B)
    (h : actualMem R M K hU (actualClass R M K hU g) (actualClass R M K hU f)) :
    ∃ b : Representative R M K, (∀ i, R (b.val i) B) ∧
      actualClass R M K hU b=actualClass R M K hU g := by
  obtain ⟨b,hb⟩ := bounded_patch R M g f hf
  let C := sourceClosure R M K (actual_internal_rank_bounds R M)
  let V := measure R M K hU
  have big : V.Large (related R g f) := h
  have eq : V.Large (agree b g) := V.upwards (C.relatedOK g f) (C.agreeOK b g)
    (fun i hi => ((hb i).1).trans (ite_eq_left (hB _ _ hi (hf i)))) big
  exact ⟨b,fun i => (hb i).2,Quotient.sound eq⟩

variable (C : QuotientChart R M K U B)

theorem QuotientChart.evaluate_bounded_representative (f : Representative R M K)
    (hf : ∀ i, R (f.val i) B) : ∃ c, C.evaluate R M hU c=actualClass R M K hU f := by
  obtain ⟨g,hg,graph⟩ := graphOf_boundedRepresentative R M K f hf
  have hp := (C.pool g).2 hg
  obtain ⟨c,hc⟩ := C.evaluate_of_raw R M hU hp
  refine ⟨c,hc.trans (congrArg (actualClass R M K hU) ?_)⟩
  apply Subtype.ext
  funext i
  exact ((representativeOfGraph_reads R M hg i (f.val i)).1 ((graph _).2 ⟨i,rfl⟩)).symm

/-- Every global reduced predecessor of a bounded class is again
coded by the same internally owned bounded quotient. -/
theorem QuotientChart.evaluate_transitive (hB : InternalTransitive R B)
    (c : {c : A // R c C.classes}) (x : ActualReduced R M K hU)
    (hx : actualMem R M K hU x (C.evaluate R M hU c)) :
    ∃ d, C.evaluate R M hU d=x := by
  obtain ⟨f,hf,_,hfc⟩ := C.raw_of_class R M hU c.property
  obtain ⟨g,e⟩ := Quotient.exists_rep x
  have eg : actualClass R M K hU g=x := e
  rw [← eg,C.evaluate_of_mem R M hU c hfc] at hx
  change actualMem R M K hU (actualClass R M K hU g)
    (actualClass R M K hU (representativeOfGraph R M ((C.pool f).1 hf))) at hx
  obtain ⟨b,hb,be⟩ := bounded_predecessor R M hU hB g
    (representativeOfGraph R M ((C.pool f).1 hf))
    (representativeOfGraph_bound R M ((C.pool f).1 hf)) hx
  obtain ⟨d,hd⟩ := C.evaluate_bounded_representative R M hU b hb
  exact ⟨d,hd.trans (be.trans eg)⟩

include hU in
theorem QuotientChart.extensional_owned (AC : NamedChoice R M) (hB : InternalTransitive R B) :
    ∀ c d, R c C.classes → R d C.classes →
      (∀ x, R x C.classes →
        (ordEdge R M C.membership x c ↔ ordEdge R M C.membership x d)) → c=d := by
  intro c d hc hd same
  let c' : {c : A // R c C.classes} := ⟨c,hc⟩
  let d' : {c : A // R c C.classes} := ⟨d,hd⟩
  suffices h : c'=d' from congrArg Subtype.val h
  apply C.evaluate_injective R M hU
  apply ext (actualMem R M K hU) (actual_reduced_ZFC R M K hU AC).1
  intro x
  constructor
  · intro hx
    obtain ⟨a,rfl⟩ := C.evaluate_transitive R M hU hB c' x hx
    exact (C.evaluate_mem R M hU a d').2 ((same a.val a.property).1 ((C.evaluate_mem R M hU a c').1 hx))
  · intro hx
    obtain ⟨a,rfl⟩ := C.evaluate_transitive R M hU hB d' x hx
    exact (C.evaluate_mem R M hU a c').2 ((same a.val a.property).2 ((C.evaluate_mem R M hU a d').1 hx))

include hU in
theorem exists_wellFounded_extensional_quotientChart (AC : NamedChoice R M)
    (hωK : R (InternalOmega.omega R M) K) (hB : InternalTransitive R B) :
    ∃ C : QuotientChart R M K U B,
      SetWF R C.classes (ordEdge R M C.membership) ∧
      ∀ c d, R c C.classes → R d C.classes →
        (∀ x, R x C.classes →
          (ordEdge R M C.membership x c ↔ ordEdge R M C.membership x d)) → c=d := by
  obtain ⟨C⟩ := exists_quotientChart R M K U B
  exact ⟨C,C.wellFounded_owned R M hU AC hωK,C.extensional_owned R M hU AC hB⟩

#print axioms bounded_patch
#print axioms QuotientChart.evaluate_transitive
#print axioms QuotientChart.extensional_owned
#print axioms exists_wellFounded_extensional_quotientChart
end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

