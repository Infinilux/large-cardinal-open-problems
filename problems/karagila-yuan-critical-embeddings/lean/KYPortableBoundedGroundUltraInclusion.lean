import KYPortableBoundedGroundUltraExtensional
import KYSyntacticMostowskiCoherence

/-! For nested transitive bounds, the exact bounded quotient charts
have a source-owned downward inclusion, constructed as the set of
pairs of classes sharing a raw function code. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure Graph)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem representativeOfGraph_same {K f B D : A}
    (hf : Graph R M f K B) (hg : Graph R M f K D) :
    representativeOfGraph R M hf=representativeOfGraph R M hg := by
  apply Subtype.ext
  funext i
  exact (representativeOfGraph_reads R M hg i _).1 ((representativeOfGraph_reads R M hf i _).2 rfl)

theorem graph_codomain_mono {f K B D : A} (h : Graph R M f K B)
    (hBD : sub R B D) : Graph R M f K D := by
  refine ⟨?_,?_,h.single⟩
  · intro i hi
    obtain ⟨y,hy,he⟩ := h.total i hi
    exact ⟨y,hBD y hy,he⟩
  · intro z hz
    obtain ⟨i,y,hi,hy,he⟩ := h.entries z hz
    exact ⟨i,y,hi,hBD y hy,he⟩

variable {K U B D : A} (hU : CompleteMeasure R M K U)
variable (C : QuotientChart R M K U B) (C' : QuotientChart R M K U D)

theorem QuotientChart.shared_raw_evaluates (c : {c : A // R c C.classes})
    (d : {d : A // R d C'.classes}) {f : A} (hfc : R f c.val) (hfd : R f d.val) :
    C.evaluate R M hU c=C'.evaluate R M hU d := by
  rw [C.evaluate_of_mem R M hU c hfc,C'.evaluate_of_mem R M hU d hfd]
  apply congrArg (actualClass R M K hU)
  apply representativeOfGraph_same R M

/-- Shared literal codes are exactly equality of global evaluations,
even if the two charts were obtained using unrelated Separation
witnesses. The forward direction does not require nested bounds. -/
theorem QuotientChart.shared_raw_iff_evaluate (hBD : sub R B D)
    (c : {c : A // R c C.classes}) (d : {d : A // R d C'.classes}) :
    (∃ f, R f c.val ∧ R f d.val) ↔ C.evaluate R M hU c=C'.evaluate R M hU d := by
  constructor
  · rintro ⟨f,hfc,hfd⟩
    exact C.shared_raw_evaluates R M hU C' c d hfc hfd
  · intro h
    obtain ⟨f,hf,_,hfc⟩ := C.raw_of_class R M hU c.property
    have hFD := (C'.pool f).2 (graph_codomain_mono R M ((C.pool f).1 hf) hBD)
    obtain ⟨d',hd,_,hf'⟩ := C'.classOf_raw R M hU hFD
    have he : C'.evaluate R M hU ⟨d',hd⟩=C'.evaluate R M hU d :=
      (C.shared_raw_evaluates R M hU C' c ⟨d',hd⟩ hfc hf').symm.trans h
    have ed := C'.evaluate_injective R M hU he
    exact ⟨f,hfc,congrArg Subtype.val ed ▸ hf'⟩

private def sharedRawF : Formula 1 :=
  .ex (.ex (.ex ((pairAt 3 2 1).and ((Formula.mem 0 2).and (.mem 0 1)))))

private theorem realize_sharedRawF (c d : A) :
    realize R sharedRawF (extend (pair R M c d) Fin.elim0) ↔ ∃ f, R f c ∧ R f d := by
  simp only [sharedRawF,realize,realize_pairAt_any R M]
  change (∃ a b f, pair R M c d=pair R M a b ∧ R f a ∧ R f b) ↔ _
  exact ⟨by rintro ⟨a,b,f,h,hfa,hfb⟩; obtain ⟨rfl,rfl⟩ := pair_inj R M h; exact ⟨f,hfa,hfb⟩,
    fun ⟨f,hfc,hfd⟩ => ⟨c,d,f,rfl,hfc,hfd⟩⟩

include hU in
theorem QuotientChart.exists_coded_inclusion (hBD : sub R B D) (hB : InternalTransitive R B) :
    ∃ J, DownwardRelationMap R M C.classes C.membership C'.classes C'.membership J ∧
      ∀ c d, ordEdge R M J c d ↔ (R c C.classes ∧ R d C'.classes) ∧ ∃ f, R f c ∧ R f d := by
  let ψ : Def R (fun z => realize R sharedRawF (extend z Fin.elim0)) :=
    ⟨0,sharedRawF,Fin.elim0,fun _ => Iff.rfl⟩
  let J := sep R M (product R M C.classes C'.classes) ψ
  have read (c d : A) : ordEdge R M J c d ↔ (R c C.classes ∧ R d C'.classes) ∧
      ∃ f, R f c ∧ R f d :=
    (mem_sep R M _ _ _).trans ((pair_mem_product R M _ _ c d).and (realize_sharedRawF R M c d))
  have reads (c : {c : A // R c C.classes}) (d : {d : A // R d C'.classes}) :
      ordEdge R M J c.val d.val ↔ C.evaluate R M hU c=C'.evaluate R M hU d :=
    (read _ _).trans (Iff.trans ⟨And.right,fun h => ⟨⟨c.property,d.property⟩,h⟩⟩
      (C.shared_raw_iff_evaluate R M hU C' hBD c d))
  refine ⟨J,⟨⟨?_,?_,?_⟩,?_,?_⟩,read⟩
  · intro c hc
    obtain ⟨f,hf,_,hfc⟩ := C.raw_of_class R M hU hc
    have hfD := (C'.pool f).2 (graph_codomain_mono R M ((C.pool f).1 hf) hBD)
    obtain ⟨d,hd,_,hfd⟩ := C'.classOf_raw R M hU hfD
    exact ⟨d,hd,(read _ _).2 ⟨⟨hc,hd⟩,f,hfc,hfd⟩⟩
  · intro z hz
    exact (mem_product R M _ _ z).1 ((mem_sep R M _ _ _).1 hz).1
  · intro x y z hy hz
    have h₁ := ((read x y).1 hy).1
    have h₂ := ((read x z).1 hz).1
    have e₁ := (reads ⟨x,h₁.1⟩ ⟨y,h₁.2⟩).1 hy
    have e₂ := (reads ⟨x,h₁.1⟩ ⟨z,h₂.2⟩).1 hz
    exact congrArg Subtype.val (C'.evaluate_injective R M hU (e₁.symm.trans e₂))
  · intro x y u v hx hy
    have h₁ := ((read x u).1 hx).1
    have h₂ := ((read y v).1 hy).1
    let x' : {c // R c C.classes} := ⟨x,h₁.1⟩
    let y' : {c // R c C.classes} := ⟨y,h₂.1⟩
    let u' : {c // R c C'.classes} := ⟨u,h₁.2⟩
    let v' : {c // R c C'.classes} := ⟨v,h₂.2⟩
    refine (C.evaluate_mem R M hU x' y').symm.trans (Iff.trans ?_ (C'.evaluate_mem R M hU u' v'))
    rw [(reads x' u').1 hx,(reads y' v').1 hy]
  · intro x u v hx hv h
    have h₁ := ((read x u).1 hx).1
    let x' : {c // R c C.classes} := ⟨x,h₁.1⟩
    let u' : {c // R c C'.classes} := ⟨u,h₁.2⟩
    let v' : {c // R c C'.classes} := ⟨v,hv⟩
    have hm := (C'.evaluate_mem R M hU v' u').2 h
    rw [← (reads x' u').1 hx] at hm
    obtain ⟨y,hy⟩ := C.evaluate_transitive R M hU hB x' (C'.evaluate R M hU v') hm
    exact ⟨y.val,y.property,(reads y v').2 hy⟩

#print axioms QuotientChart.exists_coded_inclusion
end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

