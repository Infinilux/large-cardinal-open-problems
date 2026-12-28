import KYPortableBoundedGroundUltraWF

/-! Actual set-coded U-equivalence classes and their reduced membership,
inside the same arbitrary ZFC ground. The classes present an injective
slice of the already constructed global reduced quotient. Neither this
chart nor its internally well-founded ordering assumes external WF. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax UltrapowerSentence
open KYGroundModel.PortableMeasure (CompleteMeasure NamedChoice Graph)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1700000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def ClassCode (D E f c : A) : Prop :=
  ∀ z, R z c ↔ R z D ∧ ordEdge R M E z f

def classCodeAt {n} (D E f c : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 c.succ)
    ((Formula.mem 0 D.succ).and (pairMemAt E.succ 0 f.succ)))

theorem realize_classCodeAt {n} (D E f c : Fin n) (ρ : Fin n → A) :
    realize R (classCodeAt D E f c) ρ ↔ ClassCode R M (ρ D) (ρ E) (ρ f) (ρ c) := by
  simp only [classCodeAt,ClassCode,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_pairMemAt_any R M,ordEdge]
  rfl

theorem exists_classCode (D E f : A) : ∃ c, ClassCode R M D E f c := by
  let ψ : Def R (fun z => ordEdge R M E z f) :=
    ⟨2,pairMemAt 1 0 2,![E,f],fun z => realize_pairMemAt_any R M 1 0 2 (extend z ![E,f])⟩
  exact ⟨sep R M D ψ,mem_sep R M D ψ⟩

theorem exists_classSet (D E : A) :
    ∃ Q, ∀ c, R c Q ↔ ∃ f, R f D ∧ ClassCode R M D E f c := by
  let ψ : Def R (fun c => ∃ f, R f D ∧ ClassCode R M D E f c) :=
    ⟨2,boundedEx 1 (classCodeAt 2 3 0 1),![D,E],fun c => by
      simp only [realize_model_boundedEx R,realize_classCodeAt R M]
      rfl⟩
  refine ⟨sep R M (power R M D) ψ,fun c => (mem_sep R M _ _ _).trans ⟨And.right,?_⟩⟩
  rintro ⟨f,hf,hc⟩
  exact ⟨(mem_power R M _ _).2 (fun z hz => ((hc z).1 hz).1),f,hf,hc⟩

def quotientEdgeAt {n} (L c d : Fin n) : Formula n :=
  boundedEx c (boundedEx d.succ (pairMemAt L.succ.succ 1 0))

theorem realize_quotientEdgeAt {n} (L c d : Fin n) (ρ : Fin n → A) :
    realize R (quotientEdgeAt L c d) ρ ↔
      ∃ f g, R f (ρ c) ∧ R g (ρ d) ∧ ordEdge R M (ρ L) f g := by
  simp only [quotientEdgeAt,realize_model_boundedEx R,realize_pairMemAt_any R M,ordEdge]
  exact ⟨fun ⟨f,hf,g,hg,h⟩ => ⟨f,g,hf,hg,h⟩,fun ⟨f,g,hf,hg,h⟩ => ⟨f,hf,g,hg,h⟩⟩

theorem exists_quotientRel (L Q : A) :
    ∃ J, (∀ c d, ordEdge R M J c d ↔
      (R c Q ∧ R d Q) ∧ ∃ f g, R f c ∧ R g d ∧ ordEdge R M L f g) ∧
      ∀ p, R p J → ∃ c d, R c Q ∧ R d Q ∧ p=pair R M c d := by
  let φ : Formula 2 := .ex (.ex ((pairAt 2 1 0).and (quotientEdgeAt 3 1 0)))
  let ψ : Def R (fun z => realize R φ (extend z (fun _ => L))) :=
    ⟨1,φ,fun _ => L,fun _ => Iff.rfl⟩
  have read (c d : A) : realize R φ (extend (pair R M c d) (fun _ => L)) ↔
      ∃ f g, R f c ∧ R g d ∧ ordEdge R M L f g := by
    simp only [φ,realize,realize_pairAt_any R M,realize_quotientEdgeAt R M]
    change (∃ a b, pair R M c d=pair R M a b ∧ ∃ f g, R f a ∧ R g b ∧ ordEdge R M L f g) ↔ _
    exact ⟨by rintro ⟨a,b,e,h⟩; obtain ⟨rfl,rfl⟩ := pair_inj R M e; exact h,
      fun h => ⟨c,d,rfl,h⟩⟩
  exact ⟨sep R M (product R M Q Q) ψ,fun c d =>
    (mem_sep R M _ _ _).trans ((pair_mem_product R M Q Q c d).and (read c d)),
    fun p hp => (mem_product R M Q Q p).1 ((mem_sep R M _ _ _).1 hp).1⟩

structure QuotientChart (K U B : A) where
  raw : A
  eqv : A
  lower : A
  classes : A
  membership : A
  pool : BoundPool R M K B raw
  eqv_spec : RawCmpCode R M false K U raw eqv
  lower_spec : RawCmpCode R M true K U raw lower
  class_spec : ∀ c, R c classes ↔ ∃ f, R f raw ∧ ClassCode R M raw eqv f c
  member_spec : ∀ c d, ordEdge R M membership c d ↔
    (R c classes ∧ R d classes) ∧ ∃ f g, R f c ∧ R g d ∧ ordEdge R M lower f g
  member_entries : ∀ p, R p membership → ∃ c d, R c classes ∧ R d classes ∧ p=pair R M c d

theorem exists_quotientChart (K U B : A) : Nonempty (QuotientChart R M K U B) := by
  obtain ⟨D,hD⟩ := actual_bounded_pool R M K B
  obtain ⟨E,hE⟩ := exists_rawCmpCode R M false K U D
  obtain ⟨L,hL⟩ := exists_rawCmpCode R M true K U D
  obtain ⟨Q,hQ⟩ := exists_classSet R M D E
  obtain ⟨J,hJ,hEntries⟩ := exists_quotientRel R M L Q
  exact ⟨⟨D,E,L,Q,J,hD,hE,hL,hQ,hJ,hEntries⟩⟩

variable {K U B : A} (C : QuotientChart R M K U B) (hU : CompleteMeasure R M K U)

def QuotientChart.rawValue (f : A) (hf : R f C.raw) : ActualReduced R M K hU :=
  actualClass R M K hU (representativeOfGraph R M ((C.pool f).1 hf))

theorem QuotientChart.rawValue_eq {f g : A} (hf : R f C.raw) (hg : R g C.raw) :
    C.rawValue R M hU f hf=C.rawValue R M hU g hg ↔ ordEdge R M C.eqv f g :=
  (bounded_graph_eq R M hU ((C.pool f).1 hf) ((C.pool g).1 hg)).trans
    ⟨fun h => (C.eqv_spec f g).2 ⟨⟨hf,hg⟩,h⟩,fun h => ((C.eqv_spec f g).1 h).2⟩

theorem QuotientChart.rawValue_mem {f g : A} (hf : R f C.raw) (hg : R g C.raw) :
    actualMem R M K hU (C.rawValue R M hU f hf) (C.rawValue R M hU g hg) ↔ ordEdge R M C.lower f g :=
  (bounded_graph_mem R M hU ((C.pool f).1 hf) ((C.pool g).1 hg)).trans
    ⟨fun h => (C.lower_spec f g).2 ⟨⟨hf,hg⟩,h⟩,fun h => ((C.lower_spec f g).1 h).2⟩

include hU in
theorem QuotientChart.raw_self {f : A} (hf : R f C.raw) : ordEdge R M C.eqv f f :=
  (C.rawValue_eq R M hU hf hf).1 rfl

include hU in
theorem QuotientChart.classOf_raw {f : A} (hf : R f C.raw) :
    ∃ c, R c C.classes ∧ ClassCode R M C.raw C.eqv f c ∧ R f c := by
  obtain ⟨c,hc⟩ := exists_classCode R M C.raw C.eqv f
  exact ⟨c,(C.class_spec c).2 ⟨f,hf,hc⟩,hc,(hc f).2 ⟨hf,C.raw_self R M hU hf⟩⟩

include hU in
theorem QuotientChart.raw_of_class {c : A} (hc : R c C.classes) :
    ∃ f, R f C.raw ∧ ClassCode R M C.raw C.eqv f c ∧ R f c := by
  obtain ⟨f,hf,h⟩ := (C.class_spec c).1 hc
  exact ⟨f,hf,h,(h f).2 ⟨hf,C.raw_self R M hU hf⟩⟩

theorem QuotientChart.class_member_raw {c f : A} (hc : R c C.classes) (hf : R f c) :
    R f C.raw := by
  obtain ⟨g,_,h⟩ := (C.class_spec c).1 hc
  exact ((h f).1 hf).1

def QuotientChart.evaluate (c : {c : A // R c C.classes}) : ActualReduced R M K hU :=
  let hc := (C.class_spec c.val).1 c.property
  C.rawValue R M hU hc.choose hc.choose_spec.1

theorem QuotientChart.evaluate_of_mem (c : {c : A // R c C.classes}) {f : A} (hf : R f c.val) :
    C.evaluate R M hU c=C.rawValue R M hU f (C.class_member_raw R M c.property hf) := by
  let hh := (C.class_spec c.val).1 c.property
  exact ((C.rawValue_eq R M hU (C.class_member_raw R M c.property hf) hh.choose_spec.1).2
    ((hh.choose_spec.2 f).1 hf).2).symm

theorem QuotientChart.evaluate_injective : Function.Injective (C.evaluate R M hU) := by
  intro c d h
  apply Subtype.ext
  obtain ⟨f,hf,hCf,hFc⟩ := C.raw_of_class R M hU c.property
  obtain ⟨g,hg,hDg,hGd⟩ := C.raw_of_class R M hU d.property
  have ea : C.rawValue R M hU f hf=C.rawValue R M hU g hg :=
    (C.evaluate_of_mem R M hU c hFc).symm.trans (h.trans (C.evaluate_of_mem R M hU d hGd))
  apply ext R M
  intro z
  refine (hCf z).trans ((Iff.rfl.and ?_).trans (hDg z).symm)
  by_cases hz : R z C.raw
  · exact (C.rawValue_eq R M hU hz hf).symm.trans
      ((Iff.of_eq (congrArg (fun w => C.rawValue R M hU z hz=w) ea)).trans
        (C.rawValue_eq R M hU hz hg))
  · constructor <;> intro he
    · exact (hz ((C.eqv_spec z f).1 he).1.1).elim
    · exact (hz ((C.eqv_spec z g).1 he).1.1).elim

theorem QuotientChart.evaluate_mem (c d : {c : A // R c C.classes}) :
    actualMem R M K hU (C.evaluate R M hU c) (C.evaluate R M hU d) ↔
      ordEdge R M C.membership c.val d.val := by
  have read {f g : A} (hf : R f c.val) (hg : R g d.val) :
      actualMem R M K hU (C.evaluate R M hU c) (C.evaluate R M hU d) ↔
        ordEdge R M C.lower f g := by
    rw [C.evaluate_of_mem R M hU c hf,C.evaluate_of_mem R M hU d hg]
    exact C.rawValue_mem R M hU _ _
  constructor
  · intro h
    obtain ⟨f,_,_,hf⟩ := C.raw_of_class R M hU c.property
    obtain ⟨g,_,_,hg⟩ := C.raw_of_class R M hU d.property
    exact (C.member_spec _ _).2 ⟨⟨c.property,d.property⟩,f,g,hf,hg,(read hf hg).1 h⟩
  · intro h
    obtain ⟨_,f,g,hf,hg,hfg⟩ := (C.member_spec _ _).1 h
    exact (read hf hg).2 hfg

theorem QuotientChart.evaluate_of_raw {f : A} (hf : R f C.raw) :
    ∃ c, C.evaluate R M hU c=C.rawValue R M hU f hf := by
  obtain ⟨c,hc,_,hfc⟩ := C.classOf_raw R M hU hf
  exact ⟨⟨c,hc⟩,C.evaluate_of_mem R M hU ⟨c,hc⟩ hfc⟩

include hU in
theorem QuotientChart.wellFounded_owned (AC : NamedChoice R M)
    (hωK : R (InternalOmega.omega R M) K) :
    SetWF R C.classes (ordEdge R M C.membership) := by
  have rawWF := bounded_raw_setWF R M AC hωK hU C.pool C.lower_spec
  intro X hX hne
  let ψ : Def R (fun f => ∃ c, R c X ∧ ClassCode R M C.raw C.eqv f c) :=
    ⟨3,boundedEx 1 (classCodeAt 3 4 1 0),![X,C.raw,C.eqv],fun f => by
      simp only [realize_model_boundedEx R,realize_classCodeAt R M]
      rfl⟩
  let Y := sep R M C.raw ψ
  have read (f : A) : R f Y ↔ R f C.raw ∧ ∃ c, R c X ∧ ClassCode R M C.raw C.eqv f c :=
    mem_sep R M C.raw ψ f
  obtain ⟨c,hc⟩ := hne
  obtain ⟨f,hf,hfC,_⟩ := C.raw_of_class R M hU (hX c hc)
  obtain ⟨f₀,hf₀,hmin⟩ := rawWF Y (fun f hf => ((read f).1 hf).1)
    ⟨f,(read f).2 ⟨hf,c,hc,hfC⟩⟩
  obtain ⟨hfRaw,c₀,hc₀,hC⟩ := (read f₀).1 hf₀
  have hfC₀ := (hC f₀).2 ⟨hfRaw,C.raw_self R M hU hfRaw⟩
  refine ⟨c₀,hc₀,fun d hd hdc => ?_⟩
  obtain ⟨g,hg,hG,hgd⟩ := C.raw_of_class R M hU (hX d hd)
  let d' : {c : A // R c C.classes} := ⟨d,hX d hd⟩
  let c' : {c : A // R c C.classes} := ⟨c₀,hX c₀ hc₀⟩
  have he := (C.evaluate_mem R M hU d' c').2 hdc
  rw [C.evaluate_of_mem R M hU d' hgd,C.evaluate_of_mem R M hU c' hfC₀] at he
  exact hmin g ((read g).2 ⟨hg,d,hd,hG⟩) ((C.rawValue_mem R M hU _ _).1 he)

#print axioms exists_quotientChart
#print axioms QuotientChart.evaluate_injective
#print axioms QuotientChart.evaluate_mem
#print axioms QuotientChart.wellFounded_owned
end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

