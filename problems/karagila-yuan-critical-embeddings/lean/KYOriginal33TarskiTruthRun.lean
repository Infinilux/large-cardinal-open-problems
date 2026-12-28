import KYOriginal33TarskiTruthStep

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundDischarge GroundHS ZFSyntax InternalSeed InternalLos
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

structure TruthRun (H S D E L P : A) (B : Fin 5 → A) (F : A) : Prop where
  ledger : ∃ box, FunctionCode R M F (InternalOmega.omega R M) box
  step : ∀ i q, R i (InternalOmega.omega R M) → Edge R M F i q →
    ∃ G, RestrictsOrderGraph R M F i G ∧ TruthStep R M H S D E L P B i G q

theorem exists_truthRun (H S D E L P : A) (B : Fin 5 → A) :
    ∃ F, TruthRun R M H S D E L P B F := by
  let bpos : Fin 5 → Fin 14 := fun z => ⟨z.val+9,by omega⟩
  let φ := truthStepAt 3 4 5 6 7 8 bpos 1 2 0
  let ρ : Fin 11 → A := ![H,S,D,E,L,P,B 0,B 1,B 2,B 3,B 4]
  have decode (i G q : A) : HistoryStep R φ ρ i G q ↔ TruthStep R M H S D E L P B i G q := by
    have he := realize_truthStepAt R M 3 4 5 6 7 8 bpos 1 2 0
      (extend q (extend i (extend G ρ)))
    have hb : extend q (extend i (extend G ρ)) ∘ bpos = B := by
      funext j
      fin_cases j <;> rfl
    rw [hb] at he
    exact he
  obtain ⟨F,box,hF⟩ := internal_open_formula_recursion R M φ ρ (InternalOmega.omega R M)
    (coded_omega R M) (fun i G => by
      obtain ⟨q,hq⟩ := truthStep_exists R M H S D E L P B i G
      exact ⟨q,(decode i G q).2 hq⟩)
    (fun i G q q' hq hq' => truthStep_unique R M ((decode i G q).1 hq) ((decode i G q').1 hq'))
  refine ⟨F,⟨⟨box,hF.fn⟩,?_⟩⟩
  intro i q hi he
  obtain ⟨i',q',_,hq',hp⟩ := hF.fn.entries (pair R M i q) he
  obtain ⟨rfl,rfl⟩ := pair_inj R M hp
  obtain ⟨G,hG,hs⟩ := hF.steps i q hi hq' he
  exact ⟨G,hG,(decode i G q).1 hs⟩

theorem run_index {H S D E L P F i q : A} {B : Fin 5 → A}
    (hF : TruthRun R M H S D E L P B F) (he : Edge R M F i q) :
    R i (InternalOmega.omega R M) := by
  obtain ⟨box,hb⟩ := hF.ledger
  obtain ⟨i',q',hi',_,hp⟩ := hb.entries (pair R M i q) he
  exact (pair_inj R M hp).1.symm ▸ hi'

theorem prior_witness_level {H S D E L P F f r : A} {B : Fin 5 → A}
    (hF : TruthRun R M H S D E L P B F) (hm : Prior R M F f r) :
    ∃ i q, R i (InternalOmega.omega R M) ∧ Edge R M F i q ∧
      R f S ∧ R r E ∧ ExactLevel R M H f i ∧ Edge R M q f r := by
  obtain ⟨i,q,he,hq⟩ := hm
  have hi := run_index R M hF he
  obtain ⟨G,_,hs⟩ := hF.step i q hi he
  obtain ⟨f',r',hp,hf,hr,hlev,_⟩ := (hs _).1 hq
  obtain ⟨rfl,rfl⟩ := pair_inj R M hp
  exact ⟨i,q,hi,he,hf,hr,hlev,hq⟩

theorem prior_cut_iff_of_lower
    {H S D E L P F G i j f r : A} {B : Fin 5 → A}
    (hist : LiteralHistory R M (InternalOmega.omega R M) H)
    (run : TruthRun R M H S D E L P B F)
    (cut : RestrictsOrderGraph R M F i G) (hj : R j (InternalOmega.omega R M))
    (hji : R j i) (hlev : ExactLevel R M H f j) :
    Prior R M G f r ↔ Prior R M F f r := by
  constructor
  · rintro ⟨k,q,hk,hq⟩
    exact ⟨k,q,((restrictOrderGraph_edge R M cut k q).1 hk).2,hq⟩
  · intro h
    obtain ⟨k,q,hk,he,_,_,hK,hq⟩ := prior_witness_level R M run h
    have e := exact_level_unique R M (coded_omega R M) hist hj hk hlev hK
    subst k
    exact ⟨j,q,(restrictOrderGraph_edge R M cut j q).2 ⟨hji,he⟩,hq⟩

theorem truth_at_level {H S D E L P F i f r q G : A} {B : Fin 5 → A}
    (hist : LiteralHistory R M (InternalOmega.omega R M) H)
    (run : TruthRun R M H S D E L P B F)
    (hi : R i (InternalOmega.omega R M)) (he : Edge R M F i q)
    (step : TruthStep R M H S D E L P B i G q)
    (hf : R f S) (hr : R r E) (hlev : ExactLevel R M H f i) :
    Prior R M F f r ↔ RHSWith R M (Prior R M G) D E L P B f r := by
  constructor
  · intro h
    obtain ⟨k,q',hk,hk',_,_,hlev',hm⟩ := prior_witness_level R M run h
    have e := exact_level_unique R M (coded_omega R M) hist hi hk hlev hlev'
    subst k
    obtain ⟨box,hb⟩ := run.ledger
    have eq := hb.single i q q' he hk'
    obtain ⟨f',r',hp,_,_,_,hR⟩ := (step _).1 (eq.symm ▸ hm)
    obtain ⟨rfl,rfl⟩ := pair_inj R M hp
    exact hR
  · intro h
    exact ⟨i,q,he,(step _).2 ⟨f,r,rfl,hf,hr,hlev,h⟩⟩

theorem exists_globalMarks {H S D E L P F : A} {B : Fin 5 → A}
    (run : TruthRun R M H S D E L P B F) :
    ∃ V, ∀ p, R p V ↔ ∃ f r, p=pair R M f r ∧ Prior R M F f r := by
  let φ : Formula 2 := .ex (.ex (.and (pairAt 2 1 0) (priorAt 3 1 0)))
  have h (p : A) : realize R φ (extend p ![F]) ↔
      ∃ f r, p=pair R M f r ∧ Prior R M F f r := by
    simp only [φ,realize,realize_pairAt_any R M,realize_priorAt R M]
    rfl
  obtain ⟨V,hV⟩ := exists_separated_table R M φ ![F] (product R M S E) (fun p hp => by
    obtain ⟨f,r,rfl,hfr⟩ := (h p).1 hp
    obtain ⟨_,_,_,_,hf,hr,_,_⟩ := prior_witness_level R M run hfr
    exact (pair_mem_product R M _ _ _ _).2 ⟨hf,hr⟩)
  exact ⟨V,fun p => (hV p).trans (h p)⟩

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
