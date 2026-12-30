import KYPortableMeasureTraces
import KYSyntacticInternalOmega
import KYSyntacticGroundTables
import KYSyntacticSourceOrdinal

set_option Elab.async false
set_option maxHeartbeats 700000

/-! Actual function iteration over the entire internal ω, including in
externally nonstandard models. This supplies the sole recursion needed
by the reduced-order Foundation argument for §6. -/
namespace KYGroundModel.PortableMeasure
open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel
open InternalZF InternalOmega InternalTables
open ZFSyntax CriticalSentenceParts UltrapowerSentence
open GroundDischarge GroundHS
open scoped Classical
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem realize_empty_model {n : ℕ} (a : Fin n) (env : Fin n → A) :
    realize R (emptyAt a) env ↔ env a=zero R M := by
  simp only [emptyAt,Axioms.realize_all,realize]
  exact ⟨fun h => InternalZF.ext R M _ _ (fun z =>
    ⟨fun hz => (h z hz).elim,fun hz => (not_mem_zero R M z hz).elim⟩),
    fun h z => by
      change ¬ R z (env a)
      rw [h]
      exact not_mem_zero R M z⟩

theorem realize_omega_model {n : ℕ} (a : Fin n) (env : Fin n → A) :
    realize R (omegaAt a) env ↔ env a=omega R M := by
  have ind {n : ℕ} (i : Fin n) (ρ : Fin n → A) :
      realize R (CriticalSentenceParts.inductiveAt i) ρ ↔ Inductive R M (ρ i) := by
    simp only [CriticalSentenceParts.inductiveAt,Inductive,realize,
      Axioms.realize_all,Axioms.realize_imp,realize_empty_model R M]
    change ((∃ e, R e (ρ i) ∧ e=zero R M) ∧ (∀ x, R x (ρ i) → ∃ y, R y (ρ i) ∧
      realize R (CriticalSentenceParts.succAt 1 0) (extend y (extend x ρ)))) ↔ _
    have equ (x y : A) : realize R (CriticalSentenceParts.succAt 1 0) (extend y (extend x ρ)) ↔
        y=succ R M x := realize_successorAt R M 1 0 _
    constructor
    · rintro ⟨⟨e,he,rfl⟩,hc⟩
      refine ⟨he,fun x hx => ?_⟩
      obtain ⟨y,hy,hxy⟩ := hc x hx
      exact (equ x y).1 hxy ▸ hy
    · rintro ⟨he,hc⟩
      exact ⟨⟨_,he,rfl⟩,fun x hx => ⟨_,hc x hx,(equ _ _).2 rfl⟩⟩
  simp only [omegaAt,realize,Axioms.realize_all,Axioms.realize_imp,ind,subsetAt]
  change (Inductive R M (env a) ∧ ∀ X, Inductive R M X → sub R (env a) X) ↔ _
  constructor
  · rintro ⟨ha,hmin⟩
    apply InternalZF.ext R M
    intro x
    exact ⟨fun hx => hmin _ (omega_inductive R M) x hx,fun hx => (mem_omega R M x).1 hx _ ha⟩
  · intro eq
    rw [eq]
    exact ⟨omega_inductive R M,fun X hx y hy => (mem_omega R M y).1 hy X hx⟩

theorem succ_ne_zero (a : A) : succ R M a ≠ zero R M :=
  fun h => not_mem_zero R M a (h ▸ (mem_succ R M _ _).2 (.inl rfl))

theorem succ_inj {a b : A} (h : succ R M a = succ R M b) : a=b := by
  have hab := (mem_succ R M b a).1 (h ▸ (mem_succ R M a a).2 (.inl rfl))
  have hba := (mem_succ R M a b).1 (h.symm ▸ (mem_succ R M b b).2 (.inl rfl))
  rcases hab with e|ha
  · exact e
  rcases hba with e|hb
  · exact e.symm
  let P := upair R M a b
  exact (setWF_noSwap R M (membership_setWF R M P)
    ((mem_upair R M _ _ _).2 (.inl rfl)) ((mem_upair R M _ _ _).2 (.inr rfl)) ha hb).elim

private def iterationBitF : Formula 6 :=
  Axioms.disj ((emptyAt 0).and (.eq 2 3))
    (.ex ((Formula.mem 0 6).and ((successorAt 0 1).and
      (.ex ((pairMemAt 3 1 0).and (pairMemAt 6 0 4))))))

private theorem realize_iterationBit (ω next init n table y : A) :
    realize R iterationBitF (extend n (extend table (extend y (vec3 init next ω)))) ↔
      (n=zero R M ∧ y=init) ∨ ∃ j, R j ω ∧ n=succ R M j ∧
        ∃ x, edge R M table j x ∧ edge R M next x y := by
  simp only [iterationBitF,Axioms.realize_disj,realize,realize_empty_model R M,
    realize_successorAt R M,realize_pairMemAt_any R M]
  rfl

private def rowUniqueF : Formula 3 :=
  boundedEx 1 ((pairMemAt 3 1 0).and
    (boundedAll 2 (Axioms.imp (pairMemAt 4 2 0) (.eq 0 1))))

private theorem realize_rowUnique (n D T : A) :
    realize R rowUniqueF (vec3 n D T) ↔
      ∃ y, R y D ∧ edge R M T n y ∧ ∀ z, R z D → edge R M T n z → z=y := by
  simp only [rowUniqueF,realize_bAll,realize_bEx,realize,realize_pairMemAt_any R M,Axioms.realize_imp]
  rfl

theorem internal_omega_iteration {D G a : A} (ha : R a D) (hG : Graph R M G D D) :
    ∃ T, Graph R M T (omega R M) D ∧ edge R M T (zero R M) a ∧
      ∀ n, R n (omega R M) → ∀ x y, edge R M T n x → edge R M T (succ R M n) y → edge R M G x y := by
  let ω := omega R M
  have hω := omega_inductive R M
  let B : Rule (A:=A) 3 := ⟨ω,D,vec3 a G ω,.mem 0 1,iterationBitF⟩
  have hb (n t y : A) : bit R B n t y ↔
      (n=zero R M ∧ y=a) ∨ ∃ j, R j ω ∧ n=succ R M j ∧
        ∃ x, edge R M t j x ∧ edge R M G x y :=
    realize_iterationBit R M ω G a n t y
  have hw : SetWF R B.nodes (lower R B) := membership_setWF R M ω
  have locality : LocalRule R M B := by
    intro n _ y _ T U eq
    rw [hb,hb]
    refine Iff.rfl.or (exists_congr fun j => and_congr_right fun hj => and_congr_right fun hnj => ?_)
    refine exists_congr fun x => and_congr_left fun hg => ?_
    have hxn := (edge_read R M hG hg).1
    have hjn : R j n := hnj.symm ▸ (mem_succ R M j j).2 (.inl rfl)
    exact eq j hj hjn x hxn
  obtain ⟨T,hT⟩ := total_table R M B hw locality
  have spec (n y : A) (hn : R n ω) (hy : R y D) : edge R M T n y ↔
      (n=zero R M ∧ y=a) ∨ ∃ j, R j ω ∧ n=succ R M j ∧
        ∃ x, edge R M T j x ∧ edge R M G x y :=
    (hT.2.2.2 n hn y hy).trans (hb n T y)
  have bounds {n y : A} (e : edge R M T n y) : R n ω ∧ R y D :=
    (pair_mem_product R M _ _ _ _).1 (hT.2.1 _ e)
  have atZero : edge R M T (zero R M) a := (spec _ _ hω.1 ha).2 (.inl ⟨rfl,rfl⟩)
  have atSucc (n y : A) (hn : R n ω) (hy : R y D) :
      edge R M T (succ R M n) y ↔ ∃ x, edge R M T n x ∧ edge R M G x y := by
    rw [spec _ _ (hω.2 n hn) hy]
    constructor
    · rintro (⟨e,_⟩|⟨j,_,e,z,hz,hGz⟩)
      · exact (succ_ne_zero R M n e).elim
      · have ej : j=n := (succ_inj R M e).symm
        exact ⟨z,ej ▸ hz,hGz⟩
    · rintro ⟨x,he,hx⟩
      exact .inr ⟨n,hn,rfl,x,he,hx⟩
  let P (n : A) := ∃ y, R y D ∧ edge R M T n y ∧
    ∀ z, R z D → edge R M T n z → z=y
  have hp (n : A) (hn : R n ω) : P n := by
    refine induction_def R M ⟨2,rowUniqueF,vec2 D T,
      fun q => realize_rowUnique R M q D T⟩ ?_ ?_ n hn
    · refine ⟨a,ha,atZero,?_⟩
      intro z hz he
      rcases (spec _ _ hω.1 hz).1 he with ⟨_,h⟩|⟨j,_,e,_,_,_⟩
      · exact h
      · exact (succ_ne_zero R M j e.symm).elim
    · rintro j hj ⟨x,hx,hTx,hxUnique⟩
      obtain ⟨y,hy,hGy⟩ := hG.total x hx
      refine ⟨y,hy,(atSucc j y hj hy).2 ⟨x,hTx,hGy⟩,?_⟩
      intro z hz hTz
      obtain ⟨w,hTw,hGw⟩ := (atSucc j z hj hz).1 hTz
      have e : w=x := hxUnique w (bounds hTw).2 hTw
      exact hG.single x z y (e ▸ hGw) hGy
  have tGraph : Graph R M T ω D := by
    refine ⟨fun n hn => (hp n hn).imp (fun _ h => ⟨h.1,h.2.1⟩),?_,?_⟩
    · intro p h
      exact (mem_product R M _ _ _).1 (hT.2.1 _ h)
    · intro n x y hx hy
      obtain ⟨z,_,_,uniq⟩ := hp n (bounds hx).1
      exact (uniq x (bounds hx).2 hx).trans (uniq y (bounds hy).2 hy).symm
  refine ⟨T,tGraph,atZero,?_⟩
  intro n hn x y hx hy
  obtain ⟨z,hz,hz'⟩ := (atSucc n y hn (bounds hy).2).1 hy
  exact tGraph.single n z x hz hx ▸ hz'

#print axioms internal_omega_iteration
end KYGroundModel.PortableMeasure

