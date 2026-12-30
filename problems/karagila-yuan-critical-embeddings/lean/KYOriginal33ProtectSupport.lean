import KYOriginal33MinimumCondition

/-! A ground condition can mention every protected row at one stage.
A row fresh for this strengthened condition is fresh for both the
original condition and the support, even when finiteness is internal. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax GroundHS
open PortableCohen
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 700000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M z₀
local notation "entry" => PortableCohen.tuple R M

def MentionsSupportAt (a e q : A) : Prop :=
  ∀ i, R (pair R M a i) e → ∃ d b, R (entry a z₀ i d b) q

private def mentionsAt {n} (a z e q : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (pairMemAt e.succ a.succ 0)
    (.ex (.ex (PriorEastonConditions.hasTupleAt q.succ.succ.succ
      a.succ.succ.succ z.succ.succ.succ 2 1 0))))

private theorem realize_mentionsAt {n} (a z e q : Fin n) (ρ : Fin n → A)
    (hz : ρ z=z₀) :
    realize R (mentionsAt a z e q) ρ ↔ MentionsSupportAt R M (ρ a) (ρ e) (ρ q) := by
  simp only [mentionsAt,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_pairMemAt_any R M,realize_hasTupleAt R M,MentionsSupportAt]
  change (∀ i, R (pair R M (ρ a) i) (ρ e) →
    ∃ d b, R (entry (ρ a) (ρ z) i d b) (ρ q)) ↔ _
  rw [hz]

variable {D Cuts : A}
theorem OriginalAction.extend_to_mention_support_at (X : OriginalAction R M D Cuts)
    {B e p a : A} (keys : RowKeyPool R M D B) (he : FiniteSupport R M B e)
    (hp : R p X.Q) (ha : R a D)
    (active : ∀ s, R s D → R (InternalOmega.omega R M) s ∧ CodedInitial R M s ∧ CodedStrongLimit R M s)
    (cuts : ∀ θ, R θ Cuts → CodedOrdinal R θ) (cutsPositive : ∀ θ, R θ Cuts → R z₀ θ) :
    ∃ q, R q X.Q ∧ sub R p q ∧ MentionsSupportAt R M a e q := by
  let P (e : A) := ∃ q, R q X.Q ∧ sub R p q ∧ MentionsSupportAt R M a e q
  -- After the existential binder the slots are q, e, p, a, z, Q.
  let φ' : Formula 5 := UltrapowerSentence.boundedEx 4
    ((FiniteRowTransfer.subsetAt 2 0).and (mentionsAt 3 4 1 0))
  have hP : Def R P := by
    refine ⟨4,φ',![p,a,z₀,X.Q],fun s => ?_⟩
    rw [show φ' = UltrapowerSentence.boundedEx 4
       ((FiniteRowTransfer.subsetAt 2 0).and (mentionsAt 3 4 1 0)) from rfl,
      realize_boundedEx_any]
    exact exists_congr (fun q => Iff.rfl.and
      ((FiniteRowTransfer.realize_subset R 2 0 (extend q (extend s ![p,a,z₀,X.Q]))).and
       (realize_mentionsAt R M 3 4 1 0 (extend q (extend s ![p,a,z₀,X.Q])) rfl)))
  have stageZero (s : A) (hs : R s D) : R z₀ s :=
    (active s hs).2.1.1.1 _ _ (InternalOmega.omega_inductive R M).1 (active s hs).1
  refine finite_induct R M hP ?_ ?_ he
  · exact ⟨p,hp,fun _ h => h,fun i hi => (InternalOmega.not_mem_zero R M _ hi).elim⟩
  · intro m x _ hM hx
    obtain ⟨q,hq,hsub,hM⟩ := hM
    obtain ⟨s,i,hs,hi,hx'⟩ := (keys x).1 hx
    have append (r : A) (hr : R r X.Q) (hrq : sub R q r)
        (protect : s=a → ∃ d b, R (entry a z₀ i d b) r) :
        P (insertOne R M x m) := by
      refine ⟨r,hr,fun z hz => hrq z (hsub z hz),?_⟩
      intro j hj
      rcases (mem_insertOne R M _ _ _).1 hj with e|hj'
      · obtain ⟨eqA,eqI⟩ := pair_inj R M (e.trans hx')
        obtain ⟨d,b,hd⟩ := protect eqA.symm
        exact ⟨d,b,eqI.symm ▸ hd⟩
      · obtain ⟨d,b,hd⟩ := hM j hj'
        exact ⟨d,b,hrq _ hd⟩
    by_cases hsa : s=a
    · have hia : R i a := hsa ▸ hi
      by_cases mentions : ∃ d b, R (entry a z₀ i d b) q
      · exact append q hq (fun _ h => h) (fun _ => mentions)
      · have hz := stageZero a ha
        have hSucc := internal_initial_succ_closed R M (active a ha).2.1 (active a ha).1 hz
        obtain ⟨w,hw,hread⟩ := exists_minimum_row_condition R M ha hia hz hSucc
          (active a ha).2.1.1 stageZero cutsPositive
        have agree : Agrees R M q w := by
          intro a' n j d b b' hq' hw'
          rcases (hread _).1 hw' with ⟨x,hx,_⟩|hx
          · exact (InternalOmega.not_mem_zero R M _ hx).elim
          · obtain ⟨rfl,rfl,rfl,_,_⟩ := tuple_inj R M hx
            exact (mentions ⟨d,b,hq'⟩).elim
        have hr := original_add_compatible_merge R M X.width X.widths X.conditions
          active cuts q w hq ((X.conditions w).2 hw) agree
        exact append (union R M q w) hr (fun z hz => (mem_union R M q w z).2 (.inl hz))
          (fun _ => ⟨z₀,z₁,(mem_union R M q w _).2 (.inr ((hread _).2 (.inr rfl)))⟩)
    · exact append q hq (fun _ h => h) (fun e => (hsa e).elim)

theorem OriginalAction.fresh_row_outside_support (X : OriginalAction R M D Cuts)
    {B e p a : A} (keys : RowKeyPool R M D B) (he : FiniteSupport R M B e)
    (hp : R p X.Q) (ha : R a D)
    (active : ∀ s, R s D → R (InternalOmega.omega R M) s ∧ CodedInitial R M s ∧ CodedStrongLimit R M s)
    (cuts : ∀ θ, R θ Cuts → CodedOrdinal R θ) (cutsPositive : ∀ θ, R θ Cuts → R z₀ θ)
    (ξ : A) : ∃ ζ, R ζ a ∧ ξ≠ζ ∧ FreshRow R M p a z₀ ζ ∧ ¬ R (pair R M a ζ) e := by
  obtain ⟨q,hq,hsub,hMention⟩ :=
    X.extend_to_mention_support_at R M keys he hp ha active cuts cutsPositive
  obtain ⟨size⟩ := actual_stage_size R M (X.pool R M) X.widths hq ((X.width a a).2 ⟨ha,rfl⟩)
  obtain ⟨ζ,hζ,ne,fr⟩ := size.fresh_other_row R M (active a ha).2.1 (active a ha).1 z₀ ξ
  refine ⟨ζ,hζ,ne,fun d b h => fr d b (hsub _ h),?_⟩
  intro h
  obtain ⟨d,b,hd⟩ := hMention ζ h
  exact fr d b hd

#print axioms OriginalAction.fresh_row_outside_support
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
