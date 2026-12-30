import KYOriginal31Geometry
import KYPortableCohenFamily

/-! The original one-row condition writing zero strictly below β
and one at β. Its entire stage slice injects into β+1 inside the
ground model; no external ordinal standardness is used. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalOmega
open KYGroundModel ZFSyntax GroundHS GroundDischarge
open PortableCohen
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 680000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => zero R M
local notation "z₁" => succ R M z₀
local notation "entry" => PortableCohen.tuple R M
local notation "read" => realize R
local notation "edge" => ordEdge R M

private def rowAt {n} (x d a i β z o : Fin n) : Formula n :=
  Axioms.disj
    ((Formula.mem d β).and (PriorEastonConditions.tupleAt x a z i d z))
    ((Formula.eq d β).and (PriorEastonConditions.tupleAt x a z i d o))

private theorem realize_rowAt {n} (x d a i β z o : Fin n) (ρ : Fin n → A) :
    read (rowAt x d a i β z o) ρ ↔
      (R (ρ d) (ρ β) ∧ ρ x=entry (ρ a) (ρ z) (ρ i) (ρ d) (ρ z)) ∨
      (ρ d=ρ β ∧ ρ x=entry (ρ a) (ρ z) (ρ i) (ρ d) (ρ o)) := by
  simp only [rowAt,Axioms.realize_disj,realize,realize_tupleAt R M]

theorem exists_minimum_row_condition {D Cuts a i β : A}
    (ha : R a D) (hi : R i a) (hβ : R β a) (hSucc : R (succ R M β) a)
    (hOrd : CodedOrdinal R a) (stagesPositive : ∀ s, R s D → R z₀ s) (cutsPositive : ∀ θ, R θ Cuts → R z₀ θ) :
    ∃ p, AddEastonCondition R M p D Cuts ∧
      ∀ x, R x p ↔ (∃ d, R d β ∧ x=entry a z₀ i d z₀) ∨ x=entry a z₀ i β z₁ := by
  let S := succ R M β
  let test (x d : A) := (R d β ∧ x=entry a z₀ i d z₀) ∨ (d=β ∧ x=entry a z₀ i d z₁)
  let φ : Formula 7 := rowAt 0 1 2 3 4 5 6
  let env : Fin 5 → A := ![a,i,β,z₀,z₁]
  have decode (x d : A) : read φ (extend x (extend d env)) ↔ test x d := by
    exact realize_rowAt R M 0 1 2 3 4 5 6 (extend x (extend d env))
  have total (d : A) (hd : R d S) : ∃! x, read φ (extend x (extend d env)) := by
    rcases (mem_succ R M β d).1 hd with he|h
    · subst d
      refine ⟨entry a z₀ i β z₁,(decode _ _).2 (.inr ⟨rfl,rfl⟩),?_⟩
      intro x hx
      rcases (decode x β).1 hx with ⟨hn,_⟩|⟨_,he⟩
      · exact (not_self R M β hn).elim
      · exact he
    · refine ⟨entry a z₀ i d z₀,(decode _ _).2 (.inl ⟨h,rfl⟩),?_⟩
      intro x hx
      rcases (decode x d).1 hx with ⟨_,he⟩|⟨e,_⟩
      · exact he
      · exact (not_self R M β (e ▸ h)).elim
  obtain ⟨p,hp,_⟩ := existsUnique_graph_root R M φ env S total
  have htest (x : A) : R x p ↔ ∃ d, R d S ∧ test x d :=
    (hp x).trans (exists_congr (fun d => Iff.rfl.and (decode x d)))
  have hread (x : A) : R x p ↔ (∃ d, R d β ∧ x=entry a z₀ i d z₀) ∨ x=entry a z₀ i β z₁ := by
    rw [htest]
    constructor
    · rintro ⟨d,_,⟨h,e⟩|⟨rfl,e⟩⟩
      · exact .inl ⟨d,h,e⟩
      · exact .inr e
    · rintro (⟨d,h,e⟩|e)
      · exact ⟨d,(mem_succ R M β _).2 (.inr h),.inl ⟨h,e⟩⟩
      · exact ⟨β,(mem_succ R M β _).2 (.inl rfl),.inr ⟨rfl,e⟩⟩
  have uniq (x d d' : A) (h : test x d) (h' : test x d') : d=d' := by
    rcases h with ⟨_,h⟩|⟨_,h⟩ <;> rcases h' with ⟨_,h'⟩|⟨_,h'⟩ <;>
      exact (tuple_inj R M (h.symm.trans h')).2.2.2.1
  let ψ : Formula 6 := .ex (.ex ((pairAt 2 1 0).and (rowAt 1 0 3 4 5 6 7)))
  have hdef : Def R (fun w => ∃ x d, w=pair R M x d ∧ test x d) := by
    refine ⟨5,ψ,![a,i,β,z₀,z₁],fun w => ?_⟩
    simp only [ψ,realize,realize_pairAt_any R M,realize_rowAt R M]
    rfl
  obtain ⟨J,hJ,hEnt⟩ := owned_graph_trace R M p S test hdef
  have hInj : CodedInjection R M p S J := CodedInjection.of_trace R M hJ hEnt
    (fun x hx => (htest x).1 hx) (fun x d d' _ _ _ => uniq x d d')
    (fun x x' d _ _ hd h h' => ((total d hd).choose_spec.2 x ((decode x d).2 h)).trans
      ((total d hd).choose_spec.2 x' ((decode x' d).2 h')).symm)
  refine ⟨p,⟨?_,?_,?_,?_⟩,hread⟩
  · intro x hx
    rcases (hread x).1 hx with ⟨d,h,e⟩|e
    · exact ⟨a,i,d,z₀,e,ha,hi,hOrd.1 d β h hβ,(mem_upair R M _ _ _).2 (.inl rfl)⟩
    · exact ⟨a,i,β,z₁,e,ha,hi,hβ,(mem_upair R M _ _ _).2 (.inr rfl)⟩
  · intro s j d b c hb hc
    rcases (hread _).1 hb with ⟨u,hu,eu⟩|eu <;>
      rcases (hread _).1 hc with ⟨v,hv,ev⟩|ev
    · exact (tuple_inj R M eu).2.2.2.2.trans (tuple_inj R M ev).2.2.2.2.symm
    · have eq := (tuple_inj R M eu).2.2.2.1.symm.trans (tuple_inj R M ev).2.2.2.1
      exact (not_self R M β (eq ▸ hu)).elim
    · have eq := (tuple_inj R M ev).2.2.2.1.symm.trans (tuple_inj R M eu).2.2.2.1
      exact (not_self R M β (eq ▸ hv)).elim
    · exact (tuple_inj R M eu).2.2.2.2.trans (tuple_inj R M ev).2.2.2.2.symm
  · have only (s : A) (hs : Active R M p s) : s=a := by
      obtain ⟨t,ht⟩ := hs
      rcases (hread _).1 ht with ⟨d,_,e⟩|e
      · exact (pair_inj R M e).1
      · exact (pair_inj R M e).1
    intro θ hθ
    by_cases h : R a θ
    · exact ⟨a,h,fun s _ _ hs => .inr (only s hs)⟩
    · exact ⟨z₀,cutsPositive θ hθ,fun s _ hs ht => (h (only s ht ▸ hs)).elim⟩
  · intro s hs
    by_cases e : s=a
    · subst s
      refine ⟨p,J,S,hSucc,fun x => ⟨?_,And.left⟩,hInj⟩
      intro hx
      rcases (hread x).1 hx with ⟨d,_,e⟩|e
      · exact ⟨hx,_,e⟩
      · exact ⟨hx,_,e⟩
    · refine ⟨z₀,z₀,z₀,stagesPositive s hs,?_,?_⟩
      · intro x
        exact ⟨fun hx => (not_mem_zero R M _ hx).elim,fun ⟨hx,t,he⟩ => by
          subst x
          rcases (hread _).1 hx with ⟨d,_,q⟩|q
          · exact (e (pair_inj R M q).1).elim
          · exact (e (pair_inj R M q).1).elim⟩
      · exact ⟨fun _ hx => (not_mem_zero R M _ hx).elim,
          fun _ hx => (not_mem_zero R M _ hx).elim,
          fun _ _ _ hx _ => (not_mem_zero R M _ hx).elim,
          fun _ _ _ hx _ => (not_mem_zero R M _ hx).elim⟩

theorem OriginalAction.dense_minimum_row {D Cuts : A} (X : OriginalAction R M D Cuts)
    (active : ∀ a, R a D → R (omega R M) a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a)
    (cuts : ∀ θ, R θ Cuts → CodedOrdinal R θ)
    (cutsPositive : ∀ θ, R θ Cuts → R z₀ θ)
    {p a β : A} (hp : R p X.Q) (ha : R a D) (hβ : R β a) :
    ∃ q i, R q X.Q ∧ sub R p q ∧ R i a ∧ R (entry a z₀ i β z₁) q ∧
      ∀ d, R d β → R (entry a z₀ i d z₀) q := by
  have stageZero (s : A) (hs : R s D) : R z₀ s :=
    (active s hs).2.1.1.1 _ _ (omega_inductive R M).1 (active s hs).1
  obtain ⟨size⟩ := actual_stage_size R M (X.pool R M) X.widths hp ((X.width a a).2 ⟨ha,rfl⟩)
  obtain ⟨i,hi,_,fresh⟩ := size.fresh_other_row R M (active a ha).2.1 (active a ha).1 z₀ z₀
  have hSucc := internal_initial_succ_closed R M (active a ha).2.1 (active a ha).1 hβ
  obtain ⟨w,hw,readW⟩ := exists_minimum_row_condition R M ha hi hβ hSucc
    (active a ha).2.1.1 stageZero cutsPositive
  have wQ : R w X.Q := (X.conditions w).2 hw
  have hagree : Agrees R M p w := by
    intro s n j d b b' hOld hWrite
    rcases (readW _).1 hWrite with ⟨d',_,hEntry⟩|hEntry
    · obtain ⟨rfl,rfl,rfl,_,_⟩ := tuple_inj R M hEntry
      exact (fresh _ _ hOld).elim
    · obtain ⟨rfl,rfl,rfl,_,_⟩ := tuple_inj R M hEntry
      exact (fresh _ _ hOld).elim
  have qQ := original_add_compatible_merge R M X.width X.widths X.conditions active cuts p w hp wQ hagree
  refine ⟨union R M p w,i,qQ,fun x hx => (mem_union R M _ _ x).2 (.inl hx),hi,?_,?_⟩
  · exact (mem_union R M _ _ _).2 (.inr ((readW _).2 (.inr rfl)))
  · intro d hd
    exact (mem_union R M _ _ _).2 (.inr ((readW _).2 (.inl ⟨d,hd,rfl⟩)))

#print axioms exists_minimum_row_condition
#print axioms OriginalAction.dense_minimum_row
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
