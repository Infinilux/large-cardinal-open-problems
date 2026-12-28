import KYPortableMeasureLeast

set_option Elab.async false
set_option maxHeartbeats 760000

/-! The model-internal pushforward preserves the exact source measure
laws, including completeness for all internally coded families. -/
namespace KYGroundModel.PortableMeasure
open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel
open InternalZF InternalOmega
open ZFSyntax GroundDischarge GroundHS CriticalSentenceParts UltrapowerSentence
open scoped Classical
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Preimage (F S i : A) : Prop := ∃ y, edge R M F i y ∧ R y S

def preimageAt {n : ℕ} (i F S : Fin n) : Formula n :=
  .ex ((pairMemAt F.succ i.succ 0).and (.mem 0 S.succ))

theorem realize_preimageAt {n : ℕ} (i F S : Fin n) (env : Fin n → A) :
    realize R (preimageAt i F S) env ↔ Preimage R M (env F) (env S) (env i) := by
  simp only [preimageAt,Preimage,edge,realize,realize_pairMemAt_any R M]
  rfl

theorem preimage_trace (K F S : A) : ∃ B, IsTrace R K B (Preimage R M F S) := by
  obtain ⟨B,hB⟩ := exists_trace R M K (preimageAt 0 1 2) (vec2 F S)
  exact ⟨B,fun i => (hB i).trans (Iff.rfl.and (realize_preimageAt R M 0 1 2 (vec3 i F S)))⟩

theorem preimage_read {K F S i y : A} (hF : Graph R M F K K) (he : edge R M F i y) :
    Preimage R M F S i ↔ R y S :=
  ⟨fun ⟨z,hz,hs⟩ => hF.single i z y hz he ▸ hs,fun hm => ⟨y,he,hm⟩⟩

def pushLargeAt {n : ℕ} (K U F S : Fin n) : Formula n :=
  boundedEx U (traceAt K.succ 0 (preimageAt 0 F.succ.succ S.succ.succ))

theorem realize_pushLarge {n : ℕ} (K U F S : Fin n) (env : Fin n → A) :
    realize R (pushLargeAt K U F S) env ↔ Large R (env K) (env U) (Preimage R M (env F) (env S)) := by
  simp only [pushLargeAt,Large,realize_bEx,realize_trace,realize_preimageAt R M]
  rfl

def IsPush (K U F V : A) : Prop := ∀ s, R s V ↔ sub R s K ∧ Large R K U (Preimage R M F s)

theorem actual_push (K U F : A) : ∃ V, IsPush R M K U F V := by
  let V := sep R M (power R M K)
    (show Def R (fun s => Large R K U (Preimage R M F s)) from
      ⟨3,pushLargeAt 1 2 3 0,vec3 K U F,fun s => realize_pushLarge R M 1 2 3 0 (vec4 s K U F)⟩)
  exact ⟨V,fun s => (mem_sep R M _ _ _).trans ((mem_power R M _ _).and Iff.rfl)⟩

private def familyAt {n : ℕ} (i j f G : Fin n) : Formula n :=
  .ex ((pairMemAt G.succ j.succ 0).and (preimageAt i.succ f.succ 0))

private theorem realize_familyAt {n : ℕ} (i j f G : Fin n) (env : Fin n → A) :
    realize R (familyAt i j f G) env ↔
      ∃ S, edge R M (env G) (env j) S ∧ Preimage R M (env f) S (env i) := by
  simp only [familyAt,edge,realize,realize_pairMemAt_any R M,realize_preimageAt R M]
  rfl

private def memberAllAt {n : ℕ} (i α G : Fin n) : Formula n :=
  boundedAll α (Axioms.all (Axioms.imp (pairMemAt G.succ.succ 1 0) (.mem i.succ.succ 0)))

private theorem realize_memberAll {n : ℕ} (i α G : Fin n) (env : Fin n → A) :
    realize R (memberAllAt i α G) env ↔
      ∀ j, R j (env α) → ∀ S, edge R M (env G) j S → R (env i) S := by
  simp only [memberAllAt,edge,realize_bAll,Axioms.realize_all,Axioms.realize_imp,
    realize_pairMemAt_any R M,realize]
  rfl

theorem push_complete {K U F V α G : A} (hU : CompleteMeasure R M K U)
    (hF : Graph R M F K K) (hV : IsPush R M K U F V)
    (hα : R α K) (hG : Graph R M G α V) :
    Large R K V (fun i => ∀ j, R j α → ∀ t, edge R M G j t → R i t) := by
  let p (i : A) := ∀ j, R j α → ∀ t, edge R M G j t → R i t
  let S := sep R M K (show Def R p from
    ⟨2,memberAllAt 0 1 2,vec2 α G,fun i => realize_memberAll R M 0 1 2 (vec3 i α G)⟩)
  have hS : IsTrace R K S p := fun i => mem_sep R M _ _ i
  have each (j : A) (hj : R j α) :
      Large R K U (fun i => realize R (familyAt 0 1 2 3) (vec4 i j F G)) := by
    obtain ⟨s,hs,he⟩ := hG.total j hj
    refine large_congr R ((hV s).1 hs).2 (fun i _ => ?_)
    have step : Preimage R M F s i ↔ ∃ t, edge R M G j t ∧ Preimage R M F t i :=
      ⟨fun h => ⟨s,he,h⟩,fun ⟨t,ht,h⟩ => hG.single _ _ _ ht he ▸ h⟩
    exact step.trans (realize_familyAt R M 0 1 2 3 (vec4 i j F G)).symm
  have hall := large_bounded_all R M hU hα (familyAt 0 1 2 3) (vec2 F G) each
  refine ⟨S,(hV S).2 ⟨trace_sub R hS,?_⟩,hS⟩
  apply large_congr R hall
  intro i hi
  obtain ⟨y,hy,he⟩ := hF.total i hi
  rw [preimage_read R M hF he,hS y]
  refine ⟨fun h => ⟨hy,?_⟩,fun h j hj => ?_⟩
  · intro j hj t ht
    obtain ⟨B,hB,hm⟩ := (realize_familyAt R M 0 1 2 3 (vec4 i j F G)).1 (h j hj)
    exact hG.single _ _ _ hB ht ▸ (preimage_read R M hF he).1 hm
  · obtain ⟨t,_,hjt⟩ := hG.total j hj
    exact (realize_familyAt R M 0 1 2 3 (vec4 i j F G)).2
      ⟨t,hjt,(preimage_read R M hF he).2 (h.2 j hj t hjt)⟩

theorem push_measure {K U F V : A}
    (hU : CompleteMeasure R M K U) (hF : Graph R M F K K)
    (hUnbounded : Unbounded R M K U F) (hV : IsPush R M K U F V) : CompleteMeasure R M K V := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · refine (hV K).2 ⟨fun _ h => h,⟨K,hU.proper.1,fun i => ?_⟩⟩
    exact ⟨fun hi => ⟨hi,by obtain ⟨y,hy,he⟩ := hF.total i hi; exact ⟨y,he,hy⟩⟩,And.left⟩
  · intro s hs
    refine ⟨((hV s).1 hs).1,?_⟩
    by_contra! hn
    exact no_large_empty R M hU ((hV s).1 hs).2 (by rintro _ _ ⟨y,_,hy⟩; exact hn y hy)
  · intro s hs t ⟨ht,hst⟩
    obtain ⟨B,hB⟩ := preimage_trace R M K F t
    exact (hV t).2 ⟨ht,large_mono R M hU ((hV s).1 hs).2 hB (by
      rintro _ _ ⟨y,he,hy⟩; exact ⟨y,he,hst y hy⟩)⟩
  · intro s hs t ht
    obtain ⟨B,hB⟩ := exists_trace R M K ((Formula.mem 0 1).and (.mem 0 2)) (vec2 s t)
    have hB' : IsTrace R K B (fun i => R i s ∧ R i t) := hB
    refine ⟨B,(hV B).2 ⟨trace_sub R hB',?_⟩,hB'⟩
    refine large_congr R (large_and R M hU ((hV s).1 hs).2 ((hV t).1 ht).2) (fun i hi => ?_)
    obtain ⟨y,hy,he⟩ := hF.total i hi
    simp only [preimage_read R M hF he,hB' y]
    exact ⟨fun h => ⟨hy,h⟩,And.right⟩
  · intro s hs
    by_cases h : R s V
    · exact .inl h
    · have hn : ¬ Large R K U (Preimage R M F s) := fun hL => h ((hV s).2 ⟨hs,hL⟩)
      obtain ⟨A₀,hA⟩ := preimage_trace R M K F s
      obtain ⟨B,hB⟩ := exists_trace R M K (.not (.mem 0 1)) (extend s emptyEnv)
      have hB' : IsTrace R K B (fun i => ¬ R i s) := hB
      refine .inr ⟨B,(hV B).2 ⟨trace_sub R hB',?_⟩,hB'⟩
      apply large_congr R (large_not R M hU hA hn)
      intro i hi
      obtain ⟨y,hy,he⟩ := hF.total i hi
      simp only [preimage_read R M hF he,hB' y]
      exact ⟨fun h' => ⟨hy,h'⟩,And.right⟩
  · intro j hj
    obtain ⟨B,hB⟩ := exists_trace R M K (.not (.eq 0 1)) (extend j emptyEnv)
    have hB' : IsTrace R K B (fun i => i≠j) := hB
    refine ⟨B,(hV B).2 ⟨trace_sub R hB',?_⟩,hB'⟩
    obtain ⟨T,hT⟩ := preimage_trace R M K F B
    apply large_mono R M hU (hUnbounded j hj) hT
    rintro i _ ⟨y,hy,ht⟩
    exact ⟨y,hy,(hB' y).2 ⟨(edge_read R M hF hy).2,fun h => not_self R M j (h ▸ ht)⟩⟩
  · intro α hα G hG
    exact push_complete R M hU hF hV hα hG

#print axioms push_measure
end KYGroundModel.PortableMeasure

