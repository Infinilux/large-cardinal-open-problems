import KYPriorLeastUnbounded

set_option Elab.async false
set_option maxHeartbeats 700000

/-! Actual pushforward exists by Separation of the native power set.
Completeness is checked on genuinely coded families. -/
namespace KYGroundModel.PriorMeasurePushforward
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open UltrapowerSentence GlobalUltrapowerSentence GroundRelationRecursion
open PriorMeasureTraces PriorLeastUnbounded
open CriticalSentenceParts (GraphFunction subsetAt realize_subsetAt)
open WBaseClosure (modelSep)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P}
local notation "T" => GroundType C

def Preimage (F S i : T) : Prop :=
  ∃ y : T, Edge C F i y ∧ y.val ∈ S.val

def preimageAt {n : ℕ} (i f s : Fin n) : Formula n :=
  .ex ((pairMemAt f.succ i.succ 0).and (.mem 0 s.succ))

theorem realize_preimageAt (M : GroundModelZF C) {n : ℕ} (i f s : Fin n) (env : Fin n → T) :
    realize GroundMem (preimageAt i f s) env ↔ Preimage (env f) (env s) (env i) := by
  simp only [preimageAt,Preimage,Edge,realize,realize_pairMemAt C M]
  rfl

theorem preimage_trace (M : GroundModelZF C) (K F S : T) :
    ∃ A : T, IsTrace K A (Preimage F S) := by
  obtain ⟨A,hA⟩ := exists_trace M K (preimageAt 0 1 2) (vec2 F S)
  exact ⟨A,fun i => (hA i).trans (Iff.rfl.and (realize_preimageAt M 0 1 2 (vec3 i F S)))⟩

def pushLargeAt {n : ℕ} (K U f s : Fin n) : Formula n :=
  boundedEx U (traceAt K.succ 0 (preimageAt 0 f.succ.succ s.succ.succ))

theorem realize_pushLargeAt (M : GroundModelZF C) {n : ℕ} (K U f s : Fin n) (env : Fin n → T) :
    realize GroundMem (pushLargeAt K U f s) env ↔
      Large (env K) (env U) (Preimage (env f) (env s)) := by
  simp only [pushLargeAt,Large,IsTrace,realize_boundedEx C,realize_traceAt C,realize_preimageAt M]
  rfl

def IsPush (K U F V : T) : Prop :=
  ∀ s : T, s.val ∈ V.val ↔ s.val ⊆ K.val ∧ Large K U (Preimage F s)

theorem actual_pushforward (M : GroundModelZF C) (K U F : T) :
    ∃ V : T, IsPush K U F V := by
  obtain ⟨p,hp,hP⟩ := internal_power_ground C M K.property
  let Pow : T := ⟨p,hp⟩
  obtain ⟨V,hV⟩ := modelSep (n:=3) C M (pushLargeAt 1 2 3 0) (vec3 K U F) Pow
  exact ⟨V,fun s => (hV s).trans ((hP s.val).trans (and_iff_right s.property) |>.and
    (realize_pushLargeAt M 1 2 3 0 (vec4 s K U F)))⟩

theorem preimage_read {K F S i y : T} (hF : GraphFunction F.val K.val K.val) (hiy : Edge C F i y) :
    Preimage F S i ↔ y.val ∈ S.val := by
  constructor
  · rintro ⟨z,hz,hm⟩
    have e : z.val=y.val := hF.single i.val z.val y.val hz hiy
    exact e ▸ hm
  · exact fun h => ⟨y,hiy,h⟩

theorem exact_at_point {K F i : T} (hF : GraphFunction F.val K.val K.val) (hi : i.val ∈ K.val) :
    ∃ y : T, y.val ∈ K.val ∧ Edge C F i y := by
  obtain ⟨y,hy,h⟩ := hF.total i.val hi
  exact ⟨⟨y,C.transitive hy K.property⟩,hy,h⟩

private def familyPullbackAt {n : ℕ} (i j f G : Fin n) : Formula n :=
  .ex ((pairMemAt G.succ j.succ 0).and (preimageAt i.succ f.succ 0))

private theorem realize_familyPullbackAt (M : GroundModelZF C) {n : ℕ}
    (i j f G : Fin n) (env : Fin n → T) :
    realize GroundMem (familyPullbackAt i j f G) env ↔
      ∃ S : T, Edge C (env G) (env j) S ∧ Preimage (env f) S (env i) := by
  simp only [familyPullbackAt,Edge,realize,realize_pairMemAt C M,realize_preimageAt M]
  rfl

private def memberAllAt {n : ℕ} (i α G : Fin n) : Formula n :=
  boundedAll α (Axioms.all (Axioms.imp (pairMemAt G.succ.succ 1 0) (.mem i.succ.succ 0)))

private theorem realize_memberAllAt (M : GroundModelZF C) {n : ℕ}
    (i α G : Fin n) (env : Fin n → T) :
    realize GroundMem (memberAllAt i α G) env ↔
      ∀ j : T, j.val ∈ (env α).val → ∀ S : T, Edge C (env G) j S → (env i).val ∈ S.val := by
  simp only [memberAllAt,Edge,realize_boundedAll C,Axioms.realize_all,Axioms.realize_imp,
    realize_pairMemAt C M,realize]
  rfl

theorem pushforward_complete (M : GroundModelZF C) {K U F V α G : T}
    (hU : MeasureOn C K U) (hF : GraphFunction F.val K.val K.val)
    (hV : IsPush K U F V)
    (hα : α.val ∈ K.val) (hG : GraphFunction G.val α.val V.val) :
    ∃ S : T, S.val ∈ V.val ∧ ∀ i : T, i.val ∈ S.val ↔ i.val ∈ K.val ∧
      ∀ j : T, j.val ∈ α.val → ∀ t : T, Edge C G j t → i.val ∈ t.val := by
  obtain ⟨S,hS₀⟩ := modelSep (n:=2) C M (memberAllAt 0 1 2) (vec2 α G) K
  have hS (i : T) : i.val ∈ S.val ↔ i.val ∈ K.val ∧
      ∀ j : T, j.val ∈ α.val → ∀ t : T, Edge C G j t → i.val ∈ t.val :=
    (hS₀ i).trans (Iff.rfl.and (realize_memberAllAt M 0 1 2 (vec3 i α G)))
  have each (j : T) (hj : j.val ∈ α.val) :
      Large K U (fun i => realize GroundMem (familyPullbackAt 0 1 2 3) (vec4 i j F G)) := by
    obtain ⟨s,hs,he⟩ := hG.total j.val hj
    let s' : T := ⟨s,C.transitive hs V.property⟩
    refine large_congr ((hV s').1 hs).2 (fun i _ => ?_)
    have step : Preimage F s' i ↔ ∃ t : T, Edge C G j t ∧ Preimage F t i :=
      ⟨fun h => ⟨s',he,h⟩,fun ⟨t,ht,h⟩ => (show t=s' from Subtype.ext (hG.single _ _ _ ht he)) ▸ h⟩
    exact step.trans (realize_familyPullbackAt M 0 1 2 3 (vec4 i j F G)).symm
  have hall := large_bounded_all M hU hα (familyPullbackAt 0 1 2 3) (vec2 F G) each
  refine ⟨S,(hV S).2 ⟨trace_subset (p:=fun i =>
    ∀ j : T, j.val ∈ α.val → ∀ t : T, Edge C G j t → i.val ∈ t.val) hS,?_⟩,hS⟩
  apply large_congr hall
  intro i hi
  obtain ⟨y,hy,he⟩ := exact_at_point hF hi
  rw [preimage_read hF he,hS y]
  refine ⟨fun h => ⟨hy,?_⟩,fun h j hj => ?_⟩
  · intro j hj t ht
    obtain ⟨B,hB,hm⟩ := (realize_familyPullbackAt M 0 1 2 3 (vec4 i j F G)).1 (h j hj)
    have eq : B=t := Subtype.ext (hG.single _ _ _ hB ht)
    exact eq ▸ (preimage_read hF he).1 hm
  · obtain ⟨t,ht,hjt⟩ := hG.total j.val hj
    let t' : T := ⟨t,C.transitive ht V.property⟩
    exact (realize_familyPullbackAt M 0 1 2 3 (vec4 i j F G)).2
      ⟨t',hjt,(preimage_read hF he).2 (h.2 j hj t' hjt)⟩

theorem pushforward_measure (M : GroundModelZF C) {K U F V : T}
    (hU : MeasureOn C K U) (hF : GraphFunction F.val K.val K.val)
    (hUF : Unbounded K U F) (hV : IsPush K U F V) : MeasureOn C K V := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · refine (hV K).2 ⟨fun _ h => h,⟨K,hU.1.1,fun i => ?_⟩⟩
    exact ⟨fun hi => ⟨hi,by
      obtain ⟨y,hy,hyF⟩ := exact_at_point hF hi
      exact ⟨y,hyF,hy⟩⟩,And.left⟩
  · intro s hs
    refine ⟨((hV s).1 hs).1,fun he => ?_⟩
    exact no_large_empty hU ((hV s).1 hs).2 (by
      rintro i _ ⟨y,_,hy⟩
      exact (ZFSet.notMem_empty y.val) (he ▸ hy))
  · intro s hs t ⟨ht,hst⟩
    obtain ⟨A,hA⟩ := preimage_trace M K F t
    exact (hV t).2 ⟨ht,large_mono hU ((hV s).1 hs).2 hA (by
      rintro _ _ ⟨y,he,hy⟩
      exact ⟨y,he,hst hy⟩)⟩
  · intro s hs t ht
    obtain ⟨B,hB⟩ := modelSep (n:=2) C M ((Formula.mem 0 1).and (.mem 0 2)) (vec2 s t) K
    have hB' : IsTrace K B (fun i => i.val ∈ s.val ∧ i.val ∈ t.val) := hB
    refine ⟨B,(hV B).2 ⟨trace_subset hB',?_⟩,hB'⟩
    refine large_congr (large_and hU ((hV s).1 hs).2 ((hV t).1 ht).2) (fun i hi => ?_)
    obtain ⟨y,hy,he⟩ := exact_at_point hF hi
    rw [preimage_read hF he,preimage_read hF he,preimage_read hF he,hB' y]
    exact ⟨fun h => ⟨hy,h⟩,And.right⟩
  · intro s hs
    by_cases h : s.val ∈ V.val
    · exact .inl h
    · have hn : ¬ Large K U (Preimage F s) := fun hL => h ((hV s).2 ⟨hs,hL⟩)
      obtain ⟨A,hA⟩ := preimage_trace M K F s
      obtain ⟨B,hB⟩ := modelSep (n:=1) C M (.not (.mem 0 1)) (extend s emptyEnv) K
      have hB' : IsTrace K B (fun i => i.val ∉ s.val) := hB
      refine .inr ⟨B,(hV B).2 ⟨trace_subset hB',?_⟩,hB'⟩
      apply large_congr (large_not hU hA hn)
      intro i hi
      obtain ⟨y,hy,he⟩ := exact_at_point hF hi
      rw [preimage_read hF he,preimage_read hF he,hB' y]
      exact ⟨fun h' => ⟨hy,h'⟩,And.right⟩
  · intro j hj
    obtain ⟨B,hB⟩ := modelSep (n:=1) C M (.not (.eq 0 1)) (extend j emptyEnv) K
    have hB' : IsTrace K B (fun i => i ≠ j) := hB
    refine ⟨B,(hV B).2 ⟨trace_subset hB',?_⟩,hB'⟩
    obtain ⟨A,hA⟩ := preimage_trace M K F B
    apply large_mono hU (hUF j hj) hA
    rintro i hi ⟨y,hy,ht⟩
    obtain ⟨y',hyK,he⟩ := exact_at_point hF hi
    have e : y' = y := Subtype.ext (hF.single _ _ _ he hy)
    exact ⟨y,hy,(hB' y).2 ⟨e ▸ hyK,fun h => ZFSet.mem_irrefl _ (h ▸ ht)⟩⟩
  · intro α hα G hG
    exact pushforward_complete M hU hF hV hα hG

#print axioms actual_pushforward
#print axioms pushforward_measure
end KYGroundModel.PriorMeasurePushforward

