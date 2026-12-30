import KYPortableMeasureIteration

set_option Elab.async false
set_option maxHeartbeats 800000

/-! A purported internally coded bad set in the ordinal ultrapower
yields an Ω-long internal descending sequence. Internal completeness and
Foundation contradict it without requiring an externally well-founded model. -/
namespace KYGroundModel.PortableMeasure
open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel
open InternalZF InternalOmega
open ZFSyntax GroundDischarge GroundHS CriticalSentenceParts UltrapowerSentence
open scoped Classical
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def LeastNamed (X W x : A) : Prop :=
  R x X ∧ ∀ y, R y X → y=x ∨ edge R M W x y

def NamedChoice : Prop :=
  ∀ B : A, ∃ W, ∀ X, sub R X B → (∃ x, R x X) → ∃! x, LeastNamed R M X W x

private def predecessorAt : Formula 4 :=
  .ex (.ex ((pairAt 2 1 0).and ((pairMemAt 4 0 1).and
    (boundedAll 3 (Axioms.imp (pairMemAt 5 0 2)
      (Axioms.disj (.eq 0 1) (pairMemAt 6 1 0)))))))

private theorem realize_predecessorAt (B L W p x y : A) (he : p=pair R M x y) :
    realize R predecessorAt (vec4 p B L W) ↔
      edge R M L y x ∧ ∀ z, R z B → edge R M L z x → z=y ∨ edge R M W y z := by
  simp only [predecessorAt,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,
    realize_bAll,Axioms.realize_imp,Axioms.realize_disj]
  change (∃ a b, p=pair R M a b ∧ edge R M L b a ∧
    ∀ z, R z B → edge R M L z a → z=b ∨ edge R M W b z) ↔ _
  constructor
  · rintro ⟨a,b,hp,h,hw⟩
    obtain ⟨rfl,rfl⟩ := pair_inj R M (he.symm.trans hp)
    exact ⟨h,hw⟩
  · rintro ⟨h,hw⟩
    exact ⟨x,y,he,h,hw⟩

theorem choose_named_predecessor (AC : NamedChoice R M) (B L : A)
    (h : ∀ x, R x B → ∃ y, R y B ∧ edge R M L y x) :
    ∃ G, Graph R M G B B ∧ ∀ x y, edge R M G x y → edge R M L y x := by
  obtain ⟨W,hW⟩ := AC B
  let pAt (x : A) : Def R (fun y => edge R M L y x) :=
    ⟨2,pairMemAt 1 0 2,vec2 L x,fun y => realize_pairMemAt_any R M 1 0 2 (vec3 y L x)⟩
  let qAt : Def R (fun p => realize R predecessorAt (vec4 p B L W)) :=
    ⟨3,predecessorAt,vec3 B L W,fun _ => Iff.rfl⟩
  let G := sep R M (product R M B B) qAt
  have row (x y : A) : edge R M G x y ↔
      (R x B ∧ R y B) ∧ (edge R M L y x ∧ ∀ z, R z B → edge R M L z x → z=y ∨ edge R M W y z) :=
    (mem_sep R M _ _ _).trans ((pair_mem_product R M _ _ _ _).and (realize_predecessorAt R M B L W _ x y rfl))
  have uniq (x : A) (hx : R x B) : ∃! y, edge R M G x y := by
    let S := sep R M B (pAt x)
    have rd (y : A) : R y S ↔ R y B ∧ edge R M L y x := mem_sep R M _ _ _
    obtain ⟨y,hy,hu⟩ := hW S (fun y hy => ((rd y).1 hy).1)
      ((h x hx).imp (fun y h => (rd y).2 h))
    obtain ⟨hyB,hyL⟩ := (rd y).1 hy.1
    refine ⟨y,(row x y).2 ⟨⟨hx,hyB⟩,hyL,fun z hz h => hy.2 z ((rd z).2 ⟨hz,h⟩)⟩,?_⟩
    intro z hz
    obtain ⟨⟨_,hzB⟩,hzL,hzMin⟩ := (row x z).1 hz
    exact hu z ⟨(rd z).2 ⟨hzB,hzL⟩,fun w hw =>
      hzMin w ((rd w).1 hw).1 ((rd w).1 hw).2⟩
  refine ⟨G,⟨?_,?_,?_⟩,fun x y e => ((row x y).1 e).2.1⟩
  · intro x hx
    obtain ⟨y,hy,_⟩ := uniq x hx
    exact ⟨y,((row x y).1 hy).1.2,hy⟩
  · intro p hp
    exact (mem_product R M _ _ _).1 ((mem_sep R M _ _ _).1 hp).1
  · intro x y z hy hz
    obtain ⟨_,_,hu⟩ := uniq x ((row x y).1 hy).1.1
    exact (hu y hy).trans (hu z hz).symm

def PointMem (i f g : A) : Prop :=
  ∃ x y, edge R M f i x ∧ edge R M g i y ∧ R x y

def LargeMem (K U f g : A) : Prop := Large R K U (fun i => PointMem R M i f g)

theorem realize_point_mem {n : ℕ} (i f g : Fin n) (env : Fin n → A) :
    realize R (pointAt true i f g) env ↔ PointMem R M (env i) (env f) (env g) := by
  simp only [pointAt,PointMem,edge,ite_true,realize,realize_pairMemAt_any R M]
  rfl

theorem realize_large_mem {n : ℕ} (K U f g : Fin n) (env : Fin n → A) :
    realize R (largeAt true K U f g) env ↔ LargeMem R M (env K) (env U) (env f) (env g) := by
  simp only [largeAt,LargeMem,Large,realize_bEx,realize_trace,realize_point_mem R M]
  rfl

private def stepPointF : Formula 3 :=
  .ex (.ex (.ex ((successorAt 4 2).and
    ((pairMemAt 5 4 1).and ((pairMemAt 5 2 0).and (pointAt true 3 0 1))))))

private theorem realize_stepPoint (i n T : A) :
    realize R stepPointF (vec3 i n T) ↔
      ∃ j f g, j=succ R M n ∧ edge R M T n f ∧ edge R M T j g ∧ PointMem R M i g f := by
  simp only [stepPointF,realize,realize_successorAt R M,realize_pairMemAt_any R M,realize_point_mem R M]
  rfl

private def pointRangeF : Formula 4 :=
  boundedEx 3 (.ex ((pairMemAt 4 1 0).and (pairMemAt 0 3 2)))

private theorem realize_pointRange (y i T ω : A) :
    realize R pointRangeF (vec4 y i T ω) ↔ ∃ n, R n ω ∧
      ∃ f, edge R M T n f ∧ edge R M f i y := by
  simp only [pointRangeF,realize_bEx,realize,realize_pairMemAt_any R M]
  rfl

theorem no_internal_descending_seq {K U D T : A}
    (hωK : R (omega R M) K) (hU : CompleteMeasure R M K U)
    (hT : Graph R M T (omega R M) D) (hPool : ∀ f, R f D → Graph R M f K K)
    (desc : ∀ n, R n (omega R M) → ∀ f g, edge R M T n f → edge R M T (succ R M n) g →
      LargeMem R M K U g f) : False := by
  let ω := omega R M
  have hω := omega_inductive R M
  have each (n : A) (hn : R n ω) : Large R K U (fun i => realize R stepPointF (vec3 i n T)) := by
    obtain ⟨f,_,hf⟩ := hT.total n hn
    obtain ⟨g,_,hg⟩ := hT.total (succ R M n) (hω.2 n hn)
    refine large_congr R (desc n hn f g hf hg) (fun i _ => ?_)
    refine ⟨fun h => (realize_stepPoint R M i n T).2 ⟨_,f,g,rfl,hf,hg,h⟩,?_⟩
    intro h
    obtain ⟨j,f',g',rfl,hf',hg',hPt⟩ := (realize_stepPoint R M i n T).1 h
    have ef : f'=f := hT.single _ _ _ hf' hf
    have eg : g'=g := hT.single _ _ _ hg' hg
    exact ef ▸ eg ▸ hPt
  obtain ⟨S,hs,hS⟩ := large_bounded_all R M hU hωK stepPointF (extend T emptyEnv) each
  obtain ⟨i,hi⟩ := (hU.proper.2 S hs).2
  obtain ⟨hiK,hiAll⟩ := (hS i).1 hi
  let pAt : Def R (fun y => ∃ n, R n ω ∧ ∃ f, edge R M T n f ∧ edge R M f i y) :=
    ⟨3,pointRangeF,vec3 i T ω,fun y => realize_pointRange R M y i T ω⟩
  let V := sep R M K pAt
  have read (y : A) : R y V ↔ R y K ∧ ∃ n, R n ω ∧ ∃ f, edge R M T n f ∧ edge R M f i y :=
    mem_sep R M _ _ _
  obtain ⟨f,hf,hf'⟩ := hT.total (zero R M) hω.1
  obtain ⟨y,hy,hy'⟩ := (hPool f hf).total i hiK
  obtain ⟨v,hv,hmin⟩ := membership_setWF R M K V (fun w hw => ((read w).1 hw).1)
    ⟨y,(read y).2 ⟨hy,_,hω.1,_,hf',hy'⟩⟩
  obtain ⟨_,n,hn,f₀,hf₀,hv₀⟩ := (read v).1 hv
  obtain ⟨j,g₀,g₁,rfl,hg₀,hg₁,x,y,hx,hy,hxy⟩ :=
    (realize_stepPoint R M i n T).1 (hiAll n hn)
  have e₀ : g₀=f₀ := hT.single _ _ _ hg₀ hf₀
  have ev : y=v := (hPool f₀ (edge_read R M hT hf₀).2).single _ _ _ (e₀ ▸ hy) hv₀
  have hxK := (edge_read R M (hPool g₁ (edge_read R M hT hg₁).2) hx).2
  exact hmin x ((read x).2 ⟨hxK,_,hω.2 n hn,_,hg₁,hx⟩) (ev ▸ hxy)

def PoolCode (K D : A) : Prop := ∀ f, R f D ↔ Graph R M f K K

theorem actual_function_pool (K : A) : ∃ D, PoolCode R M K D := by
  let P := power R M (product R M K K)
  let D := sep R M P (show Def R (fun F => Graph R M F K K) from
    ⟨1,arrowAt 0 1 1,extend K emptyEnv,fun F => realize_arrow R M 0 1 1 (vec2 F K)⟩)
  refine ⟨D,fun f => (mem_sep R M _ _ _).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  apply (mem_power R M _ _).2
  intro p hp
  exact (mem_product R M _ _ _).2 (h.entries p hp)

private def cmpPairF : Formula 3 :=
  .ex (.ex ((pairAt 2 1 0).and (largeAt true 3 4 1 0)))

private theorem realize_cmpPair (K U p f g : A) (he : p=pair R M f g) :
    realize R cmpPairF (vec3 p K U) ↔ LargeMem R M K U f g := by
  simp only [cmpPairF,realize,realize_pairAt_any R M,realize_large_mem R M]
  change (∃ f' g', p=pair R M f' g' ∧ LargeMem R M K U f' g') ↔ _
  constructor
  · rintro ⟨a,b,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj R M (he.symm.trans e)
    exact h
  · exact fun h => ⟨f,g,he,h⟩

theorem weak_reduced_measure_wf (AC : NamedChoice R M) {K U : A}
    (hωK : R (omega R M) K) (hU : CompleteMeasure R M K U) :
    ∃ D L, PoolCode R M K D ∧
      (∀ f g, edge R M L f g ↔ (R f D ∧ R g D) ∧ LargeMem R M K U f g) ∧
      SetWF R D (edge R M L) := by
  obtain ⟨D,hD⟩ := actual_function_pool R M K
  let L := sep R M (product R M D D)
    (show Def R (fun p => realize R cmpPairF (vec3 p K U)) from
      ⟨2,cmpPairF,vec2 K U,fun _ => Iff.rfl⟩)
  have hL (f g : A) :
      edge R M L f g ↔ (R f D ∧ R g D) ∧ LargeMem R M K U f g :=
    (mem_sep R M _ _ _).trans ((pair_mem_product R M _ _ _ _).and (realize_cmpPair R M K U _ f g rfl))
  refine ⟨D,L,hD,hL,?_⟩
  intro B subB hne
  by_contra! hn
  obtain ⟨x,hx⟩ := hne
  obtain ⟨G,hG,hChoose⟩ := choose_named_predecessor R M AC B L hn
  obtain ⟨T,hT,_,desc⟩ := internal_omega_iteration R M hx hG
  refine no_internal_descending_seq R M hωK hU hT (fun f hf => (hD f).1 (subB f hf)) ?_
  intro n hn f g hf hg
  exact ((hL g f).1 (hChoose f g (desc n hn f g hf hg))).2

#print axioms weak_reduced_measure_wf
end KYGroundModel.PortableMeasure

