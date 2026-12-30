import KYPortableCheckEval
import KYPortableSliceRootEval
import KYPortableSlicePairs
import KYSyntacticCollapseDensity
import KYSyntacticEndExtension

/-! Literal union graph of the preparatory collapse, interpreted in the
same generic quotient. Conditions are not replaced by external maps.
For the ordinary (trivial action) frame every condition code is fixed. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open GroundNameAction
open PortableSlice (closedHS_of_local_children localOK_of_rows native_iff_closedHS)
open KYGroundModel.UltrapowerSentence (boundedEx)
open KYGroundModel.PortableMeasure (Graph edge replace_range CompleteMeasure)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1550000

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

private def unionRootEntryF : Formula 3 :=
  boundedEx 1 (.ex (.ex ((pairAt 3 2 1).and ((Formula.mem 0 2).and (checkAt 5 0 1)))))

private theorem realize_unionRootEntryF (w Q top : A) :
    realize R unionRootEntryF (extend w ![Q,top]) ↔
      ∃ p, R p Q ∧ ∃ c z, w=pair R M p c ∧ R z p ∧ Check R top z c := by
  simp only [unionRootEntryF,realize_model_boundedEx R,realize,realize_pairAt_any R M,realize_checkAt R]
  rfl

/-- The literal preparatory union code contains all pairs (p, check z)
with p in the actual condition object and z in that literal condition. -/
theorem exists_literal_unionRoot (Q top : A) :
    ∃ U, ∀ w, R w U ↔ ∃ p, R p Q ∧ ∃ c z, w=pair R M p c ∧ R z p ∧ Check R top z c := by
  obtain ⟨T,hT₀⟩ := replace_range R M (sUnion R M Q) (checkAt (n:=3) 2 1 0)
    (fun _ => top) (by
      intro z _
      obtain ⟨c,hc,uniq⟩ := existsUnique_check R M top z
      exact ⟨c,(realize_checkAt R 2 1 0 (extend c (extend z (fun _ => top)))).2 hc,fun y hy =>
        uniq y ((realize_checkAt R 2 1 0 (extend y (extend z (fun _ => top)))).1 hy)⟩)
  have hT (c : A) : R c T ↔ ∃ z, R z (sUnion R M Q) ∧ Check R top z c :=
    (hT₀ c).trans (exists_congr fun z =>
      Iff.rfl.and (realize_checkAt R 2 1 0 (extend c (extend z (fun _ => top)))))
  obtain ⟨U,hU⟩ := sepExists R M (product R M Q T)
    ⟨2,unionRootEntryF,![Q,top],fun w => realize_unionRootEntryF R M w Q top⟩
  refine ⟨U,fun w => (hU w).trans ⟨And.right,?_⟩⟩
  rintro ⟨p,hp,c,z,he,hz,hc⟩
  have hcT : R c T := (hT c).2 ⟨z,(mem_sUnion R M Q z).2 ⟨p,hp,hz⟩,hc⟩
  exact ⟨he.symm ▸ (pair_mem_product R M Q T p c).2 ⟨hp,hcT⟩,p,hp,c,z,he,hz,hc⟩

def LiteralUnionRoot (Q top U : A) : Prop :=
  ∀ w, R w U ↔ ∃ p, R p Q ∧ ∃ c z, w=pair R M p c ∧ R z p ∧ Check R top z c

theorem literal_unionRoot_entry {Q top U : A} (hU : LiteralUnionRoot R M Q top U)
    (p c : A) : R (pair R M p c) U ↔ R p Q ∧ ∃ z, R z p ∧ Check R top z c := by
  constructor
  · intro he
    obtain ⟨q,hq,b,z,he,hz,hc⟩ := (hU _).1 he
    obtain ⟨rfl,rfl⟩ := pair_inj R M he
    exact ⟨hq,z,hz,hc⟩
  · rintro ⟨hp,z,hz,hc⟩
    exact (hU _).2 ⟨p,hp,c,z,rfl,hz,hc⟩

variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) := ⟨Laws⟩

theorem literal_unionRoot_closedHS (ht : R top Q) (i : A) (hi : R i I)
    (fixed : ∀ g, R g G → ∀ p, R p Q → PortableMove.CondMove R M Act g p p)
    {U : A} (hU : LiteralUnionRoot R M Q top U) : ClosedHS R M U Q G I Inc Act z₀ := by
  apply closedHS_of_local_children R M
  · refine localOK_of_rows R M ?_ ⟨i,hi,fun g hg _ => ?_⟩
    · intro w hw
      obtain ⟨p,hp,c,_,he,_,_⟩ := (hU w).1 hw
      exact ⟨p,hp,c,he⟩
    · have moves (p c : A) (hp : R p Q) (hEntry : R (pair R M p c) U) :
          ∃ q b, R q Q ∧ R (pair R M q b) U ∧ PortableMove.CondMove R M Act g p q ∧
            PortableMove.Moves R M Q Act g z₀ c b := by
        obtain ⟨_,z,_,hz⟩ := (literal_unionRoot_entry R M hU p c).1 hEntry
        exact ⟨p,c,hp,hEntry,fixed g hg p hp,check_moves R M hz ht (fixed g hg top ht)⟩
      apply (PortableMove.moves_iff_steps R M Q Act g z₀ U U).2
      exact ⟨moves,fun p c hp he => by
        obtain ⟨_,z,_,hz⟩ := (literal_unionRoot_entry R M hU p c).1 he
        exact ⟨p,c,hp,he,fixed g hg p hp,check_moves R M hz ht (fixed g hg top ht)⟩⟩
  · rintro c ⟨p,_,he⟩
    obtain ⟨_,z,_,hz⟩ := (literal_unionRoot_entry R M hU p c).1 he
    exact check_closedHS R M hz ht hi (fun g hg => fixed g hg top ht)

theorem literal_generic_union_name (ht : R top Q) (i : A) (hi : R i I)
    (fixed : ∀ g, R g G → ∀ p, R p Q → PortableMove.CondMove R M Act g p p) :
    ∃ U : A₀, LiteralUnionRoot R M Q top U.val := by
  obtain ⟨r,hr⟩ := exists_literal_unionRoot R M Q top
  exact ⟨⟨r,(native_iff_closedHS R M Q G I Inc Act r).2
    (literal_unionRoot_closedHS R M Q G I Inc Act top ht i hi fixed hr)⟩,hr⟩

/-- Exact ordinary-generic union: a literal old entry appears iff it
belongs to a condition already in this very generic. -/
theorem literal_generic_union_eval (ht : R top Q) (i : A) (hi : R i I)
    (hTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (U : A₀) (hU : LiteralUnionRoot R M Q top U.val)
    (v : GenericModel B₀ F hF) :
    genericMem B₀ F hF v (classOf B₀ F hF U) ↔
      ∃ p∈F, ∃ z, R z p.val ∧
        v=classOf B₀ F hF (literalCheck R M Q G I Inc Act top ht i hi hTop z) := by
  let ck := literalCheck R M Q G I Inc Act top ht i hi hTop
  have checks := literalCheck_exact R M Q G I Inc Act top ht i hi hTop
  refine (root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M)
    ![G,I,Inc,Act,z₀] U
    (fun p c he => native_HSCode_child R M Q G I Inc Act U c ⟨p.val,p.property,he⟩) F hF meet v).trans ?_
  constructor
  · rintro ⟨p,hp,c,he,hv⟩
    obtain ⟨_,z,hz,hc⟩ := (literal_unionRoot_entry R M hU p.val c.val).1 he
    have eq : c=ck z := Subtype.ext (check_unique R M hc (checks z))
    exact ⟨p,hp,z,hz,hv.trans (congrArg (classOf B₀ F hF) eq)⟩
  · rintro ⟨p,hp,z,hz,hv⟩
    exact ⟨p,hp,ck z,(literal_unionRoot_entry R M hU p.val (ck z).val).2 ⟨p.property,z,hz,checks z⟩,hv⟩


/-- Old collapse density hypotheses, on the actual literal condition pool. -/
def LiteralDomainDense (D Q : A) : Prop :=
  ∀ a p, R a D → R p Q → ∃ q, R q Q ∧ sub R p q ∧ ∃ b, ordEdge R M q a b

def LiteralRangeDense (B Q : A) : Prop :=
  ∀ b p, R b B → R p Q → ∃ q, R q Q ∧ sub R p q ∧ ∃ a, ordEdge R M q a b

private def domainTraceF : Formula 2 := .ex (pairMemAt 1 2 0)
private def rangeTraceF : Formula 2 := .ex (pairMemAt 1 0 2)

private theorem realize_domainTraceF (p a : A) :
    realize R domainTraceF (extend p (fun _ => a)) ↔ ∃ b, ordEdge R M p a b := by
  simp only [domainTraceF,ordEdge,realize,realize_pairMemAt_any R M]
  rfl

private theorem realize_rangeTraceF (p b : A) :
    realize R rangeTraceF (extend p (fun _ => b)) ↔ ∃ a, ordEdge R M p a b := by
  simp only [rangeTraceF,ordEdge,realize,realize_pairMemAt_any R M]
  rfl

private theorem literal_below (p q : P₀) : p≤q ↔ sub R q.val p.val :=
  code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,z₀] p q

theorem literal_generic_meets_domain {D : A} (dense : LiteralDomainDense R M D Q)
    (F : Set P₀) (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    {a : A} (ha : R a D) : ∃ p∈F, ∃ b, ordEdge R M p.val a b := by
  obtain ⟨E,hE⟩ := sepExists R M Q ⟨1,domainTraceF,fun _ => a,fun p => realize_domainTraceF R M p a⟩
  obtain ⟨p,hp,he⟩ := meet E (fun p => by
    obtain ⟨q,hq,hpq,b,hb⟩ := dense a p.val ha p.property
    let q' : P₀ := ⟨q,hq⟩
    exact ⟨q',(literal_below R M Q G I Inc Act q' p).2 hpq,(hE _).2 ⟨hq,b,hb⟩⟩)
  obtain ⟨_,b,hb⟩ := (hE _).1 he
  exact ⟨p,hp,b,hb⟩

theorem literal_generic_meets_range {B : A} (dense : LiteralRangeDense R M B Q)
    (F : Set P₀) (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    {b : A} (hb : R b B) : ∃ p∈F, ∃ a, ordEdge R M p.val a b := by
  obtain ⟨E,hE⟩ := sepExists R M Q ⟨1,rangeTraceF,fun _ => b,fun p => realize_rangeTraceF R M p b⟩
  obtain ⟨p,hp,he⟩ := meet E (fun p => by
    obtain ⟨q,hq,hpq,a,ha⟩ := dense b p.val hb p.property
    let q' : P₀ := ⟨q,hq⟩
    exact ⟨q',(literal_below R M Q G I Inc Act q' p).2 hpq,(hE _).2 ⟨hq,a,ha⟩⟩)
  obtain ⟨_,a,ha⟩ := (hE _).1 he
  exact ⟨p,hp,a,ha⟩

/-- The actual ordinary union name gives an internal surjection on the
check images of the domain and codomain, in the same quotient and under
the same literal check embedding as preservation. -/
theorem literal_generic_union_graph {K D B : A} (pool : CodedCollapsePool R M K D B Q)
    (domains : LiteralDomainDense R M D Q) (ranges : LiteralRangeDense R M B Q)
    (ht : R top Q) (i : A) (hi : R i I)
    (fixed : ∀ g, R g G → ∀ p, R p Q → PortableMove.CondMove R M Act g p p)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (N : WModelOfZF (genericMem B₀ F hF))
    (e : EndExtension R (genericMem B₀ F hF))
    (mapExact : ∀ a, e.map a=classOf B₀ F hF
      (literalCheck R M Q G I Inc Act top ht i hi (fun g hg => fixed g hg top ht) a)) :
    ∃ U : A₀, LiteralUnionRoot R M Q top U.val ∧
      Graph (genericMem B₀ F hF) N (classOf B₀ F hF U) (e.map D) (e.map B) ∧
      ∀ b, genericMem B₀ F hF b (e.map B) → ∃ a, genericMem B₀ F hF a (e.map D) ∧
        edge (genericMem B₀ F hF) N (classOf B₀ F hF U) a b := by
  obtain ⟨U,hU⟩ := literal_generic_union_name R M Q G I Inc Act top ht i hi fixed
  let S := genericMem B₀ F hF
  let out := classOf B₀ F hF U
  have read (v : GenericModel B₀ F hF) :
      S v out ↔ ∃ p∈F, ∃ z, R z p.val ∧ v=e.map z := by
    refine (literal_generic_union_eval R M Q G I Inc Act top ht i hi
      (fun g hg => fixed g hg top ht) F hF meet U hU v).trans ?_
    simp only [mapExact]
  have pairRead (a b : A) : edge S N out (e.map a) (e.map b) ↔
      ∃ p∈F, ordEdge R M p.val a b := by
    change S (pair S N (e.map a) (e.map b)) out ↔ _
    rw [← e.pair_map R S M N, read]
    constructor
    · rintro ⟨p,hp,z,hz,he⟩
      refine ⟨p,hp,?_⟩
      change R (pair R M a b) p.val
      rw [e.map.injective he]
      exact hz
    · rintro ⟨p,hp,he⟩
      exact ⟨p,hp,_,he,rfl⟩
  have oldEntry (v : GenericModel B₀ F hF) (hv : S v out) :
      ∃ a b : A, R a D ∧ R b B ∧ v=pair S N (e.map a) (e.map b) := by
    obtain ⟨p,_,z,hz,he⟩ := (read v).1 hv
    obtain ⟨a,b,ha,hb,hpair⟩ := (mem_product R M D B z).1
      (((pool p.val).1 p.property).bound z hz)
    exact ⟨a,b,ha,hb,he.trans ((congrArg e.map hpair).trans (e.pair_map R S M N a b))⟩
  have entry (v : GenericModel B₀ F hF) (hv : S v out) :
      ∃ a b, S a (e.map D) ∧ S b (e.map B) ∧ v=pair S N a b := by
    obtain ⟨a,b,ha,hb,he⟩ := oldEntry v hv
    exact ⟨e.map a,e.map b,(e.mem_iff a D).2 ha,(e.mem_iff b B).2 hb,he⟩
  refine ⟨U,hU,⟨?_,entry,?_⟩,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := e.lift_member D x hx
    obtain ⟨p,hp,b,hb⟩ := literal_generic_meets_domain R M Q G I Inc Act domains F meet ha
    have bounds := (pair_mem_product R M D B a b).1 (((pool p.val).1 p.property).bound _ hb)
    exact ⟨e.map b,(e.mem_iff b B).2 bounds.2,(pairRead a b).2 ⟨p,hp,hb⟩⟩
  · intro x y z hy hz
    obtain ⟨a,b,_,_,he₁⟩ := oldEntry _ hy
    obtain ⟨c,u,_,_,he₂⟩ := oldEntry _ hz
    obtain ⟨hx,hy'⟩ := pair_inj S N he₁
    obtain ⟨hx',hz'⟩ := pair_inj S N he₂
    have eac : a=c := e.map.injective (hx.symm.trans hx')
    have hba' : edge S N out (e.map a) (e.map b) := by
      rw [← hx,← hy']
      exact hy
    have hua' : edge S N out (e.map a) (e.map u) := by
      rw [eac,← hx',← hz']
      exact hz
    obtain ⟨p,hp,hba⟩ := (pairRead a b).1 hba'
    obtain ⟨q,hq,hua⟩ := (pairRead a u).1 hua'
    obtain ⟨r,_,hrp,hrq⟩ := hF.directed hp hq
    have eq := ((pool r.val).1 r.property).functional a b u
      ((literal_below R M Q G I Inc Act r p).1 hrp _ hba)
      ((literal_below R M Q G I Inc Act r q).1 hrq _ hua)
    exact hy'.trans ((congrArg e.map eq).trans hz'.symm)
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := e.lift_member B y hy
    obtain ⟨p,hp,a,ha⟩ := literal_generic_meets_range R M Q G I Inc Act ranges F meet hb
    have bounds := (pair_mem_product R M D B a b).1 (((pool p.val).1 p.property).bound _ ha)
    exact ⟨e.map a,(e.mem_iff a D).2 bounds.1,(pairRead a b).2 ⟨p,hp,ha⟩⟩

/-- The measured preparatory collapse with literal domain κ⁺ and literal
old P(κ) has an actual generic surjection in the supplied quotient.
The two ground density facts are derived from the actual pool. -/
theorem literal_measured_collapse_surjects_old_power {K U D bound : A}
    (pool : CodedCollapsePool R M K D (power R M K) Q) (hU : CompleteMeasure R M K U)
    (hD : CodedSuccessorCard R M bound K D)
    (ht : R top Q) (i : A) (hi : R i I)
    (fixed : ∀ g, R g G → ∀ p, R p Q → PortableMove.CondMove R M Act g p p)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (N : WModelOfZF (genericMem B₀ F hF))
    (e : EndExtension R (genericMem B₀ F hF))
    (mapExact : ∀ a, e.map a=classOf B₀ F hF
      (literalCheck R M Q G I Inc Act top ht i hi (fun g hg => fixed g hg top ht) a)) :
    ∃ U₀ : A₀, LiteralUnionRoot R M Q top U₀.val ∧
      Graph (genericMem B₀ F hF) N (classOf B₀ F hF U₀) (e.map D) (e.map (power R M K)) ∧
      ∀ b, genericMem B₀ F hF b (e.map (power R M K)) →
        ∃ a, genericMem B₀ F hF a (e.map D) ∧
          edge (genericMem B₀ F hF) N (classOf B₀ F hF U₀) a b := by
  have hB : ∃ b, R b (power R M K) :=
    ⟨z₀,(mem_power R M K z₀).2 (fun z hz => (InternalOmega.not_mem_zero R M z hz).elim)⟩
  obtain ⟨domains,ranges⟩ := coded_collapse_density_at_successor R M pool hU hD hB
  exact literal_generic_union_graph R M Q G I Inc Act top pool
    (fun a p ha hp => domains a ha p hp) (fun b p hb hp => ranges b hb p hp)
    ht i hi fixed F hF meet N e mapExact

#print axioms literal_measured_collapse_surjects_old_power
#print axioms literal_generic_union_graph
#print axioms exists_literal_unionRoot
#print axioms literal_generic_union_name
#print axioms literal_generic_union_eval
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
