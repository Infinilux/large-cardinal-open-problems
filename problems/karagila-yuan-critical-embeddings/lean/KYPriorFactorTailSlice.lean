import KYPriorTailSlice
import KYActualPriorFactor
import KYPriorCollapseInPrior

/-! The actual Easton projection from the owned high-condition trace,
and the resulting tail slice and valuation in the proper prior ground. -/
namespace KYGroundModel.PriorTailSlice
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open PriorEastonForcingCodes (Typed code code_mem code_injective code_surjective codeGround)
open PriorEastonTransport (liftedGround liftedZF j actualHighPool actual_prior_factor)
open ActualPriorGroundCollapse (lifted_ground_subset_prior)
open PriorGroundUltrapower (GroundWellOrdering)
open UltrapowerSentence (NormalOn)
open PriorEastonStages (Regular)
open PriorEastonAssembly (StageData bits)
open PriorEastonConditions (Condition)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1000000

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def unionAt {n} (q p h : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 q.succ)
    (Axioms.disj (.mem 0 p.succ) (.mem 0 h.succ)))

theorem realize_unionAt {n} (q p h : Fin n) (e : Fin n → T) :
    realize GroundMem (unionAt q p h) e ↔ (e q).val = (e p).val ∪ (e h).val := by
  simp only [unionAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,realize]
  change (∀ z : T, z.val ∈ (e q).val ↔ z.val ∈ (e p).val ∨ z.val ∈ (e h).val) ↔ _
  constructor
  · intro hs
    ext z
    rw [ZFSet.mem_union]
    constructor
    · intro hz
      exact (hs ⟨z,C.transitive hz (e q).property⟩).1 hz
    · rintro (hp|hh)
      · exact (hs ⟨z,C.transitive hp (e p).property⟩).2 (.inl hp)
      · exact (hs ⟨z,C.transitive hh (e h).property⟩).2 (.inr hh)
  · intro he z
    rw [he,ZFSet.mem_union]

def projectionAt {n} (B S z : Fin n) : Formula n :=
  .ex (.ex (.ex ((pairAt z.succ.succ.succ 2 1).and
    ((Formula.mem 0 B.succ.succ.succ).and ((Formula.mem 0 S.succ.succ.succ).and (unionAt 2 1 0))))))

include M in
theorem realize_projectionAt {n} (B S z : Fin n) (e : Fin n → T) :
    realize GroundMem (projectionAt B S z) e ↔
    ∃ q p h : T, (e z).val = ZFSet.pair q.val p.val ∧ h.val ∈ (e B).val ∧
      h.val ∈ (e S).val ∧ q.val = p.val ∪ h.val := by
  simp only [projectionAt,realize,ground_realize_pairAt C M,realize_unionAt C]
  rfl

include M in
/-- Separation of the owned pair pool constructs the exact projection,
with no assumption that a graph of the externally given order-isomorphism
belongs to the ground. Only its verified literal union equation is used. -/
theorem exists_owned_projection (A B E S : T)
    (e : Typed A.val × Typed B.val ≃ Typed E.val)
    (hUnion : ∀ p t, code (e (p,t)) = code p ∪ code t)
    (H : Set (Typed B.val)) (hH : ∀ t : Typed B.val, code t ∈ S.val ↔ t ∈ H) :
    ∃ L : T, Functional L.val ∧ ∀ q : Typed E.val, ∀ p : ZFSet.{u},
      ZFSet.pair (code q) p ∈ L.val ↔ (e.symm q).2 ∈ H ∧ p = code (e.symm q).1 := by
  let D : T := ⟨ZFSet.prod E.val A.val,prod_ground C M E.property A.property⟩
  let η : Fin 2 → T := extend B (extend S Fin.elim0)
  obtain ⟨L,hL⟩ := WBaseClosure.modelSep (n:=2) C M (projectionAt 1 2 0) η D
  have read (q p : ZFSet.{u}) :
      ZFSet.pair q p ∈ L.val ↔ ∃ x : Typed E.val, q = code x ∧
        (e.symm x).2 ∈ H ∧ p = code (e.symm x).1 := by
    constructor
    · intro hp
      let z : T := ⟨_,C.transitive hp L.property⟩
      obtain ⟨hBound,hProj⟩ := (hL z).1 hp
      obtain ⟨hq,ha⟩ := ZFSet.pair_mem_prod.1 (show ZFSet.pair q p ∈ ZFSet.prod E.val A.val from hBound)
      obtain ⟨x,hx⟩ := code_surjective hq
      obtain ⟨y,hy⟩ := code_surjective ha
      obtain ⟨q',p',t,he,hb,hs,htu⟩ := (realize_projectionAt C M 1 2 0 (extend z η)).1 hProj
      obtain ⟨hx',hy'⟩ := ZFSet.pair_inj.1 (show ZFSet.pair q p = ZFSet.pair q'.val p'.val from he)
      obtain ⟨r,hr⟩ := code_surjective hb
      have e₁ : e (y,r) = x := code_injective (calc
        code (e (y,r)) = code y ∪ code r := hUnion y r
        _ = p'.val ∪ t.val := by rw [hy,hr,hy']
        _ = q'.val := htu.symm
        _ = code x := hx'.symm.trans hx.symm)
      have e₂ : e.symm x = (y,r) := (congrArg e.symm e₁).symm.trans (e.symm_apply_apply _)
      exact ⟨x,hx.symm,e₂.symm ▸ (hH r).1 (hr.symm ▸ hs),e₂.symm ▸ hy.symm⟩
    · rintro ⟨x,rfl,hh,rfl⟩
      let y := (e.symm x).1
      let r := (e.symm x).2
      let q' : T := ⟨code x,C.transitive (code_mem x) E.property⟩
      let p' : T := ⟨code y,C.transitive (code_mem y) A.property⟩
      let t : T := ⟨code r,C.transitive (code_mem r) B.property⟩
      let z : T := ⟨ZFSet.pair (code x) (code y),rawPair_ground C M q'.property p'.property⟩
      have eq : code x = code y ∪ code r := by
        rw [← hUnion y r]
        exact congrArg (code (Q:=E.val)) (e.apply_symm_apply x).symm
      exact (hL z).2 ⟨ZFSet.pair_mem_prod.2 ⟨code_mem x,code_mem y⟩,
        (realize_projectionAt C M 1 2 0 (extend z η)).2
        ⟨q',p',t,rfl,code_mem r,(hH r).2 hh,eq⟩⟩
  refine ⟨L,?_,?_⟩
  · intro q p p' hp hp'
    obtain ⟨x,hx,_,he⟩ := (read q p).1 hp
    obtain ⟨x',hx',_,he'⟩ := (read q p').1 hp'
    obtain rfl := code_injective (hx.symm.trans hx')
    exact he.trans he'.symm
  · intro q p
    exact (read (code q) p).trans
      ⟨fun ⟨x,hx,h⟩ => (code_injective hx).symm ▸ h,fun h => ⟨q,rfl,h⟩⟩

include M in
theorem owned_factor_tail_slice (A B E S : T)
    (e : Typed A.val × Typed B.val ≃ Typed E.val)
    (hUnion : ∀ p t, code (e (p,t)) = code p ∪ code t)
    (H : Set (Typed B.val)) (hH : ∀ t : Typed B.val, code t ∈ S.val ↔ t ∈ H)
    (a : T) {x : Name (Typed E.val)}
    (ha : CanonicalDecoder.decode (code (Q:=E.val)) code_injective a.val = some x) :
    ∃ s : GroundType (codeGround C A),
      (codeGround C A).decode s.val = some (conditional e.symm H x) ∧
      ∀ F : Set (Typed A.val), Name.val F (conditional e.symm H x) =
        Name.val (e '' (F ×ˢ H)) x := by
  obtain ⟨L,hfun,hL⟩ := exists_owned_projection C M A B E S e hUnion H hH
  let C₀ := codeGround C A
  let D₀ : RootCoding C₀ := CanonicalDecoder.rootCoding
    (code (Q:=A.val)) code_injective C.ground C.transitive A.val A.property code_mem
  have M₀ : GroundModelZF C₀ := M
  obtain ⟨s,hs⟩ := exists_owned_tail_code C₀ M₀ (code (Q:=E.val)) code_injective e.symm H
    D₀ L a hfun hL ha
  refine ⟨s,hs,fun F => ?_⟩
  rw [val_conditional]
  apply congrArg (fun G => Name.val G x)
  ext q
  constructor
  · intro h
    exact ⟨e.symm q,h,e.apply_symm_apply q⟩
  · rintro ⟨y,hy,rfl⟩
    change e.symm (e y) ∈ F ×ˢ H
    rwa [e.symm_apply_apply]

#print axioms exists_owned_projection
#print axioms owned_factor_tail_slice
end KYGroundModel.PriorTailSlice

