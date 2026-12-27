import Mathlib.Tactic.FinCases
import KYUniformGroundHS
import KYGroundTruth

/-! Compiles every fixed first-order formula to the pure ground formula
defining its symmetric forcing relation. Recursive `exists` uses actual
admitted HS names via the internally definable code guard. -/
namespace KYGroundModel.GroundForcing

open KYForcingNames KYForcingNames.Atomic GroundDischarge GroundHS GroundAtomic GroundNameAction
open GroundOrbit (relabel realize_relabel)
open KaragilaYuan.InternalLos

universe u v
variable {P : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]

/-- The eleven fixed parameters describe the same poset and support data
in the ordinary atom and HS code predicates. -/
structure Context (C : CodedGround P) (enc : P → ZFSet.{u}) (H : ℕ → Subgroup G) where
  poset : PosetCodes C enc
  supports : SupportCodes C H
  actions : UniformActionCodes C enc H supports
  conditions_agree : actions.conditions = poset.conditions

def ctxParams (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (H : ℕ → Subgroup G) (D : Context C enc H) : Fin 11 → GroundType C :=
  ![D.poset.conditions, D.poset.order,
    atomicGroundParams C M enc D.poset 2, atomicGroundParams C M enc D.poset 3,
    atomicGroundParams C M enc D.poset 4, atomicGroundParams C M enc D.poset 5,
    D.supports.groups, D.supports.indices, D.supports.incidence, D.actions.actions, ⟨∅,empty_ground C M⟩]

private def atomicRename {m : ℕ} (p a b : Fin m) (vars : Fin 11 → Fin m) : Fin 9 → Fin m :=
  ![p,a,b,vars 0,vars 1,vars 2,vars 3,vars 4,vars 5]

/-- Generalized compiler with arbitrary placements for the current
condition, free name variables, and the eleven ground parameters. -/
def compile {n m : ℕ} (φ : FirstOrder.Formula n) (p : Fin m)
    (env : Fin n → Fin m) (vars : Fin 11 → Fin m) : Formula m :=
  match φ with
  | .equal i j => relabel (atomicRename p (env i) (env j) vars) (atomQuery .equal)
  | .member i j => relabel (atomicRename p (env i) (env j) vars) (atomQuery .member)
  | .conj φ ψ => .and (compile φ p env vars) (compile ψ p env vars)
  | .neg φ =>
    Axioms.all (Axioms.imp (.and (.mem 0 (vars 0).succ) (pairMemAt (vars 1).succ 0 p.succ))
      (.not (compile φ 0 (Fin.succ ∘ env) (Fin.succ ∘ vars))))
  | .exists_ φ =>
    Axioms.all (Axioms.imp (.and (.mem 0 (vars 0).succ) (pairMemAt (vars 1).succ 0 p.succ))
      (.ex (.and (.and (.mem 0 (vars 0).succ.succ) (pairMemAt (vars 1).succ.succ 0 1))
        (.ex (.and
          (admittedHSAt 0 (vars 0).succ.succ.succ (vars 6).succ.succ.succ (vars 7).succ.succ.succ
            (vars 8).succ.succ.succ (vars 9).succ.succ.succ (vars 10).succ.succ.succ)
          (compile φ 1 (Fin.cons 0 (fun i ↦ (env i).succ.succ.succ))
            (fun i ↦ (vars i).succ.succ.succ)))))))


private theorem atomic_env (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (H : ℕ → Subgroup G) (D : Context C enc H)
    {m : ℕ} (p a b : Fin m) (vars : Fin 11 → Fin m)
    (ρ : Fin m → GroundType C) (hD : ∀ i, ρ (vars i) = ctxParams C M enc H D i) :
    ρ ∘ atomicRename p a b vars =
      extend (ρ p) (extend (ρ a) (extend (ρ b) (atomicGroundParams C M enc D.poset))) := by
  funext i
  fin_cases i <;> first | rfl | exact hD _

/-- Definition theorem for arbitrary fixed formulas and arbitrary decoded
parameter names, over the same genuine supported name pool as truth. -/
theorem compile_correct (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    {n m : ℕ} (φ : FirstOrder.Formula n) (p : Fin m)
    (env : Fin n → Fin m) (vars : Fin 11 → Fin m)
    (ρ : Fin m → GroundType (CanonicalDecoder.codedGround enc inj V hV))
    (hD : ∀ i, ρ (vars i) = ctxParams _ M enc H D i)
    (q : P) (hq : (ρ p).1 = enc q) (names : Fin n → Name P)
    (hNames : ∀ i, CanonicalDecoder.decode enc inj (ρ (env i)).1 = some (names i)) :
    realize GroundMem (compile φ p env vars) ρ ↔
      FirstOrder.Forces (admittedHS (CanonicalDecoder.codedGround enc inj V hV).arena (Generated H))
        φ q names := by
  let C := CanonicalDecoder.codedGround enc inj V hV
  induction φ generalizing m q with
  | equal i j =>
    rw [compile,realize_relabel,atomic_env C M enc H D p (env i) (env j) vars ρ hD]
    exact atomQuery_correct C M enc inj D.poset rfl (ρ p) (ρ (env i)) (ρ (env j))
      q hq (names i) (names j) (hNames i) (hNames j) .equal
  | member i j =>
    rw [compile,realize_relabel,atomic_env C M enc H D p (env i) (env j) vars ρ hD]
    exact atomQuery_correct C M enc inj D.poset rfl (ρ p) (ρ (env i)) (ρ (env j))
      q hq (names i) (names j) (hNames i) (hNames j) .member
  | conj φ ψ ihφ ihψ =>
    exact (ihφ p env vars ρ hD q hq names hNames).and (ihψ p env vars ρ hD q hq names hNames)
  | neg φ ih =>
    have hc : ρ (vars 0) = D.poset.conditions := hD 0
    have ho : ρ (vars 1) = D.poset.order := hD 1
    simp only [compile,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairMemAt C M,
      FirstOrder.Forces]
    change (∀ r : GroundType C, r.1 ∈ (ρ (vars 0)).1 ∧
      ZFSet.pair r.1 (ρ p).1 ∈ (ρ (vars 1)).1 →
      ¬ realize GroundMem (compile φ 0 (Fin.succ ∘ env) (Fin.succ ∘ vars)) (extend r ρ)) ↔ _
    rw [hc,ho,hq]
    have recQuery (r : GroundType C) (s : P) (hs : r.1 = enc s) :=
      ih 0 (Fin.succ ∘ env) (Fin.succ ∘ vars) (extend r ρ) hD s hs names hNames
    constructor
    · intro h s hs ht
      let r : GroundType C := ⟨enc s,C.transitive (D.poset.complete s) D.poset.conditions.2⟩
      exact h r ⟨D.poset.complete s,(D.poset.correct s q).mpr hs⟩ ((recQuery r s rfl).mpr ht)
    · rintro h r ⟨hr,hord⟩ hn
      obtain ⟨s,hs⟩ := D.poset.exactCode r.1 hr
      exact h s ((D.poset.correct s q).mp (hs.symm ▸ hord)) ((recQuery r s hs.symm).mp hn)
  | @exists_ k φ ih =>
    have hc : ρ (vars 0) = D.poset.conditions := hD 0
    have ho : ρ (vars 1) = D.poset.order := hD 1
    have hG : ρ (vars 6) = D.supports.groups := hD 6
    have hI : ρ (vars 7) = D.supports.indices := hD 7
    have hS : ρ (vars 8) = D.supports.incidence := hD 8
    have hA : ρ (vars 9) = D.actions.actions := hD 9
    have hz : (ρ (vars 10)).1 = ∅ := congrArg Subtype.val (hD 10)
    let HS := admittedHS C.arena (Generated H)
    let codeEnv := fun u v w : GroundType C ↦ extend w (extend v (extend u ρ))
    have guard (u v w : GroundType C) :
        realize GroundMem (admittedHSAt 0 (vars 0).succ.succ.succ (vars 6).succ.succ.succ (vars 7).succ.succ.succ
          (vars 8).succ.succ.succ (vars 9).succ.succ.succ (vars 10).succ.succ.succ) (codeEnv u v w) ↔
          ∃ x, CanonicalDecoder.decode enc inj w.1 = some x ∧ Name.HS (Generated H) x :=
      realize_admittedHSAt enc inj V hV M H D.supports D.actions 0 _ _ _ _ _ _ (codeEnv u v w)
        (hc.trans D.conditions_agree.symm) hG hI hS hA hz
    have recQuery (u v w : GroundType C) (s : P) (hs : v.1 = enc s) (x : Name P)
        (hx : CanonicalDecoder.decode enc inj w.1 = some x) :
        realize GroundMem (compile φ 1 (Fin.cons 0 (fun i ↦ (env i).succ.succ.succ))
          (fun i ↦ (vars i).succ.succ.succ)) (codeEnv u v w) ↔
          FirstOrder.Forces HS φ s (Fin.cons x names) := by
      refine ih 1 (Fin.cons 0 (fun i ↦ (env i).succ.succ.succ)) (fun i ↦ (vars i).succ.succ.succ)
        (codeEnv u v w) hD s hs (Fin.cons x names) ?_
      intro i
      refine Fin.cases hx (fun j ↦ ?_) i
      exact hNames j
    simp only [compile,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairMemAt C M,
      FirstOrder.Forces,DenseBelow,Set.mem_ofPred_eq]
    change (∀ u : GroundType C, u.1 ∈ (ρ (vars 0)).1 ∧
      ZFSet.pair u.1 (ρ p).1 ∈ (ρ (vars 1)).1 →
      ∃ v : GroundType C, (v.1 ∈ (ρ (vars 0)).1 ∧
        ZFSet.pair v.1 u.1 ∈ (ρ (vars 1)).1) ∧ ∃ w : GroundType C, _ ∧ _) ↔
      ∀ r ≤ q, ∃ s ≤ r, ∃ x ∈ HS, FirstOrder.Forces HS φ s (Fin.cons x names)
    rw [hc,ho,hq]
    constructor
    · intro h r hr
      let u : GroundType C := ⟨enc r,C.transitive (D.poset.complete r) D.poset.conditions.2⟩
      obtain ⟨v,⟨hv,hvle⟩,w,hw,hrec⟩ := h u ⟨D.poset.complete r,(D.poset.correct r q).mpr hr⟩
      obtain ⟨s,hs⟩ := D.poset.exactCode v.1 hv
      obtain ⟨x,hx,hhs⟩ := (guard u v w).mp hw
      exact ⟨s,(D.poset.correct s r).mp (hs.symm ▸ hvle),x,
        ⟨⟨w.1,w.2,hx⟩,hhs⟩,(recQuery u v w s hs.symm x hx).mp hrec⟩
    · rintro h u ⟨hu,hord⟩
      obtain ⟨r,hr⟩ := D.poset.exactCode u.1 hu
      obtain ⟨s,hs,x,⟨⟨w,hw,hx⟩,hhs⟩,hforces⟩ := h r ((D.poset.correct r q).mp (hr.symm ▸ hord))
      let v : GroundType C := ⟨enc s,C.transitive (D.poset.complete s) D.poset.conditions.2⟩
      let w' : GroundType C := ⟨w,hw⟩
      exact ⟨v,⟨D.poset.complete s,hr ▸ (D.poset.correct s r).mpr hs⟩,
        w',(guard u v w').mpr ⟨x,hx,hhs⟩,(recQuery u v w' s rfl x hx).mpr hforces⟩

#print axioms compile_correct

end KYGroundModel.GroundForcing
