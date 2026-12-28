import KYPortableTailAction

/-! The factor projection code is formed inside an arbitrary source
model by Separation, using the actual owned high trace and literal
union decomposition of the factored conditions. -/

set_option Elab.async false
set_option maxHeartbeats 1700000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF KYGroundModel ZFSyntax GroundHS GroundDischarge
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def factorUnionAt {n : ℕ} (q p t : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 q.succ) (Axioms.disj (.mem 0 p.succ) (.mem 0 t.succ)))

theorem realize_factorUnionAt {n : ℕ} (q p t : Fin n) (ρ : Fin n → A) :
    realize R (factorUnionAt q p t) ρ ↔ ρ q=union R M (ρ p) (ρ t) := by
  simp only [factorUnionAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,realize]
  constructor
  · intro h
    exact ext R M _ _ (fun x => (h x).trans (mem_union R M _ _ x).symm)
  · intro h x
    change R x (ρ q) ↔ R x (ρ p) ∨ R x (ρ t)
    rw [h,mem_union R M]

def factorProjectionAt {n : ℕ} (e T H : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ.succ.succ
  .ex (.ex (.ex ((pairAt (i e) 2 1).and ((Formula.mem 0 (i T)).and
    ((Formula.mem 0 (i H)).and (factorUnionAt 2 1 0))))))

theorem realize_factorProjectionAt {n : ℕ} (e T H : Fin n) (ρ : Fin n → A) :
    realize R (factorProjectionAt e T H) ρ ↔
      ∃ q p t, ρ e=pair R M q p ∧ R t (ρ T) ∧ R t (ρ H) ∧ q=union R M p t := by
  simp only [factorProjectionAt,realize,realize_pairAt_any R M,realize_factorUnionAt R M]
  rfl

theorem exists_owned_projection (Q P T H : A) :
    ∃ L, TypedProjection R M Q P L ∧ ∀ q p, R (pair R M q p) L ↔
      R q Q ∧ R p P ∧ ∃ t, R t T ∧ R t H ∧ q=union R M p t := by
  let row : InternalZF.Def R (fun e =>
    ∃ q p t, e=pair R M q p ∧ R t T ∧ R t H ∧ q=union R M p t) :=
    ⟨2,factorProjectionAt 0 1 2,![T,H],fun e => realize_factorProjectionAt R M 0 1 2 _⟩
  let L := InternalZF.sep R M (product R M Q P) row
  have hExact (q p : A) : R (pair R M q p) L ↔
      R q Q ∧ R p P ∧ ∃ t, R t T ∧ R t H ∧ q=union R M p t := by
    rw [mem_sep R M,pair_mem_product R M]
    constructor
    · rintro ⟨⟨hq,hp⟩,q',p',t,he,ht,hT,hQ⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M he
      exact ⟨hq,hp,t,ht,hT,hQ⟩
    · rintro ⟨hq,hp,t,ht,hT,hQ⟩
      exact ⟨⟨hq,hp⟩,q,p,t,rfl,ht,hT,hQ⟩
  exact ⟨L,fun q p _ hp => ((hExact q p).mp hp).2.1,hExact⟩

/-- The actual decomposed condition is unique, and the output head
label is literally its first component iff the tail belongs to H. -/
theorem exists_exact_factor_projection (Q P T H : A)
    (factor : {p : A // R p P} × {r : A // R r T} ≃ {q : A // R q Q})
    (literal : ∀ p r, (factor (p,r)).val=union R M p.val r.val) :
    ∃ L, TypedProjection R M Q P L ∧
      ∀ q : {q : A // R q Q}, ∀ p, R (pair R M q.val p) L ↔
        R (factor.symm q).2.val H ∧ p=(factor.symm q).1.val := by
  obtain ⟨L,hTyped,hL⟩ := exists_owned_projection R M Q P T H
  refine ⟨L,hTyped,fun q p => (hL q.val p).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,hp,t,ht,hTH,hEq⟩
    let p' : {p : A // R p P} := ⟨p,hp⟩
    let t' : {r : A // R r T} := ⟨t,ht⟩
    have hP : factor (p',t')=q := Subtype.ext ((literal p' t').trans hEq.symm)
    have h := (congrArg factor.symm hP).symm.trans (factor.symm_apply_apply _)
    exact h.symm ▸ ⟨hTH,rfl⟩
  · rintro ⟨ht,rfl⟩
    let z := factor.symm q
    exact ⟨q.property,z.1.property,z.2.val,z.2.property,ht,
      (congrArg Subtype.val (factor.apply_symm_apply q)).symm.trans (literal z.1 z.2)⟩

#print axioms exists_owned_projection
#print axioms exists_exact_factor_projection

end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

