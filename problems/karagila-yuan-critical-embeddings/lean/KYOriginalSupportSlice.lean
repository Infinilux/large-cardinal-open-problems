import KYOriginalFiniteSupport

/-! Restrict an actual finite support to an admitted coordinate slice.
This is valid for internal finite sets and does not use external ω. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M

def IntersectionRead (x y e : A) : Prop := ∀ p, R p e ↔ R p x ∧ R p y

def intersectionReadAt {n} (x y e : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 e.succ)
    ((Formula.mem 0 x.succ).and (.mem 0 y.succ)))

theorem realize_intersectionReadAt {n} (x y e : Fin n) (ρ : Fin n → A) :
    realize R (intersectionReadAt x y e) ρ ↔ IntersectionRead R (ρ x) (ρ y) (ρ e) := by
  simp only [intersectionReadAt,IntersectionRead,Axioms.realize_all,Axioms.realize_equiv,realize]
  rfl

include M in
theorem exists_owned_intersection (x y : A) : ∃ e, IntersectionRead R x y e := by
  let θ : Def R (fun p => R p y) := ⟨1,.mem 0 1,fun _ => y,fun _ => Iff.rfl⟩
  exact ⟨sep R M x θ,fun p => mem_sep R M x θ p⟩

theorem finite_support_intersection {B x y e : A} (hx : FiniteSupport R M B x)
    (he : IntersectionRead R x y e) : FiniteSupport R M B e := by
  let φ : Formula 4 := Axioms.all (Axioms.imp
    (intersectionReadAt 1 2 0) (finiteSupportAt 3 0 4))
  let θ : Def R (fun x => ∀ e, IntersectionRead R x y e → FiniteSupport R M B e) :=
    ⟨3,φ,![y,B,z₀],fun x => by
      simp only [φ,Axioms.realize_all,Axioms.realize_imp,realize_intersectionReadAt R]
      exact forall_congr' (fun e => imp_congr_right (fun _ =>
        realize_finiteSupportAt R M 3 0 4 (extend e (extend x ![y,B,z₀])) rfl))⟩
  refine finite_induct R M θ ?_ ?_ hx e he
  · intro t ht
    have eq : t=z₀ := ext R M _ _ (fun p => ⟨fun hp =>
      (InternalOmega.not_mem_zero R M p ((ht p).1 hp).1).elim,fun hp =>
      (InternalOmega.not_mem_zero R M p hp).elim⟩)
    exact eq.symm ▸ finite_zero R M B
  · intro m p _ hm hp t ht
    obtain ⟨v,hv⟩ := exists_owned_intersection R M m y
    have hFin := hm v hv
    by_cases hy : R p y
    · have eq : t=insertOne R M p v := by
        apply ext R M
        intro x
        rw [ht,mem_insertOne R M,mem_insertOne R M,hv]
        exact ⟨fun ⟨h,hy'⟩ => h.elim Or.inl (fun hx' => .inr ⟨hx',hy'⟩),
          fun h => h.elim (fun e => ⟨.inl e,e.symm ▸ hy⟩) (fun ⟨hm',hy'⟩ => ⟨.inr hm',hy'⟩)⟩
      exact eq.symm ▸ finite_insert R M hFin hp
    · have eq : t=v := by
        apply ext R M
        intro x
        rw [ht,hv,mem_insertOne R M]
        exact ⟨fun ⟨h,hy'⟩ => h.elim (fun e => (hy (e ▸ hy')).elim) (fun hm' => ⟨hm',hy'⟩),
          fun ⟨hm',hy'⟩ => ⟨.inr hm',hy'⟩⟩
      exact eq.symm ▸ hFin

theorem finite_support_of_subset {B x e : A} (hx : FiniteSupport R M B x)
    (he : sub R e x) : FiniteSupport R M B e :=
  finite_support_intersection R M hx
    (fun p => ⟨fun h => ⟨he p h,h⟩,And.right⟩ : IntersectionRead R x e e)

theorem finite_support_transport {T : Type v}
    (S : T → T → Prop) (N : WModelOfZF S) (j : A → T)
    (elem : Elementary R S j) (hz : j z₀=InternalOmega.zero S N) (B e : A) :
    FiniteSupport S N (j B) (j e) ↔ FiniteSupport R M B e := by
  let ρ : Fin 3 → A := ![B,e,z₀]
  exact (realize_finiteSupportAt S N 0 1 2 (j ∘ ρ) hz).symm.trans
    ((elem (finiteSupportAt (0 : Fin 3) 1 2) ρ).trans
      (realize_finiteSupportAt R M 0 1 2 ρ rfl))

#print axioms finite_support_intersection
#print axioms finite_support_of_subset
#print axioms finite_support_transport
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

