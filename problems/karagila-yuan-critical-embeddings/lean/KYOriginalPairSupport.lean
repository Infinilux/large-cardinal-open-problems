import KYOriginalSupportSlice
import KYPortableSameHeadFixedConditions

/-! Native fixedness of low-coordinate pairs and sets of bounded pairs. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open UltrapowerSentence (boundedAll boundedEx)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u v
variable {A : Type u} {T : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)

local notation "z₀" => InternalOmega.zero R M

theorem finite_support_intersection_from_right {B x y e : A} (hx : FiniteSupport R M B x)
    (he : IntersectionRead R x y e) : FiniteSupport R M y e := by
  let φ : Formula 4 := Axioms.all (Axioms.imp
    (intersectionReadAt 1 2 0) (finiteSupportAt 2 0 4))
  let θ : Def R (fun x => ∀ e, IntersectionRead R x y e → FiniteSupport R M y e) :=
    ⟨3,φ,![y,B,z₀],fun x => by
      simp only [φ,Axioms.realize_all,Axioms.realize_imp,realize_intersectionReadAt R]
      exact forall_congr' (fun e => imp_congr_right (fun _ =>
        realize_finiteSupportAt R M 2 0 4 (extend e (extend x ![y,B,z₀])) rfl))⟩
  refine finite_induct R M θ ?_ ?_ hx e he
  · intro t ht
    have eq : t=z₀ := ext R M _ _ (fun p => ⟨fun hp =>
      (InternalOmega.not_mem_zero R M p ((ht p).1 hp).1).elim,fun hp =>
      (InternalOmega.not_mem_zero R M p hp).elim⟩)
    exact eq.symm ▸ finite_zero R M y
  · intro m p _ hm _ t ht
    obtain ⟨v,hv⟩ := exists_owned_intersection R M m y
    have hFin := hm v hv
    by_cases hy : R p y
    · have eq : t=insertOne R M p v := by
        apply ext R M
        intro x
        rw [ht,mem_insertOne R M,mem_insertOne R M,hv]
        exact ⟨fun ⟨h,hy'⟩ => h.elim Or.inl (fun hx' => .inr ⟨hx',hy'⟩),
          fun h => h.elim (fun e => ⟨.inl e,e.symm ▸ hy⟩) (fun ⟨hm',hy'⟩ => ⟨.inr hm',hy'⟩)⟩
      exact eq.symm ▸ finite_insert R M hFin hy
    · have eq : t=v := by
        apply ext R M
        intro x
        rw [ht,hv,mem_insertOne R M]
        exact ⟨fun ⟨h,hy'⟩ => h.elim (fun e => (hy (e ▸ hy')).elim) (fun hm' => ⟨hm',hy'⟩),
          fun ⟨hm',hy'⟩ => ⟨.inr hm',hy'⟩⟩
      exact eq.symm ▸ hFin

def PairBound (p β : A) := ∀ x, R x p → ∃ a i, R a β ∧ R i β ∧ x=pair R M a i

def pairBoundAt {k : ℕ} (p β : Fin k) : Formula k :=
  boundedAll p (boundedEx β.succ (boundedEx β.succ.succ (pairAt 2 1 0)))

theorem realize_pairBoundAt {k : ℕ} (p β : Fin k) (ρ : Fin k → A) :
    realize R (pairBoundAt p β) ρ ↔ PairBound R M (ρ p) (ρ β) := by
  simp only [pairBoundAt, PairBound, realize_boundedAll_any, realize_boundedEx_any,
    realize_pairAt_any R M]
  exact ⟨fun h x hx => by
      obtain ⟨a,ha,i,hi,e⟩ := h x hx
      exact ⟨a,i,ha,hi,e⟩,
    fun h x hx => by
      obtain ⟨a,i,ha,hi,e⟩ := h x hx
      exact ⟨a,ha,i,hi,e⟩⟩

variable (S : T → T → Prop) (N : WModelOfZF S) (E : EndExtension S R)
variable (j : A → T) (elem : Elementary R S j)

include N elem in
theorem composite_pair (a i : A) :
    E.map (j (pair R M a i))=pair R M (E.map (j a)) (E.map (j i)) := by
  let φ : Formula 3 := pairAt 0 1 2
  let ρ : Fin 3 → A := ![pair R M a i,a,i]
  have h := (realize_pairAt_any S N 0 1 2 (j ∘ ρ)).1
    ((elem φ ρ).2 ((realize_pairAt_any R M 0 1 2 ρ).2 rfl))
  change j (pair R M a i)=pair S N (j a) (j i) at h
  rw [h,E.pair_map S R N M]

include N elem in
theorem composite_fixes_bounded_pair_set {p β : A} (hp : PairBound R M p β)
    (fixβ : E.map (j β)=β) (fix : ∀ x, R x β → E.map (j x)=x) :
    E.map (j p)=p := by
  have m (x : A) : R (E.map (j x)) (E.map (j p)) ↔ R x p :=
    (E.mem_iff _ _).trans (elem (Formula.mem (0 : Fin 2) 1) ![x,p])
  have fp (a i : A) (ha : R a β) (hi : R i β) :
      E.map (j (pair R M a i))=pair R M a i := by
    rw [composite_pair R M S N E j elem,fix a ha,fix i hi]
  have lifted : PairBound S N (j p) (j β) :=
    (realize_pairBoundAt S N 0 1 (j ∘ (![p,β] : Fin 2 → A))).1
      ((elem (pairBoundAt 0 1) ![p,β]).2 ((realize_pairBoundAt R M 0 1 _).2 hp))
  apply ext R M
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,ex⟩ := E.lift_member (j p) x hx
    obtain ⟨a,i,ha,hi,ey⟩ := lifted y hy
    have read : x=pair R M (E.map a) (E.map i) := by
      rw [← ex,ey,E.pair_map S R N M]
    have hfix : E.map (j x)=x := by
      rw [read]
      exact fp _ _ (fixβ ▸ (E.mem_iff _ _).2 ha) (fixβ ▸ (E.mem_iff _ _).2 hi)
    exact (m x).1 (hfix.symm ▸ hx)
  · intro hx
    obtain ⟨a,i,ha,hi,rfl⟩ := hp x hx
    exact fp a i ha hi ▸ (m _).2 hx

#print axioms finite_support_intersection_from_right
#print axioms composite_fixes_bounded_pair_set
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

