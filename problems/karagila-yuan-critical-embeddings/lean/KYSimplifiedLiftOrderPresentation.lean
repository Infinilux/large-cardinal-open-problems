import KYSyntacticInitialNoninjection
import KYPortableTailNativeSyntax

/-! Every model-owned partial order has a model-owned presentation by
reverse inclusion, via principal upper cones. This concerns conditions;
it is not itself a change-of-presentation theorem for symmetric names. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF KYGroundModel ZFSyntax GroundHS GroundDischarge
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def UpperCone (P O p B : A) : Prop :=
  ∀ x, R x B ↔ R x P ∧ ordEdge R M O p x

def upperConeAt {n : Nat} (P O p B : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 B.succ)
    ((Formula.mem 0 P.succ).and (pairMemAt O.succ p.succ 0)))

theorem realize_upperConeAt {n : Nat} (P O p B : Fin n) (ρ : Fin n → A) :
    realize R (upperConeAt P O p B) ρ ↔ UpperCone R M (ρ P) (ρ O) (ρ p) (ρ B) := by
  simp only [upperConeAt,UpperCone,ordEdge,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_pairMemAt_any R M]
  rfl

theorem exists_owned_inclusion_presentation (P O : A)
    (refl : ∀ p, R p P → ordEdge R M O p p)
    (trans : ∀ p q z, R p P → R q P → R z P →
      ordEdge R M O p q → ordEdge R M O q z → ordEdge R M O p z)
    (antisymm : ∀ p q, R p P → R q P → ordEdge R M O p q → ordEdge R M O q p → p=q) :
    ∃ B F, CodedBijection R M P B F ∧
      ∀ p q p' q', ordEdge R M F p p' → ordEdge R M F q q' →
        (ordEdge R M O p q ↔ le R p' q') := by
  let φ : Def R (fun z => ∃ p B, z=pair R M p B ∧ UpperCone R M P O p B) :=
    ⟨2,.ex (.ex ((pairAt 2 1 0).and (upperConeAt 3 4 1 0))),![P,O],fun z => by
      simp only [realize,realize_pairAt_any R M,realize_upperConeAt R M]
      rfl⟩
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M P (power R M P) (UpperCone R M P O) φ
  have hgraph : CodedInjection R M P (power R M P) F := by
    refine ⟨?_,hEnt,?_,?_⟩
    · intro p hp
      let q : Def R (fun z => ordEdge R M O p z) :=
        ⟨2,pairMemAt 1 2 0,![O,p],fun _ => realize_pairMemAt_any R M _ _ _ _⟩
      obtain ⟨B,hB⟩ := sepExists R M P q
      have hBP := (mem_power R M _ _).2 (fun z hz => ((hB z).1 hz).1)
      exact ⟨B,hBP,(hF p B).2 ⟨hp,hBP,hB⟩⟩
    · intro p X Y ex ey
      exact InternalZF.ext R M X Y (fun z =>
        (((hF p X).1 ex).2.2 z).trans (((hF p Y).1 ey).2.2 z).symm)
    · intro p q X hp hq
      obtain ⟨hP,_,hX⟩ := (hF p X).1 hp
      obtain ⟨hQ,_,hY⟩ := (hF q X).1 hq
      exact antisymm p q hP hQ
        (((hX q).1 ((hY q).2 ⟨hQ,refl q hQ⟩)).2)
        (((hY p).1 ((hX p).2 ⟨hP,refl p hP⟩)).2)
  obtain ⟨B,_,hB⟩ := coded_image_bijection R M hgraph
  refine ⟨B,F,hB,?_⟩
  intro p q X Y ex ey
  obtain ⟨hp,_,hx⟩ := (hF p X).1 ex
  obtain ⟨hq,_,hy⟩ := (hF q Y).1 ey
  constructor
  · intro h z hz
    obtain ⟨hzP,hqz⟩ := (hy z).1 hz
    exact (hx z).2 ⟨hzP,trans p q z hp hq hzP h hqz⟩
  · intro h
    exact ((hx q).1 (h q ((hy q).2 ⟨hq,refl q hq⟩))).2
#print axioms exists_owned_inclusion_presentation
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
