import KYCor26SmallPartition

/-! A small condition pool gives a ground-owned dense set of conditions
deciding a measure-one set at once. The positive and negative decision
relations may depend on the symmetric name. -/
namespace KYGroundModel.PortableMeasure
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF ZFSyntax GroundHS GroundDischarge
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Homogeneous (U P N p : A) : Prop :=
  ∃ b, R b U ∧ ((∀ i, R i b → edge R M P p i) ∨
    (∀ i, R i b → edge R M N p i))

def signAt {n : Nat} (B T p : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 B.succ) (pairMemAt T.succ p.succ 0))

theorem realize_signAt {n : Nat} (B T p : Fin n) (ρ : Fin n → A) :
    realize R (signAt B T p) ρ ↔ ∀ i, R i (ρ B) → edge R M (ρ T) (ρ p) i := by
  simp only [signAt,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairMemAt_any R M,edge]
  rfl

def homogeneousAt {n : Nat} (U P N p : Fin n) : Formula n :=
  .ex ((Formula.mem 0 U.succ).and (Axioms.disj (signAt 0 P.succ p.succ) (signAt 0 N.succ p.succ)))

theorem realize_homogeneousAt {n : Nat} (U P N p : Fin n) (ρ : Fin n → A) :
    realize R (homogeneousAt U P N p) ρ ↔ Homogeneous R M (ρ U) (ρ P) (ρ N) (ρ p) := by
  simp only [homogeneousAt,realize,Axioms.realize_disj,realize_signAt R M,Homogeneous]
  rfl

theorem small_owned_homogeneous_dense {K U Q P N d J : A}
    (hU : CompleteMeasure R M K U) (hd : R d K)
    (num : CodedInjection R M Q d J)
    (decide : ∀ q, R q Q → ∀ i, R i K →
      ∃ p, R p Q ∧ sub R q p ∧ (edge R M P p i ∨ edge R M N p i)) :
    ∃ B, (∀ p, R p B ↔ R p Q ∧ Homogeneous R M U P N p) ∧
      ∀ q, R q Q → ∃ p, R p Q ∧ sub R q p ∧ R p B := by
  let ψ : Def R (fun p => Homogeneous R M U P N p) :=
    ⟨3,homogeneousAt 1 2 3 0,![U,P,N],fun p =>
      realize_homogeneousAt R M 1 2 3 0 (extend p ![U,P,N])⟩
  obtain ⟨B,hB⟩ := sepExists R M Q ψ
  refine ⟨B,hB,?_⟩
  intro q hq
  let Φ : Formula 7 := .ex ((Formula.mem 0 3).and
    ((subAt 4 0).and ((pairMemAt 5 0 2).and (Axioms.disj
      (pairMemAt 6 0 1) (pairMemAt 7 0 1)))))
  let env : Fin 5 → A := ![Q,q,J,P,N]
  have read (i j : A) : realize R Φ (extend i (extend j env)) ↔
      ∃ p, R p Q ∧ sub R q p ∧ ordEdge R M J p j ∧
        (edge R M P p i ∨ edge R M N p i) := by
    simp only [Φ,realize,realize_subAt R,realize_pairMemAt_any R M,Axioms.realize_disj,
      ordEdge,edge]
    rfl
  obtain ⟨j,_,C,hC,hRead⟩ := large_some_of_cover R M hU hd Φ env (fun i hi => by
    obtain ⟨p,hp,hqp,hdec⟩ := decide q hq i hi
    obtain ⟨j,hj,he⟩ := num.total p hp
    exact ⟨j,hj,(read i j).2 ⟨p,hp,hqp,he,hdec⟩⟩)
  obtain ⟨i,hi⟩ := (hU.proper.2 C hC).2
  obtain ⟨p,hp,hqp,hpj,_⟩ := (read i j).1 ((hRead i).1 hi).2
  have fixed (x : A) (hx : R x C) : edge R M P p x ∨ edge R M N p x := by
    obtain ⟨r,_,_,hrj,hrx⟩ := (read x j).1 ((hRead x).1 hx).2
    exact (num.one r p j hrj hpj) ▸ hrx
  obtain ⟨S,hS⟩ := exists_trace R M K (pairMemAt 1 2 0) ![P,p]
  have sRead (x : A) : R x S ↔ R x K ∧ edge R M P p x :=
    (hS x).trans (and_congr_right fun _ => realize_pairMemAt_any R M 1 2 0 (extend x ![P,p]))
  refine ⟨p,hp,hqp,(hB p).2 ⟨hp,?_⟩⟩
  rcases hU.ultra S (fun x hx => ((sRead x).1 hx).1) with hS'|⟨Z,hZ,hZr⟩
  · exact ⟨S,hS',.inl (fun x hx => ((sRead x).1 hx).2)⟩
  · obtain ⟨T,hT,readT⟩ := hU.inter C hC Z hZ
    refine ⟨T,hT,.inr (fun x hx => ?_)⟩
    obtain ⟨hk,hxC,hxZ⟩ := (readT x).1 hx
    exact (fixed x hxC).resolve_left (fun e => ((hZr x).1 hxZ).2 ((sRead x).2 ⟨hk,e⟩))

#print axioms small_owned_homogeneous_dense
end KYGroundModel.PortableMeasure
