import KYBoundedGroundRecursion

/-! Explicit first-order presentation of good partial tables and row cuts.
Only the individual dependency and row tests have to be presented in
the ground language; the surrounding recursion is not an assumption. -/

namespace KYGroundModel.GroundTables

open KYForcingNames
open GroundDischarge GroundHS
open KaragilaYuan.InternalLos

universe u w
variable {P : Type u}

private def liftVar {n m} (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i ↦ (f i).succ)

private def relabelFormula {n m} (f : Fin n → Fin m) : Formula n → Formula m
  | .eq a b => .eq (f a) (f b)
  | .mem a b => .mem (f a) (f b)
  | .not φ => .not (relabelFormula f φ)
  | .and φ ψ => .and (relabelFormula f φ) (relabelFormula f ψ)
  | .ex φ => .ex (relabelFormula (liftVar f) φ)

private theorem relabel_sound {A : Type w} (R : A → A → Prop) {n m}
    (f : Fin n → Fin m) (φ : Formula n) (ρ : Fin m → A) :
    realize R (relabelFormula f φ) ρ ↔ realize R φ (ρ ∘ f) := by
  induction φ generalizing m with
  | eq i j => rfl
  | mem i j => rfl
  | not φ ih => exact not_congr (ih f ρ)
  | and φ ψ ihφ ihψ => exact (ihφ f ρ).and (ihψ f ρ)
  | ex φ ih =>
    change (∃ a, realize R (relabelFormula (liftVar f) φ) (extend a ρ)) ↔ _
    apply exists_congr
    intro a
    rw [ih]
    have h : extend a ρ ∘ liftVar f = extend a (ρ ∘ f) := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rfl
      · rfl
    rw [h]

private def p2 {k : ℕ} {A : Type w} (a b : A) (ρ : Fin k → A) : Fin (k+2) → A :=
  extend a (extend b ρ)

private def p3 {k : ℕ} {A : Type w} (a b c : A) (ρ : Fin k → A) : Fin (k+3) → A :=
  extend a (extend b (extend c ρ))

private theorem p2_comp {k m : ℕ} {A : Type w} (a b : Fin m) (f : Fin k → Fin m)
    (ρ : Fin m → A) : ρ ∘ p2 a b f = p2 (ρ a) (ρ b) (ρ ∘ f) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · refine Fin.cases ?_ (fun _ ↦ ?_) j <;> rfl

private theorem p3_comp {k m : ℕ} {A : Type w} (a b c : Fin m) (f : Fin k → Fin m)
    (ρ : Fin m → A) : ρ ∘ p3 a b c f = p3 (ρ a) (ρ b) (ρ c) (ρ ∘ f) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · refine Fin.cases ?_ (fun l ↦ ?_) j
    · rfl
    · refine Fin.cases ?_ (fun _ ↦ ?_) l <;> rfl

/-- The local dependency and local bit have exact ground formula codes.
The bit may inspect the supplied set parameter but is not given a fixed
point. This presentation has no table-existence premise. -/
structure RulePresentation (C : CodedGround P) (R : Rule.{u}) where
  parameters : ℕ
  env : Fin parameters → GroundType C
  lowerFormula : Formula (parameters+2)
  bitFormula : Formula (parameters+3)
  lower_correct : ∀ b a : GroundType C,
    realize GroundMem lowerFormula (p2 b a env) ↔ R.lower b.1 a.1
  bit_correct : ∀ a T i : GroundType C,
    realize GroundMem bitFormula (p3 a T i env) ↔ R.bit a.1 T.1 i.1

private theorem realize_lowerAt (C : CodedGround P) (R : Rule.{u}) (K : RulePresentation C R)
    {m : ℕ} (b a : Fin m) (place : Fin K.parameters → Fin m) (ρ : Fin m → GroundType C)
    (h : ρ ∘ place = K.env) :
    realize GroundMem (relabelFormula (p2 b a place) K.lowerFormula) ρ ↔ R.lower (ρ b).1 (ρ a).1 := by
  rw [relabel_sound, p2_comp, h]
  exact K.lower_correct _ _

private theorem realize_bitAt (C : CodedGround P) (R : Rule.{u}) (K : RulePresentation C R)
    {m : ℕ} (a T i : Fin m) (place : Fin K.parameters → Fin m) (ρ : Fin m → GroundType C)
    (h : ρ ∘ place = K.env) :
    realize GroundMem (relabelFormula (p3 a T i place) K.bitFormula) ρ ↔
      R.bit (ρ a).1 (ρ T).1 (ρ i).1 := by
  rw [relabel_sound, p3_comp, h]
  exact K.bit_correct _ _ _

private def goodFormula (C : CodedGround P) (R : Rule.{u}) (K : RulePresentation C R) :
    Formula (K.parameters+3) :=
  let lowerPlace : Fin K.parameters → Fin (K.parameters+7) :=
    fun i ↦ i.succ.succ.succ.succ.succ.succ.succ
  let rowPlace : Fin K.parameters → Fin (K.parameters+7) := lowerPlace
  let sub : Formula (K.parameters+5) := Axioms.all (Axioms.imp (.mem 0 2) (.mem 0 4))
  let bound : Formula (K.parameters+5) :=
    Axioms.all (Axioms.imp (.mem 0 1)
      (.ex (.ex (.and (.mem 1 4) (.and (.mem 0 7) (pairAt 2 1 0))))))
  let down : Formula (K.parameters+5) :=
    Axioms.all (Axioms.all (Axioms.imp
      (.and (.mem 1 3) (.and (.mem 0 5) (relabelFormula (p2 0 1 lowerPlace) K.lowerFormula)))
      (.mem 0 3)))
  let bits : Formula (K.parameters+5) :=
    Axioms.all (Axioms.all (Axioms.imp (.and (.mem 1 3) (.mem 0 6))
      (Axioms.equiv (pairMemAt 2 1 0) (relabelFormula (p3 1 2 0 rowPlace) K.bitFormula))))
  .ex (.ex (.and (pairAt 2 1 0) (.and sub (.and bound (.and down bits)))))

private def rowFormula (C : CodedGround P) (R : Rule.{u}) (K : RulePresentation C R) :
    Formula (K.parameters+4) :=
  let place : Fin K.parameters → Fin (K.parameters+5) := fun i ↦ i.succ.succ.succ.succ.succ
  .ex (.and (.mem 0 4) (.and (pairAt 1 2 0) (relabelFormula (p3 2 3 0 place) K.bitFormula)))

private theorem good_formula_sound (C : CodedGround P) (M : GroundModelZF C)
    (R : Rule.{u}) (K : RulePresentation C R) {N I : GroundType C}
    (hN : N.1 = R.nodes) (hI : I.1 = R.keys) (z : GroundType C) :
    realize GroundMem (goodFormula C R K) (p3 z N I K.env) ↔
      ∃ D T, z.1 = ZFSet.pair D T ∧ Good R D T := by
  have hshape :
      realize GroundMem (goodFormula C R K) (p3 z N I K.env) ↔
        ∃ D T : GroundType C, z.1 = ZFSet.pair D.1 T.1 ∧
          (∀ a : GroundType C, a.1 ∈ D.1 → a.1 ∈ R.nodes) ∧
          (∀ r : GroundType C, r.1 ∈ T.1 →
            ∃ a i : GroundType C, a.1 ∈ D.1 ∧ i.1 ∈ R.keys ∧ r.1 = ZFSet.pair a.1 i.1) ∧
          (∀ a b : GroundType C, a.1 ∈ D.1 ∧ b.1 ∈ R.nodes ∧ R.lower b.1 a.1 → b.1 ∈ D.1) ∧
          (∀ a i : GroundType C, a.1 ∈ D.1 ∧ i.1 ∈ R.keys →
            (ZFSet.pair a.1 i.1 ∈ T.1 ↔ R.bit a.1 T.1 i.1)) := by
    simp only [goodFormula, realize, Axioms.realize_all, Axioms.realize_imp, Axioms.realize_equiv,
      ground_realize_pairAt C M, realize_pairMemAt C M]
    apply exists_congr
    intro D
    apply exists_congr
    intro T
    refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · exact forall_congr' fun _ ↦ by
        change (_ → _ ∈ N.1) ↔ (_ → _ ∈ R.nodes)
        rw [hN]
        rfl
    · apply forall_congr'
      intro a
      apply imp_congr_right
      intro _
      apply exists_congr
      intro u
      apply exists_congr
      intro i
      change (_ ∧ i.1 ∈ I.1 ∧ _) ↔ (_ ∧ i.1 ∈ R.keys ∧ _)
      rw [hI]
      rfl
    · apply forall_congr'
      intro a
      apply forall_congr'
      intro b
      apply imp_congr (Iff.rfl.and ?_) Iff.rfl
      change (b.1 ∈ N.1 ∧ _) ↔ (b.1 ∈ R.nodes ∧ _)
      rw [hN]
      exact Iff.rfl.and (realize_lowerAt C R K _ _ _ _ rfl)
    · apply forall_congr'
      intro a
      apply forall_congr'
      intro i
      apply imp_congr ?_ (Iff.rfl.iff ?_)
      · change (_ ∧ i.1 ∈ I.1) ↔ (_ ∧ i.1 ∈ R.keys)
        rw [hI]
        rfl
      · exact realize_bitAt C R K _ _ _ _ _ rfl
  rw [hshape]
  constructor
  · rintro ⟨D,T,hz,hsub,hbound,hdown,hbit⟩
    refine ⟨D.1,T.1,hz,⟨?_,?_,?_,?_⟩⟩
    · intro a ha
      exact hsub ⟨a, C.transitive ha D.2⟩ ha
    · intro t ht
      obtain ⟨a,i,ha,hi,he⟩ := hbound ⟨t,C.transitive ht T.2⟩ ht
      exact ZFSet.mem_prod.mpr ⟨a.1,ha,i.1,hi,he⟩
    · intro a ha b hb hl
      exact hdown ⟨a, C.transitive ha D.2⟩ ⟨b, C.transitive (hN.symm ▸ hb) N.2⟩ ⟨ha,hb,hl⟩
    · intro a ha i hi
      exact hbit ⟨a, C.transitive ha D.2⟩ ⟨i, C.transitive (hI.symm ▸ hi) I.2⟩ ⟨ha,hi⟩
  · rintro ⟨D,T,hz,h⟩
    have hp : ZFSet.pair D T ∈ C.ground := hz ▸ z.2
    have hpair : ({D,T} : ZFSet.{u}) ∈ C.ground :=
      C.transitive (ZFSet.mem_pair.mpr (.inr rfl)) hp
    have hD := C.transitive (ZFSet.mem_pair.mpr (.inl rfl)) hpair
    have hT := C.transitive (ZFSet.mem_pair.mpr (.inr rfl)) hpair
    refine ⟨⟨D,hD⟩, ⟨T,hT⟩, hz, fun _ ha ↦ h.domain ha, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨a,ha,i,hi,he⟩ := ZFSet.mem_prod.mp (h.bounded hr)
      exact ⟨⟨a,C.transitive ha hD⟩,⟨i,C.transitive (hI.symm ▸ hi) I.2⟩,ha,hi,he⟩
    · exact fun a b hab ↦ h.down a.1 hab.1 b.1 hab.2.1 hab.2.2
    · exact fun a i hai ↦ h.exactBit a.1 hai.1 i.1 hai.2

private theorem row_formula_sound (C : CodedGround P) (M : GroundModelZF C)
    (R : Rule.{u}) (K : RulePresentation C R) {I : GroundType C} (hI : I.1 = R.keys)
    (z a T : GroundType C) :
    realize GroundMem (rowFormula C R K) (extend z (p3 a T I K.env)) ↔
      ∃ i ∈ R.keys, z.1 = ZFSet.pair a.1 i ∧ R.bit a.1 T.1 i := by
  have hs : realize GroundMem (rowFormula C R K) (extend z (p3 a T I K.env)) ↔
      ∃ i : GroundType C, i.1 ∈ R.keys ∧ z.1 = ZFSet.pair a.1 i.1 ∧ R.bit a.1 T.1 i.1 := by
    simp only [rowFormula, realize, ground_realize_pairAt C M]
    apply exists_congr
    intro i
    refine and_congr ?_ (Iff.rfl.and ?_)
    · change i.1 ∈ I.1 ↔ i.1 ∈ R.keys
      rw [hI]
    · exact realize_bitAt C R K _ _ _ _ _ rfl
  rw [hs]
  constructor
  · rintro ⟨i,hi,hz,hb⟩
    exact ⟨i.1,hi,hz,hb⟩
  · rintro ⟨i,hi,hz,hb⟩
    exact ⟨⟨i,C.transitive (hI.symm ▸ hi) I.2⟩,hi,hz,hb⟩

/-- Lower and bit formulas alone suffice: all the surrounding good-table
and row-cut predicates are compiled to exact internal formulas. -/
theorem groundRulesOfPresentation (C : CodedGround P) (M : GroundModelZF C)
    (R : Rule.{u}) (K : RulePresentation C R)
    (hN : R.nodes ∈ C.ground) (hI : R.keys ∈ C.ground) : GroundRules C R where
  nodesGround := hN
  keysGround := hI
  goodTableDef := by
    intro B hB
    let N : GroundType C := ⟨R.nodes,hN⟩
    let I : GroundType C := ⟨R.keys,hI⟩
    refine ⟨K.parameters+2, goodFormula C R K, p2 N I K.env, ?_⟩
    intro z _
    exact (good_formula_sound C M R K (N := N) (I := I) rfl rfl z).symm
  newRowDef := by
    intro a ha T hT
    let A : GroundType C := ⟨a,C.transitive ha hN⟩
    let t : GroundType C := ⟨T,hT⟩
    let I : GroundType C := ⟨R.keys,hI⟩
    refine ⟨K.parameters+3, rowFormula C R K, p3 A t I K.env, ?_⟩
    intro z _
    exact (row_formula_sound C M R K (I := I) rfl z A t).symm

#print axioms groundRulesOfPresentation

end KYGroundModel.GroundTables
