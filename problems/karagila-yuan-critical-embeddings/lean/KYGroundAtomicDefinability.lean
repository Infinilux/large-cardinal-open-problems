import KYGroundAtomicRowFormula
import KYGroundRank

/-! Ordinary atomic forcing is definable by one actual pure membership
formula over the coded ground. Quantified tables range only over the
ground, and the ground transitive hull of the two arguments supplies a
sufficient domain. -/

namespace KYGroundModel.GroundAtomic

open KYForcingNames KYForcingNames.Atomic GroundDischarge GroundHS GroundTables
open KaragilaYuan.InternalLos

universe u
variable {P : Type u} [Preorder P]

def prodMemAt {n : ℕ} (x A B : Fin n) : Formula n :=
  .ex (.ex (.and (.mem 1 A.succ.succ) (.and (.mem 0 B.succ.succ)
    (pairAt x.succ.succ 1 0))))

omit [Preorder P] in
theorem realize_prodMemAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (x A B : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (prodMemAt x A B) ρ ↔ (ρ x).1 ∈ ZFSet.prod (ρ A).1 (ρ B).1 := by
  simp only [prodMemAt, realize, ground_realize_pairAt C M, ZFSet.mem_prod]
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    exact ⟨a.1,ha,b.1,hb,h⟩
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨⟨a,C.transitive ha (ρ A).2⟩,⟨b,C.transitive hb (ρ B).2⟩,ha,hb,h⟩

def prodAt {n : ℕ} (X A B : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 X.succ) (prodMemAt 0 A.succ B.succ))

omit [Preorder P] in
theorem realize_prodAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (X A B : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (prodAt X A B) ρ ↔ (ρ X).1 = ZFSet.prod (ρ A).1 (ρ B).1 := by
  simp only [prodAt, Axioms.realize_all, Axioms.realize_equiv, realize_prodMemAt C M, realize]
  change (∀ x : GroundType C, x.1 ∈ (ρ X).1 ↔ x.1 ∈ ZFSet.prod (ρ A).1 (ρ B).1) ↔ _
  constructor
  · intro h
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      exact (h ⟨x,C.transitive hx (ρ X).2⟩).mp hx
    · intro hx
      exact (h ⟨x,C.transitive hx (prod_ground C M (ρ A).2 (ρ B).2)⟩).mpr hx
  · intro h x
    rw [h]

/-- Genuine transitivity of a ground bound implies closure under name
children, regardless whether unrelated members of the bound are names. -/
def boundsOfTransitive (C : CodedGround P) (enc : P → ZFSet.{u})
    (D : PosetCodes C enc) (B : GroundType C) (hB : B.1.IsTransitive) : Bounds enc where
  left := B.1
  right := B.1
  conditions := D.conditions.1
  left_closed := by
    rintro a ha b ⟨r,hr⟩
    have h1 := hB.mem_trans hr ha
    have h2 := hB.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) h1
    exact hB.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) h2
  right_closed := by
    rintro a ha b ⟨r,hr⟩
    have h1 := hB.mem_trans hr ha
    have h2 := hB.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) h1
    exact hB.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) h2
  cond_mem := D.complete
  cond_exact := D.exactCode

/-- A complete table has no missing rows, so its recursion is checked by
the ordinary row equation throughout the specified product. -/
def tableAt {n : ℕ}
    (nodes keys T conditions ord eqTag memTag revTag : Fin n) : Formula n :=
  .and (Axioms.all (Axioms.imp (.mem 0 T.succ) (prodMemAt 0 nodes.succ keys.succ)))
    (Axioms.all (Axioms.all (Axioms.imp (.and (.mem 1 nodes.succ.succ) (.mem 0 keys.succ.succ))
      (Axioms.equiv (pairMemAt T.succ.succ 1 0)
        (atomicRowAt 1 T.succ.succ 0 conditions.succ.succ ord.succ.succ
          eqTag.succ.succ memTag.succ.succ revTag.succ.succ)))))

theorem realize_tableAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (D : PosetCodes C enc)
    (B : Bounds enc) {n : ℕ}
    (nodes keys T conditions ord eqTag memTag revTag : Fin n) (ρ : Fin n → GroundType C)
    (hn : (ρ nodes).1 = ZFSet.prod B.left B.right)
    (hk : (ρ keys).1 = ZFSet.prod B.conditions tagSet)
    (hc : ρ conditions = D.conditions) (ho : ρ ord = D.order)
    (he : (ρ eqTag).1 = Tag.equal.code) (hm : (ρ memTag).1 = Tag.member.code)
    (hr : (ρ revTag).1 = Tag.reversed.code) :
    realize GroundMem (tableAt nodes keys T conditions ord eqTag memTag revTag) ρ ↔
      Good (rule enc inj B) (ZFSet.prod B.left B.right) (ρ T).1 := by
  rw [show realize GroundMem (tableAt nodes keys T conditions ord eqTag memTag revTag) ρ ↔
    (∀ r : GroundType C, r.1 ∈ (ρ T).1 → r.1 ∈ ZFSet.prod (ρ nodes).1 (ρ keys).1) ∧
    (∀ a i : GroundType C, a.1 ∈ (ρ nodes).1 ∧ i.1 ∈ (ρ keys).1 →
      (ZFSet.pair a.1 i.1 ∈ (ρ T).1 ↔ evalBit enc a.1 (ρ T).1 i.1)) by
      simp only [tableAt, Axioms.realize_all, Axioms.realize_imp, Axioms.realize_equiv,
        realize_prodMemAt C M, realize_pairMemAt C M, realize]
      apply and_congr Iff.rfl
      apply forall_congr'
      intro a
      apply forall_congr'
      intro i
      apply imp_congr Iff.rfl (Iff.rfl.iff ?_)
      exact realize_atomicRowAt C M enc D _ _ _ _ _ _ _ _ _ hc ho he hm hr]
  constructor
  · rintro ⟨hbound,hbit⟩
    refine ⟨fun _ h => h, ?_, fun _ _ _ h _ => h, ?_⟩
    · intro x hx
      have h := hbound ⟨x,C.transitive hx (ρ T).2⟩ hx
      rwa [hn,hk] at h
    · intro a ha i hi
      have ha' : a ∈ (ρ nodes).1 := hn.symm ▸ ha
      have hi' : i ∈ (ρ keys).1 := hk.symm ▸ hi
      exact hbit ⟨a,C.transitive ha' (ρ nodes).2⟩ ⟨i,C.transitive hi' (ρ keys).2⟩ ⟨ha',hi'⟩
  · intro h
    refine ⟨?_,?_⟩
    · intro x hx
      rw [hn,hk]
      exact h.bounded hx
    · intro a i hmem
      have hi : i.1 ∈ ZFSet.prod B.conditions tagSet := hk ▸ hmem.2
      exact h.exactBit _ (hn ▸ hmem.1) _ hi

omit [Preorder P] in
private theorem atomic_tags_ground (C : CodedGround P) (M : GroundModelZF C) :
    (Tag.equal.code : ZFSet.{u}) ∈ C.ground ∧
    (Tag.member.code : ZFSet.{u}) ∈ C.ground ∧
    (Tag.reversed.code : ZFSet.{u}) ∈ C.ground ∧
    (tagSet : ZFSet.{u}) ∈ C.ground := by
  have h₀ : (Tag.equal.code : ZFSet.{u}) ∈ C.ground := empty_ground C M
  have h₁ : (Tag.member.code : ZFSet.{u}) ∈ C.ground := singleton_ground C M h₀
  have h₂ : (Tag.reversed.code : ZFSet.{u}) ∈ C.ground := pair_ground C M h₀ h₁
  refine ⟨h₀,h₁,h₂,?_⟩
  let A : ZFSet.{u} := {Tag.equal.code}
  let B : ZFSet.{u} := {Tag.member.code, Tag.reversed.code}
  have h : (tagSet : ZFSet.{u}) = ZFSet.sUnion ({A,B} : ZFSet.{u}) := by
    rw [ZFSet.sUnion_pair]
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_union]
    change z ∈ insert Tag.equal.code ({Tag.member.code, Tag.reversed.code} : ZFSet.{u}) ↔ _
    rw [ZFSet.mem_insert_iff]
    exact (ZFSet.mem_singleton (x := z) (y := Tag.equal.code)).symm.or Iff.rfl
  exact h.symm ▸ sUnion_ground C M (pair_ground C M (singleton_ground C M h₀) (pair_ground C M h₁ h₂))

/-- All six parameters belong to the ground; no forcing truth table is
among the parameters. The first three slots are q, a, b. -/
def atomicGroundParams (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (D : PosetCodes C enc) : Fin 6 → GroundType C :=
  extend D.conditions (extend D.order
    (extend ⟨Tag.equal.code,(atomic_tags_ground C M).1⟩
      (extend ⟨Tag.member.code,(atomic_tags_ground C M).2.1⟩
        (extend ⟨Tag.reversed.code,(atomic_tags_ground C M).2.2.1⟩
          (extend ⟨tagSet,(atomic_tags_ground C M).2.2.2⟩ Axioms.emptyEnv)))))

private def tagIndex : Tag → Fin 13
  | .equal => 9
  | .member => 10
  | .reversed => 11

/-- The query holds exactly when some ground transitive domain containing
both roots admits a checked total atomic recursion with the requested bit. -/
def atomQuery (t : Tag) : Formula 9 :=
  .ex (.ex (.ex (.ex
    (.and (GroundRank.transAt 3) (.and (.mem 5 3) (.and (.mem 6 3)
      (.and (prodAt 1 3 3) (.and (prodAt 0 7 12)
        (.and (tableAt 1 0 2 7 8 9 10 11) (cellAt 2 5 6 4 (tagIndex t)))))))))))

private def extendQ {A : Type u} (q a b : A) (params : Fin 6 → A) : Fin 9 → A :=
  extend q (extend a (extend b params))

theorem realize_atomQuery (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (D : PosetCodes C enc)
    (q a b : GroundType C) (p : P) (hp : q.1 = enc p)
    (t : Tag) :
    realize GroundMem (atomQuery t) (extendQ q a b (atomicGroundParams C M enc D)) ↔
      ∃ T : GroundType C, ∃ B : GroundType C, ∃ hB : B.1.IsTransitive,
        a.1 ∈ B.1 ∧ b.1 ∈ B.1 ∧
        Good (rule enc inj (boundsOfTransitive C enc D B hB)) (ZFSet.prod B.1 B.1) T.1 ∧
        bitAt enc T.1 a.1 b.1 p t := by
  let ρ := extendQ q a b (atomicGroundParams C M enc D)
  rw [show realize GroundMem (atomQuery t) ρ ↔
    ∃ B T N I : GroundType C, B.1.IsTransitive ∧ a.1 ∈ B.1 ∧ b.1 ∈ B.1 ∧
      N.1 = ZFSet.prod B.1 B.1 ∧ I.1 = ZFSet.prod D.conditions.1 tagSet ∧
      realize GroundMem (tableAt 1 0 2 7 8 9 10 11) (extend I (extend N (extend T (extend B ρ)))) ∧
      bitAt enc T.1 a.1 b.1 p t by
    simp only [atomQuery, realize, GroundRank.realize_transAt C, realize_prodAt C M, realize_cellAt C M]
    apply exists_congr
    intro B
    apply exists_congr
    intro T
    apply exists_congr
    intro N
    apply exists_congr
    intro I
    refine Iff.rfl.and (Iff.rfl.and (Iff.rfl.and (Iff.rfl.and (Iff.rfl.and (Iff.rfl.and ?_)))))
    cases t <;>
      change ZFSet.pair (ZFSet.pair a.1 b.1) (ZFSet.pair q.1 _) ∈ T.1 ↔ _ <;>
      rw [hp] <;> rfl]
  constructor
  · rintro ⟨B,T,N,I,hB,ha,hb,hN,hI,hT,hbit⟩
    let Bd := boundsOfTransitive C enc D B hB
    let e := extend I (extend N (extend T (extend B ρ)))
    exact ⟨T,B,hB,ha,hb,
      (realize_tableAt C M enc inj D Bd 1 0 2 7 8 9 10 11 e hN hI rfl rfl rfl rfl rfl).mp hT,hbit⟩
  · rintro ⟨T,B,hB,ha,hb,hT,hbit⟩
    let Bd := boundsOfTransitive C enc D B hB
    let N : GroundType C := ⟨ZFSet.prod B.1 B.1,prod_ground C M B.2 B.2⟩
    let I : GroundType C := ⟨ZFSet.prod D.conditions.1 tagSet,
      prod_ground C M D.conditions.2 (atomic_tags_ground C M).2.2.2⟩
    let e := extend I (extend N (extend T (extend B ρ)))
    exact ⟨B,T,N,I,hB,ha,hb,rfl,rfl,
      (realize_tableAt C M enc inj D Bd 1 0 2 7 8 9 10 11 e rfl rfl rfl rfl rfl rfl rfl).mpr hT,hbit⟩

def ForcedAtom (p : P) (x y : Name P) : Tag → Prop
  | .equal => EqForce p x y
  | .member => MemForce p x y
  | .reversed => RevMemForce p x y

/-- Genuine first-order definability of ordinary atomic forcing over a
transitive coded ZF ground. The two successful decodes are external
hypotheses on actual code arguments, not predicates admitted as
additional ground language oracles. -/
theorem atomQuery_correct (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (D : PosetCodes C enc)
    (he : C.condCode = enc) (q a b : GroundType C) (p : P) (hp : q.1 = enc p)
    (x y : Name P) (hax : CanonicalDecoder.decode enc inj a.1 = some x)
    (hby : CanonicalDecoder.decode enc inj b.1 = some y) (t : Tag) :
    realize GroundMem (atomQuery t) (extendQ q a b (atomicGroundParams C M enc D)) ↔
      ForcedAtom p x y t := by
  rw [realize_atomQuery C M enc inj D q a b p hp t]
  have agrees (T B : GroundType C) (hB : B.1.IsTransitive) (ha : a.1 ∈ B.1)
      (hb : b.1 ∈ B.1)
      (hT : Good (rule enc inj (boundsOfTransitive C enc D B hB))
        (ZFSet.prod B.1 B.1) T.1) :
      bitAt enc T.1 a.1 b.1 p t ↔ ForcedAtom p x y t := by
    have h := table_agrees enc inj (boundsOfTransitive C enc D B hB) T.1 hT ha hb hax hby p
    cases t
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  constructor
  · rintro ⟨T,B,hB,ha,hb,hT,h⟩
    exact (agrees T B hB ha hb hT).mp h
  · intro hh
    let ab : GroundType C := ⟨{a.1,b.1},pair_ground C M a.2 b.2⟩
    obtain ⟨B,hab,hB,_⟩ := GroundRank.exists_least_ground_transitive C M ab
    have ha : a.1 ∈ B.1 := hB.mem_trans (ZFSet.mem_pair.mpr (.inl rfl)) hab
    have hb : b.1 ∈ B.1 := hB.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) hab
    let Bd := boundsOfTransitive C enc D B hB
    obtain ⟨T,hg,hT⟩ := total_ground_table C M (rule enc inj Bd)
      (groundRules_codedAtomic C M enc inj Bd D he rfl B.2 B.2)
    let Tc : GroundType C := ⟨T,hg⟩
    exact ⟨Tc,B,hB,ha,hb,hT,(agrees Tc B hB ha hb hT).mpr hh⟩

#print axioms realize_tableAt
#print axioms realize_atomQuery
#print axioms atomQuery_correct

end KYGroundModel.GroundAtomic
