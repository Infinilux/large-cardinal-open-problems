import KYGroundForcingDefinability

/-! Every truth-lemma density obligation has an actual code in the
transitive ground. Hence the genericity required by forcing truth is
supplied by ordinary meeting of its globally dense ground sets. -/
namespace KYGroundModel.GroundForcing

open KYForcingNames KYForcingNames.Atomic GroundDischarge GroundHS GroundAtomic GroundNameAction
open GroundOrbit (relabel realize_relabel)
open KaragilaYuan.InternalLos
open scoped Classical

universe u v
variable {P : Type u} [Preorder P]

/-- The ground eligible sets are exactly traces of genuine set codes;
ambient subsets are not implicitly members of the ground. -/
def GroundConditionSets (C : CodedGround P) (enc : P → ZFSet.{u}) : Set (Set P) :=
  {E | ∃ d ∈ C.ground, ∀ p, enc p ∈ d ↔ p ∈ E}

theorem groundConditionSets_of_formula (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (D : PosetCodes C enc) (E : Set P)
    {n : ℕ} (φ : Formula (n+1)) (params : Fin n → GroundType C)
    (correct : ∀ p, realize GroundMem φ (extend
      ⟨enc p,C.transitive (D.complete p) D.conditions.2⟩ params) ↔ p ∈ E) :
    E ∈ GroundConditionSets C enc := by
  let R : ZFSet.{u} → Prop := fun x ↦ ∃ hx : x ∈ C.ground,
    realize GroundMem φ (extend ⟨x,hx⟩ params)
  refine ⟨D.conditions.1.sep R,sep_ground_of_definable C M D.conditions.2 ?_,?_⟩
  · refine ⟨n,φ,params,?_⟩
    exact fun z _ ↦ ⟨fun ⟨_,h⟩ ↦ h,fun h ↦ ⟨z.2,h⟩⟩
  · intro p
    rw [ZFSet.mem_sep]
    exact ⟨fun ⟨_,_,h⟩ ↦ (correct p).mp h,fun h ↦
      ⟨D.complete p,C.transitive (D.complete p) D.conditions.2,(correct p).mpr h⟩⟩

private def globalAt : Formula 5 :=
  Axioms.disj (.and (pairMemAt 4 0 1) (.mem 0 2))
    (.not (.ex (.and (.mem 0 4) (.and (pairMemAt 5 0 1) (pairMemAt 5 0 2)))))

theorem globalize_ground (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (D : PosetCodes C enc) (E : Set P) (p : P)
    (he : E ∈ GroundConditionSets C enc) : globalize E p ∈ GroundConditionSets C enc := by
  obtain ⟨d,hd,hE⟩ := he
  let pc : GroundType C := ⟨enc p,C.transitive (D.complete p) D.conditions.2⟩
  let params : Fin 4 → GroundType C := ![pc,⟨d,hd⟩,D.conditions,D.order]
  refine groundConditionSets_of_formula C M enc D _ globalAt params ?_
  intro q
  simp only [globalAt,Axioms.realize_disj,realize,realize_pairMemAt C M]
  change (ZFSet.pair (enc q) (enc p) ∈ D.order.1 ∧ enc q ∈ d) ∨
    ¬ (∃ r : GroundType C, r.1 ∈ D.conditions.1 ∧
      ZFSet.pair r.1 (enc q) ∈ D.order.1 ∧ ZFSet.pair r.1 (enc p) ∈ D.order.1) ↔ _
  rw [D.correct q p,hE q]
  apply Iff.rfl.or
  apply not_congr
  constructor
  · rintro ⟨r,hr,hrq,hrp⟩
    obtain ⟨s,hs⟩ := D.exactCode r.1 hr
    exact ⟨s,(D.correct s q).mp (hs.symm ▸ hrq),(D.correct s p).mp (hs.symm ▸ hrp)⟩
  · rintro ⟨r,hrq,hrp⟩
    exact ⟨⟨enc r,C.transitive (D.complete r) D.conditions.2⟩,D.complete r,
      (D.correct r q).mpr hrq,(D.correct r p).mpr hrp⟩

private def atomicAt {m : ℕ} (tag : Tag) (p a b : Fin m) (vars : Fin 6 → Fin m) : Formula m :=
  relabel ![p,a,b,vars 0,vars 1,vars 2,vars 3,vars 4,vars 5] (atomQuery tag)

private theorem realize_atomicAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (D : PosetCodes C enc)
    (he : C.condCode = enc) {m : ℕ} (tag : Tag) (p a b : Fin m) (vars : Fin 6 → Fin m)
    (ρ : Fin m → GroundType C)
    (hρ : ∀ i, ρ (vars i) = atomicGroundParams C M enc D i)
    (q : P) (hq : (ρ p).1 = enc q) {x y : Name P}
    (hx : CanonicalDecoder.decode enc inj (ρ a).1 = some x)
    (hy : CanonicalDecoder.decode enc inj (ρ b).1 = some y) :
    realize GroundMem (atomicAt tag p a b vars) ρ ↔ ForcedAtom q x y tag := by
  rw [atomicAt,realize_relabel,show ρ ∘ ![p,a,b,vars 0,vars 1,vars 2,vars 3,vars 4,vars 5] =
    extend (ρ p) (extend (ρ a) (extend (ρ b) (atomicGroundParams C M enc D))) by
      funext i
      fin_cases i <;> first | rfl | exact hρ _]
  exact atomQuery_correct C M enc inj D he (ρ p) (ρ a) (ρ b) q hq x y hx hy tag

private def branchAtomAt {m : ℕ} (negative : Bool) (tag : Tag) (p a b : Fin m)
    (vars : Fin 6 → Fin m) : Formula m :=
  if negative then
    Axioms.all (Axioms.imp (.and (.mem 0 (vars 0).succ) (pairMemAt (vars 1).succ 0 p.succ))
      (.not (atomicAt tag 0 a.succ b.succ (Fin.succ ∘ vars))))
  else atomicAt tag p a b vars

private theorem realize_branchAtomAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (D : PosetCodes C enc)
    (he : C.condCode = enc) {m : ℕ} (negative : Bool) (tag : Tag)
    (p a b : Fin m) (vars : Fin 6 → Fin m) (ρ : Fin m → GroundType C)
    (hρ : ∀ i, ρ (vars i) = atomicGroundParams C M enc D i)
    (q : P) (hq : (ρ p).1 = enc q) {x y : Name P}
    (hx : CanonicalDecoder.decode enc inj (ρ a).1 = some x)
    (hy : CanonicalDecoder.decode enc inj (ρ b).1 = some y) :
    realize GroundMem (branchAtomAt negative tag p a b vars) ρ ↔
      (if negative then ∀ r ≤ q, ¬ ForcedAtom r x y tag else ForcedAtom q x y tag) := by
  cases negative
  · exact realize_atomicAt C M enc inj D he tag p a b vars ρ hρ q hq hx hy
  · simp only [branchAtomAt,↓reduceIte,Axioms.realize_all,Axioms.realize_imp,realize,
      realize_pairMemAt C M]
    change (∀ r : GroundType C, r.1 ∈ (ρ (vars 0)).1 ∧
      ZFSet.pair r.1 (ρ p).1 ∈ (ρ (vars 1)).1 →
      ¬ realize GroundMem (atomicAt tag 0 a.succ b.succ (Fin.succ ∘ vars)) (extend r ρ)) ↔ _
    have hc : ρ (vars 0) = D.conditions := hρ 0
    have ho : ρ (vars 1) = D.order := hρ 1
    rw [hc,ho,hq]
    have query (r : GroundType C) (s : P) (hs : r.1 = enc s) :=
      realize_atomicAt C M enc inj D he tag 0 a.succ b.succ (Fin.succ ∘ vars)
        (extend r ρ) hρ s hs hx hy
    constructor
    · intro h r hr hh
      let s : GroundType C := ⟨enc r,C.transitive (D.complete r) D.conditions.2⟩
      exact h s ⟨D.complete r,(D.correct r q).mpr hr⟩ ((query s r rfl).mpr hh)
    · rintro h r ⟨hr,hord⟩ hat
      obtain ⟨s,hs⟩ := D.exactCode r.1 hr
      exact h s ((D.correct s q).mp (hs.symm ▸ hord)) ((query r s hs.symm).mp hat)

private def childBranchAt {m : ℕ} (left negative : Bool) (tag : Tag)
    (p a b : Fin m) (vars : Fin 6 → Fin m) : Formula m :=
  let v := Fin.succ ∘ Fin.succ ∘ vars
  .ex (.ex (.and (.mem 1 (v 0)) (.and (pairMemAt (if left then a.succ.succ else b.succ.succ) 1 0)
    (.and (pairMemAt (v 1) p.succ.succ 1)
      (branchAtomAt negative tag p.succ.succ (if left then 0 else a.succ.succ)
        (if left then b.succ.succ else 0) v)))))

private def branchTruth (negative : Bool) (tag : Tag) (q : P) (x y : Name P) : Prop :=
  if negative then ∀ r ≤ q, ¬ ForcedAtom r x y tag else ForcedAtom q x y tag

private theorem realize_childBranchAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (D : PosetCodes C enc)
    (he : C.condCode = enc) {m : ℕ} (left negative : Bool) (tag : Tag)
    (p a b : Fin m) (vars : Fin 6 → Fin m) (ρ : Fin m → GroundType C)
    (hρ : ∀ i, ρ (vars i) = atomicGroundParams C M enc D i)
    (q : P) (hq : (ρ p).1 = enc q) {x y : Name P}
    (hx : CanonicalDecoder.decode enc inj (ρ a).1 = some x)
    (hy : CanonicalDecoder.decode enc inj (ρ b).1 = some y) :
    realize GroundMem (childBranchAt left negative tag p a b vars) ρ ↔
      (if left then ∃ r z, (r,z) ∈ x.entries ∧ q ≤ r ∧ branchTruth negative tag q z y
      else ∃ r z, (r,z) ∈ y.entries ∧ q ≤ r ∧ branchTruth negative tag q x z) := by
  let src := if left then (ρ a) else (ρ b)
  let X := if left then x else y
  have hX : CanonicalDecoder.decode enc inj src.1 = some X := by cases left <;> assumption
  let vc := Fin.succ ∘ Fin.succ ∘ vars
  let ac := if left then (0 : Fin (m+1+1)) else a.succ.succ
  let bc := if left then b.succ.succ else 0
  have hc : ρ (vars 0) = D.conditions := hρ 0
  have ho : ρ (vars 1) = D.order := hρ 1
  have query (r c : GroundType C) (z : Name P)
      (hz : CanonicalDecoder.decode enc inj c.1 = some z) :
      realize GroundMem (branchAtomAt negative tag p.succ.succ ac bc vc) (extend c (extend r ρ)) ↔
        branchTruth negative tag q (if left then z else x) (if left then y else z) := by
    cases left
    · exact realize_branchAtomAt C M enc inj D he negative tag p.succ.succ a.succ.succ 0
        vc (extend c (extend r ρ)) hρ q hq hx hz
    · exact realize_branchAtomAt C M enc inj D he negative tag p.succ.succ 0 b.succ.succ
        vc (extend c (extend r ρ)) hρ q hq hz hy
  rw [show (if left then ∃ r z, (r,z) ∈ x.entries ∧ q ≤ r ∧ branchTruth negative tag q z y
      else ∃ r z, (r,z) ∈ y.entries ∧ q ≤ r ∧ branchTruth negative tag q x z) ↔
      ∃ r z, (r,z) ∈ X.entries ∧ q ≤ r ∧ branchTruth negative tag q
        (if left then z else x) (if left then y else z) by cases left <;> rfl]
  simp only [childBranchAt,realize,realize_pairMemAt C M]
  have hsrc (r c : GroundType C) :
      (extend c (extend r ρ) (if left then a.succ.succ else b.succ.succ)).1 = src.1 := by
    cases left <;> rfl
  change (∃ r c : GroundType C, r.1 ∈ (ρ (vars 0)).1 ∧
      ZFSet.pair r.1 c.1 ∈ (extend c (extend r ρ) (if left then a.succ.succ else b.succ.succ)).1 ∧
      ZFSet.pair (ρ p).1 r.1 ∈ (ρ (vars 1)).1 ∧
      realize GroundMem (branchAtomAt negative tag p.succ.succ ac bc vc) (extend c (extend r ρ))) ↔ _
  rw [show (∃ r c : GroundType C, r.1 ∈ (ρ (vars 0)).1 ∧
      ZFSet.pair r.1 c.1 ∈ (extend c (extend r ρ) (if left then a.succ.succ else b.succ.succ)).1 ∧
      ZFSet.pair (ρ p).1 r.1 ∈ (ρ (vars 1)).1 ∧
      realize GroundMem (branchAtomAt negative tag p.succ.succ ac bc vc) (extend c (extend r ρ))) ↔
      ∃ r c : GroundType C, r.1 ∈ D.conditions.1 ∧ ZFSet.pair r.1 c.1 ∈ src.1 ∧
        ZFSet.pair (enc q) r.1 ∈ D.order.1 ∧
        realize GroundMem (branchAtomAt negative tag p.succ.succ ac bc vc) (extend c (extend r ρ)) by
    apply exists_congr; intro r
    apply exists_congr; intro c
    rw [hc,ho,hq,hsrc]]
  constructor
  · rintro ⟨r,c,hr,hc,hle,hpsi⟩
    obtain ⟨s,hs⟩ := D.exactCode r.1 hr
    have hmem : ZFSet.pair (enc s) c.1 ∈ src.1 := hs.symm ▸ hc
    obtain ⟨t,d,z,he,hz⟩ := ((CanonicalDecoder.decode_complete_iff enc inj src.1).mp ⟨X,hX⟩) _ hmem
    have hcd : c.1 = d := (ZFSet.pair_inj.mp he).2
    have hz' : CanonicalDecoder.decode enc inj c.1 = some z := hcd.symm ▸ hz
    exact ⟨s,z,(CanonicalDecoder.decode_entries enc inj hX s z).mpr ⟨c.1,hmem,hz'⟩,
      (D.correct q s).mp (hs.symm ▸ hle),(query r c z hz').mp hpsi⟩
  · rintro ⟨s,z,hmem,hle,hpsi⟩
    obtain ⟨c,hc,hz⟩ := (CanonicalDecoder.decode_entries enc inj hX s z).mp hmem
    have hcG : c ∈ C.ground :=
      C.transitive (ZFSet.mem_pair.mpr (.inr rfl))
        (C.transitive (ZFSet.mem_pair.mpr (.inr rfl) : ({enc s,c} : ZFSet.{u}) ∈ ZFSet.pair (enc s) c)
          (C.transitive hc src.2))
    let r : GroundType C := ⟨enc s,C.transitive (D.complete s) D.conditions.2⟩
    let c' : GroundType C := ⟨c,hcG⟩
    exact ⟨r,c',D.complete s,hc,(D.correct q s).mpr hle,(query r c' z hz).mpr hpsi⟩


theorem atomic_obligations_ground (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (D : PosetCodes (CanonicalDecoder.codedGround enc inj V hV) enc)
    (A : Set (Name P)) (hA : A ⊆ {x | (CanonicalDecoder.codedGround enc inj V hV).arena.admits x}) :
    Atomic.obligations A ⊆ GroundConditionSets (CanonicalDecoder.codedGround enc inj V hV) enc := by
  let C := CanonicalDecoder.codedGround enc inj V hV
  rintro E ⟨x,hx,y,hy,he⟩
  obtain ⟨a,hag,ha⟩ := hA hx
  obtain ⟨b,hbg,hb⟩ := hA hy
  let params : Fin 8 → GroundType C := extend ⟨a,hag⟩
    (extend ⟨b,hbg⟩ (atomicGroundParams C M enc D))
  let vr : Fin 6 → Fin 9 := fun i ↦ i.succ.succ.succ
  let e (q : P) := extend (⟨enc q,C.transitive (D.complete q) D.conditions.2⟩ : GroundType C) params
  have child (l neg : Bool) (tag : Tag) (q : P) :=
    realize_childBranchAt C M enc inj D rfl l neg tag 0 1 2 vr (e q) (fun _ ↦ rfl) q rfl
      (x := x) (y := y) ha hb
  have equal (q : P) :=
    realize_atomicAt C M enc inj D rfl .equal 0 1 2 vr (e q) (fun _ ↦ rfl) q rfl
      (x := x) (y := y) ha hb
  rcases he with rfl | rfl | rfl
  · exact groundConditionSets_of_formula C M enc D _ (childBranchAt false false .equal 0 1 2 vr)
      params (fun q ↦ child false false .equal q)
  · exact groundConditionSets_of_formula C M enc D _ (childBranchAt true false .equal 0 1 2 vr)
      params (fun q ↦ child true false .equal q)
  · refine groundConditionSets_of_formula C M enc D _
      (Axioms.disj (atomicAt .equal 0 1 2 vr) (Axioms.disj (childBranchAt true true .member 0 1 2 vr)
        (childBranchAt false true .reversed 0 1 2 vr))) params ?_
    intro q
    simp only [Axioms.realize_disj]
    exact (equal q).or ((child true true .member q).or (child false true .reversed q))

variable {G : Type v} [Group G] [MulAction G P]

theorem decision_ground (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    {n : ℕ} (φ : FirstOrder.Formula n) (names : Fin n → Name P)
    (hN : FirstOrder.EnvIn (admittedHS (CanonicalDecoder.codedGround enc inj V hV).arena (Generated H)) names) :
    FirstOrder.decision (admittedHS (CanonicalDecoder.codedGround enc inj V hV).arena (Generated H)) φ names ∈
      GroundConditionSets (CanonicalDecoder.codedGround enc inj V hV) enc := by
  let C := CanonicalDecoder.codedGround enc inj V hV
  have hex (i : Fin n) : ∃ b : GroundType C, CanonicalDecoder.decode enc inj b.1 = some (names i) := by
    obtain ⟨b,hg,hd⟩ := (hN i).1
    exact ⟨⟨b,hg⟩,hd⟩
  let e : Fin n → GroundType C := fun i ↦ (hex i).choose
  let ec : Fin (n+11) → GroundType C := Fin.addCases e (ctxParams C M enc H D)
  let ei (i : Fin n) : Fin (n+11+1) := (i.castAdd 11).succ
  let vi (i : Fin 11) : Fin (n+11+1) := (Fin.natAdd n i).succ
  refine groundConditionSets_of_formula C M enc D.poset _
    (Axioms.disj (compile φ 0 ei vi) (compile (.neg φ) 0 ei vi)) ec ?_
  intro p
  let ρ := extend (⟨enc p,C.transitive (D.poset.complete p) D.poset.conditions.2⟩ : GroundType C) ec
  have recQuery (ψ : FirstOrder.Formula n) :=
    compile_correct enc inj V hV M H D ψ 0 ei vi ρ
      (fun i ↦ by change ec (Fin.natAdd n i) = _; simp [ec]; rfl) p rfl names
      (fun i ↦ by change CanonicalDecoder.decode enc inj (ec (i.castAdd 11)).1 = _
                  simpa [ec,e] using (hex i).choose_spec)
  simp only [Axioms.realize_disj]
  exact (recQuery φ).or (recQuery (.neg φ))

theorem existsWitness_ground (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    {n : ℕ} (φ : FirstOrder.Formula (n+1)) (names : Fin n → Name P)
    (hN : FirstOrder.EnvIn (admittedHS (CanonicalDecoder.codedGround enc inj V hV).arena (Generated H)) names) :
    FirstOrder.existsWitness (admittedHS (CanonicalDecoder.codedGround enc inj V hV).arena (Generated H)) φ names ∈
      GroundConditionSets (CanonicalDecoder.codedGround enc inj V hV) enc := by
  let C := CanonicalDecoder.codedGround enc inj V hV
  have hex (i : Fin n) : ∃ b : GroundType C, CanonicalDecoder.decode enc inj b.1 = some (names i) := by
    obtain ⟨b,hg,hd⟩ := (hN i).1
    exact ⟨⟨b,hg⟩,hd⟩
  let e : Fin n → GroundType C := fun i ↦ (hex i).choose
  let ec : Fin (n+11) → GroundType C := Fin.addCases e (ctxParams C M enc H D)
  let ei (i : Fin n) : Fin (n+11+1+1) := (i.castAdd 11).succ.succ
  let vi (i : Fin 11) : Fin (n+11+1+1) := (Fin.natAdd n i).succ.succ
  refine groundConditionSets_of_formula C M enc D.poset _
    (.ex (.and (admittedHSAt 0 (vi 0) (vi 6) (vi 7) (vi 8) (vi 9) (vi 10))
      (compile φ 1 (Fin.cons 0 ei) vi))) ec ?_
  intro p
  let pc : GroundType C := ⟨enc p,C.transitive (D.poset.complete p) D.poset.conditions.2⟩
  let ρ (x : GroundType C) := extend x (extend pc ec)
  have hp (x : GroundType C) (i : Fin 11) : ρ x (vi i) = ctxParams C M enc H D i := by
    change ec (Fin.natAdd n i) = _
    simp [ec]
  have guard (x : GroundType C) :=
    realize_admittedHSAt enc inj V hV M H D.supports D.actions 0 (vi 0) (vi 6) (vi 7) (vi 8) (vi 9)
      (vi 10) (ρ x) ((hp x 0).trans D.conditions_agree.symm)
      (hp x 6) (hp x 7) (hp x 8) (hp x 9) (congrArg Subtype.val (hp x 10))
  have query (a : GroundType C) {x : Name P} (hx : CanonicalDecoder.decode enc inj a.1 = some x) :=
    compile_correct enc inj V hV M H D φ 1 (Fin.cons 0 ei) vi (ρ a) (hp a) p rfl (Fin.cons x names)
      (fun i ↦ Fin.cases hx (fun j ↦ by
        change CanonicalDecoder.decode enc inj (ec (j.castAdd 11)).1 = _
        simpa [ec,e] using (hex j).choose_spec) i)
  simp only [realize,FirstOrder.existsWitness,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a,ha,hφ⟩
    obtain ⟨x,hx,hhs⟩ := (guard a).mp ha
    exact ⟨x,⟨⟨a.1,a.2,hx⟩,hhs⟩,(query a hx).mp hφ⟩
  · rintro ⟨x,⟨⟨a,ha,hx⟩,hhs⟩,hφ⟩
    let a' : GroundType C := ⟨a,ha⟩
    exact ⟨a',(guard a').mpr ⟨x,hx,hhs⟩,(query a' hx).mpr hφ⟩

/-- Every obligation of the actual symmetric truth theorem is a genuine
ground set of conditions, including the (stronger) explicit atomic
counterexample-producing equality decisions. -/
theorem truth_obligations_ground (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H) :
    let W := admittedHS (CanonicalDecoder.codedGround enc inj V hV).arena (Generated H)
    FirstOrder.obligations W W ⊆ GroundConditionSets (CanonicalDecoder.codedGround enc inj V hV) enc := by
  intro W E hE
  rcases hE with hA | ⟨n,φ,names,hN,rfl⟩ | ⟨n,φ,names,hN,rfl⟩
  · exact atomic_obligations_ground enc inj V hV M D.poset W (fun _ h ↦ h.1) hA
  · exact decision_ground enc inj V hV M H D φ names hN
  · exact existsWitness_ground enc inj V hV M H D φ names hN

theorem genericOver_of_ground_globalMeeting (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    (F : Set P) (hn : F.Nonempty)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    (meet : ∀ E ∈ GroundConditionSets (CanonicalDecoder.codedGround enc inj V hV) enc,
      (∀ q : P, ∃ r ≤ q, r ∈ E) → ∃ q ∈ F, q ∈ E) :
    let W := admittedHS (CanonicalDecoder.codedGround enc inj V hV).arena (Generated H)
    GenericOver (FirstOrder.obligations W W) F :=
  GenericOver.of_globalMeeting hn up dir (fun E hE p ↦
    globalize_ground _ M enc D.poset E p (truth_obligations_ground enc inj V hV M H D hE)) meet

#print axioms atomic_obligations_ground
#print axioms truth_obligations_ground
#print axioms genericOver_of_ground_globalMeeting

end KYGroundModel.GroundForcing
