import KYGroundForcingDefinability

/-! The candidate-name cut used for the symmetric Power Set axiom is
an actual pure ground formula: canonical admission, uniform hereditary
symmetry, and syntactic root boundedness against a given decoded root. -/
namespace KYGroundModel.GroundForcing

open KYForcingNames GroundDischarge GroundHS GroundAtomic GroundNameAction
open KaragilaYuan.InternalLos

universe u v
variable {P : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]

def rootBoundAt {m : ℕ} (a b conditions ord : Fin m) : Formula m :=
  Axioms.all (Axioms.all (Axioms.imp (.and (.mem 1 conditions.succ.succ)
    (pairMemAt b.succ.succ 1 0)) (.ex
      (.and (.mem 0 conditions.succ.succ.succ) (.and (pairMemAt a.succ.succ.succ 0 1)
        (pairMemAt ord.succ.succ.succ 2 0))))))

omit [Preorder P] in
private theorem right_ground (C : CodedGround P) {p b a : ZFSet.{u}}
    (ha : a ∈ C.ground) (hm : ZFSet.pair p b ∈ a) : b ∈ C.ground :=
  C.transitive (ZFSet.mem_pair.mpr (.inr rfl))
    (C.transitive (ZFSet.mem_pair.mpr (.inr rfl) : ({p,b} : ZFSet.{u}) ∈ ZFSet.pair p b)
      (C.transitive hm ha))

/-- Faithfulness of canonical codes converts equality of shared child
names into literal equality of child codes in the two roots. -/
theorem realize_rootBoundAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (D : PosetCodes C enc)
    {m : ℕ} (a b conditions ord : Fin m) (ρ : Fin m → GroundType C)
    (hc : ρ conditions = D.conditions) (ho : ρ ord = D.order)
    {x y : Name P} (hx : CanonicalDecoder.decode enc inj (ρ a).1 = some x)
    (hy : CanonicalDecoder.decode enc inj (ρ b).1 = some y) :
    realize GroundMem (rootBoundAt a b conditions ord) ρ ↔ PowerNames.RootBounded x y := by
  simp only [rootBoundAt,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairMemAt C M]
  change (∀ p c : GroundType C, p.1 ∈ (ρ conditions).1 ∧
    ZFSet.pair p.1 c.1 ∈ (ρ b).1 → ∃ q : GroundType C, q.1 ∈ (ρ conditions).1 ∧
      ZFSet.pair q.1 c.1 ∈ (ρ a).1 ∧ ZFSet.pair p.1 q.1 ∈ (ρ ord).1) ↔ _
  rw [hc,ho]
  constructor
  · intro h p z hz
    obtain ⟨c,hc,hd⟩ := (CanonicalDecoder.decode_entries enc inj hy p z).mp hz
    let pc : GroundType C := ⟨enc p,C.transitive (D.complete p) D.conditions.2⟩
    let cc : GroundType C := ⟨c,right_ground C (ρ b).2 hc⟩
    obtain ⟨q,hq,hqa,hpq⟩ := h pc cc ⟨D.complete p,hc⟩
    obtain ⟨r,hr⟩ := D.exactCode q.1 hq
    exact ⟨r,(CanonicalDecoder.decode_entries enc inj hx r z).mpr ⟨c,hr.symm ▸ hqa,hd⟩,
      (D.correct p r).mp (hr.symm ▸ hpq)⟩
  · rintro h p c ⟨hp,hm⟩
    obtain ⟨r,hr⟩ := D.exactCode p.1 hp
    have hc : ZFSet.pair (enc r) c.1 ∈ (ρ b).1 := hr.symm ▸ hm
    obtain ⟨_,d,z,he,hz⟩ := ((CanonicalDecoder.decode_complete_iff enc inj (ρ b).1).mp ⟨y,hy⟩) _ hc
    have hcd : c.1 = d := (ZFSet.pair_inj.mp he).2
    have hz' : CanonicalDecoder.decode enc inj c.1 = some z := hcd.symm ▸ hz
    have hmem := (CanonicalDecoder.decode_entries enc inj hy r z).mpr ⟨c.1,hc,hz'⟩
    obtain ⟨q,hq,hle⟩ := h hmem
    obtain ⟨k,hk,hd⟩ := (CanonicalDecoder.decode_entries enc inj hx q z).mp hq
    have hck : c.1 = k := CanonicalDecoder.decode_unique enc inj c.1 k z hz' hd
    exact ⟨⟨enc q,C.transitive (D.complete q) D.conditions.2⟩,D.complete q,
      hck.symm ▸ hk,hr ▸ (D.correct r q).mpr hle⟩

private def candidateFormula : Formula 9 :=
  .and (admittedHSAt 0 2 4 5 6 7 8) (rootBoundAt 1 0 2 3)

theorem candidate_definable (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    (x : Name P) (E : ZFSet.{u})
    (hx : (CanonicalDecoder.codedGround enc inj V hV).arena.admits x) :
    DefinableOn (CanonicalDecoder.codedGround enc inj V hV) E
      (PowerNames.CodedCandidate (CanonicalDecoder.codedGround enc inj V hV) H x) := by
  let C := CanonicalDecoder.codedGround enc inj V hV
  obtain ⟨a,hag,ha⟩ := hx
  let params : Fin 8 → GroundType C := ![⟨a,hag⟩,D.poset.conditions,D.poset.order,
    D.supports.groups,D.supports.indices,D.supports.incidence,D.actions.actions,⟨∅,empty_ground C M⟩]
  refine ⟨8,candidateFormula,params,?_⟩
  intro b _
  let ρ := extend b params
  have sh := realize_admittedHSAt enc inj V hV M H D.supports D.actions 0 2 4 5 6 7 8 ρ
    (show D.poset.conditions = D.actions.conditions from D.conditions_agree.symm) rfl rfl rfl rfl rfl
  have bound (y : Name P) (hy : C.decode b.1 = some y) :=
    realize_rootBoundAt C M enc inj D.poset 1 0 2 3 ρ rfl rfl (x := x) (y := y) ha hy
  change (∃ y, C.decode b.1 = some y ∧ Name.HS (Generated H) y ∧ PowerNames.RootBounded x y) ↔
    realize GroundMem (admittedHSAt 0 2 4 5 6 7 8) ρ ∧ realize GroundMem (rootBoundAt 1 0 2 3) ρ
  rw [sh]
  constructor
  · rintro ⟨y,hy,hhs,hb⟩
    exact ⟨⟨y,hy,hhs⟩,(bound y hy).mpr hb⟩
  · rintro ⟨⟨y,hy,hhs⟩,hb⟩
    exact ⟨y,hy,hhs,(bound y hy).mp hb⟩

/-- Supplies every Power Set code operation from the actual ground ZF,
the explicitly coded poset/support data, and the canonical decoder. -/
noncomputable def powerCodes_from_groundZF (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H) :
    PowerNames.GroundPowerOps (CanonicalDecoder.codedGround enc inj V hV) H :=
  powerOps_of_groundZF _ M
    (CanonicalDecoder.rootCoding enc inj V hV D.poset.conditions.1 D.poset.conditions.2 D.poset.complete)
    H (CanonicalDecoder.codedGround_noJunk enc inj V hV)
    (fun x E hx _ ↦ candidate_definable enc inj V hV M H D x E hx)

#print axioms realize_rootBoundAt
#print axioms candidate_definable
#print axioms powerCodes_from_groundZF

end KYGroundModel.GroundForcing
