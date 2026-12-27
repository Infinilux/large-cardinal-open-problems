import KYGroundNameAction
import KYCanonicalDecodeDomain

/-! Uniform pure ground definability of admitted hereditarily symmetric
names. The only action parameter is the actual set-level action on
conditions; no name-level action graph is assumed. -/
namespace KYGroundModel.GroundNameAction

open KYForcingNames GroundDischarge GroundHS
open KaragilaYuan.InternalLos

universe u v
variable {P : Type u} {G : Type v} [Group G] [MulAction G P]

structure UniformActionCodes (C : CodedGround P) (enc : P → ZFSet.{u})
    (H : ℕ → Subgroup G) (S : SupportCodes C H) where
  conditions : GroundType C
  actions : GroundType C
  complete : ∀ p, enc p ∈ conditions.1
  exactCode : ∀ c ∈ conditions.1, ∃ p, enc p = c
  actionCorrect : ∀ (g : G) (p q : P),
    ZFSet.pair (S.groupCode g).1 (ZFSet.pair (enc p) (enc q)) ∈ actions.1 ↔ g • p = q

def UniformActionCodes.specialize (C : CodedGround P) (enc : P → ZFSet.{u})
    (H : ℕ → Subgroup G) (S : SupportCodes C H) (D : UniformActionCodes C enc H S) (g : G) :
    ConditionActionCodes C enc g where
  gCode := S.groupCode g
  conditions := D.conditions
  actions := D.actions
  complete := D.complete
  exactCode := D.exactCode
  actionCorrect := D.actionCorrect g

def uniformSymAt {n : ℕ} (a conditions groups indices incidence actions zero : Fin n) : Formula n :=
  .ex (.and (.mem 0 indices.succ)
    (Axioms.all (Axioms.imp
      (.and (.mem 0 groups.succ.succ) (pairMemAt incidence.succ.succ 1 0))
      (moveQueryAt a.succ.succ a.succ.succ conditions.succ.succ actions.succ.succ 0 zero.succ.succ))))

theorem realize_uniformSymAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (he : C.condCode = enc)
    (H : ℕ → Subgroup G) (S : SupportCodes C H) (D : UniformActionCodes C enc H S)
    {n : ℕ} (a conditions groups indices incidence actions zero : Fin n) (ρ : Fin n → GroundType C)
    (hc : ρ conditions = D.conditions) (hG : ρ groups = S.groups) (hI : ρ indices = S.indices)
    (hS : ρ incidence = S.incidence) (hA : ρ actions = D.actions) (hz : (ρ zero).1 = ∅)
    {x : Name P} (hx : CanonicalDecoder.decode enc inj (ρ a).1 = some x) :
    realize GroundMem (uniformSymAt a conditions groups indices incidence actions zero) ρ ↔
      Name.Symmetric (Generated H) x := by
  rw [symmetric_iff]
  simp only [uniformSymAt,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairMemAt C M]
  change (∃ i : GroundType C, i.1 ∈ (ρ indices).1 ∧ ∀ g : GroundType C,
    g.1 ∈ (ρ groups).1 ∧ ZFSet.pair i.1 g.1 ∈ (ρ incidence).1 →
      realize GroundMem (moveQueryAt a.succ.succ a.succ.succ conditions.succ.succ
        actions.succ.succ 0 zero.succ.succ) (extend g (extend i ρ))) ↔ _
  rw [hI,hG,hS]
  have hm (i : GroundType C) (g : G) :=
    realize_moveQueryAt C M enc inj g (D.specialize C enc H S g) he
      a.succ.succ a.succ.succ conditions.succ.succ actions.succ.succ 0 zero.succ.succ
      (extend (S.groupCode g) (extend i ρ)) hc rfl hA hz hx hx
  constructor
  · rintro ⟨i,hi,hs⟩
    obtain ⟨k,rfl⟩ := S.index_exact i hi
    exact ⟨k,fun g hg ↦ (hm (S.indexCode k) g).mp
      (hs (S.groupCode g) ⟨S.group_mem g,(S.incidence_correct k g).mpr hg⟩)⟩
  · rintro ⟨k,hk⟩
    refine ⟨S.indexCode k,S.index_mem k,?_⟩
    rintro g ⟨hg,hgi⟩
    obtain ⟨t,rfl⟩ := S.group_exact g hg
    exact (hm (S.indexCode k) t).mpr (hk t ((S.incidence_correct k t).mp hgi))

def uniformHSAt {n : ℕ} (a conditions groups indices incidence actions zero : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (reachAt a.succ 0 conditions.succ)
    (uniformSymAt 0 conditions.succ groups.succ indices.succ incidence.succ actions.succ zero.succ))

theorem realize_uniformHSAt (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (S : SupportCodes (CanonicalDecoder.codedGround enc inj V hV) H)
    (D : UniformActionCodes (CanonicalDecoder.codedGround enc inj V hV) enc H S)
    {n : ℕ} (a conditions groups indices incidence actions zero : Fin n)
    (ρ : Fin n → GroundType (CanonicalDecoder.codedGround enc inj V hV))
    (hc : ρ conditions = D.conditions) (hG : ρ groups = S.groups) (hI : ρ indices = S.indices)
    (hS : ρ incidence = S.incidence) (hA : ρ actions = D.actions) (hz : (ρ zero).1 = ∅)
    {x : Name P} (hx : CanonicalDecoder.decode enc inj (ρ a).1 = some x) :
    realize GroundMem (uniformHSAt a conditions groups indices incidence actions zero) ρ ↔
      Name.HS (Generated H) x := by
  let C := CanonicalDecoder.codedGround enc inj V hV
  have NJ : PowerNames.NoJunk C := CanonicalDecoder.codedGround_noJunk enc inj V hV
  rw [hs_iff_code_descendants C NJ _ (show C.decode (ρ a).1 = some x from hx)]
  simp only [uniformHSAt, Axioms.realize_all, Axioms.realize_imp]
  have hReach (z : GroundType C) :
      realize GroundMem (reachAt a.succ 0 conditions.succ) (extend z ρ) ↔
        CodeReach C (ρ a).1 z.1 :=
    realize_reachAt C M _ _ _ (extend z ρ)
      (fun p ↦ by change enc p ∈ (ρ conditions).1; rw [hc]; exact D.complete p)
      (fun q h ↦ by change q ∈ (ρ conditions).1 at h; rw [hc] at h; exact D.exactCode q h)
  have hSym (z : GroundType C) {y : Name P} (hd : C.decode z.1 = some y) :
      realize GroundMem (uniformSymAt 0 conditions.succ groups.succ indices.succ
        incidence.succ actions.succ zero.succ) (extend z ρ) ↔ Name.Symmetric (Generated H) y :=
    realize_uniformSymAt C M enc inj rfl H S D 0 conditions.succ groups.succ indices.succ
      incidence.succ actions.succ zero.succ (extend z ρ) hc hG hI hS hA hz hd
  constructor
  · intro h b y hr hd
    let z : GroundType C := ⟨b,reach_ground C (ρ a).2 hr⟩
    exact (hSym z hd).mp (h z ((hReach z).mpr hr))
  · intro h z hz'
    have hr := (hReach z).mp hz'
    obtain ⟨y,hy,_⟩ := reach_decode C NJ (show C.decode (ρ a).1 = some x from hx) hr
    exact (hSym z hy).mpr (h z.1 y hr hy)

def admittedHSAt {n : ℕ} (a conditions groups indices incidence actions zero : Fin n) : Formula n :=
  .and (CanonicalDecoder.decodesAt a conditions)
    (uniformHSAt a conditions groups indices incidence actions zero)

/-- Exact quantified name pool for the subsequent first-order forcing
compiler. Membership in the pool is checked by one pure ground formula. -/
theorem realize_admittedHSAt (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (S : SupportCodes (CanonicalDecoder.codedGround enc inj V hV) H)
    (D : UniformActionCodes (CanonicalDecoder.codedGround enc inj V hV) enc H S)
    {n : ℕ} (a conditions groups indices incidence actions zero : Fin n)
    (ρ : Fin n → GroundType (CanonicalDecoder.codedGround enc inj V hV))
    (hc : ρ conditions = D.conditions) (hG : ρ groups = S.groups) (hI : ρ indices = S.indices)
    (hS : ρ incidence = S.incidence) (hA : ρ actions = D.actions) (hz : (ρ zero).1 = ∅) :
    realize GroundMem (admittedHSAt a conditions groups indices incidence actions zero) ρ ↔
      ∃ x, CanonicalDecoder.decode enc inj (ρ a).1 = some x ∧ Name.HS (Generated H) x := by
  simp only [admittedHSAt,realize]
  have hd := CanonicalDecoder.realize_decodesAt enc inj V hV M a conditions ρ
    (fun p ↦ hc.symm ▸ D.complete p) (fun q h ↦ D.exactCode q (hc ▸ h))
  constructor
  · rintro ⟨hdec,hhs⟩
    obtain ⟨x,hx⟩ := hd.mp hdec
    exact ⟨x,hx,(realize_uniformHSAt enc inj V hV M H S D _ _ _ _ _ _ _ ρ hc hG hI hS hA hz hx).mp hhs⟩
  · rintro ⟨x,hx,hh⟩
    exact ⟨hd.mpr ⟨x,hx⟩,(realize_uniformHSAt enc inj V hV M H S D _ _ _ _ _ _ _ ρ hc hG hI hS hA hz hx).mpr hh⟩

#print axioms realize_uniformHSAt
#print axioms realize_admittedHSAt

end KYGroundModel.GroundNameAction
