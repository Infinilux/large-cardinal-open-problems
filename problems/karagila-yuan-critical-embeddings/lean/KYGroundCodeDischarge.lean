import KYZFModel

/-! What ordinary ground ZF gives without any forcing definability input.
The ground power set contains only ground subsets. A ground Separation
instance applies only to a predicate represented by a ground formula. -/

namespace KYGroundModel.GroundDischarge

open KYForcingNames
open KaragilaYuan.InternalLos

universe u v

variable {P : Type u}

abbrev GroundType (C : CodedGround P) := {a : ZFSet.{u} // a ∈ C.ground}

def GroundMem {C : CodedGround P} (a b : GroundType C) : Prop := a.1 ∈ b.1

abbrev GroundModelZF (C : CodedGround P) := ZFSyntax.WModelOfZF (GroundMem (C := C))

theorem empty_ground (C : CodedGround P) (M : GroundModelZF C) :
    (∅ : ZFSet.{u}) ∈ C.ground := by
  obtain ⟨z, hz⟩ := (Axioms.realize_axEmpty GroundMem).mp (M _ .empty)
  have he : z.1 = ∅ := (ZFSet.eq_empty z.1).mpr
    (fun t ht ↦ hz ⟨t, C.transitive ht z.2⟩ ht)
  exact he ▸ z.2

theorem pair_ground (C : CodedGround P) (M : GroundModelZF C)
    {a b : ZFSet.{u}} (ha : a ∈ C.ground) (hb : b ∈ C.ground) :
    ({a,b} : ZFSet.{u}) ∈ C.ground := by
  obtain ⟨z, hz⟩ := (Axioms.realize_axPairing GroundMem).mp
    (M _ .pairing) (⟨a, ha⟩ : GroundType C) ⟨b, hb⟩
  have he : z.1 = ({a,b} : ZFSet.{u}) := by
    apply ZFSet.ext
    intro t
    rw [ZFSet.mem_pair]
    constructor
    · intro ht
      have hg := C.transitive ht z.2
      rcases (hz ⟨t, hg⟩).mp ht with h | h
      · exact .inl (congrArg Subtype.val h)
      · exact .inr (congrArg Subtype.val h)
    · rintro (rfl | rfl)
      · exact (hz ⟨_, ha⟩).mpr (.inl rfl)
      · exact (hz ⟨_, hb⟩).mpr (.inr rfl)
  exact he ▸ z.2

theorem singleton_ground (C : CodedGround P) (M : GroundModelZF C)
    {a : ZFSet.{u}} (ha : a ∈ C.ground) : ({a} : ZFSet.{u}) ∈ C.ground := by
  have hp := pair_ground C M ha ha
  have he : ({a, a} : ZFSet.{u}) = {a} := by
    apply ZFSet.ext
    intro t
    simp only [ZFSet.mem_pair, ZFSet.mem_singleton, or_self]
  exact he ▸ hp

theorem sUnion_ground (C : CodedGround P) (M : GroundModelZF C)
    {a : ZFSet.{u}} (ha : a ∈ C.ground) : ZFSet.sUnion a ∈ C.ground := by
  obtain ⟨z, hz⟩ := (Axioms.realize_axUnion GroundMem).mp
    (M _ .union) (⟨a, ha⟩ : GroundType C)
  have he : z.1 = ZFSet.sUnion a := by
    apply ZFSet.ext
    intro t
    rw [ZFSet.mem_sUnion]
    constructor
    · intro ht
      have hg := C.transitive ht z.2
      obtain ⟨b, hb, htb⟩ := (hz ⟨t, hg⟩).mp ht
      exact ⟨b.1, hb, htb⟩
    · rintro ⟨b, hb, htb⟩
      have hg := C.transitive hb ha
      exact (hz ⟨t, C.transitive htb hg⟩).mpr ⟨⟨b,hg⟩, hb, htb⟩
  exact he ▸ z.2

/-- Internal Power Set, not closure under the ambient power set. -/
theorem internal_power_ground (C : CodedGround P) (M : GroundModelZF C)
    {a : ZFSet.{u}} (ha : a ∈ C.ground) :
    ∃ E ∈ C.ground, ∀ b : ZFSet.{u}, b ∈ E ↔ b ∈ C.ground ∧ b ⊆ a := by
  obtain ⟨z, hz⟩ := (PowerNames.Pure.realize_axPower GroundMem).mp
    (M _ .power) (⟨a, ha⟩ : GroundType C)
  refine ⟨z.1, z.2, fun b ↦ ⟨?_, ?_⟩⟩
  · intro hb
    have hg := C.transitive hb z.2
    refine ⟨hg, ?_⟩
    intro t ht
    exact (hz ⟨b,hg⟩).mp hb ⟨t,C.transitive ht hg⟩ ht
  · rintro ⟨hg, hba⟩
    exact (hz ⟨b,hg⟩).mpr (fun _ ht ↦ hba ht)

/-- A predicate can be used on a candidate bound only when it is represented
there by a single internal membership formula with finitely many ground
parameters. No ambient subset closure is used. -/
def DefinableOn (C : CodedGround P) (E : ZFSet.{u}) (R : ZFSet.{u} → Prop) : Prop :=
  ∃ (n : ℕ) (φ : Formula (n+1)) (ρ : Fin n → GroundType C),
    ∀ z : GroundType C, z.1 ∈ E → (R z.1 ↔ realize GroundMem φ (extend z ρ))

/-- Apply internal Separation to one genuinely internally definable
predicate, producing the exact ambient filter of the ground bound. -/
theorem sep_ground_of_definable (C : CodedGround P) (M : GroundModelZF C)
    {E : ZFSet.{u}} {R : ZFSet.{u} → Prop} (hE : E ∈ C.ground)
    (definable : DefinableOn C E R) : E.sep R ∈ C.ground := by
  obtain ⟨n, φ, ρ, hφ⟩ := definable
  have hh := (ZFSyntax.realize_allClose GroundMem _).mp (M _ (.separation φ)) ρ
  obtain ⟨b, hb⟩ := (ZFSyntax.realize_axSeparation GroundMem φ ρ).mp hh ⟨E,hE⟩
  have he : b.1 = E.sep R := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep]
    constructor
    · intro hz
      let w : GroundType C := ⟨z, C.transitive hz b.2⟩
      obtain ⟨hw, hr⟩ := (hb w).mp hz
      exact ⟨hw, (hφ w hw).mpr hr⟩
    · rintro ⟨hz, hr⟩
      let w : GroundType C := ⟨z, C.transitive hz hE⟩
      exact (hb w).mpr ⟨hz, (hφ w hz).mp hr⟩
  exact he ▸ b.2

private theorem ground_ext (C : CodedGround P) (a b : GroundType C)
    (h : ∀ t : GroundType C, GroundMem t a ↔ GroundMem t b) : a.1 = b.1 := by
  apply ZFSet.ext
  intro t
  exact ⟨fun ht ↦ (h ⟨t, C.transitive ht a.2⟩).mp ht,
    fun ht ↦ (h ⟨t, C.transitive ht b.2⟩).mpr ht⟩

private theorem mem_underlying_singleton {C : CodedGround P} (t a : GroundType C) :
    t.1 ∈ ({a.1} : ZFSet.{u}) ↔ t = a :=
  ZFSet.mem_singleton.trans ⟨Subtype.ext, congrArg Subtype.val⟩

private theorem mem_underlying_pair {C : CodedGround P} (t a b : GroundType C) :
    t.1 ∈ ({a.1,b.1} : ZFSet.{u}) ↔ t = a ∨ t = b := by
  rw [ZFSet.mem_pair]
  constructor
  · rintro (h | h)
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)
  · rintro (h | h)
    · exact .inl (congrArg Subtype.val h)
    · exact .inr (congrArg Subtype.val h)

private def pairAt {n : ℕ} (z a b : Fin n) : Formula n :=
  .ex (.ex (.and
    (Axioms.all (Axioms.equiv (.mem 0 2) (.eq 0 a.succ.succ.succ)))
    (.and
      (Axioms.all (Axioms.equiv (.mem 0 1)
        (Axioms.disj (.eq 0 a.succ.succ.succ) (.eq 0 b.succ.succ.succ))))
      (Axioms.all (Axioms.equiv (.mem 0 z.succ.succ.succ)
        (Axioms.disj (.eq 0 2) (.eq 0 1)))))))

private theorem realize_pairAt {A : Type u} (R : A → A → Prop) {n : ℕ}
    (z a b : Fin n) (ρ : Fin n → A) :
    realize R (pairAt z a b) ρ ↔ ∃ r s,
      (∀ t, R t r ↔ t = ρ a) ∧
      (∀ t, R t s ↔ t = ρ a ∨ t = ρ b) ∧
      (∀ t, R t (ρ z) ↔ t = r ∨ t = s) := by
  simp only [pairAt, Axioms.realize_all, Axioms.realize_equiv, Axioms.realize_disj, realize]
  rfl

private theorem ground_realize_pairAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (z a b : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (pairAt z a b) ρ ↔ (ρ z).1 = ZFSet.pair (ρ a).1 (ρ b).1 := by
  rw [realize_pairAt]
  let t : GroundType C := ⟨{(ρ a).1}, singleton_ground C M (ρ a).2⟩
  let e : GroundType C := ⟨{(ρ a).1, (ρ b).1}, pair_ground C M (ρ a).2 (ρ b).2⟩
  constructor
  · rintro ⟨r, s, hr, hs, hz⟩
    let qe : GroundType C := ⟨{r.1,s.1}, pair_ground C M r.2 s.2⟩
    have hr' : r.1 = t.1 :=
      ground_ext C r t (fun x ↦ (hr x).trans (mem_underlying_singleton x (ρ a)).symm)
    have hs' : s.1 = e.1 :=
      ground_ext C s e (fun x ↦ (hs x).trans (mem_underlying_pair x (ρ a) (ρ b)).symm)
    have hz' : (ρ z).1 = qe.1 :=
      ground_ext C (ρ z) qe (fun x ↦ (hz x).trans (mem_underlying_pair x r s).symm)
    change (ρ z).1 = ({r.1,s.1} : ZFSet.{u}) at hz'
    rw [hr', hs'] at hz'
    exact hz'
  · intro he
    refine ⟨t, e, fun x ↦ mem_underlying_singleton x (ρ a),
      fun x ↦ mem_underlying_pair x (ρ a) (ρ b), ?_⟩
    intro x
    change x.1 ∈ (ρ z).1 ↔ x = t ∨ x = e
    rw [he]
    exact mem_underlying_pair x t e

private def prodFormula : Formula 3 :=
  .ex (.ex (.and (.mem 1 3) (.and (.mem 0 4) (pairAt 2 1 0))))

private def twoEnv {A : Type u} (a b : A) : Fin 2 → A :=
  extend a (extend b Axioms.emptyEnv)

private theorem ground_realize_prodFormula (C : CodedGround P) (M : GroundModelZF C)
    (z a b : GroundType C) :
    realize GroundMem prodFormula (extend z (twoEnv a b)) ↔ z.1 ∈ ZFSet.prod a.1 b.1 := by
  rw [ZFSet.mem_prod]
  change (∃ x y : GroundType C, GroundMem x a ∧ GroundMem y b ∧
    realize GroundMem (pairAt (2 : Fin 5) 1 0) (extend y (extend x (extend z (twoEnv a b))))) ↔ _
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    exact ⟨x.1, hx, y.1, hy, (ground_realize_pairAt C M 2 1 0 _).mp h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    let x' : GroundType C := ⟨x, C.transitive hx a.2⟩
    let y' : GroundType C := ⟨y, C.transitive hy b.2⟩
    exact ⟨x', y', hx, hy, (ground_realize_pairAt C M 2 1 0 _).mpr h⟩

/-- Cartesian products are derived from two internal power operations
and one genuinely internally definable Separation instance. -/
theorem prod_ground (C : CodedGround P) (M : GroundModelZF C)
    {a b : ZFSet.{u}} (ha : a ∈ C.ground) (hb : b ∈ C.ground) :
    ZFSet.prod a b ∈ C.ground := by
  let S := ZFSet.sUnion ({a,b} : ZFSet.{u})
  have hS : S ∈ C.ground := sUnion_ground C M (pair_ground C M ha hb)
  have haS : a ⊆ S := by
    intro x hx
    exact ZFSet.mem_sUnion.mpr ⟨a, ZFSet.mem_pair.mpr (.inl rfl), hx⟩
  have hbS : b ⊆ S := by
    intro y hy
    exact ZFSet.mem_sUnion.mpr ⟨b, ZFSet.mem_pair.mpr (.inr rfl), hy⟩
  obtain ⟨E₁, hE₁, h₁⟩ := internal_power_ground C M hS
  obtain ⟨E₂, hE₂, h₂⟩ := internal_power_ground C M hE₁
  have hBound : ZFSet.prod a b ⊆ E₂ := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hz
    have hxg := C.transitive hx ha
    have hyg := C.transitive hy hb
    have hg₁ := singleton_ground C M hxg
    have hg₂ := pair_ground C M hxg hyg
    have hk₁ : ({x} : ZFSet.{u}) ∈ E₁ := (h₁ _).mpr ⟨hg₁, by
      rintro t ht
      obtain rfl := ZFSet.mem_singleton.mp ht
      exact haS hx⟩
    have hk₂ : ({x,y} : ZFSet.{u}) ∈ E₁ := (h₁ _).mpr ⟨hg₂, by
      rintro t ht
      rcases ZFSet.mem_pair.mp ht with rfl | rfl
      · exact haS hx
      · exact hbS hy⟩
    exact (h₂ _).mpr ⟨pair_ground C M hg₁ hg₂, by
      rintro t ht
      rcases ZFSet.mem_pair.mp ht with rfl | rfl
      · exact hk₁
      · exact hk₂⟩
  have hD : DefinableOn C E₂ (fun z ↦ z ∈ ZFSet.prod a b) :=
    ⟨2, prodFormula, twoEnv ⟨a, ha⟩ ⟨b, hb⟩,
      fun z _ ↦ (ground_realize_prodFormula C M z ⟨a, ha⟩ ⟨b, hb⟩).symm⟩
  have hs := sep_ground_of_definable C M hE₂ hD
  have he : E₂.sep (fun z ↦ z ∈ ZFSet.prod a b) = ZFSet.prod a b := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sep]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hBound h, h⟩⟩
  exact he ▸ hs

section ForcingCut

variable [Preorder P] {G : Type v} [Group G] [MulAction G P]

/-- Syntax-only information about condition codes and successful decoding.
Decoder completeness concerns finite or infinite sets of correctly labelled
pairs whose child codes already decode; it concerns no forcing truth. -/
structure RootCoding (C : CodedGround P) where
  conditionSet : ZFSet.{u}
  conditionGround : conditionSet ∈ C.ground
  conditionMem : ∀ p, C.condCode p ∈ conditionSet
  conditionInjective : Function.Injective C.condCode
  decodeComplete : ∀ a ∈ C.ground,
    (∀ z ∈ a, ∃ p b y, z = ZFSet.pair (C.condCode p) b ∧ C.decode b = some y) →
    ∃ y, C.decode a = some y

omit [Preorder P] in
/-- The empty check name is admitted from ground Empty Set and syntax-only
decoder completeness. There is no assumption admitting all check names. -/
theorem empty_check_admitted (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (p₀ : P) : C.arena.admits (Name.check p₀ (∅ : ZFSet.{u})) := by
  have hEmpty := empty_ground C M
  obtain ⟨x,hx⟩ := D.decodeComplete ∅ hEmpty (fun z hz ↦ (ZFSet.notMem_empty z hz).elim)
  have he : x = Name.check p₀ (∅ : ZFSet.{u}) := by
    apply Name.eq_iff_entries.mpr
    ext ⟨p,y⟩
    constructor
    · intro h
      obtain ⟨b, hb, _⟩ := (C.decode_entries hx p y).mp h
      exact (ZFSet.notMem_empty _ hb).elim
    · intro h
      have hf : Name.check p₀ (∅ : ZFSet.{u}) =
          Name.mk (RawName.check p₀ (∅ : PSet.{u})) := Name.check_mk p₀ _
      rw [hf, Name.entries_mk] at h
      rw [PSet.empty_def] at h
      obtain ⟨i, _⟩ := h
      exact i.elim
  exact ⟨∅, hEmpty, he ▸ hx⟩

omit [Preorder P] in
/-- The top-labelled Pairing name is obtained from ordinary ground Pairing
and Cartesian product, plus the exact decoder. -/
theorem pairSetName_admitted (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (p₀ : P) {x y : Name P}
    (hx : C.arena.admits x) (hy : C.arena.admits y) :
    C.arena.admits (UniformSupportChoice.ActualNameBridge.pairSetName p₀ x y) := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  let K := ZFSet.prod ({C.condCode p₀} : ZFSet.{u}) ({a,b} : ZFSet.{u})
  have htop : C.condCode p₀ ∈ C.ground := C.transitive (D.conditionMem p₀) D.conditionGround
  have hK : K ∈ C.ground :=
    prod_ground C M (singleton_ground C M htop) (pair_ground C M ha hb)
  have hValid : ∀ z ∈ K, ∃ p c w,
      z = ZFSet.pair (C.condCode p) c ∧ C.decode c = some w := by
    intro z hz
    obtain ⟨q, hq, c, hc, he⟩ := ZFSet.mem_prod.mp hz
    have hq' := ZFSet.mem_singleton.mp hq
    rcases ZFSet.mem_pair.mp hc with hca | hcb
    · exact ⟨p₀, a, x, hq' ▸ hca ▸ he, hax⟩
    · exact ⟨p₀, b, y, hq' ▸ hcb ▸ he, hby⟩
  obtain ⟨z, hz⟩ := D.decodeComplete K hK hValid
  have hRoot (p : P) (w : Name P) :
      (p,w) ∈ z.entries ↔ p = p₀ ∧ (w = x ∨ w = y) := by
    constructor
    · intro hw
      obtain ⟨c, hc, hcw⟩ := (C.decode_entries hz p w).mp hw
      obtain ⟨q, hq, c', hc', he⟩ := ZFSet.mem_prod.mp hc
      obtain ⟨hp, hcc'⟩ := ZFSet.pair_inj.mp he
      have hp' : p = p₀ := D.conditionInjective (hp.trans (ZFSet.mem_singleton.mp hq))
      subst c
      refine ⟨hp', ?_⟩
      rcases ZFSet.mem_pair.mp hc' with rfl | rfl
      · exact .inl (Option.some.inj (hcw.symm.trans hax))
      · exact .inr (Option.some.inj (hcw.symm.trans hby))
    · rintro ⟨hp, hw | hw⟩
      · subst p
        subst w
        exact (C.decode_entries hz p₀ x).mpr ⟨a,
          ZFSet.mem_prod.mpr ⟨_, ZFSet.mem_singleton.mpr rfl, _,
            ZFSet.mem_pair.mpr (.inl rfl), rfl⟩, hax⟩
      · subst p
        subst w
        exact (C.decode_entries hz p₀ y).mpr ⟨b,
          ZFSet.mem_prod.mpr ⟨_, ZFSet.mem_singleton.mpr rfl, _,
            ZFSet.mem_pair.mpr (.inr rfl), rfl⟩, hby⟩
  have he : z = UniformSupportChoice.ActualNameBridge.pairSetName p₀ x y := by
    apply Name.eq_iff_entries.mpr
    ext ⟨p,w⟩
    rw [hRoot, UniformSupportChoice.ActualNameBridge.pairSetName, Name.entries_ofEntries]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, and_or_left]
  exact ⟨K, hK, he ▸ hz⟩

/-- The exact formula-defined cut on candidate root-pair codes. -/
def CutPredicate (C : CodedGround P) (W : Set (Name P)) {n}
    (φ : FirstOrder.Formula (n+1)) (ρ : Fin n → Name P) (x : Name P) :
    ZFSet.{u} → Prop :=
  fun z ↦ ∃ (p : P) (b : ZFSet.{u}) (y : Name P),
    z = ZFSet.pair (C.condCode p) b ∧ C.decode b = some y ∧
      ∃ r, (r, y) ∈ Name.entries x ∧ p ≤ r ∧ FirstOrder.Forces W φ p (Fin.cons y ρ)

/-- Exact definability needed from the *ground* forcing calculus: the
ambient cut agrees on its one ground code bound with an internal formula
using ground parameters. This does not request arbitrary external predicate
comprehension or any satisfaction in the evaluated W. -/
def ForcingCutDefinable (C : CodedGround P) (D : RootCoding C) (S : Set (Subgroup G)) : Prop :=
  ∀ {n} (φ : FirstOrder.Formula (n+1)) (ρ : Fin n → Name P) (x : Name P),
    FirstOrder.EnvIn (admittedHS C.arena S) ρ → x ∈ admittedHS C.arena S →
    ∀ a ∈ C.ground, C.decode a = some x →
    DefinableOn C (PowerNames.codeBound D.conditionSet a)
      (CutPredicate C (admittedHS C.arena S) φ ρ x)

/-- Discharge GroundSeparation from ordinary ground ZF and the precise
internal definability of its candidate cut. Pair codes are filtered inside
one actual ground bound and decoded once; arbitrary ambient codes are
never admitted. -/
theorem groundSeparation_of_coded_cut (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (S : Set (Subgroup G))
    (forceDef : ForcingCutDefinable C D S) : GroundSeparation C.arena S := by
  intro n φ ρ x hρ hx
  let W := admittedHS C.arena S
  obtain ⟨a, ha, hax⟩ := hx.1
  let E := PowerNames.codeBound D.conditionSet a
  let R := CutPredicate C W φ ρ x
  have hE : E ∈ C.ground :=
    prod_ground C M D.conditionGround (sUnion_ground C M (sUnion_ground C M ha))
  let output := E.sep R
  have ho : output ∈ C.ground := sep_ground_of_definable C M hE (forceDef φ ρ x hρ hx a ha hax)
  have hValid : ∀ z ∈ output, ∃ p b y, z = ZFSet.pair (C.condCode p) b ∧ C.decode b = some y := by
    intro z hz
    obtain ⟨p, b, y, hp, hb, _⟩ := (ZFSet.mem_sep.mp hz).2
    exact ⟨p, b, y, hp, hb⟩
  obtain ⟨y, hy⟩ := D.decodeComplete output ho hValid
  have he : y = separationName W φ ρ x := by
    apply Name.eq_iff_entries.mpr
    ext ⟨p, z⟩
    rw [mem_entries_separationName]
    constructor
    · intro hz
      obtain ⟨b, hb, hbz⟩ := (C.decode_entries hy p z).mp hz
      obtain ⟨q, c, w, hpair, hcw, r, hwr, hqr, hforce⟩ := (ZFSet.mem_sep.mp hb).2
      obtain ⟨hpq, hbc⟩ := ZFSet.pair_inj.mp hpair
      have eqp : p = q := D.conditionInjective hpq
      subst q
      subst c
      have eqz : z = w := Option.some.inj (hbz.symm.trans hcw)
      subst w
      exact ⟨r, hwr, hqr, hforce⟩
    · rintro ⟨r, hz, hpr, hf⟩
      obtain ⟨b, hb, hdec⟩ := (C.decode_entries hax r z).mp hz
      have hbBound : ZFSet.pair (C.condCode p) b ∈ E :=
        ZFSet.mem_prod.mpr ⟨C.condCode p, D.conditionMem p, b,
          PowerNames.pairRight_mem_doubleUnion hb, rfl⟩
      have hbCut : ZFSet.pair (C.condCode p) b ∈ output :=
        ZFSet.mem_sep.mpr ⟨hbBound, p, b, z, rfl, hdec, r, hz, hpr, hf⟩
      exact (C.decode_entries hy p z).mpr ⟨b, hbCut, hdec⟩
  exact ⟨output, ho, he ▸ hy⟩

/-- The Power Set code operations reduce to ground ZF, basic syntax coding,
and internal definability of a specific bounded HS-candidate predicate. -/
def powerOps_of_groundZF (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (H : ℕ → Subgroup G) (exactCode : PowerNames.NoJunk C)
    (candidateDef : ∀ x e, C.arena.admits x → e ∈ C.ground →
      DefinableOn C e (PowerNames.CodedCandidate C H x)) :
    PowerNames.GroundPowerOps C H where
  exactCode := exactCode
  conditionInjective := D.conditionInjective
  conditionSet := D.conditionSet
  conditionGround := D.conditionGround
  conditionMem := D.conditionMem
  pairGround := pair_ground C M
  unionGround := sUnion_ground C M
  prodGround := prod_ground C M
  groundPower := fun _ ha ↦ internal_power_ground C M ha
  boundedSep := fun x e hx he ↦ sep_ground_of_definable C M he (candidateDef x e hx he)
  decodeComplete := D.decodeComplete

end ForcingCut

#print axioms empty_ground
#print axioms empty_check_admitted
#print axioms pairSetName_admitted
#print axioms pair_ground
#print axioms sUnion_ground
#print axioms internal_power_ground
#print axioms sep_ground_of_definable
#print axioms prod_ground
#print axioms groundSeparation_of_coded_cut
#print axioms powerOps_of_groundZF

end KYGroundModel.GroundDischarge
