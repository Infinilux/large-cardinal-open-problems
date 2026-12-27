import KYGroundCodeDischarge

/-! Ground-code reachability by well-founded certificates. Such a certificate
cannot assert a spurious infinite upward search: at each step its auxiliary
rank set strictly decreases in ambient membership. Every finite path has a
certificate built from finite ground pairing and union. -/

namespace KYGroundModel.GroundHS

open KYForcingNames
open GroundDischarge
open scoped Classical

universe u v
variable {P : Type u}

/-- An immediate child code is recorded by some condition code at the root. -/
def CodeChild (C : CodedGround P) (parent child : ZFSet.{u}) : Prop :=
  ∃ p : P, ZFSet.pair (C.condCode p) child ∈ parent

abbrev CodeReach (C : CodedGround P) := Relation.ReflTransGen (CodeChild C)

/-- Ranked reachability certificates need not be finite. Foundation on the
auxiliary ranks guarantees that every certified token has a finite root path. -/
def RankedCertificate (C : CodedGround P) (root T : ZFSet.{u}) : Prop :=
  ∀ x t : ZFSet.{u}, ZFSet.pair x t ∈ T →
    x = root ∨ ∃ y s : ZFSet.{u}, s ∈ t ∧ ZFSet.pair y s ∈ T ∧ CodeChild C y x

theorem certificate_sound (C : CodedGround P) {root T : ZFSet.{u}}
    (hT : RankedCertificate C root T) (t : ZFSet.{u}) :
    ∀ x, ZFSet.pair x t ∈ T → CodeReach C root x := by
  induction t using ZFSet.mem_wf.induction with
  | h t ih =>
    intro x h
    rcases hT x t h with rfl | ⟨y, s, hs, hys, hyx⟩
    · exact .refl
    · exact (ih s hs y hys).tail hyx

private theorem kpair_ground (C : CodedGround P) (M : GroundModelZF C)
    {a b : ZFSet.{u}} (ha : a ∈ C.ground) (hb : b ∈ C.ground) :
    ZFSet.pair a b ∈ C.ground :=
  pair_ground C M (singleton_ground C M ha) (pair_ground C M ha hb)

/-- Both components of a Kuratowski pair in a transitive ground are ground. -/
theorem pair_components_ground (C : CodedGround P) {a b z : ZFSet.{u}}
    (hz : z ∈ C.ground) (h : ZFSet.pair a b ∈ z) : a ∈ C.ground ∧ b ∈ C.ground := by
  have hp := C.transitive h hz
  have hab : ({a,b} : ZFSet.{u}) ∈ ZFSet.pair a b := ZFSet.mem_pair.mpr (.inr rfl)
  have hg := C.transitive hab hp
  exact ⟨C.transitive (ZFSet.mem_pair.mpr (.inl rfl)) hg,
    C.transitive (ZFSet.mem_pair.mpr (.inr rfl)) hg⟩

/-- A finite path from a ground root has a certificate in the ground.
Only finite adjunctions are used; no external countable closure is needed. -/
theorem certificate_of_reach (C : CodedGround P) (M : GroundModelZF C)
    {root x : ZFSet.{u}} (hr : root ∈ C.ground) (hx : CodeReach C root x) :
    ∃ T ∈ C.ground, ∃ t ∈ C.ground, ZFSet.pair x t ∈ T ∧ RankedCertificate C root T := by
  induction hx with
  | refl =>
    have ht := empty_ground C M
    let a := ZFSet.pair root (∅ : ZFSet.{u})
    have ha := kpair_ground C M hr ht
    refine ⟨{a}, singleton_ground C M ha, ∅, ht, ZFSet.mem_singleton.mpr rfl, ?_⟩
    intro y t hy
    have he : ZFSet.pair y t = ZFSet.pair root ∅ := ZFSet.mem_singleton.mp hy
    exact .inl (ZFSet.pair_inj.mp he).1
  | @tail y z _ hyz ih =>
    obtain ⟨T, hT, t, ht, hyt, cert⟩ := ih
    have hy := (pair_components_ground C hT hyt).1
    obtain ⟨p, hp⟩ := hyz
    have hz := (pair_components_ground C hy hp).2
    let s : ZFSet.{u} := {t}
    have hs : s ∈ C.ground := singleton_ground C M ht
    let a := ZFSet.pair z s
    let U := ZFSet.sUnion ({T, ({a} : ZFSet.{u})} : ZFSet.{u})
    have ha : a ∈ C.ground := kpair_ground C M hz hs
    have hU : U ∈ C.ground := sUnion_ground C M (pair_ground C M hT (singleton_ground C M ha))
    have old (w : ZFSet.{u}) (hw : w ∈ T) : w ∈ U :=
      ZFSet.mem_sUnion.mpr ⟨T, ZFSet.mem_pair.mpr (.inl rfl), hw⟩
    refine ⟨U, hU, s, hs, ?_, ?_⟩
    · exact ZFSet.mem_sUnion.mpr ⟨{a}, ZFSet.mem_pair.mpr (.inr rfl), ZFSet.mem_singleton.mpr rfl⟩
    · intro b q hbq
      obtain ⟨V, hV, hw⟩ := ZFSet.mem_sUnion.mp hbq
      rcases ZFSet.mem_pair.mp hV with hVT | hVa
      · rw [hVT] at hw
        rcases cert b q hw with h | ⟨v, r, hr, hvr, hvb⟩
        · exact .inl h
        · exact .inr ⟨v, r, hr, old _ hvr, hvb⟩
      · rw [hVa] at hw
        have he : ZFSet.pair b q = ZFSet.pair z s := ZFSet.mem_singleton.mp hw
        obtain ⟨hbz, hqs⟩ := ZFSet.pair_inj.mp he
        subst b
        subst q
        exact .inr ⟨y, t, ZFSet.mem_singleton.mpr rfl, old _ hyt, p, hp⟩

/-- The successful decoder maps a code edge to a name edge and recovers
children; no junk is required so extra code pairs cannot create false edges. -/
theorem codeChild_decode (C : CodedGround P) (exactCode : PowerNames.NoJunk C)
    {a b : ZFSet.{u}} {x : Name P} (ha : C.decode a = some x) (hb : CodeChild C a b) :
    ∃ y, C.decode b = some y ∧ Name.Child y x := by
  obtain ⟨p, hp⟩ := hb
  obtain ⟨q, c, y, he, hy⟩ := exactCode ha _ hp
  have h : b = c := (ZFSet.pair_inj.mp he).2
  subst c
  exact ⟨y, hy, p, (C.decode_entries ha p y).mpr ⟨b, hp, hy⟩⟩

theorem nameChild_code (C : CodedGround P)
    {a : ZFSet.{u}} {x y : Name P} (ha : C.decode a = some x) (hy : Name.Child y x) :
    ∃ b, C.decode b = some y ∧ CodeChild C a b := by
  obtain ⟨p, hp⟩ := hy
  obtain ⟨b, hb, hdec⟩ := (C.decode_entries ha p y).mp hp
  exact ⟨b, hdec, p, hb⟩

/-- Every code descendant of a successful root code is a successful code
for a constituent name. -/
theorem reach_decode (C : CodedGround P) (exactCode : PowerNames.NoJunk C)
    {a b : ZFSet.{u}} {x : Name P} (ha : C.decode a = some x) (h : CodeReach C a b) :
    ∃ y, C.decode b = some y ∧ Relation.ReflTransGen (fun parent child ↦ Name.Child child parent) x y := by
  induction h with
  | refl => exact ⟨x, ha, .refl⟩
  | tail _ hxy ih =>
    obtain ⟨z, hz, hr⟩ := ih
    obtain ⟨y, hy, hzy⟩ := codeChild_decode C exactCode hz hxy
    exact ⟨y, hy, hr.tail hzy⟩

/-- Conversely every descendant name has a code reachable from the chosen
original root code; uniqueness of codes is not assumed here. -/
theorem reach_code (C : CodedGround P) {a : ZFSet.{u}} {x y : Name P}
    (ha : C.decode a = some x)
    (h : Relation.ReflTransGen (fun parent child ↦ Name.Child child parent) x y) :
    ∃ b, C.decode b = some y ∧ CodeReach C a b := by
  induction h with
  | refl => exact ⟨a, ha, .refl⟩
  | tail _ hxy ih =>
    obtain ⟨d, hd, hr⟩ := ih
    obtain ⟨b, hb, hdb⟩ := nameChild_code C hd hxy
    exact ⟨b, hb, hr.tail hdb⟩

theorem reach_ground (C : CodedGround P) {a b : ZFSet.{u}} (ha : a ∈ C.ground)
    (h : CodeReach C a b) : b ∈ C.ground := by
  induction h with
  | refl => exact ha
  | tail _ hc ih =>
    obtain ⟨p, hp⟩ := hc
    exact (pair_components_ground C ih hp).2

variable {G : Type v} [Group G] [MulAction G P]

private abbrev NameReach :=
  Relation.ReflTransGen (fun parent child : Name P ↦ Name.Child child parent)

private theorem hs_iff_descendants (S : Set (Subgroup G)) (x : Name P) :
    Name.HS S x ↔ ∀ y, NameReach x y → Name.Symmetric S y := by
  constructor
  · intro hx y h
    have hy : Name.HS S y := by
      induction h with
      | refl => exact hx
      | tail _ hzy ih => exact ((Name.hs_iff _ _).mp ih).2 _ hzy
    exact ((Name.hs_iff _ _).mp hy).1
  · induction x using Name.child_wf.induction with
    | h x ih =>
      intro h
      refine (Name.hs_iff _ _).mpr ⟨h x .refl, ?_⟩
      intro y hy
      exact ih y hy (fun z hr ↦ h z ((show NameReach x y from Relation.ReflTransGen.single hy).trans hr))

/-- Checking the actual stabilizer only on the correctly decoded code
descendants is equivalent to the ambient hereditary symmetry predicate. -/
theorem hs_iff_code_descendants (C : CodedGround P) (exactCode : PowerNames.NoJunk C)
    (S : Set (Subgroup G)) {a : ZFSet.{u}} {x : Name P} (ha : C.decode a = some x) :
    Name.HS S x ↔ ∀ b y, CodeReach C a b → C.decode b = some y → Name.Symmetric S y := by
  rw [hs_iff_descendants]
  constructor
  · intro h b y hreach hy
    obtain ⟨z, hz, hr⟩ := reach_decode C exactCode ha hreach
    exact Option.some.inj (hz.symm.trans hy) ▸ h z hr
  · intro h y hy
    obtain ⟨b, hb, hr⟩ := reach_code C ha hy
    exact h b y hr hb

#print axioms certificate_sound
#print axioms certificate_of_reach
#print axioms reach_decode
#print axioms reach_code
#print axioms hs_iff_code_descendants

end KYGroundModel.GroundHS
