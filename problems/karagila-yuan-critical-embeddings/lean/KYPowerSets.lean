import KYSeparation

/-! # A single ground set bound for the Power Set name

The ambient power set of a ground object is never substituted for the
ground power set. Candidate codes lie in one actual ground set, and
ground separation selects the supported names from the ground subsets of
that bound. The only semantic input for coverage is the normalized
separation name for membership, with inherited root entries. -/

namespace KYGroundModel.PowerNames
open KYForcingNames
open scoped Classical

universe u v

variable {P : Type u} {G : Type v} [Group G] [MulAction G P]

/-- Every member of a successful code really is a condition/subname pair.
The entry equation of CodedGround already supplies the opposite direction. -/
def NoJunk (C : CodedGround P) : Prop :=
  ∀ {a n}, C.decode a = some n → ∀ z ∈ a,
    ∃ p b m, z = ZFSet.pair (C.condCode p) b ∧ C.decode b = some m

theorem pairRight_mem_doubleUnion {p b a : ZFSet.{u}} (h : ZFSet.pair p b ∈ a) :
    b ∈ ZFSet.sUnion (ZFSet.sUnion a) := by
  refine ZFSet.mem_sUnion.mpr ⟨({p,b} : ZFSet), ?_, ZFSet.mem_pair.mpr (Or.inr rfl)⟩
  exact ZFSet.mem_sUnion.mpr ⟨ZFSet.pair p b,h,ZFSet.mem_pair.mpr (Or.inr rfl)⟩

theorem pairRight_descends {p b a : ZFSet.{u}} (h : ZFSet.pair p b ∈ a) :
    Relation.TransGen (fun x y : ZFSet.{u} => x ∈ y) b a :=
  .tail (.tail (.single (show b ∈ ({p,b} : ZFSet) from ZFSet.mem_pair.mpr (Or.inr rfl)))
    (show ({p,b} : ZFSet) ∈ ZFSet.pair p b from ZFSet.mem_pair.mpr (Or.inr rfl))) h

/-- Faithful decoding is deduced by induction, rather than assumed.
Given two successful codes for the same extensional name, match their
condition/subname pairs and invoke induction on the subname codes. -/
theorem decode_unique (C : CodedGround P) (exactCode : NoJunk C) (a : ZFSet.{u}) :
    ∀ b n, C.decode a = some n → C.decode b = some n → a = b := by
  induction a using ZFSet.mem_wf.transGen.induction with
  | h a ih =>
    intro b n ha hb
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨p,c,m,rfl,hc⟩ := exactCode ha z hz
      have hm := (C.decode_entries ha p m).mpr ⟨c,hz,hc⟩
      obtain ⟨d,hd,hdec⟩ := (C.decode_entries hb p m).mp hm
      have he := ih c (pairRight_descends hz) d m hc hdec
      rwa [he]
    · intro hz
      obtain ⟨p,d,m,rfl,hd⟩ := exactCode hb z hz
      have hm := (C.decode_entries hb p m).mpr ⟨d,hz,hd⟩
      obtain ⟨c,hc,hdec⟩ := (C.decode_entries ha p m).mp hm
      have he := ih c (pairRight_descends hc) d m hdec hd
      rwa [← he]

variable [Preorder P]

/-- Every root entry of y uses an immediate constituent of x, at a
strengthening of its original condition. -/
def RootBounded (x y : Name P) : Prop :=
  ∀ {p n}, (p,n) ∈ Name.entries y →
    ∃ q, (q,n) ∈ Name.entries x ∧ p ≤ q

def codeBound (conditionSet : ZFSet.{u}) (parentCode : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.prod conditionSet (ZFSet.sUnion (ZFSet.sUnion parentCode))

theorem decoded_rootBounded_subset (C : CodedGround P) (exactCode : NoJunk C)
    {a b : ZFSet.{u}} {x y : Name P} (ha : C.decode a = some x) (hb : C.decode b = some y)
    (conditionSet : ZFSet.{u}) (hCond : ∀ p, C.condCode p ∈ conditionSet)
    (hBound : RootBounded x y) : b ⊆ codeBound conditionSet a := by
  intro z hz
  obtain ⟨p,c,n,rfl,hc⟩ := exactCode hb z hz
  obtain ⟨q,hq,_⟩ := hBound ((C.decode_entries hb p n).mpr ⟨c,hz,hc⟩)
  obtain ⟨d,hd,hdecode⟩ := (C.decode_entries ha q n).mp hq
  have he := decode_unique C exactCode c d n hc hdecode
  apply ZFSet.mem_prod.mpr
  exact ⟨C.condCode p,hCond p,c,he.symm ▸ pairRight_mem_doubleUnion hd,rfl⟩

theorem rooted_value_subset {x y : Name P} {F : Set P} (h : RootBounded x y)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F) :
    Name.val F y ⊆ Name.val F x := by
  intro z hz
  obtain ⟨p,hp,n,hn,hv⟩ := (Name.mem_val_iff F y z).mp hz
  obtain ⟨q,hq,hpq⟩ := h hn
  exact (Name.mem_val_iff F x z).mpr ⟨q,up hp hpq,n,hq,hv⟩

theorem rootBounded_smul
    (order : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (g : G) {x y : Name P} (h : RootBounded x y) :
    RootBounded (g • x) (g • y) := by
  intro p n hn
  rw [Name.entries_smul] at hn
  obtain ⟨⟨q,m⟩,hm,he⟩ := hn
  obtain ⟨r,hr,hqr⟩ := h hm
  have hp : g • q = p := congrArg Prod.fst he
  have hn' : g • m = n := congrArg Prod.snd he
  refine ⟨g • r,?_,hp ▸ (order g q r).mpr hqr⟩
  rw [Name.entries_smul]
  exact ⟨(r,m),hr,Prod.ext rfl hn'⟩

def Candidate (C : CodedGround P) (H : ℕ → Subgroup G) (x y : Name P) : Prop :=
  y ∈ admittedHS C.arena (Generated H) ∧ RootBounded x y

theorem candidate_smul_iff (C : CodedGround P) (H : ℕ → Subgroup G)
    (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, C.arena.admits x → C.arena.admits (g • x))
    (order : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (g : G) {x y : Name P} (hx : g • x = x) :
    Candidate C H x (g • y) ↔ Candidate C H x y := by
  constructor
  · intro h
    refine ⟨(admittedHS_generated_smul_iff C.arena H normal groundAction g y).mp h.1,?_⟩
    have hx' : g⁻¹ • x = x := by
      simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) hx.symm
    have hr : RootBounded (g⁻¹ • x) (g⁻¹ • (g • y)) := rootBounded_smul order g⁻¹ h.2
    rw [hx',inv_smul_smul] at hr
    intro p n hn
    exact hr hn
  · intro h
    refine ⟨(admittedHS_generated_smul_iff C.arena H normal groundAction g y).mpr h.1,?_⟩
    have hr : RootBounded (g • x) (g • y) := rootBounded_smul order g h.2
    rw [hx] at hr
    intro p n hn
    exact hr hn

def CodedCandidate (C : CodedGround P) (H : ℕ → Subgroup G) (x : Name P)
    (b : ZFSet.{u}) : Prop :=
  ∃ y, C.decode b = some y ∧ Name.HS (Generated H) y ∧ RootBounded x y

/-- Inputs about the *ground*, not about closure of the evaluated model.
The Separation operation is only for the displayed bounded predicate, not
for all ambient predicates. Decoder completeness applies to a set of
encoded condition/name pairs whose child codes all already decode. -/
structure GroundPowerOps (C : CodedGround P) (H : ℕ → Subgroup G) where
  exactCode : NoJunk C
  conditionInjective : Function.Injective C.condCode
  conditionSet : ZFSet.{u}
  conditionGround : conditionSet ∈ C.ground
  conditionMem : ∀ p, C.condCode p ∈ conditionSet
  pairGround : ∀ {a b : ZFSet.{u}}, a ∈ C.ground → b ∈ C.ground → ({a,b} : ZFSet.{u}) ∈ C.ground
  unionGround : ∀ {a}, a ∈ C.ground → ZFSet.sUnion a ∈ C.ground
  prodGround : ∀ {a b}, a ∈ C.ground → b ∈ C.ground → ZFSet.prod a b ∈ C.ground
  groundPower : ∀ a, a ∈ C.ground →
    ∃ e ∈ C.ground, ∀ b, b ∈ e ↔ b ∈ C.ground ∧ b ⊆ a
  boundedSep : ∀ x e, C.arena.admits x → e ∈ C.ground →
    e.sep (CodedCandidate C H x) ∈ C.ground
  decodeComplete : ∀ a ∈ C.ground,
    (∀ z ∈ a, ∃ p b m, z = ZFSet.pair (C.condCode p) b ∧ C.decode b = some m) →
    ∃ n, C.decode a = some n

#print axioms decode_unique
#print axioms decoded_rootBounded_subset

/-- Construct the actual top-labelled root in the ground: first form the
ground powerset of one bound, separate the normalized HS candidates, then
take the product of their codes with the singleton top condition. -/
theorem coded_power_root (C : CodedGround P) (H : ℕ → Subgroup G)
    (D : GroundPowerOps C H) (p₀ : P) {x : Name P} (hx : C.arena.admits x) :
    ∃ z, C.arena.admits z ∧ ∀ p y, (p,y) ∈ Name.entries z ↔ p = p₀ ∧ Candidate C H x y := by
  obtain ⟨a,ha,hd⟩ := hx
  let B := codeBound D.conditionSet a
  have hB : B ∈ C.ground := D.prodGround D.conditionGround (D.unionGround (D.unionGround ha))
  obtain ⟨E,hE,hE_mem⟩ := D.groundPower B hB
  let T := E.sep (CodedCandidate C H x)
  have hT : T ∈ C.ground := D.boundedSep x E ⟨a,ha,hd⟩ hE
  have hSingleton : ({C.condCode p₀} : ZFSet.{u}) ∈ C.ground := by
    have hc : C.condCode p₀ ∈ C.ground := C.transitive (D.conditionMem p₀) D.conditionGround
    have hg := D.pairGround hc hc
    have he : ({C.condCode p₀,C.condCode p₀} : ZFSet.{u}) = {C.condCode p₀} := by
      apply ZFSet.ext
      intro z
      simp only [ZFSet.mem_pair,ZFSet.mem_singleton,or_self]
    exact he ▸ hg
  let K := ZFSet.prod ({C.condCode p₀} : ZFSet.{u}) T
  have hK : K ∈ C.ground := D.prodGround hSingleton hT
  have hExact : ∀ w ∈ K, ∃ p b y,
      w = ZFSet.pair (C.condCode p) b ∧ C.decode b = some y := by
    intro w hw
    obtain ⟨c,hc,b,hb,he⟩ := ZFSet.mem_prod.mp hw
    have hc' := ZFSet.mem_singleton.mp hc
    obtain ⟨_,y,hy,_,_⟩ := ZFSet.mem_sep.mp hb
    exact ⟨p₀,b,y,hc' ▸ he,hy⟩
  obtain ⟨z,hz⟩ := D.decodeComplete K hK hExact
  refine ⟨z,⟨K,hK,hz⟩,?_⟩
  intro p y
  constructor
  · intro h
    obtain ⟨b,hb,hy⟩ := (C.decode_entries hz p y).mp h
    obtain ⟨c,hc,b',hb',he⟩ := ZFSet.mem_prod.mp hb
    obtain ⟨hpc,hbb'⟩ := ZFSet.pair_inj.mp he
    subst b'
    have hp := D.conditionInjective (hpc.trans (ZFSet.mem_singleton.mp hc))
    obtain ⟨hEb,n,hn,hhs,hr⟩ := ZFSet.mem_sep.mp hb'
    have hyn : y = n := Option.some.inj (hy.symm.trans hn)
    subst n
    exact ⟨hp,⟨⟨b,(hE_mem b).mp hEb |>.1,hy⟩,hhs⟩,hr⟩
  · rintro ⟨hp,⟨⟨b,hb,hy⟩,hhs⟩,hr⟩
    subst p
    have hBound := decoded_rootBounded_subset C D.exactCode hd hy D.conditionSet D.conditionMem hr
    have hbE := (hE_mem b).mpr ⟨hb,hBound⟩
    have hbT : b ∈ T := ZFSet.mem_sep.mpr ⟨hbE,y,hy,hhs,hr⟩
    exact (C.decode_entries hz p₀ y).mpr ⟨b,
      ZFSet.mem_prod.mpr ⟨C.condCode p₀,ZFSet.mem_singleton.mpr rfl,b,hbT,rfl⟩,hy⟩

theorem power_root_hs (C : CodedGround P) (H : ℕ → Subgroup G)
    (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, C.arena.admits x → C.arena.admits (g • x))
    (order : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (p₀ : P) (hTop : ∀ g : G, g • p₀ = p₀)
    {x z : Name P} (hx : Name.HS (Generated H) x)
    (hz : ∀ p y, (p,y) ∈ Name.entries z ↔ p = p₀ ∧ Candidate C H x y) :
    Name.HS (Generated H) z := by
  obtain ⟨n,hn⟩ := symmetric_iff.mp ((Name.hs_iff _ _).mp hx).1
  refine (Name.hs_iff _ _).mpr ⟨symmetric_iff.mpr ⟨n,?_⟩,?_⟩
  · intro g hg
    have hFix := hn g hg
    have hFix' : g⁻¹ • x = x := by
      simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) hFix.symm
    apply Name.eq_iff_entries.mpr
    rw [Name.entries_smul]
    ext a
    rcases a with ⟨p,y⟩
    constructor
    · rintro ⟨⟨r,t⟩,ht,hEq⟩
      obtain ⟨hTop',hCan⟩ := (hz r t).mp ht
      have hp : g • r = p := congrArg Prod.fst hEq
      have hy : g • t = y := congrArg Prod.snd hEq
      subst r
      subst y
      exact (hz _ _).mpr ⟨hp.symm.trans (hTop g),
        (candidate_smul_iff C H normal groundAction order g hFix).mpr hCan⟩
    · intro h
      obtain ⟨hp,hCan⟩ := (hz p y).mp h
      subst p
      refine ⟨(g⁻¹ • p₀,g⁻¹ • y), (hz _ _).mpr ⟨hTop g⁻¹,
        (candidate_smul_iff C H normal groundAction order g⁻¹ hFix').mpr hCan⟩,?_⟩
      exact Prod.ext (smul_inv_smul g p₀) (smul_inv_smul g y)
  · rintro y ⟨p,hy⟩
    exact ((hz p y).mp hy).2.1.2

theorem val_power_root (C : CodedGround P) (H : ℕ → Subgroup G)
    (F : Set P) (p₀ : P) (hF : p₀ ∈ F) {x z : Name P}
    (hz : ∀ p y, (p,y) ∈ Name.entries z ↔ p = p₀ ∧ Candidate C H x y) (a : ZFSet.{u}) :
    a ∈ Name.val F z ↔ ∃ y, Candidate C H x y ∧ Name.val F y = a := by
  constructor
  · intro h
    obtain ⟨p,_,y,hy,hv⟩ := (Name.mem_val_iff F z a).mp h
    exact ⟨y,((hz p y).mp hy).2,hv⟩
  · rintro ⟨y,hy,hv⟩
    exact (Name.mem_val_iff F z a).mpr ⟨p₀,hF,y,(hz p₀ y).mpr ⟨rfl,hy⟩,hv⟩

/-- Normalization supplied by the separation name for the formula z∈y.
Importantly it asserts both preserving the required value and inheriting
the root-entry bound of x. -/
def NormalizesSubsets (C : CodedGround P) (H : ℕ → Subgroup G) (F : Set P) : Prop :=
  ∀ x y : Name P, x ∈ admittedHS C.arena (Generated H) →
    y ∈ admittedHS C.arena (Generated H) → Name.val F y ⊆ Name.val F x →
    ∃ n, Candidate C H x n ∧ Name.val F n = Name.val F y

theorem powerset_internal (C : CodedGround P) (H : ℕ → Subgroup G)
    (D : GroundPowerOps C H)
    (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, C.arena.admits x → C.arena.admits (g • x))
    (order : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (F : Set P) (p₀ : P) (hTop : ∀ g : G, g • p₀ = p₀) (hF : p₀ ∈ F)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (normalize : NormalizesSubsets C H F)
    (a : WType C.arena (Generated H) F) :
    ∃ z, ∀ y, WMem y z ↔ ∀ i, WMem i y → WMem i a := by
  obtain ⟨x,hx,hhs,hval⟩ := a.property
  obtain ⟨z,hz,hroot⟩ := coded_power_root C H D p₀ hx
  have hs := power_root_hs C H normal groundAction order p₀ hTop hhs hroot
  refine ⟨⟨Name.val F z,⟨z,hz,hs,rfl⟩⟩,?_⟩
  intro y
  change y.val ∈ Name.val F z ↔ ∀ i : WType C.arena (Generated H) F, i.val ∈ y.val → i.val ∈ a.val
  constructor
  · intro h i hi
    obtain ⟨n,hn,hv⟩ := (val_power_root C H F p₀ hF hroot _).mp h
    exact hval ▸ rooted_value_subset hn.2 up (hv.symm ▸ hi)
  · intro h
    obtain ⟨n,hn,hHn,hvn⟩ := y.property
    have hsub : Name.val F n ⊆ Name.val F x := by
      intro i hi
      have hi' : i ∈ y.val := hvn ▸ hi
      exact hval.symm ▸ h ⟨i,transitive y.property hi'⟩ hi'
    obtain ⟨m,hm,hvm⟩ := normalize x n ⟨hx,hhs⟩ ⟨hn,hHn⟩ hsub
    exact (val_power_root C H F p₀ hF hroot _).mpr ⟨m,hm,hvm.trans hvn⟩

#print axioms coded_power_root
#print axioms power_root_hs
#print axioms powerset_internal

namespace Pure

open KaragilaYuan.InternalLos
open KYGroundModel.Axioms (all imp equiv disj emptyEnv realize_all realize_imp realize_equiv realize_disj)

def axPower : Formula 0 :=
  all (.ex (all (equiv (.mem 0 1) (all (imp (.mem 0 1) (.mem 0 3))))))

theorem realize_axPower {A : Type w} (R : A → A → Prop) :
    realize R axPower emptyEnv ↔
      ∀ a, ∃ z, ∀ y, R y z ↔ ∀ i, R i y → R i a := by
  simp only [axPower,realize_all,realize_imp,realize_equiv,realize]
  rfl

theorem power_in_W (C : CodedGround P) (H : ℕ → Subgroup G)
    (D : GroundPowerOps C H) (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, C.arena.admits x → C.arena.admits (g • x))
    (order : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (F : Set P) (p₀ : P) (hTop : ∀ g : G, g • p₀ = p₀) (hF : p₀ ∈ F)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (normalize : NormalizesSubsets C H F) :
    realize (WMem (V := C.arena) (S := Generated H) (F := F)) axPower emptyEnv :=
  (realize_axPower _).mpr (powerset_internal C H D normal groundAction order F p₀ hTop hF up normalize)

def axInfinity : Formula 0 :=
  .ex (.and (.ex (.and (.mem 0 1) (all (.not (.mem 0 1)))))
    (all (imp (.mem 0 1) (.ex (.and (.mem 0 2)
      (all (equiv (.mem 0 1) (disj (.eq 0 2) (.mem 0 2)))))))))

theorem realize_axInfinity {A : Type w} (R : A → A → Prop) :
    realize R axInfinity emptyEnv ↔ ∃ a, (∃ e, R e a ∧ ∀ x, ¬R x e) ∧
      ∀ x, R x a → ∃ y, R y a ∧ ∀ z, R z y ↔ z = x ∨ R z x := by
  simp only [axInfinity,realize_all,realize_imp,realize_equiv,realize_disj,realize]
  rfl

omit [Preorder P] in
/-- A genuinely admitted check omega suffices, not admission of all
ambient check names. Its members and successors lie in W by transitivity. -/
theorem infinity_in_W (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P) (p₀ : P)
    (hTop : ∀ g : G, g • p₀ = p₀) (hF : p₀ ∈ F)
    (hOmega : V.admits (Name.check p₀ ZFSet.omega.{u})) :
    realize (WMem (V := V) (S := Generated H) (F := F)) axInfinity emptyEnv := by
  apply (realize_axInfinity _).mpr
  have hw := of_admitted_check V H F p₀ hTop hF ZFSet.omega hOmega
  have hzero : (∅ : ZFSet.{u}) ∈ ZFSet.omega := ZFSet.omega_zero
  refine ⟨⟨ZFSet.omega,hw⟩,⟨⟨∅,transitive hw hzero⟩,hzero,fun x => ZFSet.notMem_empty x.val⟩,?_⟩
  intro x hx
  have hsucc : insert x.val x.val ∈ ZFSet.omega := ZFSet.omega_succ hx
  refine ⟨⟨insert x.val x.val,transitive hw hsucc⟩,hsucc,?_⟩
  intro z
  change z.val ∈ insert x.val x.val ↔ z = x ∨ z.val ∈ x.val
  rw [ZFSet.mem_insert_iff]
  constructor
  · rintro (hEq | hMem)
    · exact Or.inl (Subtype.ext hEq)
    · exact Or.inr hMem
  · rintro (hEq | hMem)
    · exact Or.inl (congrArg Subtype.val hEq)
    · exact Or.inr hMem

end Pure

#print axioms Pure.power_in_W
#print axioms Pure.infinity_in_W

section Generic

open KYForcingNames.Atomic (GenericOver)

/-- The needed normal form is exactly the previously verified Separation
name for the formula z∈y, not an additional model or genericity axiom. -/
theorem normalization_from_separation (C : CodedGround P) (H : ℕ → Subgroup G) (F : Set P)
    (hH : Antitone H) (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, C.arena.admits x → C.arena.admits (g • x))
    (order : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundSep : GroundSeparation C.arena (Generated H))
    (generic : GenericOver (KYForcingNames.FirstOrder.obligations
      (admittedHS C.arena (Generated H)) (admittedHS C.arena (Generated H))) F) :
    NormalizesSubsets C H F := by
  intro x y hx hy hsub
  obtain ⟨z,hz,he,hBound⟩ :=
    intersection_name_normalized C.arena H F hH normal groundAction order groundSep generic hx hy
  exact ⟨z,⟨hz,fun {p n} h => hBound p n h⟩,he.trans (ZFSet.inter_eq_right_of_subset hsub)⟩

/-- The pure-membership Power Set axiom, with the ground code operations
and first-order genericity obligations as its explicit inputs. -/
theorem power_in_W_of_separation (C : CodedGround P) (H : ℕ → Subgroup G)
    (D : GroundPowerOps C H) (hH : Antitone H) (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, C.arena.admits x → C.arena.admits (g • x))
    (order : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (F : Set P) (p₀ : P) (hTop : ∀ g : G, g • p₀ = p₀) (hF : p₀ ∈ F)
    (groundSep : GroundSeparation C.arena (Generated H))
    (generic : GenericOver (KYForcingNames.FirstOrder.obligations
      (admittedHS C.arena (Generated H)) (admittedHS C.arena (Generated H))) F) :
    KaragilaYuan.InternalLos.realize (WMem (V := C.arena) (S := Generated H) (F := F))
      Pure.axPower Axioms.emptyEnv :=
  Pure.power_in_W C H D normal groundAction order F p₀ hTop hF generic.up
    (normalization_from_separation C H F hH normal groundAction order groundSep generic)

end Generic

#print axioms normalization_from_separation
#print axioms power_in_W_of_separation

end KYGroundModel.PowerNames
