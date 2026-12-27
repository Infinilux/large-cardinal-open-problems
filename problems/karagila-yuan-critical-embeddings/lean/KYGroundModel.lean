import ActualNameBridge
import InternalLos

/-! Ground-admitted symmetric names, transitivity of their evaluated class,
and elementary ZF closure. Raw Name is an ambient coding universe;
ground admission is a separate condition, including for check names. -/

namespace KYGroundModel

open KYForcingNames
open scoped Classical

universe u v

variable {P : Type u} {G : Type v} [Group G] [MulAction G P]

/-- A ground name arena, closed under taking an immediate subname.
Admission is a predicate on names, not an unrestricted check-name map. -/
structure GroundArena (P : Type u) where
  admits : Name P → Prop
  subname : ∀ {x y}, admits x → Name.Child y x → admits y

/-- The symmetric model consists only of evaluations admitting a ground,
hereditarily symmetric representative. -/
def InW (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P) (a : ZFSet.{u}) : Prop :=
  ∃ n : Name P, V.admits n ∧ Name.HS S n ∧ Name.val F n = a

abbrev WType (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P) :=
  {a : ZFSet.{u} // InW V S F a}

def WMem {V : GroundArena P} {S : Set (Subgroup G)} {F : Set P}
    (a b : WType V S F) : Prop := a.val ∈ b.val

/-- Ground admission, as well as hereditary symmetry, descends to a
constituent. Ambient membership therefore does not leave W. -/
theorem transitive {V : GroundArena P} {S : Set (Subgroup G)} {F : Set P} {a b : ZFSet.{u}}
    (hb : InW V S F b) (ha : a ∈ b) : InW V S F a := by
  obtain ⟨n,hn,hs,rfl⟩ := hb
  obtain ⟨p,hp,m,hm,he⟩ := (Name.mem_val_iff F n a).mp ha
  exact ⟨m,V.subname hn ⟨p,hm⟩,((Name.hs_iff S n).mp hs).2 m ⟨p,hm⟩,he⟩

theorem extensionality {V : GroundArena P} {S : Set (Subgroup G)} {F : Set P}
    (a b : WType V S F) (h : ∀ x, WMem x a ↔ WMem x b) : a = b := by
  apply Subtype.ext
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    exact (h ⟨x,transitive a.property hx⟩).mp hx
  · intro hx
    exact (h ⟨x,transitive b.property hx⟩).mpr hx

theorem membership_wf (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P) :
    WellFounded (WMem (V := V) (S := S) (F := F)) :=
  InvImage.wf Subtype.val ZFSet.mem_wf

/-- The internal first-order Foundation statement. -/
theorem foundation {V : GroundArena P} {S : Set (Subgroup G)} {F : Set P}
    (a : WType V S F) (hne : ∃ x, WMem x a) :
    ∃ x, WMem x a ∧ ∀ y, WMem y x → ¬ WMem y a := by
  obtain ⟨x,hx⟩ := hne
  have ha : a.val ≠ ∅ := fun he =>
    ZFSet.notMem_empty x.val (he ▸ (show x.val ∈ a.val from hx))
  obtain ⟨b,hb,hd⟩ := ZFSet.regularity a.val ha
  refine ⟨⟨b,transitive a.property hb⟩,hb,?_⟩
  intro y hy hya
  have hh : y.val ∈ a.val ∩ b := ZFSet.mem_inter.mpr ⟨hya,hy⟩
  exact ZFSet.notMem_empty y.val (hd ▸ hh)

def Generated (H : ℕ → Subgroup G) : Set (Subgroup G) :=
  {K | ∃ n, H n ≤ K}

theorem symmetric_iff {H : ℕ → Subgroup G} {x : Name P} :
    Name.Symmetric (Generated H) x ↔ ∃ n, ∀ g ∈ H n, g • x = x :=
  Iff.rfl

private theorem check_hs_raw (H : ℕ → Subgroup G) (p₀ : P)
    (hp₀ : ∀ g : G, g • p₀ = p₀) :
    ∀ x : PSet.{u}, Name.HS (Generated H) (Name.mk (RawName.check p₀ x))
  | ⟨A,f⟩ => by
    refine (Name.hs_iff _ _).mpr ⟨?_,?_⟩
    · apply symmetric_iff.mpr
      refine ⟨0,fun g _ => ?_⟩
      simpa only [Name.check_mk] using
        Name.smul_check g p₀ (hp₀ g) (ZFSet.mk ⟨A,f⟩)
    · intro y hy
      obtain ⟨r,i,h⟩ := hy
      have he : Name.mk (RawName.check p₀ (f i)) = y := congrArg Prod.snd h
      exact he ▸ check_hs_raw H p₀ hp₀ (f i)

theorem check_hs (H : ℕ → Subgroup G) (p₀ : P) (hp₀ : ∀ g : G, g • p₀ = p₀)
    (x : ZFSet.{u}) : Name.HS (Generated H) (Name.check p₀ x) := by
  rw [← ZFSet.mk_out x, Name.check_mk]
  exact check_hs_raw H p₀ hp₀ x.out

/-- A check value is included when its check name is actually admitted. -/
theorem of_admitted_check (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (p₀ : P) (hp₀ : ∀ g : G, g • p₀ = p₀) (hF : p₀ ∈ F)
    (x : ZFSet.{u}) (hx : V.admits (Name.check p₀ x)) : InW V (Generated H) F x :=
  ⟨Name.check p₀ x,hx,check_hs H p₀ hp₀ x,Name.val_check hF x⟩

/-- Why one must not silently admit every ambient check name. -/
theorem all_ambient_checks_make_all_values (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (p₀ : P) (hp₀ : ∀ g : G, g • p₀ = p₀) (hF : p₀ ∈ F)
    (hAll : ∀ x : ZFSet.{u}, V.admits (Name.check p₀ x)) :
    ∀ x, InW V (Generated H) F x :=
  fun x => of_admitted_check V H F p₀ hp₀ hF x (hAll x)

def admittedHS (V : GroundArena P) (S : Set (Subgroup G)) : Set (Name P) :=
  {n | V.admits n ∧ Name.HS S n}

theorem admittedHS_child {V : GroundArena P} {S : Set (Subgroup G)} {x y : Name P}
    (hx : x ∈ admittedHS V S) (hy : Name.Child y x) : y ∈ admittedHS V S :=
  ⟨V.subname hx.1 hy,((Name.hs_iff S x).mp hx.2).2 y hy⟩

theorem inW_iff_image (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P) (a : ZFSet.{u}) :
    InW V S F a ↔ a ∈ Name.val F '' admittedHS V S := by
  constructor
  · rintro ⟨n,hn,hhs,hv⟩
    exact ⟨n,⟨hn,hhs⟩,hv⟩
  · rintro ⟨n,⟨hn,hhs⟩,hv⟩
    exact ⟨n,hn,hhs,hv⟩

theorem admittedHS_smul {V : GroundArena P} {S : Set (Subgroup G)}
    (groundAction : ∀ (g : G) x, V.admits x → V.admits (g • x))
    (normal : ∀ (g : G) (x : Name P), Name.Symmetric S x → Name.Symmetric S (g • x))
    (g : G) {x : Name P} (hx : x ∈ admittedHS V S) : g • x ∈ admittedHS V S :=
  ⟨groundAction g x hx.1,Name.hs_smul S normal g x hx.2⟩

theorem W_nonempty (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (p₀ : P) (hp₀ : ∀ g : G, g • p₀ = p₀) (hF : p₀ ∈ F)
    (hEmpty : V.admits (Name.check p₀ (∅ : ZFSet.{u}))) :
    ∃ a : WType V (Generated H) F, ∀ x, ¬ WMem x a :=
  ⟨⟨∅,of_admitted_check V H F p₀ hp₀ hF ∅ hEmpty⟩,fun x => ZFSet.notMem_empty x.val⟩

/-- Discharge internal Pairing from an actual ground constructor together
with its support and valuation equations. The constructor can be the
literal two-entry name from ActualNameBridge. -/
theorem pairing_from_name (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P)
    (pairName : Name P → Name P → Name P)
    (groundPair : ∀ x y, V.admits x → V.admits y → V.admits (pairName x y))
    (hsPair : ∀ x y, Name.HS S x → Name.HS S y → Name.HS S (pairName x y))
    (valPair : ∀ x y, Name.val F (pairName x y) = ({Name.val F x,Name.val F y} : ZFSet.{u}))
    (a b : WType V S F) : ∃ z, ∀ x, WMem x z ↔ x = a ∨ x = b := by
  obtain ⟨n,hn,hsn,hvn⟩ := a.property
  obtain ⟨m,hm,hsm,hvm⟩ := b.property
  let z := pairName n m
  have hz : Name.val F z = ({a.val,b.val} : ZFSet.{u}) := by
    change Name.val F (pairName n m) = _
    rw [valPair,hvn,hvm]
  refine ⟨⟨{a.val,b.val},⟨z,groundPair n m hn hm,hsPair n m hsn hsm,hz⟩⟩,?_⟩
  intro x
  change x.val ∈ ({a.val,b.val} : ZFSet.{u}) ↔ x = a ∨ x = b
  rw [ZFSet.mem_pair]
  constructor
  · rintro (ha | hb)
    · exact Or.inl (Subtype.ext ha)
    · exact Or.inr (Subtype.ext hb)
  · rintro (ha | hb)
    · exact Or.inl (congrArg Subtype.val ha)
    · exact Or.inr (congrArg Subtype.val hb)

open UniformSupportChoice.ActualNameBridge (pairSetName pairSetName_hs val_pairSetName)

theorem pairing_internal (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P) (p₀ : P)
    (hH : Antitone H) (hTop : ∀ g : G, g • p₀ = p₀) (hF : p₀ ∈ F)
    (groundPair : ∀ x y, V.admits x → V.admits y → V.admits (pairSetName p₀ x y))
    (a b : WType V (Generated H) F) :
    ∃ z, ∀ x, WMem x z ↔ x = a ∨ x = b :=
  pairing_from_name V (Generated H) F (pairSetName p₀) groundPair
    (fun _ _ hs₁ hs₂ => pairSetName_hs hH p₀ hTop hs₁ hs₂)
    (val_pairSetName hF) a b

theorem symmetric_generated_smul (H : ℕ → Subgroup G) (normal : ∀ n, (H n).Normal)
    (g : G) (x : Name P) (hx : Name.Symmetric (Generated H) x) :
    Name.Symmetric (Generated H) (g • x) := by
  obtain ⟨n,hn⟩ := symmetric_iff.mp hx
  refine symmetric_iff.mpr ⟨n,?_⟩
  intro k hk
  have hmem := (normal n).conj_mem' k hk g
  have he : g * (g⁻¹ * k * g) = k * g := by simp [← mul_assoc]
  calc
    k • (g • x) = g • ((g⁻¹ * k * g) • x) := by rw [← mul_smul, ← mul_smul, he]
    _ = g • x := by rw [hn _ hmem]

theorem admittedHS_generated_smul_iff (V : GroundArena P) (H : ℕ → Subgroup G)
    (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, V.admits x → V.admits (g • x))
    (g : G) (x : Name P) :
    g • x ∈ admittedHS V (Generated H) ↔ x ∈ admittedHS V (Generated H) := by
  constructor
  · intro h
    have h' := admittedHS_smul groundAction (symmetric_generated_smul H normal) g⁻¹ h
    simpa only [inv_smul_smul] using h'
  · exact admittedHS_smul groundAction (symmetric_generated_smul H normal) g


section Union

variable [Preorder P]

/-- Flatten two levels of an extensional name, using all common refinements
of the two edge conditions. Ground admission of this operation is a separate
hypothesis below. -/
noncomputable def unionName (x : Name P) : Name P :=
  let z := Quotient.out x
  Name.mk ⟨Σ i : z.Index, Σ j : (z.child i).Index,
      {p : P // p ≤ z.label i ∧ p ≤ (z.child i).label j},
    fun e => e.2.2.val, fun e => (z.child e.1).child e.2.1⟩

theorem entries_union_iff {x y : Name P} {p : P} :
    (p,y) ∈ Name.entries (unionName x) ↔
      ∃ q r t, (q,t) ∈ Name.entries x ∧ (r,y) ∈ Name.entries t ∧ p ≤ q ∧ p ≤ r := by
  let z := Quotient.out x
  have he : Name.mk z = x := Quotient.out_eq x
  conv_rhs => rw [← he]
  constructor
  · rintro ⟨⟨i,j,s,hsq,hsr⟩,hs⟩
    have hsp : s = p := congrArg Prod.fst hs
    have hsy : Name.mk ((z.child i).child j) = y := congrArg Prod.snd hs
    exact ⟨z.label i,(z.child i).label j,Name.mk (z.child i),
      ⟨i,rfl⟩,⟨j,Prod.ext rfl hsy⟩,hsp ▸ hsq,hsp ▸ hsr⟩
  · rintro ⟨q,r,t,⟨i,hi⟩,ht,hpq,hpr⟩
    have hi₁ : z.label i = q := congrArg Prod.fst hi
    have hi₂ : Name.mk (z.child i) = t := congrArg Prod.snd hi
    subst t
    obtain ⟨j,hj⟩ := ht
    have hj₁ : (z.child i).label j = r := congrArg Prod.fst hj
    have hj₂ : Name.mk ((z.child i).child j) = y := congrArg Prod.snd hj
    exact ⟨⟨i,j,p,hi₁.symm ▸ hpq,hj₁.symm ▸ hpr⟩,Prod.ext rfl hj₂⟩

/-- The evaluation equation uses only upward closure and directedness,
not any semantic forcing theorem. -/
theorem val_union (F : Set P) (x : Name P)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q) :
    Name.val F (unionName x) = ZFSet.sUnion (Name.val F x) := by
  apply ZFSet.ext
  intro a
  rw [Name.mem_val_iff,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨p,hp,y,hy,hv⟩
    obtain ⟨q,r,t,ht,hq,hpq,hpr⟩ := entries_union_iff.mp hy
    exact ⟨Name.val F t,(Name.mem_val_iff F x _).mpr ⟨q,up hp hpq,t,ht,rfl⟩,
      (Name.mem_val_iff F t a).mpr ⟨r,up hp hpr,y,hq,hv⟩⟩
  · rintro ⟨b,hb,ha⟩
    obtain ⟨q,hq,t,ht,he⟩ := (Name.mem_val_iff F x b).mp hb
    obtain ⟨r,hr,y,hy,hv⟩ := (Name.mem_val_iff F t a).mp (he.symm ▸ ha)
    obtain ⟨p,hp,hpq,hpr⟩ := dir hq hr
    exact ⟨p,hp,y,entries_union_iff.mpr ⟨q,r,t,ht,hy,hpq,hpr⟩,hv⟩

theorem smul_union (order : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (g : G) (x : Name P) : g • unionName x = unionName (g • x) := by
  apply Name.eq_iff_entries.mpr
  rw [Name.entries_smul]
  ext z
  rcases z with ⟨p,y⟩
  constructor
  · rintro ⟨⟨s,v⟩,hv,he⟩
    obtain ⟨q,r,t,ht,hr,hsq,hsr⟩ := entries_union_iff.mp hv
    have hp : g • s = p := congrArg Prod.fst he
    have hy : g • v = y := congrArg Prod.snd he
    apply entries_union_iff.mpr
    refine ⟨g • q,g • r,g • t,?_,?_,hp ▸ (order g s q).mpr hsq,hp ▸ (order g s r).mpr hsr⟩
    · rw [Name.entries_smul]
      exact ⟨(q,t),ht,rfl⟩
    · rw [Name.entries_smul]
      exact ⟨(r,v),hr,Prod.ext rfl hy⟩
  · intro h
    obtain ⟨q,r,t,ht,hr,hpq,hpr⟩ := entries_union_iff.mp h
    rw [Name.entries_smul] at ht
    obtain ⟨⟨q',t'⟩,ht',he⟩ := ht
    have hq : g • q' = q := congrArg Prod.fst he
    have ht : g • t' = t := congrArg Prod.snd he
    rw [← ht,Name.entries_smul] at hr
    obtain ⟨⟨r',y'⟩,hr',hr_e⟩ := hr
    have hr_eq : g • r' = r := congrArg Prod.fst hr_e
    have hy : g • y' = y := congrArg Prod.snd hr_e
    refine ⟨(g⁻¹ • p,y'), entries_union_iff.mpr ⟨q',r',t',ht',hr',?_,?_⟩,
      Prod.ext (smul_inv_smul g p) hy⟩
    · exact (order g _ _).mp (by rw [smul_inv_smul,hq]; exact hpq)
    · exact (order g _ _).mp (by rw [smul_inv_smul,hr_eq]; exact hpr)

theorem hs_union (H : ℕ → Subgroup G)
    (order : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    {x : Name P} (h : Name.HS (Generated H) x) :
    Name.HS (Generated H) (unionName x) := by
  obtain ⟨hs,hchild⟩ := (Name.hs_iff _ _).mp h
  obtain ⟨n,hn⟩ := symmetric_iff.mp hs
  refine (Name.hs_iff _ _).mpr ⟨symmetric_iff.mpr ⟨n,?_⟩,?_⟩
  · intro g hg
    rw [smul_union order, hn g hg]
  · rintro y ⟨p,hy⟩
    obtain ⟨q,r,t,ht,hr,_,_⟩ := entries_union_iff.mp hy
    have hy' := ((Name.hs_iff _ _).mp (hchild t ⟨q,ht⟩)).2 y ⟨r,hr⟩
    exact hy'

/-- Closure of W under union, once ground closure of the actual name
operation is supplied. The membership characterization is internal. -/
theorem union_internal (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (order : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    (groundUnion : ∀ x, V.admits x → V.admits (unionName x))
    (a : WType V (Generated H) F) :
    ∃ z, ∀ y, WMem y z ↔ ∃ x, WMem x a ∧ WMem y x := by
  obtain ⟨x,hx,hhs,hval⟩ := a.property
  have hValue : Name.val F (unionName x) = ZFSet.sUnion a.val := (val_union F x up dir).trans (congrArg ZFSet.sUnion hval)
  have hW : InW V (Generated H) F (ZFSet.sUnion a.val) := ⟨unionName x,groundUnion x hx,hs_union H order hhs,hValue⟩
  refine ⟨⟨ZFSet.sUnion a.val,hW⟩,?_⟩
  intro y
  change y.val ∈ ZFSet.sUnion a.val ↔ ∃ t : WType V (Generated H) F, t.val ∈ a.val ∧ y.val ∈ t.val
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨t,ht,hy⟩
    exact ⟨⟨t,transitive a.property ht⟩,ht,hy⟩
  · rintro ⟨t,ht,hy⟩
    exact ⟨t.val,ht,hy⟩

end Union

#print axioms transitive
#print axioms extensionality
#print axioms foundation
#print axioms union_internal

/-- Codes are actual well-founded sets, and only codes in the supplied
transitive ground class are admitted. The decoder's entry equation is a
syntactic interface: a condition/subname pair is the Kuratowski pair of its
condition code and a code for the immediate subname. -/
structure CodedGround (P : Type u) where
  ground : Set ZFSet.{u}
  transitive : ∀ {a b}, a ∈ b → b ∈ ground → a ∈ ground
  condCode : P → ZFSet.{u}
  decode : ZFSet.{u} → Option (Name P)
  decode_entries : ∀ {a n}, decode a = some n → ∀ p m,
    (p,m) ∈ Name.entries n ↔ ∃ b, ZFSet.pair (condCode p) b ∈ a ∧ decode b = some m

/-- Child closure follows from the explicit pair code: a constituent code
is an element of an element of the Kuratowski pair in the parent code. -/
def CodedGround.arena (C : CodedGround P) : GroundArena P where
  admits n := ∃ a ∈ C.ground, C.decode a = some n
  subname := by
    rintro x y ⟨a,ha,hd⟩ ⟨p,hp⟩
    obtain ⟨b,hb,hy⟩ := (C.decode_entries hd p y).mp hp
    have hpair := C.transitive hb ha
    have h₂ : ({C.condCode p,b} : ZFSet.{u}) ∈ ZFSet.pair (C.condCode p) b := by
      exact ZFSet.mem_pair.mpr (Or.inr rfl)
    have h₃ : b ∈ ({C.condCode p,b} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inr rfl)
    exact ⟨b,C.transitive h₃ (C.transitive h₂ hpair),hy⟩

/-- No satisfaction, closure, or forcing axiom is ascribed to the ground
predicate here. To use Pairing and Union for this coded presentation,
supply the actual two name-building operations on ground codes. -/
structure GroundCodeOps [Preorder P] (C : CodedGround P) (p₀ : P) where
  pairCode : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
  unionCode : ZFSet.{u} → ZFSet.{u}
  pairGround : ∀ {a b}, a ∈ C.ground → b ∈ C.ground → pairCode a b ∈ C.ground
  unionGround : ∀ {a}, a ∈ C.ground → unionCode a ∈ C.ground
  pairDecode : ∀ {a b x y}, a ∈ C.ground → b ∈ C.ground →
    C.decode a = some x → C.decode b = some y →
    C.decode (pairCode a b) = some (pairSetName p₀ x y)
  unionDecode : ∀ {a x}, a ∈ C.ground → C.decode a = some x →
    C.decode (unionCode a) = some (unionName x)

theorem GroundCodeOps.pair_admitted [Preorder P] {C : CodedGround P} {p₀ : P}
    (D : GroundCodeOps C p₀) (x y : Name P) (hx : C.arena.admits x) (hy : C.arena.admits y) :
    C.arena.admits (pairSetName p₀ x y) := by
  obtain ⟨a,ha,hda⟩ := hx
  obtain ⟨b,hb,hdb⟩ := hy
  exact ⟨D.pairCode a b,D.pairGround ha hb,D.pairDecode ha hb hda hdb⟩

theorem GroundCodeOps.union_admitted [Preorder P] {C : CodedGround P} {p₀ : P}
    (D : GroundCodeOps C p₀) (x : Name P) (hx : C.arena.admits x) :
    C.arena.admits (unionName x) := by
  obtain ⟨a,ha,hda⟩ := hx
  exact ⟨D.unionCode a,D.unionGround ha,D.unionDecode ha hda⟩


namespace Axioms

open KaragilaYuan.InternalLos

def all (p : Formula (n+1)) : Formula n := .not (.ex (.not p))

def imp (p q : Formula n) : Formula n := .not (.and p (.not q))

def equiv (p q : Formula n) : Formula n := .and (imp p q) (imp q p)

def disj (p q : Formula n) : Formula n := .not (.and (.not p) (.not q))

def emptyEnv {A : Type w} : Fin 0 → A := Fin.elim0

theorem realize_all {A : Type w} (R : A → A → Prop) (p : Formula (n+1))
    (ρ : Fin n → A) : realize R (all p) ρ ↔ ∀ x, realize R p (extend x ρ) := by
  classical
  simp [all,realize]

theorem realize_imp {A : Type w} (R : A → A → Prop) (p q : Formula n)
    (ρ : Fin n → A) : realize R (imp p q) ρ ↔ (realize R p ρ → realize R q ρ) := by
  classical
  simp [imp,realize]

theorem realize_equiv {A : Type w} (R : A → A → Prop) (p q : Formula n)
    (ρ : Fin n → A) : realize R (equiv p q) ρ ↔ (realize R p ρ ↔ realize R q ρ) := by
  simp only [equiv,realize,realize_imp,iff_iff_implies_and_implies]

theorem realize_disj {A : Type w} (R : A → A → Prop) (p q : Formula n)
    (ρ : Fin n → A) : realize R (disj p q) ρ ↔ (realize R p ρ ∨ realize R q ρ) := by
  classical
  simp [disj,realize,imp_iff_not_or]

def axExtensionality : Formula 0 :=
  all (all (imp (all (equiv (.mem 0 2) (.mem 0 1))) (.eq 1 0)))

def axFoundation : Formula 0 :=
  all (imp (.ex (.mem 0 1)) (.ex (.and (.mem 0 1) (all (imp (.mem 0 1) (.not (.mem 0 2)))))))

def axEmpty : Formula 0 := .ex (all (.not (.mem 0 1)))

def axPairing : Formula 0 :=
  all (all (.ex (all (equiv (.mem 0 1) (disj (.eq 0 3) (.eq 0 2))))))

def axUnion : Formula 0 :=
  all (.ex (all (equiv (.mem 0 1) (.ex (.and (.mem 0 3) (.mem 1 0))))))

theorem realize_axExtensionality {A : Type w} (R : A → A → Prop) :
    realize R axExtensionality emptyEnv ↔ (∀ a b, (∀ x, R x a ↔ R x b) → a = b) := by
  simp only [axExtensionality,realize_all,realize_imp,realize_equiv,realize]
  rfl

theorem realize_axFoundation {A : Type w} (R : A → A → Prop) :
    realize R axFoundation emptyEnv ↔
      (∀ a, (∃ x, R x a) → ∃ x, R x a ∧ ∀ y, R y x → ¬ R y a) := by
  simp only [axFoundation,realize_all,realize_imp,realize]
  rfl

theorem realize_axEmpty {A : Type w} (R : A → A → Prop) :
    realize R axEmpty emptyEnv ↔ (∃ a, ∀ x, ¬ R x a) := by
  simp only [axEmpty,realize_all,realize]
  rfl

theorem realize_axPairing {A : Type w} (R : A → A → Prop) :
    realize R axPairing emptyEnv ↔ (∀ a b, ∃ z, ∀ x, R x z ↔ x = a ∨ x = b) := by
  simp only [axPairing,realize_all,realize_equiv,realize_disj,realize]
  rfl

theorem realize_axUnion {A : Type w} (R : A → A → Prop) :
    realize R axUnion emptyEnv ↔ (∀ a, ∃ z, ∀ y, R y z ↔ ∃ x, R x a ∧ R y x) := by
  simp only [axUnion,realize_all,realize_equiv,realize]
  rfl

theorem extensionality_in_W (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P) :
    realize (WMem (V := V) (S := S) (F := F)) axExtensionality emptyEnv :=
  (realize_axExtensionality _).mpr extensionality

theorem foundation_in_W (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P) :
    realize (WMem (V := V) (S := S) (F := F)) axFoundation emptyEnv :=
  (realize_axFoundation _).mpr foundation

theorem empty_in_W (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P) (p₀ : P)
    (hTop : ∀ g : G, g • p₀ = p₀) (hF : p₀ ∈ F)
    (hEmpty : V.admits (Name.check p₀ (∅ : ZFSet.{u}))) :
    realize (WMem (V := V) (S := Generated H) (F := F)) axEmpty emptyEnv :=
  (realize_axEmpty _).mpr (W_nonempty V H F p₀ hTop hF hEmpty)

theorem pairing_in_W (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P) (p₀ : P)
    (hH : Antitone H) (hTop : ∀ g : G, g • p₀ = p₀) (hF : p₀ ∈ F)
    (groundPair : ∀ x y, V.admits x → V.admits y → V.admits (pairSetName p₀ x y)) :
    realize (WMem (V := V) (S := Generated H) (F := F)) axPairing emptyEnv :=
  (realize_axPairing _).mpr (pairing_internal V H F p₀ hH hTop hF groundPair)

theorem union_in_W [Preorder P] (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (order : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    (groundUnion : ∀ x, V.admits x → V.admits (unionName x)) :
    realize (WMem (V := V) (S := Generated H) (F := F)) axUnion emptyEnv :=
  (realize_axUnion _).mpr (union_internal V H F order up dir groundUnion)

end Axioms

#print axioms pairing_internal
#print axioms admittedHS_generated_smul_iff
#print axioms Axioms.extensionality_in_W
#print axioms Axioms.foundation_in_W
#print axioms Axioms.empty_in_W
#print axioms Axioms.pairing_in_W
#print axioms Axioms.union_in_W

end KYGroundModel
