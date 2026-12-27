
import KYGroundHSFormula
import KYConcreteGuardedGraph

/-! Ground Replacement for an internally definable family of literal
orbit root codes. No externally presented ω-indexed name family is
treated as an element of the ground. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames GroundDischarge GroundHS KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge
open scoped Classical

universe u
variable {P : Type u}

def liftRename {n m : ℕ} (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (f i).succ)

def relabel {n m : ℕ} (f : Fin n → Fin m) : Formula n → Formula m
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .not φ => .not (relabel f φ)
  | .and φ ψ => .and (relabel f φ) (relabel f ψ)
  | .ex φ => .ex (relabel (liftRename f) φ)

theorem realize_relabel {T : Type u} (R : T → T → Prop)
    {n m : ℕ} (f : Fin n → Fin m) (φ : Formula n) (ρ : Fin m → T) :
    realize R (relabel f φ) ρ ↔ realize R φ (ρ ∘ f) := by
  induction φ generalizing m with
  | eq i j => rfl
  | mem i j => rfl
  | not ψ ih => exact not_congr (ih f ρ)
  | and p q ihP ihQ => exact (ihP f ρ).and (ihQ f ρ)
  | ex p ih =>
    apply exists_congr
    intro z
    rw [ih]
    have h : extend z ρ ∘ liftRename f = extend z (ρ ∘ f) := by
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    rw [h]

private def skipSecond (n : ℕ) : Fin (n+2) → Fin (n+3) :=
  Fin.cases 0 (fun i => i.succ.succ)

private theorem extend_skipSecond {T : Type u} {n : ℕ}
    (x y z : T) (ρ : Fin n → T) :
    extend x (extend y (extend z ρ)) ∘ skipSecond n = extend x (extend z ρ) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- The formula whose output is the ground Separation cut for a given
input index. Test has free variables candidate, index, then parameters. -/
def cutOutput {n : ℕ} (bound : Fin n) (test : Formula (n+2)) : Formula (n+2) :=
  Axioms.all (Axioms.equiv (.mem 0 1)
    (.and (.mem 0 bound.succ.succ.succ) (relabel (skipSecond n) test)))

noncomputable def cutValue (C : CodedGround P) {n : ℕ} (ρ : Fin n → GroundType C)
    (bound : Fin n) (test : Formula (n+2)) (i : GroundType C) : ZFSet.{u} :=
  (ρ bound).val.sep (fun z => ∃ h : z∈C.ground,
    realize GroundMem test (extend ⟨z,h⟩ (extend i ρ)))

theorem cutValue_ground (C : CodedGround P) (M : GroundModelZF C)
    {n : ℕ} (ρ : Fin n → GroundType C) (bound : Fin n) (test : Formula (n+2)) (i : GroundType C) :
    cutValue C ρ bound test i ∈ C.ground := by
  apply sep_ground_of_definable C M (ρ bound).property
  refine ⟨n+1,test,extend i ρ,?_⟩
  intro z _
  constructor
  · rintro ⟨h,ht⟩
    exact ht
  · intro ht
    exact ⟨z.property,ht⟩

theorem realize_cutOutput (C : CodedGround P) {n : ℕ} (ρ : Fin n → GroundType C)
    (bound : Fin n) (test : Formula (n+2)) (i out : GroundType C) :
    realize GroundMem (cutOutput bound test) (extend out (extend i ρ)) ↔
      out.val=cutValue C ρ bound test i := by
  simp only [cutOutput,Axioms.realize_all,Axioms.realize_equiv,realize,realize_relabel,extend_skipSecond]
  constructor
  · intro h
    apply ZFSet.ext
    rw [cutValue]
    intro a
    rw [ZFSet.mem_sep]
    constructor
    · intro ha
      let z : GroundType C := ⟨a,C.transitive ha out.property⟩
      obtain ⟨hz,ht⟩ := (h z).mp ha
      exact ⟨hz,z.property,ht⟩
    · rintro ⟨ha,hg,ht⟩
      exact (h ⟨a,hg⟩).mpr ⟨ha,ht⟩
  · intro h a
    change a.val ∈ out.val ↔ a.val ∈ (ρ bound).val ∧ _
    rw [h,cutValue,ZFSet.mem_sep]
    exact and_congr_right' ⟨fun ⟨_,hh⟩ => hh,fun hh => ⟨a.property,hh⟩⟩

/-- Literal top-labelled code for the name whose two children have
codes a and b. -/
noncomputable def pairRootCode (q a b : ZFSet.{u}) : ZFSet.{u} :=
  {ZFSet.pair q a,ZFSet.pair q b}

noncomputable def kpairRootCode (q a b : ZFSet.{u}) : ZFSet.{u} :=
  pairRootCode q (pairRootCode q a a) (pairRootCode q a b)

noncomputable def sequenceEntry (q a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair q (kpairRootCode q a b)

theorem rawPair_ground (C : CodedGround P) (M : GroundModelZF C)
    {a b : ZFSet.{u}} (ha : a∈C.ground) (hb : b∈C.ground) :
    ZFSet.pair a b ∈ C.ground :=
  pair_ground C M (singleton_ground C M ha) (pair_ground C M ha hb)

theorem pairRoot_ground (C : CodedGround P) (M : GroundModelZF C)
    {q a b : ZFSet.{u}} (hq : q∈C.ground) (ha : a∈C.ground) (hb : b∈C.ground) :
    pairRootCode q a b ∈ C.ground :=
  pair_ground C M (rawPair_ground C M hq ha) (rawPair_ground C M hq hb)

theorem kpairRoot_ground (C : CodedGround P) (M : GroundModelZF C)
    {q a b : ZFSet.{u}} (hq : q∈C.ground) (ha : a∈C.ground) (hb : b∈C.ground) :
    kpairRootCode q a b ∈ C.ground :=
  pairRoot_ground C M hq (pairRoot_ground C M hq ha ha) (pairRoot_ground C M hq ha hb)

theorem decode_literal_root (C : CodedGround P) (D : RootCoding C)
    {rs : ZFSet.{u}} (hrs : rs∈C.ground)
    (valid : ∀ z∈rs, ∃ p b y, z=ZFSet.pair (C.condCode p) b ∧ C.decode b=some y)
    (target : Name P)
    (entries : ∀ p y, (p,y) ∈ target.entries ↔
      ∃ b, ZFSet.pair (C.condCode p) b∈rs ∧ C.decode b=some y) :
    C.decode rs=some target := by
  obtain ⟨x,hx⟩ := D.decodeComplete rs hrs valid
  have he : x=target := by
    apply Name.eq_iff_entries.mpr
    ext ⟨p,y⟩
    exact ((C.decode_entries hx p y).trans (entries p y).symm)
  rwa [he] at hx

theorem decode_pairRoot (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (top : P) {a b : ZFSet.{u}} {x y : Name P}
    (ha : a∈C.ground) (hb : b∈C.ground) (hax : C.decode a=some x) (hby : C.decode b=some y) :
    C.decode (pairRootCode (C.condCode top) a b)=some (pairSetName top x y) := by
  have hq := C.transitive (D.conditionMem top) D.conditionGround
  apply decode_literal_root C D (pairRoot_ground C M hq ha hb)
  · intro z hz
    rcases ZFSet.mem_pair.mp hz with rfl|rfl
    · exact ⟨top,a,x,rfl,hax⟩
    · exact ⟨top,b,y,rfl,hby⟩
  · intro p w
    rw [pairSetName,Name.entries_ofEntries]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨a,ZFSet.mem_pair.mpr (Or.inl rfl),hax⟩
      · exact ⟨b,ZFSet.mem_pair.mpr (Or.inr rfl),hby⟩
    · rintro ⟨c,hc,hcw⟩
      rcases ZFSet.mem_pair.mp hc with hh|hh
      · obtain ⟨hq',rfl⟩ := ZFSet.pair_injective hh
        exact Or.inl ⟨D.conditionInjective hq',Option.some.inj (hcw.symm.trans hax)⟩
      · obtain ⟨hq',rfl⟩ := ZFSet.pair_injective hh
        exact Or.inr ⟨D.conditionInjective hq',Option.some.inj (hcw.symm.trans hby)⟩

theorem decode_kpairRoot (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (top : P) {a b : ZFSet.{u}} {x y : Name P}
    (ha : a∈C.ground) (hb : b∈C.ground) (hax : C.decode a=some x) (hby : C.decode b=some y) :
    C.decode (kpairRootCode (C.condCode top) a b)=some (kpairName top x y) := by
  have hq := C.transitive (D.conditionMem top) D.conditionGround
  exact decode_pairRoot C M D top (pairRoot_ground C M hq ha ha) (pairRoot_ground C M hq ha hb)
    (decode_pairRoot C M D top ha ha hax hax) (decode_pairRoot C M D top ha hb hax hby)

/-- A syntactic finite formula for the literal top-labelled pair code. -/
def pairRootAt {n : ℕ} (z q a b : Fin n) : Formula n :=
  .ex (.ex (.and (pairAt 1 q.succ.succ a.succ.succ)
    (.and (pairAt 0 q.succ.succ b.succ.succ)
      (Axioms.all (Axioms.equiv (.mem 0 z.succ.succ.succ)
        (Axioms.disj (.eq 0 2) (.eq 0 1)))))))

theorem realize_pairRootAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (z q a b : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (pairRootAt z q a b) ρ ↔
      (ρ z).val=pairRootCode (ρ q).val (ρ a).val (ρ b).val := by
  simp only [pairRootAt,realize,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,
    ground_realize_pairAt C M]
  change (∃ x y : GroundType C, x.val=ZFSet.pair (ρ q).val (ρ a).val ∧
    y.val=ZFSet.pair (ρ q).val (ρ b).val ∧ (∀ t : GroundType C, t.val ∈ (ρ z).val ↔ t=x ∨ t=y)) ↔ _
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    apply ZFSet.ext
    intro t
    rw [pairRootCode,ZFSet.mem_pair,←hx,←hy]
    constructor
    · intro ht
      exact ((h ⟨t,C.transitive ht (ρ z).property⟩).mp ht).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (h x).mpr (Or.inl rfl)
      · exact (h y).mpr (Or.inr rfl)
  · intro h
    let x : GroundType C := ⟨_,rawPair_ground C M (ρ q).property (ρ a).property⟩
    let y : GroundType C := ⟨_,rawPair_ground C M (ρ q).property (ρ b).property⟩
    refine ⟨x,y,rfl,rfl,?_⟩
    intro t
    rw [h,pairRootCode,ZFSet.mem_pair]
    constructor
    · rintro (ht|ht)
      · exact Or.inl (Subtype.ext ht)
      · exact Or.inr (Subtype.ext ht)
    · rintro (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl

def entryAt {n : ℕ} (z q a b : Fin n) : Formula n :=
  .ex (.ex (.ex (.and
    (pairRootAt 2 q.succ.succ.succ a.succ.succ.succ a.succ.succ.succ)
    (.and (pairRootAt 1 q.succ.succ.succ a.succ.succ.succ b.succ.succ.succ)
      (.and (pairRootAt 0 q.succ.succ.succ 2 1)
        (pairAt z.succ.succ.succ q.succ.succ.succ 0))))))

theorem realize_entryAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (z q a b : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (entryAt z q a b) ρ ↔
      (ρ z).val=sequenceEntry (ρ q).val (ρ a).val (ρ b).val := by
  simp only [entryAt,realize,realize_pairRootAt C M,ground_realize_pairAt C M]
  constructor
  · rintro ⟨s,t,u,hs,ht,hu,hz⟩
    change (ρ z).val=ZFSet.pair (ρ q).val u.val at hz
    change u.val=pairRootCode (ρ q).val s.val t.val at hu
    change s.val=pairRootCode (ρ q).val (ρ a).val (ρ a).val at hs
    change t.val=pairRootCode (ρ q).val (ρ a).val (ρ b).val at ht
    rw [hz,hu,hs,ht]
    rfl
  · intro h
    let s : GroundType C := ⟨_,pairRoot_ground C M (ρ q).property (ρ a).property (ρ a).property⟩
    let t : GroundType C := ⟨_,pairRoot_ground C M (ρ q).property (ρ a).property (ρ b).property⟩
    let u : GroundType C := ⟨_,pairRoot_ground C M (ρ q).property s.property t.property⟩
    exact ⟨s,t,u,rfl,rfl,rfl,h⟩

/-- One pure formula pairing the input's natural check code with the
output of the uniform row formula. This is the actual Replacement
formula for root entries of the final sequence name. -/
def liftedEntryOutput {n : ℕ} (q tab : Fin n) (row : Formula (n+2)) : Formula (n+2) :=
  .ex (.and (relabel (skipSecond n) row)
    (.ex (.and (pairMemAt tab.succ.succ.succ.succ 3 0)
      (entryAt 2 q.succ.succ.succ.succ 0 1))))

theorem realize_liftedEntryOutput (C : CodedGround P) (M : GroundModelZF C)
    {n : ℕ} (ρ : Fin n → GroundType C) (q tab : Fin n) (row : Formula (n+2))
    (i z : GroundType C) :
    realize GroundMem (liftedEntryOutput q tab row) (extend z (extend i ρ)) ↔
      ∃ b a : GroundType C, realize GroundMem row (extend b (extend i ρ)) ∧
        ZFSet.pair i.val a.val ∈ (ρ tab).val ∧
        z.val=sequenceEntry (ρ q).val a.val b.val := by
  simp only [liftedEntryOutput,realize,realize_relabel,extend_skipSecond,
    realize_pairMemAt C M,realize_entryAt C M]
  aesop

/-- Actual internal ZF Replacement collects the exact root-entry codes.
The infinite index set and check-code graph are ground parameters.
Neither a countably closed arena nor any arbitrary external sequence
of ground members is assumed to be a ground set. -/
theorem replace_ground_range (C : CodedGround P) (M : GroundModelZF C)
    (a : GroundType C) {n : ℕ} (φ : Formula (n+2)) (ρ : Fin n → GroundType C)
    (single : ∀ x : GroundType C, x.val∈a.val →
      ∃ y, realize GroundMem φ (extend y (extend x ρ)) ∧
        ∀ z, realize GroundMem φ (extend z (extend x ρ)) → z=y) :
    ∃ b ∈ C.ground, ∀ y : GroundType C, y.val∈b ↔
      ∃ x : GroundType C, x.val∈a.val ∧ realize GroundMem φ (extend y (extend x ρ)) := by
  have h := (ZFSyntax.realize_allClose GroundMem _).mp (M _ (.replacement φ)) ρ
  obtain ⟨b,hb⟩ := (ZFSyntax.realize_axReplacement GroundMem φ ρ).mp h a single
  exact ⟨b.val,b.property,hb⟩

#print axioms KYGroundModel.GroundOrbit.cutValue_ground
#print axioms KYGroundModel.GroundOrbit.replace_ground_range
end KYGroundModel.GroundOrbit

