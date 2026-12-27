import KYGroundGenericity

/-! Actual Pairing and Union on canonical ground codes. The Union name
is cut out by internal Separation in a condition×transitive-hull bound,
with all genuine two-entry paths and common refinements. -/
namespace KYGroundModel.GroundForcing

open KYForcingNames GroundDischarge GroundHS GroundAtomic
open GroundOrbit (pairRootCode pairRoot_ground decode_literal_root)
open KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge (pairSetName)
open scoped Classical

universe u
variable {P : Type u} [Preorder P]

private def unionCodeFormula : Formula 4 :=
  .ex (.ex (.ex (.ex (.ex
    (.and (.mem 4 7) (.and (.mem 2 7) (.and (.mem 1 7)
      (.and (pairAt 5 4 3) (.and (pairMemAt 6 2 0) (.and (pairMemAt 0 1 3)
        (.and (pairMemAt 8 4 2) (pairMemAt 8 4 1))))))))))))

private def UnionBranch (enc : P → ZFSet.{u}) (a z : ZFSet.{u}) : Prop :=
  ∃ (p q r : P) (b c : ZFSet.{u}), z = ZFSet.pair (enc p) b ∧
    ZFSet.pair (enc q) c ∈ a ∧ ZFSet.pair (enc r) b ∈ c ∧ p ≤ q ∧ p ≤ r

omit [Preorder P] in
private theorem pairChildGround (C : CodedGround P) {s b a : ZFSet.{u}}
    (ha : a ∈ C.ground) (hm : ZFSet.pair s b ∈ a) : b ∈ C.ground :=
  C.transitive (ZFSet.mem_pair.mpr (.inr rfl))
    (C.transitive (ZFSet.mem_pair.mpr (.inr rfl) : ({s,b} : ZFSet.{u}) ∈ ZFSet.pair s b)
      (C.transitive hm ha))

private theorem pairChildInTransitive {B s b a : ZFSet.{u}} (hB : B.IsTransitive)
    (ha : a ∈ B) (hm : ZFSet.pair s b ∈ a) : b ∈ B :=
  hB.mem_trans (ZFSet.mem_pair.mpr (.inr rfl))
    (hB.mem_trans (ZFSet.mem_pair.mpr (.inr rfl) : ({s,b} : ZFSet.{u}) ∈ ZFSet.pair s b)
      (hB.mem_trans hm ha))

private theorem realize_unionCodeFormula (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (D : PosetCodes C enc) (a z : GroundType C) :
    realize GroundMem unionCodeFormula (extend z ![a,D.conditions,D.order]) ↔ UnionBranch enc a.1 z.1 := by
  simp only [unionCodeFormula,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
  change (∃ p b q r c : GroundType C, p.1 ∈ D.conditions.1 ∧
    q.1 ∈ D.conditions.1 ∧ r.1 ∈ D.conditions.1 ∧ z.1 = ZFSet.pair p.1 b.1 ∧
    ZFSet.pair q.1 c.1 ∈ a.1 ∧ ZFSet.pair r.1 b.1 ∈ c.1 ∧
      ZFSet.pair p.1 q.1 ∈ D.order.1 ∧ ZFSet.pair p.1 r.1 ∈ D.order.1) ↔ _
  constructor
  · rintro ⟨p,b,q,r,c,hp,hq,hr,hz,hc,hb,hpq,hpr⟩
    obtain ⟨p',hp'⟩ := D.exactCode p.1 hp
    obtain ⟨q',hq'⟩ := D.exactCode q.1 hq
    obtain ⟨r',hr'⟩ := D.exactCode r.1 hr
    exact ⟨p',q',r',b.1,c.1,hp'.symm ▸ hz,hq'.symm ▸ hc,hr'.symm ▸ hb,
      (D.correct p' q').mp (hp'.symm ▸ hq'.symm ▸ hpq),
      (D.correct p' r').mp (hp'.symm ▸ hr'.symm ▸ hpr)⟩
  · rintro ⟨p,q,r,b,c,hz,hc,hb,hpq,hpr⟩
    have hcG := pairChildGround C a.2 hc
    have hbG := pairChildGround C hcG hb
    let pc : GroundType C := ⟨enc p,C.transitive (D.complete p) D.conditions.2⟩
    let qc : GroundType C := ⟨enc q,C.transitive (D.complete q) D.conditions.2⟩
    let rc : GroundType C := ⟨enc r,C.transitive (D.complete r) D.conditions.2⟩
    exact ⟨pc,⟨b,hbG⟩,qc,rc,⟨c,hcG⟩,D.complete p,D.complete q,D.complete r,hz,hc,hb,
      (D.correct p q).mpr hpq,(D.correct p r).mpr hpr⟩

/-- Canonical code of the actual two-level name union, admitted by the
ordinary coded ground ZF and exact condition order. -/
theorem unionRoot_from_groundZF (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (D : PosetCodes (CanonicalDecoder.codedGround enc inj V hV) enc)
    (a : GroundType (CanonicalDecoder.codedGround enc inj V hV))
    (x : Name P) (hx : CanonicalDecoder.decode enc inj a.1 = some x) :
    ∃ a' ∈ V, CanonicalDecoder.decode enc inj a' = some (unionName x) := by
  let C := CanonicalDecoder.codedGround enc inj V hV
  let R := CanonicalDecoder.rootCoding enc inj V hV D.conditions.1 D.conditions.2 D.complete
  obtain ⟨B,haB,hB,_⟩ := GroundRank.exists_least_ground_transitive C M a
  let E := ZFSet.prod D.conditions.1 B.1
  have hE : E ∈ C.ground := prod_ground C M D.conditions.2 B.2
  let output := E.sep (UnionBranch enc a.1)
  have ho : output ∈ C.ground := sep_ground_of_definable C M hE
    ⟨3,unionCodeFormula,![a,D.conditions,D.order],fun z _ ↦
      (realize_unionCodeFormula C M enc D a z).symm⟩
  have hmem (p : P) (b : ZFSet.{u}) :
      ZFSet.pair (enc p) b ∈ output ↔
        ∃ q r c, ZFSet.pair (enc q) c ∈ a.1 ∧ ZFSet.pair (enc r) b ∈ c ∧ p ≤ q ∧ p ≤ r := by
    constructor
    · intro h
      obtain ⟨p',q,r,b',c,he,hc,hb,hpq,hpr⟩ := (ZFSet.mem_sep.mp h).2
      obtain ⟨hp,hb'⟩ := ZFSet.pair_inj.mp he
      have hpp : p = p' := inj hp
      subst p'
      subst b'
      exact ⟨q,r,c,hc,hb,hpq,hpr⟩
    · rintro ⟨q,r,c,hc,hb,hpq,hpr⟩
      have hcB := pairChildInTransitive hB haB hc
      have hbB := pairChildInTransitive hB hcB hb
      exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨D.complete p,hbB⟩,
        p,q,r,b,c,rfl,hc,hb,hpq,hpr⟩
  refine ⟨output,ho,decode_literal_root C R ho ?_ (unionName x) ?_⟩
  · intro z hz
    obtain ⟨p,q,r,b,c,hz',hc,hb,_,_⟩ := (ZFSet.mem_sep.mp hz).2
    obtain ⟨_,c',v,hc',hd⟩ := ((CanonicalDecoder.decode_complete_iff enc inj a.1).mp ⟨x,hx⟩) _ hc
    have hcc : c = c' := (ZFSet.pair_inj.mp hc').2
    subst c'
    obtain ⟨_,b',y,hb',hy⟩ := ((CanonicalDecoder.decode_complete_iff enc inj c).mp ⟨v,hd⟩) _ hb
    have hbb : b = b' := (ZFSet.pair_inj.mp hb').2
    exact ⟨p,b,y,hz',hbb.symm ▸ hy⟩
  · intro p y
    rw [entries_union_iff]
    constructor
    · rintro ⟨q,r,t,hqt,hry,hpq,hpr⟩
      obtain ⟨c,hc,ht⟩ := (CanonicalDecoder.decode_entries enc inj hx q t).mp hqt
      obtain ⟨b,hb,hy⟩ := (CanonicalDecoder.decode_entries enc inj ht r y).mp hry
      exact ⟨b,(hmem p b).mpr ⟨q,r,c,hc,hb,hpq,hpr⟩,hy⟩
    · rintro ⟨b,hout,hy⟩
      obtain ⟨q,r,c,hc,hb,hpq,hpr⟩ := (hmem p b).mp hout
      obtain ⟨_,c',t,hc',ht⟩ := ((CanonicalDecoder.decode_complete_iff enc inj a.1).mp ⟨x,hx⟩) _ hc
      have hcc : c = c' := (ZFSet.pair_inj.mp hc').2
      subst c'
      exact ⟨q,r,t,(CanonicalDecoder.decode_entries enc inj hx q t).mpr ⟨c,hc,ht⟩,
        (CanonicalDecoder.decode_entries enc inj ht r y).mpr ⟨b,hb,hy⟩,hpq,hpr⟩

noncomputable def basicCodes_from_groundZF (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (D : PosetCodes (CanonicalDecoder.codedGround enc inj V hV) enc) (top : P) :
    GroundCodeOps (CanonicalDecoder.codedGround enc inj V hV) top := by
  let C := CanonicalDecoder.codedGround enc inj V hV
  let R := CanonicalDecoder.rootCoding enc inj V hV D.conditions.1 D.conditions.2 D.complete
  have htop : enc top ∈ C.ground := C.transitive (D.complete top) D.conditions.2
  have hui (a : ZFSet.{u}) : ∃ b ∈ C.ground, ∀ x,
      a ∈ C.ground → CanonicalDecoder.decode enc inj a = some x →
        CanonicalDecoder.decode enc inj b = some (unionName x) := by
    by_cases ha : a ∈ C.ground
    · cases hx : CanonicalDecoder.decode enc inj a with
      | none =>
        exact ⟨∅,empty_ground C M,by intro x _ h; cases h⟩
      | some x =>
        obtain ⟨b,hb,hbx⟩ := unionRoot_from_groundZF enc inj V hV M D ⟨a,ha⟩ x hx
        refine ⟨b,hb,fun y _ hy ↦ ?_⟩
        have he : x = y := Option.some.inj hy
        exact he ▸ hbx
    · exact ⟨∅,empty_ground C M,fun x h _ ↦ (ha h).elim⟩
  refine ⟨pairRootCode (enc top),fun a ↦ (hui a).choose,
    fun ha hb ↦ pairRoot_ground C M htop ha hb,
    fun {a} _ ↦ (hui a).choose_spec.1, ?_,
    fun {a x} ha hx ↦ (hui a).choose_spec.2 x ha hx⟩
  intro a b x y ha hb hx hy
  refine decode_literal_root C R (pairRoot_ground C M htop ha hb) ?_ (pairSetName top x y) ?_
  · intro z hz
    rcases ZFSet.mem_pair.mp hz with rfl | rfl
    · exact ⟨top,a,x,rfl,hx⟩
    · exact ⟨top,b,y,rfl,hy⟩
  · intro p z
    rw [pairSetName,Name.entries_ofEntries]
    constructor
    · intro hz
      rcases Set.mem_insert_iff.mp hz with hi | hi
      · cases hi
        exact ⟨a,ZFSet.mem_pair.mpr (.inl rfl),hx⟩
      · have he := Set.mem_singleton_iff.mp hi
        cases he
        exact ⟨b,ZFSet.mem_pair.mpr (.inr rfl),hy⟩
    · rintro ⟨c,hc,hcz⟩
      rcases ZFSet.mem_pair.mp hc with he | he
      · obtain ⟨hp,rfl⟩ := ZFSet.pair_inj.mp he
        have hpp : p = top := inj hp
        have he' : z = x := Option.some.inj (hcz.symm.trans hx)
        subst p
        subst z
        exact Set.mem_insert _ _
      · obtain ⟨hp,rfl⟩ := ZFSet.pair_inj.mp he
        have hpp : p = top := inj hp
        have he' : z = y := Option.some.inj (hcz.symm.trans hy)
        subst p
        subst z
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

#print axioms unionRoot_from_groundZF
#print axioms basicCodes_from_groundZF

end KYGroundModel.GroundForcing
