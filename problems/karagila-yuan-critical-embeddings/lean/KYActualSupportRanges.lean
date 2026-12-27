import KYSemanticBucketChoice
import KYGroundSequenceFromFormula
import KYGroundForcingDefinability

/-! Exact support ranges built from the actual hereditary descendants
of one family name. The whole sequence has a common support. -/
namespace KYGroundModel.ActualSupportRanges

open KYForcingNames
open UniformSupportChoice (FixedAt descendant_smul fixed_smul)
open UniformSupportChoice.ActualNameBridge
open GroundDischarge GroundHS GroundOrbit GroundNameAction GroundForcing
open KaragilaYuan.InternalLos
open KYFinalRank (ωSet natSet mem_ωSet natSet_inj)
open scoped Classical
universe u v

variable {P : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]

def names (H : ℕ → Subgroup G) (family : Name P) (n : ℕ) : Set (Name P) :=
  {a | a ∈ Name.descendants family ∧ FixedAt H n a}

omit [Preorder P] in
theorem names_small (H : ℕ → Subgroup G) (family : Name P) (n : ℕ) : Small.{u} (names H family n) :=
  small_subset (s := Name.descendants family) (fun _ h => h.1)

noncomputable def bucketName (H : ℕ → Subgroup G) (top : P) (family : Name P) (n : ℕ) : Name P := by
  haveI := names_small H family n
  exact Name.ofEntries ((fun a => (top,a)) '' names H family n)

omit [Preorder P] in
theorem entries_bucketName (H : ℕ → Subgroup G) (top : P) (family : Name P) (n : ℕ)
    (p : P) (a : Name P) :
    (p,a) ∈ Name.entries (bucketName H top family n) ↔
      p = top ∧ a ∈ Name.descendants family ∧ FixedAt H n a := by
  rw [bucketName,Name.entries_ofEntries]
  constructor
  · rintro ⟨b,hb,he⟩
    have hab : b = a := congrArg Prod.snd he
    exact ⟨(congrArg Prod.fst he).symm,hab ▸ hb⟩
  · rintro ⟨rfl,ha,hf⟩
    exact ⟨a,⟨ha,hf⟩,rfl⟩

omit [Preorder P] in
theorem val_bucketName {F : Set P} (H : ℕ → Subgroup G) (top : P) (ht : top ∈ F)
    (family : Name P) (n : ℕ) (z : ZFSet.{u}) :
    z ∈ Name.val F (bucketName H top family n) ↔
      ∃ y ∈ names H family n, Name.val F y = z := by
  rw [Name.mem_val_iff]
  constructor
  · rintro ⟨p,hp,a,ha,he⟩
    exact ⟨a,((entries_bucketName H top family n p a).1 ha).2,he⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨top,ht,a,(entries_bucketName H top family n top a).2 ⟨rfl,ha⟩,he⟩

omit [Preorder P] in
theorem bucketName_fixed (H : ℕ → Subgroup G) (top : P) (family : Name P)
    (_norm : ∀ n, (H n).Normal) (_ht : ∀ g : G, g • top = top)
    (n m : ℕ) (_hf : FixedAt H m family) : FixedAt H m (bucketName H top family n) := by
  intro g hg
  have move (t : G) (ht : t • family = family) (y : Name P) (hy : y ∈ names H family n) :
      t • y ∈ names H family n := by
    have h := descendant_smul (fun g {_ _} hc => (Name.child_smul_iff g).2 hc) t hy.1
    rw [ht] at h
    exact ⟨h,fixed_smul _norm hy.2 t⟩
  apply Name.eq_iff_entries.2
  rw [Name.entries_smul]
  ext ⟨p,y⟩
  constructor
  · rintro ⟨⟨q,a⟩,ha,he⟩
    obtain ⟨hq,ha'⟩ := (entries_bucketName H top family n q a).1 ha
    have hp : g • q = p := congrArg Prod.fst he
    have hy : g • a = y := congrArg Prod.snd he
    exact (entries_bucketName H top family n p y).2
      ⟨hp.symm.trans (hq.symm ▸ _ht g),hy ▸ move g (_hf g hg) a ha'⟩
  · intro hy
    obtain ⟨hp,hy'⟩ := (entries_bucketName H top family n p y).1 hy
    have hgf : g⁻¹ • family = family := _hf _ ((H m).inv_mem hg)
    have h3 := move g⁻¹ hgf y hy'
    exact ⟨(top,g⁻¹ • y),(entries_bucketName H top family n _ _).2 ⟨rfl,h3⟩,
      Prod.ext ((_ht g).trans hp.symm) (smul_inv_smul _ _)⟩

omit [Preorder P] in
theorem bucketName_hs (H : ℕ → Subgroup G) (top : P) (family : Name P)
    (_norm : ∀ n, (H n).Normal) (_ht : ∀ g : G, g • top = top)
    (_hf : Name.HS (acceptable H) family) (n m : ℕ) (_hfix : FixedAt H m family) :
    Name.HS (acceptable H) (bucketName H top family n) := by
  apply (Name.hs_iff _ _).2
  refine ⟨⟨m,bucketName_fixed H top family _norm _ht n m _hfix⟩,?_⟩
  rintro y ⟨p,hp⟩
  exact Name.descendants_hs _hf ((entries_bucketName H top family n p y).1 hp).2.1

/-- A single specified support, not existential support at any stage. -/
def fixedAtCode {n} (a j : Fin n) (v : Fin 11 → Fin n) : Formula n :=
  Formula.all ((Formula.and (.mem 0 (v 6).succ) (pairMemAt (v 8).succ j.succ 0)).imp
    (moveQueryAt a.succ a.succ (v 0).succ (v 9).succ 0 (v 10).succ))

def rowAt {n} (z root i top : Fin n) (v : Fin 11 → Fin n) : Formula n :=
  .ex ((pairAt z.succ top.succ 0).and
    ((reachAt root.succ 0 (v 0).succ).and (fixedAtCode 0 i.succ (fun j => (v j).succ))))

section Ground

variable (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
variable (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
local notation "C" => CanonicalDecoder.codedGround enc inj V hV
local notation "T" => GroundType (CanonicalDecoder.codedGround enc inj V hV)
variable (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV)) (H : ℕ → Subgroup G)
variable (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)

theorem realize_fixedAtCode {n} (a j : Fin n) (v : Fin 11 → Fin n) (η : Fin n → T)
    (_hD : ∀ k, η (v k) = ctxParams C M enc H D k)
    (k : ℕ) (_hj : η j = D.supports.indexCode k) (x : Name P)
    (_hx : CanonicalDecoder.decode enc inj (η a).val = some x) :
    realize GroundMem (fixedAtCode a j v) η ↔ FixedAt H k x := by
  simp only [fixedAtCode,realize_all,realize_imp,realize,realize_pairMemAt C M]
  change (∀ g : T, g.val ∈ (η (v 6)).val ∧ ZFSet.pair (η j).val g.val ∈ (η (v 8)).val →
    realize GroundMem (moveQueryAt a.succ a.succ (v 0).succ (v 9).succ 0 (v 10).succ)
      (extend g η)) ↔ _
  rw [_hD 6,_hD 8,_hj]
  have valid (g : G) :=
    realize_moveQueryAt C M enc inj g (D.actions.specialize C enc H D.supports g) rfl
      a.succ a.succ (v 0).succ (v 9).succ 0 (v 10).succ
      (extend (D.supports.groupCode g) η) ((_hD 0).trans D.conditions_agree.symm) rfl
      (_hD 9) (congrArg Subtype.val (_hD 10)) _hx _hx
  constructor
  · intro h g hg
    exact (valid g).1 (h _ ⟨D.supports.group_mem g,(D.supports.incidence_correct k g).2 hg⟩)
  · rintro h g ⟨hg,hj⟩
    obtain ⟨t,rfl⟩ := D.supports.group_exact g hg
    exact (valid t).2 (h t ((D.supports.incidence_correct k t).1 hj))

def RowSpec (H : ℕ → Subgroup G) (top : P) (root z : ZFSet.{u}) (n : ℕ) : Prop :=
  ∃ d x, z = ZFSet.pair (enc top) d ∧ CodeReach C root d ∧
    CanonicalDecoder.decode enc inj d = some x ∧ FixedAt H n x

theorem rowAt_correct {n} (z root j top : Fin n) (v : Fin 11 → Fin n) (η : Fin n → T)
    (_hD : ∀ k, η (v k) = ctxParams C M enc H D k)
    (k : ℕ) (_hj : η j = D.supports.indexCode k) (p : P) (_hp : (η top).val = enc p)
    (family : Name P) (_hf : CanonicalDecoder.decode enc inj (η root).val = some family) :
    realize GroundMem (rowAt z root j top v) η ↔
      RowSpec enc inj V hV H p (η root).val (η z).val k := by
  have NJ : PowerNames.NoJunk C := CanonicalDecoder.codedGround_noJunk enc inj V hV
  have reach (d : T) :
      realize GroundMem (reachAt root.succ 0 (v 0).succ) (extend d η) ↔
        CodeReach C (η root).val d.val := by
    apply realize_reachAt C M
    · intro q
      rw [show extend d η (v 0).succ = D.poset.conditions from _hD 0]
      exact D.poset.complete q
    · intro a ha
      change a ∈ (η (v 0)).val at ha
      rw [show η (v 0) = D.poset.conditions from _hD 0] at ha
      exact D.poset.exactCode a ha
  have fix (d : T) (x : Name P) (hx : CanonicalDecoder.decode enc inj d.val = some x) :=
    realize_fixedAtCode enc inj V hV M H D 0 j.succ (fun k => (v k).succ) (extend d η)
      _hD k _hj x hx
  simp only [rowAt,realize,ground_realize_pairAt C M,reach]
  change (∃ d : T, (η z).val = ZFSet.pair (η top).val d.val ∧ CodeReach C (η root).val d.val ∧
      realize GroundMem (fixedAtCode 0 j.succ (fun k => (v k).succ)) (extend d η)) ↔ _
  rw [_hp]
  constructor
  · rintro ⟨d,he,hr,hx⟩
    obtain ⟨x,hDec,_⟩ := reach_decode C NJ _hf hr
    exact ⟨d.val,x,he,hr,hDec,(fix d x hDec).1 hx⟩
  · rintro ⟨d,x,he,hr,hd,hFix⟩
    let d' : T := ⟨d,reach_ground C (η root).property hr⟩
    exact ⟨d',he,hr,(fix d' x hd).2 hFix⟩

end Ground


section Roots

variable (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
variable (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
local notation "C" => CanonicalDecoder.codedGround enc inj V hV
local notation "T" => GroundType (CanonicalDecoder.codedGround enc inj V hV)
variable (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV)) (H : ℕ → Subgroup G)
variable (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)

structure BucketRoots (top : P) (family : Name P) where
  bound : T
  row : ℕ → T
  decode : ∀ n, CanonicalDecoder.decode enc inj (row n).val = some (bucketName H top family n)
  inside : ∀ n d, ZFSet.pair (enc top) d ∈ (row n).val → d ∈ bound.val
  seq : (C).arena.admits (actualSeqName top natSet (bucketName H top family))

def rowTest : Formula 17 :=
  rowAt 0 2 1 3 (fun i => i.succ.succ.succ.succ.succ.succ)

include M in
set_option maxHeartbeats 700000 in
theorem bucketRoots_ground
    (_hIdx : ∀ n, (D.supports.indexCode n).val = natSet n)
    (top : P) (TT : NatCheckTable C top) (hω : ωSet ∈ V)
    (family : Name P) (root : T) (_hroot : CanonicalDecoder.decode enc inj root.val = some family) :
    Nonempty (BucketRoots enc inj V hV H top family) := by
  have NJ : PowerNames.NoJunk C := CanonicalDecoder.codedGround_noJunk enc inj V hV
  let RR := CanonicalDecoder.rootCoding enc inj V hV D.poset.conditions.val D.poset.conditions.property
    D.poset.complete
  obtain ⟨B,hB⟩ := GroundRank.exists_least_ground_transitive C M root
  let qc : T := ⟨enc top,(C).transitive (D.poset.complete top) D.poset.conditions.property⟩
  let E : T := ⟨ZFSet.prod ({enc top} : ZFSet.{u}) B.val,
    prod_ground C M (singleton_ground C M qc.property) B.property⟩
  let params : Fin 15 → T := extend root (extend qc (extend TT.table (extend E (ctxParams C M enc H D))))
  let i (n : ℕ) : T := ⟨natSet n,(C).transitive ((mem_ωSet _).2 ⟨n,rfl⟩) hω⟩
  let row (n : ℕ) : T := ⟨cutValue C params 3 rowTest (i n),
    cutValue_ground C M params 3 rowTest (i n)⟩
  have test (n : ℕ) (a : T) : realize GroundMem rowTest (extend a (extend (i n) params)) ↔
      RowSpec enc inj V hV H top root.val a.val n := by
    have hi : i n = D.supports.indexCode n := Subtype.ext (_hIdx n).symm
    exact rowAt_correct enc inj V hV M H D 0 2 1 3 (fun j => j.succ.succ.succ.succ.succ.succ)
      (extend a (extend (i n) params)) (fun _ => rfl) n hi top rfl family _hroot
  have rowExact (n : ℕ) (z : ZFSet.{u}) :
      z ∈ (row n).val ↔ z ∈ E.val ∧ RowSpec enc inj V hV H top root.val z n := by
    change z ∈ cutValue C params 3 rowTest (i n) ↔ _
    rw [cutValue,ZFSet.mem_sep]
    exact and_congr_right' ⟨fun ⟨hg,ht⟩ => (test n ⟨z,hg⟩).1 ht,
      fun h => by
        have hh := h
        obtain ⟨d,x,q,hr,_,_⟩ := hh
        have hd := reach_ground C root.property hr
        have hg := q.symm ▸ rawPair_ground C M qc.property hd
        exact ⟨hg,(test n ⟨z,hg⟩).2 h⟩⟩
  have dec (n : ℕ) : CanonicalDecoder.decode enc inj (row n).val = some (bucketName H top family n) := by
    apply decode_literal_root C RR (row n).property
    · intro z hz
      obtain ⟨d,x,he,_,hx,_⟩ := ((rowExact n z).1 hz).2
      exact ⟨top,d,x,he,hx⟩
    · intro q a
      rw [entries_bucketName]
      constructor
      · rintro ⟨rfl,ha,ha'⟩
        obtain ⟨d,hd,hr⟩ := reach_code C _hroot (Relation.reflTransGen_swap.2 ha)
        have hdB := reach_mem_transitive_bound C hB.2.1 hB.1 hr
        exact ⟨d,(rowExact n _).2
          ⟨ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_singleton.2 rfl,hdB⟩,d,a,rfl,hr,hd,ha'⟩,hd⟩
      · rintro ⟨d,hd,hd'⟩
        obtain ⟨b,x,he,hr,hx,hfix⟩ := ((rowExact n _).1 hd).2
        obtain ⟨hp,hb⟩ := ZFSet.pair_inj.1 he
        subst b
        have ha : a = x := Option.some.inj (hd'.symm.trans hx)
        subst x
        obtain ⟨y,hy,hr'⟩ := reach_decode C NJ _hroot hr
        have hay : a = y := Option.some.inj (hd'.symm.trans hy)
        exact ⟨inj hp,hay.symm ▸ (Relation.reflTransGen_swap.1 hr' : y ∈ Name.descendants family),hfix⟩
  have hSeq : (C).arena.admits (actualSeqName top natSet (bucketName H top family)) :=
    actualSeqName_ground_of_uniformRows C M RR NJ top TT hω params 1 2 rfl rfl
      (cutOutput 3 rowTest) _ row dec (fun n k z hk => by
        have hki : k = i n := Subtype.ext hk
        subst k
        exact (realize_cutOutput C params 3 rowTest (i n) z).trans
          ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩)
  refine ⟨⟨B,row,dec,?_,hSeq⟩⟩
  intro n d hd
  exact (ZFSet.pair_mem_prod.1 ((rowExact n _).1 hd).1).2

end Roots

#print axioms bucketRoots_ground


section Valuation

variable {enc : P → ZFSet.{u}} {inj : Function.Injective enc}
variable {V : Set ZFSet.{u}} {hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V}
local notation "C" => CanonicalDecoder.codedGround enc inj V hV

variable {H : ℕ → Subgroup G} {top : P} {family : Name P} {F : Set P}
variable (R : BucketRoots enc inj V hV H top family)

local notation "W₁" => WType (CodedGround.arena (CanonicalDecoder.codedGround enc inj V hV)) (acceptable H) F

noncomputable def BucketRoots.rangeObj (hn : ∀ n, (H n).Normal) (htop : ∀ g : G, g • top = top)
    (hf : Name.HS (acceptable H) family) (m : ℕ) (hm : FixedAt H m family) (n : ℕ) : W₁ :=
  ⟨Name.val F (bucketName H top family n),bucketName H top family n,
    ⟨(R.row n).val,(R.row n).property,R.decode n⟩,bucketName_hs H top family hn htop hf n m hm,rfl⟩

noncomputable def BucketRoots.seqObj (hH : Antitone H) (hn : ∀ n, (H n).Normal)
    (htop : ∀ g : G, g • top = top) (hf : Name.HS (acceptable H) family)
    (m : ℕ) (hm : FixedAt H m family) : W₁ :=
  ⟨Name.val F (actualSeqName top natSet (bucketName H top family)),
    actualSeqName top natSet (bucketName H top family), R.seq,
    actualSeqName_hs hH top htop natSet (bucketName H top family)
      ⟨m,fun n => bucketName_fixed H top family hn htop n m hm⟩
      (fun n => bucketName_hs H top family hn htop hf n m hm), rfl⟩

omit [Preorder P] in
theorem BucketRoots.rowObj_exact (hH : Antitone H) (hn : ∀ n, (H n).Normal)
    (htop : ∀ g : G, g • top = top) (hf : Name.HS (acceptable H) family)
    (m : ℕ) (hm : FixedAt H m family) (ht : top ∈ F) (a : W₁) (n : ℕ) :
    ZFSet.pair (natSet n) a.val ∈ (R.seqObj (F := F) hH hn htop hf m hm).val ↔
      a = R.rangeObj hn htop hf m hm n := by
  change ZFSet.pair (natSet n) a.val ∈ Name.val F (actualSeqName top natSet (bucketName H top family)) ↔ _
  rw [actualSeqName_val_exact ht]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨hi,he⟩ := ZFSet.pair_inj.1 hk
    have hkn := natSet_inj hi
    subst k
    exact Subtype.ext he.symm
  · rintro rfl
    exact ⟨n,rfl⟩

end Valuation

#print axioms BucketRoots.rowObj_exact

end KYGroundModel.ActualSupportRanges
