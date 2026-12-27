import KYSemanticBucketChoice
import KYGroundCheckNames
import InternalFactorCollapse

/-! Retain a truly ground-coded ordinal labelling for the wellordering
step. An external Lean well-order of the type of names is never used. -/
namespace KYGroundModel.GroundBucketEnumeration

open KYForcingNames
open UniformSupportChoice (FixedAt)
open UniformSupportChoice.ActualNameBridge
open GroundDischarge GroundHS GroundOrbit GroundCheck
open KaragilaYuan.InternalLos
open scoped Classical
universe u v

variable {P : Type u}

structure OrdinalLabels (C : CodedGround P) (B : GroundType C) where
  order : GroundType C
  ordinal : order.val.IsOrdinal
  graph : GroundType C
  total : ∀ b : GroundType C, b.val ∈ B.val →
    ∃ a : GroundType C, a.val ∈ order.val ∧ ZFSet.pair b.val a.val ∈ graph.val
  rightUnique : ∀ b a a' : GroundType C,
    ZFSet.pair b.val a.val ∈ graph.val → ZFSet.pair b.val a'.val ∈ graph.val → a = a'
  leftUnique : ∀ b b' a : GroundType C,
    ZFSet.pair b.val a.val ∈ graph.val → ZFSet.pair b'.val a.val ∈ graph.val → b = b'
  into : ∀ b a : GroundType C, ZFSet.pair b.val a.val ∈ graph.val → a.val ∈ order.val

/-- Ordinary Choice for the ground, in the exact code format needed
by the construction. The optional witness depends on the bound set. -/
def GroundOrdinalLabellings (C : CodedGround P) : Prop :=
  ∀ B : GroundType C, Nonempty (OrdinalLabels C B)

def enumEntryF : Formula 4 :=
  .ex (.ex (.ex
    ((pairAt 4 5 2).and ((pairMemAt 6 2 1).and
      ((checkCodeFormula.rename (vec3 0 1 5)).and (entryAt 3 5 0 2))))))

theorem realize_enumEntryF (C : CodedGround P) (M : GroundModelZF C)
    (s z q L : GroundType C) :
    realize GroundMem enumEntryF (vec4 s z q L) ↔
      ∃ b a : GroundType C,
        z.val = ZFSet.pair q.val b.val ∧ ZFSet.pair b.val a.val ∈ L.val ∧
        s.val = sequenceEntry q.val (checkCode q.val a.val) b.val := by
  simp only [enumEntryF,realize,ground_realize_pairAt C M,realize_pairMemAt C M,
    realize_rename,map_vec3,realize_entryAt C M]
  change (∃ b a c : GroundType C, z.val = ZFSet.pair q.val b.val ∧
    ZFSet.pair b.val a.val ∈ L.val ∧
    realize GroundMem checkCodeFormula (vec3 c a q) ∧ s.val = sequenceEntry q.val c.val b.val) ↔ _
  have chk (a c : GroundType C) :=
    realize_checkCodeFormula C M q a c
  constructor
  · rintro ⟨b,a,c,hz,ha,hc,hs⟩
    have hcc := (chk a c).1 hc
    exact ⟨b,a,hz,ha,hcc ▸ hs⟩
  · rintro ⟨b,a,hz,ha,hs⟩
    let c : GroundType C := ⟨_,checkCode_ground C M q a⟩
    exact ⟨b,a,c,hz,ha,(chk a c).2 rfl,hs⟩

section Root
variable {G : Type v} [Group G] [MulAction G P]

set_option maxHeartbeats 650000 in
/-- Build the genuine recursive name of the ordinal enumeration using
one Replacement on the actual bucket root. -/
theorem coded_enumeration_name
    (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (NJ : PowerNames.NoJunk C) (top : P) (B row : GroundType C)
    (L : OrdinalLabels C B) (x : Name P) (_dec : C.decode row.val = some x)
    (_atTop : ∀ p a, (p,a) ∈ Name.entries x → p = top)
    (_inside : ∀ b, ZFSet.pair (C.condCode top) b ∈ row.val → b ∈ B.val) :
    ∃ e : Name P, C.arena.admits e ∧ ∀ p y, (p,y) ∈ Name.entries e ↔
      p = top ∧ ∃ b a : GroundType C, ∃ t : Name P,
        ZFSet.pair (C.condCode top) b.val ∈ row.val ∧ C.decode b.val = some t ∧
        ZFSet.pair b.val a.val ∈ L.graph.val ∧ y = kpairName top (Name.check top a.val) t := by
  let q : GroundType C := ⟨C.condCode top,C.transitive (D.conditionMem top) D.conditionGround⟩
  let params := vec2 q L.graph
  have raw (z : GroundType C) (hz : z.val ∈ row.val) :
      ∃ b : GroundType C, ∃ t : Name P, z.val = ZFSet.pair q.val b.val ∧ C.decode b.val = some t := by
    obtain ⟨p,b,t,he,hd⟩ := NJ _dec _ hz
    have hpb : ZFSet.pair (C.condCode p) b ∈ row.val := he ▸ hz
    have hp := _atTop p t ((C.decode_entries _dec p t).2 ⟨b,hpb,hd⟩)
    subst p
    exact ⟨⟨b,(pair_components_ground C row.property hpb).2⟩,t,he,hd⟩
  have ext (z : GroundType C) (hz : z.val ∈ row.val) :
      ∃ s : GroundType C, realize GroundMem enumEntryF (extend s (extend z params)) ∧
        ∀ s', realize GroundMem enumEntryF (extend s' (extend z params)) → s' = s := by
    obtain ⟨b,t,hb,_⟩ := raw z hz
    obtain ⟨a,ha,he⟩ := L.total b (_inside b.val (hb ▸ hz))
    have hcG := checkCode_ground C M q a
    let p : GroundType C := ⟨sequenceEntry q.val (checkCode q.val a.val) b.val,
      rawPair_ground C M q.property (kpairRoot_ground C M q.property hcG b.property)⟩
    refine ⟨p,(realize_enumEntryF C M p z q L.graph).2 ⟨b,a,hb,he,rfl⟩,?_⟩
    intro s hs
    obtain ⟨b',a',hb',he',hr⟩ := (realize_enumEntryF C M s z q L.graph).1 hs
    have hh : b' = b := Subtype.ext (ZFSet.pair_inj.1 (hb'.symm.trans hb)).2
    subst b'
    have haa := L.rightUnique b a' a he' he
    subst a'
    exact Subtype.ext hr
  obtain ⟨Z,hZ,hMem⟩ := replace_ground_range C M row enumEntryF params ext
  have valZ (z : ZFSet.{u}) :
      z ∈ Z ↔ ∃ b a : GroundType C, ZFSet.pair q.val b.val ∈ row.val ∧
        ZFSet.pair b.val a.val ∈ L.graph.val ∧
        z = sequenceEntry q.val (checkCode q.val a.val) b.val := by
    constructor
    · intro hz
      let z' : GroundType C := ⟨z,C.transitive hz hZ⟩
      obtain ⟨r,hr,hs⟩ := (hMem z').1 hz
      obtain ⟨b,a,hb,ha,he⟩ := (realize_enumEntryF C M z' r q L.graph).1 hs
      exact ⟨b,a,hb ▸ hr,ha,he⟩
    · rintro ⟨b,a,hb,ha,rfl⟩
      let z' : GroundType C := ⟨_,rawPair_ground C M q.property
        (kpairRoot_ground C M q.property (checkCode_ground C M q a) b.property)⟩
      let r : GroundType C := ⟨_,C.transitive hb row.property⟩
      exact (hMem z').2 ⟨r,hb,(realize_enumEntryF C M z' r q L.graph).2 ⟨b,a,rfl,ha,rfl⟩⟩
  have total {b : GroundType C} (hb : ZFSet.pair q.val b.val ∈ row.val) : ∃ t, C.decode b.val = some t := by
    obtain ⟨p,d,t,he,hd⟩ := NJ _dec _ hb
    have h := (ZFSet.pair_inj.1 he).2
    exact ⟨t,h.symm ▸ hd⟩
  have childDec (b a : GroundType C) (t : Name P) (ht : C.decode b.val = some t) :
      C.decode (kpairRootCode q.val (checkCode q.val a.val) b.val) =
        some (kpairName top (Name.check top a.val) t) :=
    decode_kpairRoot C M D top (checkCode_ground C M q a) b.property (checkCode_decodes C M D top a) ht
  obtain ⟨e,he⟩ := D.decodeComplete Z hZ (by
    intro z hz
    obtain ⟨b,a,hb,_,h⟩ := (valZ z).1 hz
    obtain ⟨t,ht⟩ := total hb
    exact ⟨top,_,_,h,childDec b a t ht⟩)
  refine ⟨e,⟨Z,hZ,he⟩,?_⟩
  intro p y
  rw [C.decode_entries he]
  constructor
  · rintro ⟨d,hd,hy⟩
    obtain ⟨b,a,hb,ha,h⟩ := (valZ _).1 hd
    obtain ⟨t,ht⟩ := total hb
    obtain ⟨hp,he'⟩ := ZFSet.pair_inj.1 h
    exact ⟨D.conditionInjective hp,b,a,t,hb,ht,ha,
      Option.some.inj (hy.symm.trans (he'.symm ▸ childDec b a t ht))⟩
  · rintro ⟨rfl,b,a,t,hb,ht,ha,rfl⟩
    exact ⟨_,(valZ _).2 ⟨b,a,hb,ha,rfl⟩,childDec b a t ht⟩

end Root


section Eval
variable {G : Type v} [Group G] [MulAction G P]

theorem actual_bucket_enumeration
    (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (NJ : PowerNames.NoJunk C) (top : P) {F : Set P} (hTop : top ∈ F)
    (htop : ∀ g : G, g • top = top)
    (H : ℕ → Subgroup G) (hH : Antitone H) (n : ℕ)
    (B row : GroundType C) (L : OrdinalLabels C B)
    (x : Name P) (hx : Name.HS (acceptable H) x)
    (_dec : C.decode row.val = some x)
    (_atTop : ∀ p a, (p,a) ∈ Name.entries x → p = top)
    (_fixed : ∀ p a, (p,a) ∈ Name.entries x → FixedAt H n a)
    (_inside : ∀ b, ZFSet.pair (C.condCode top) b ∈ row.val → b ∈ B.val) :
    Nonempty (SemanticBucketChoice.Enumeration (evaluatedSetCarrier C.arena H F)
      (⟨Name.val F x,x,⟨row.val,row.property,_dec⟩,hx,rfl⟩ :
        WType C.arena (acceptable H) F)) := by
  obtain ⟨e,he,hEntry⟩ := coded_enumeration_name C M D NJ top B row L x _dec _atTop _inside
  have fix (g : G) (hg : g ∈ H n) (p : P) (y : Name P) (hp : (p,y) ∈ Name.entries e) :
      g • p = p ∧ g • y = y := by
    obtain ⟨hpTop,b,a,t,hb,ht,_,rfl⟩ := (hEntry p y).1 hp
    subst p
    have hx' := (C.decode_entries _dec top t).2 ⟨b.val,hb,ht⟩
    exact ⟨htop g,by rw [smul_kpairName _ _ (htop g),Name.smul_check _ _ (htop g),_fixed _ _ hx' g hg]⟩
  have hs : Name.HS (acceptable H) e := by
    apply (Name.hs_iff _ _).2
    refine ⟨⟨n,?_⟩,?_⟩
    · intro g hg
      apply Name.eq_iff_entries.2
      rw [Name.entries_smul]
      ext ⟨p,y⟩
      constructor
      · rintro ⟨⟨q,t⟩,ht,heq⟩
        obtain ⟨hq,ht'⟩ := fix g hg q t ht
        have heq' : (q,t) = (p,y) := (Prod.ext hq ht').symm.trans heq
        exact heq' ▸ ht
      · intro ht
        obtain ⟨hp,hy⟩ := fix g hg p y ht
        exact ⟨(p,y),ht,Prod.ext hp hy⟩
    · rintro y ⟨p,hh⟩
      obtain ⟨_,b,a,t,hb,ht,_,rfl⟩ := (hEntry p y).1 hh
      exact kpairName_hs hH top htop (check_hs H top htop _)
        (((Name.hs_iff _ _).1 hx).2 _ ⟨top,(C.decode_entries _dec top t).2 ⟨b.val,hb,ht⟩⟩)
  let Wo := evaluatedSetCarrier C.arena H F
  let E : GroundType Wo := ⟨Name.val F e,e,he,hs,rfl⟩
  have hCheck := arbitrary_checkName_admitted C M D top L.order.property
  have hOrd : L.order.val ∈ Wo.ground :=
    ⟨Name.check top L.order.val,hCheck,check_hs H top htop _,Name.val_check hTop _⟩
  let order : GroundType Wo := ⟨L.order.val,hOrd⟩
  have entryVal (z : ZFSet.{u}) : z ∈ E.val ↔
      ∃ b a : GroundType C, ∃ t : Name P,
        ZFSet.pair (C.condCode top) b.val ∈ row.val ∧ C.decode b.val = some t ∧
        ZFSet.pair b.val a.val ∈ L.graph.val ∧ z = ZFSet.pair a.val (Name.val F t) := by
    change z ∈ Name.val F e ↔ _
    rw [Name.mem_val_iff]
    constructor
    · rintro ⟨p,hp,y,hy,h⟩
      obtain ⟨_,b,a,t,hb,ht,ha,rfl⟩ := (hEntry p y).1 hy
      rw [val_kpairName hTop,Name.val_check hTop] at h
      exact ⟨b,a,t,hb,ht,ha,h.symm⟩
    · rintro ⟨b,a,t,hb,ht,ha,rfl⟩
      refine ⟨top,hTop,_,(hEntry top _).2 ⟨rfl,b,a,t,hb,ht,ha,rfl⟩,?_⟩
      rw [val_kpairName hTop,Name.val_check hTop]
  refine ⟨⟨order,L.ordinal,E,?_,?_⟩⟩
  · intro y
    constructor
    · intro hy
      change y.val ∈ Name.val F x at hy
      obtain ⟨p,_,t,hp,ht⟩ := (Name.mem_val_iff F x _).1 hy
      have hEq := _atTop p t hp
      subst p
      obtain ⟨b,hb,hd⟩ := (C.decode_entries _dec _ _).1 hp
      let b' : GroundType C := ⟨b,(pair_components_ground C row.property hb).2⟩
      obtain ⟨a,ha,hLab⟩ := L.total b' (_inside b hb)
      have hWa := Wo.transitive ha hOrd
      exact ⟨⟨a.val,hWa⟩,ha,(entryVal _).2 ⟨b',a,t,hb,hd,hLab,
        congrArg (ZFSet.pair a.val) ht.symm⟩⟩
    · rintro ⟨a,_,hy⟩
      obtain ⟨b,a',t,hb,ht,hL,h⟩ := (entryVal _).1 hy
      have ht' := (ZFSet.pair_inj.1 h).2
      exact (Name.mem_val_iff F x y.val).2 ⟨top,hTop,t,(C.decode_entries _dec _ _).2 ⟨b.val,hb,ht⟩,ht'.symm⟩
  · intro a y z _ hy hz
    obtain ⟨b,c,t,_,ht,hLab,hy'⟩ := (entryVal _).1 hy
    obtain ⟨b',c',t',_,ht',hLab',hz'⟩ := (entryVal _).1 hz
    obtain ⟨hu,hv⟩ := ZFSet.pair_inj.1 hy'
    obtain ⟨hs,hw⟩ := ZFSet.pair_inj.1 hz'
    have hc : c = c' := Subtype.ext (hu.symm.trans hs)
    subst c'
    have hb := L.leftUnique b b' c hLab hLab'
    subst b'
    have htt : t = t' := Option.some.inj (ht.symm.trans ht')
    subst t'
    exact Subtype.ext (hv.trans hw.symm)

end Eval

#print axioms coded_enumeration_name
#print axioms actual_bucket_enumeration

end KYGroundModel.GroundBucketEnumeration
