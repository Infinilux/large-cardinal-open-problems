import KYPriorTailSlice
import InternalFactorCollapse
import KYAmenableLiftGraph

/-! The actual ground code of the lift's image graph, once each sliced
child code belongs to the one owned lookup table. Outer graph entries
retain their original forcing labels; the Kuratowski pair children use top. -/
namespace KYGroundModel.PriorImageGraph
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open UniformSupportChoice.ActualNameBridge
open KaragilaYuan.InternalLos
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

/-- A Kuratowski name-pair entry with independent outer and inner labels. -/
def taggedEntryAt {n : ℕ} (z p q a b : Fin n) : Formula n :=
  .ex (.ex (.ex (.and
    (pairRootAt 2 q.succ.succ.succ a.succ.succ.succ a.succ.succ.succ)
    (.and (pairRootAt 1 q.succ.succ.succ a.succ.succ.succ b.succ.succ.succ)
      (.and (pairRootAt 0 q.succ.succ.succ 2 1)
        (pairAt z.succ.succ.succ p.succ.succ.succ 0))))))

include M in
theorem realize_taggedEntryAt {n : ℕ} (z p q a b : Fin n) (ρ : Fin n → T) :
    realize GroundMem (taggedEntryAt z p q a b) ρ ↔
      (ρ z).val = ZFSet.pair (ρ p).val (kpairRootCode (ρ q).val (ρ a).val (ρ b).val) := by
  simp only [taggedEntryAt,realize,realize_pairRootAt C M,ground_realize_pairAt C M]
  constructor
  · rintro ⟨s,t,u,hs,ht,hu,hz⟩
    change (ρ z).val = ZFSet.pair (ρ p).val u.val at hz
    change u.val = pairRootCode (ρ q).val s.val t.val at hu
    change s.val = pairRootCode (ρ q).val (ρ a).val (ρ a).val at hs
    change t.val = pairRootCode (ρ q).val (ρ a).val (ρ b).val at ht
    rw [hz,hu,hs,ht]
    rfl
  · intro h
    let s : T := ⟨_,pairRoot_ground C M (ρ q).property (ρ a).property (ρ a).property⟩
    let t : T := ⟨_,pairRoot_ground C M (ρ q).property (ρ a).property (ρ b).property⟩
    let u : T := ⟨_,pairRoot_ground C M (ρ q).property s.property t.property⟩
    exact ⟨s,t,u,rfl,rfl,rfl,h⟩

/-- Output root entry z, input root entry w, top condition, slice table. -/
def imageEntryF : Formula 4 :=
  .ex (.ex (.ex ((pairAt 4 2 1).and ((pairMemAt 6 1 0).and
    (taggedEntryAt 3 2 5 1 0)))))

include M in
theorem realize_imageEntryF (z w top S : T) :
    realize GroundMem imageEntryF (vec4 z w top S) ↔
      ∃ p b s : T, w.val = ZFSet.pair p.val b.val ∧ ZFSet.pair b.val s.val ∈ S.val ∧
        z.val = ZFSet.pair p.val (kpairRootCode top.val b.val s.val) := by
  simp only [imageEntryF,realize,ground_realize_pairAt C M,realize_pairMemAt C M,realize_taggedEntryAt C M]
  rfl

structure SliceTable (D S : T) (lift : Name P → Name P) : Prop where
  total : ∀ a : T, a.val ∈ D.val → ∃ s : T, ZFSet.pair a.val s.val ∈ S.val
  unique : ∀ a s t : T, ZFSet.pair a.val s.val ∈ S.val → ZFSet.pair a.val t.val ∈ S.val → s = t
  decoded : ∀ a s : T, ∀ x : Name P, C.decode a.val = some x →
    ZFSet.pair a.val s.val ∈ S.val → C.decode s.val = some (lift x)

include M in
set_option maxHeartbeats 1050000 in
theorem imageGraphName_owned (D₀ : RootCoding C) (NJ : PowerNames.NoJunk C)
    (D S root : T) (τ : Name P) (hRoot : C.decode root.val = some τ)
    (top : P) (lift : Name P → Name P) (hS : SliceTable C D S lift)
    (inside : ∀ p (b : T), ZFSet.pair (C.condCode p) b.val ∈ root.val → b.val ∈ D.val) :
    ∃ graph : T, C.decode graph.val = some (FirstOrder.imageGraphName top lift τ) ∧
      ∀ z, z ∈ graph.val ↔ ∃ (p : P) (b s : T), ZFSet.pair (C.condCode p) b.val ∈ root.val ∧
        ZFSet.pair b.val s.val ∈ S.val ∧
        z = ZFSet.pair (C.condCode p) (kpairRootCode (C.condCode top) b.val s.val) := by
  let q : T := ⟨C.condCode top,C.transitive (D₀.conditionMem top) D₀.conditionGround⟩
  let qCode (p : P) : T := ⟨C.condCode p,C.transitive (D₀.conditionMem p) D₀.conditionGround⟩
  let params := vec2 q S
  have raw (w : T) (hw : w.val ∈ root.val) : ∃ (p : P) (b : T) (x : Name P),
      w.val = ZFSet.pair (C.condCode p) b.val ∧ C.decode b.val = some x := by
    obtain ⟨p,b,x,he,hd⟩ := NJ hRoot w.val hw
    exact ⟨p,⟨b,(pair_components_ground C root.property (he ▸ hw)).2⟩,x,he,hd⟩
  let out (p : P) (b s : T) : T :=
    ⟨ZFSet.pair (C.condCode p) (kpairRootCode q.val b.val s.val),rawPair_ground C M (qCode p).property
      (kpairRoot_ground C M q.property b.property s.property)⟩
  have ext (w : T) (hw : w.val ∈ root.val) :
      ∃ z : T, realize GroundMem imageEntryF (extend z (extend w params)) ∧
        ∀ z' : T, realize GroundMem imageEntryF (extend z' (extend w params)) → z' = z := by
    obtain ⟨p,b,_,hw',_⟩ := raw w hw
    obtain ⟨s,hs⟩ := hS.total b (inside p b (hw' ▸ hw))
    refine ⟨out p b s,(realize_imageEntryF C M _ _ _ _).2 ⟨qCode p,b,s,hw',hs,rfl⟩,?_⟩
    intro z hz
    obtain ⟨p',b',s',he,hs',hz'⟩ := (realize_imageEntryF C M _ _ _ _).1 hz
    obtain ⟨hp,hb⟩ := ZFSet.pair_inj.1 (he.symm.trans hw')
    have hb' : b' = b := Subtype.ext hb
    subst b'
    have hss := hS.unique b s' s hs' hs
    subst s'
    exact Subtype.ext (hz'.trans (congrArg (fun x => ZFSet.pair x (kpairRootCode q.val b.val s.val)) hp))
  obtain ⟨Z,hZ,hMem⟩ := replace_ground_range C M root imageEntryF params ext
  have entries (z : ZFSet.{u}) : z ∈ Z ↔ ∃ (p : P) (b s : T),
      ZFSet.pair (C.condCode p) b.val ∈ root.val ∧ ZFSet.pair b.val s.val ∈ S.val ∧
        z = (out p b s).val := by
    constructor
    · intro hz
      let z' : T := ⟨z,C.transitive hz hZ⟩
      obtain ⟨w,hw,hz'⟩ := (hMem z').1 hz
      obtain ⟨p,b,_,he,_⟩ := raw w hw
      obtain ⟨p',b',s,he',hs,hh⟩ := (realize_imageEntryF C M z' w q S).1 hz'
      obtain ⟨hp,hb⟩ := ZFSet.pair_inj.1 (he'.symm.trans he)
      have hb' : b' = b := Subtype.ext hb
      subst b'
      exact ⟨p,b,s,he ▸ hw,hs,hh.trans (congrArg (fun x => ZFSet.pair x (kpairRootCode q.val b.val s.val)) hp)⟩
    · rintro ⟨p,b,s,hb,hs,rfl⟩
      let w : T := ⟨_,C.transitive hb root.property⟩
      exact (hMem (out p b s)).2 ⟨w,hb,(realize_imageEntryF C M _ w q S).2 ⟨qCode p,b,s,rfl,hs,rfl⟩⟩
  have child (p : P) (b : T) (hb : ZFSet.pair (C.condCode p) b.val ∈ root.val) :
      ∃ x, C.decode b.val = some x ∧ (p,x) ∈ τ.entries := by
    obtain ⟨p',b',x,he,hd⟩ := NJ hRoot _ hb
    obtain ⟨hp,hbb⟩ := ZFSet.pair_inj.1 he
    have hp' : p = p' := D₀.conditionInjective hp
    subst p'
    exact ⟨x,hbb.symm ▸ hd,(C.decode_entries hRoot p x).2 ⟨b.val,hb,hbb.symm ▸ hd⟩⟩
  have pairDec (b s : T) (x : Name P) (hx : C.decode b.val = some x)
      (hs : ZFSet.pair b.val s.val ∈ S.val) :
      C.decode (kpairRootCode q.val b.val s.val) = some (kpairName top x (lift x)) :=
    decode_kpairRoot C M D₀ top b.property s.property hx (hS.decoded b s x hx hs)
  refine ⟨⟨Z,hZ⟩,decode_literal_root C D₀ hZ ?_ (FirstOrder.imageGraphName top lift τ) ?_,entries⟩
  · intro z hz
    obtain ⟨p,b,s,hb,hs,he⟩ := (entries z).1 hz
    obtain ⟨x,hx,_⟩ := child p b hb
    exact ⟨p,_,_,he,pairDec b s x hx hs⟩
  · intro p y
    rw [FirstOrder.imageGraphName,Name.entries_ofEntries,FirstOrder.imageGraphEntries]
    constructor
    · rintro ⟨⟨r,x⟩,hx,he⟩
      have hr : r = p := congrArg Prod.fst he
      have hy : kpairName top x (lift x) = y := congrArg Prod.snd he
      subst r
      obtain ⟨b,hb,hbx⟩ := (C.decode_entries hRoot p x).1 hx
      let b' : T := ⟨b,(pair_components_ground C root.property hb).2⟩
      obtain ⟨s,hs⟩ := hS.total b' (inside p b' hb)
      exact ⟨_,(entries _).2 ⟨p,b',s,hb,hs,rfl⟩,hy ▸ pairDec b' s x hbx hs⟩
    · rintro ⟨z,hz,hy⟩
      obtain ⟨p',b,s,hb,hs,he⟩ := (entries _).1 hz
      obtain ⟨hp,hz'⟩ := ZFSet.pair_inj.1 he
      have hp' : p = p' := D₀.conditionInjective hp
      subst p'
      obtain ⟨x,hx,hxE⟩ := child p b hb
      exact ⟨(p,x),hxE,Prod.ext rfl
        (Option.some.inj ((pairDec b s x hx hs).symm.trans (hz' ▸ hy)))⟩

#print axioms imageGraphName_owned

end KYGroundModel.PriorImageGraph
