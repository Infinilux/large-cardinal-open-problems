import KYUniformGroundHS

/-! Every translated canonical name code stays in the transitive ZF
ground. After the uniform comparison theorem, the graph that maps each
entry to its translated entry is first-order, and ordinary ground
Replacement collects the new root. No ambient set of transformed names
is admitted wholesale. -/
namespace KYGroundModel.GroundNameAction

open KYForcingNames GroundDischarge GroundHS
open GroundOrbit (rawPair_ground replace_ground_range decode_literal_root)
open KaragilaYuan.InternalLos

universe u v
variable {P : Type u} {G : Type v} [Group G] [MulAction G P]

private def entryParams (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (g : G) (D : ConditionActionCodes C enc g) : Fin 4 → GroundType C :=
  ![D.conditions,D.actions,D.gCode,⟨∅,empty_ground C M⟩]

def moveEntryFormula : Formula 6 :=
  .ex (.ex (.ex (.ex (.and (.mem 3 6) (.and (.mem 1 6)
    (.and (pairAt 5 3 2) (.and (pairAt 4 1 0)
      (.and (innerPairAt 7 8 3 1) (.and (CanonicalDecoder.decodesAt 2 6)
        (.and (CanonicalDecoder.decodesAt 0 6) (moveQueryAt 2 0 6 7 8 9)))))))))))

def EntryMoves (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (g : G)
    (z s : ZFSet.{u}) : Prop :=
  ∃ (p : P) (b d : ZFSet.{u}) (x : Name P),
    z = ZFSet.pair (enc p) b ∧ s = ZFSet.pair (enc (g • p)) d ∧
      CanonicalDecoder.decode enc inj b = some x ∧
      CanonicalDecoder.decode enc inj d = some (g • x)

theorem realize_moveEntryFormula (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (g : G) (D : ConditionActionCodes (CanonicalDecoder.codedGround enc inj V hV) enc g)
    (z s : GroundType (CanonicalDecoder.codedGround enc inj V hV)) :
    realize GroundMem moveEntryFormula (extend s (extend z (entryParams _ M enc g D))) ↔
      EntryMoves enc inj g z.1 s.1 := by
  let C := CanonicalDecoder.codedGround enc inj V hV
  let ρ := extend s (extend z (entryParams C M enc g D))
  let E := fun p b q d : GroundType C ↦ extend d (extend q (extend b (extend p ρ)))
  have decodeB (p b q d : GroundType C) :
      realize GroundMem (CanonicalDecoder.decodesAt 2 6) (E p b q d) ↔
      ∃ x, CanonicalDecoder.decode enc inj b.1 = some x :=
    CanonicalDecoder.realize_decodesAt enc inj V hV M 2 6 _ D.complete D.exactCode
  have decodeD (p b q d : GroundType C) :
      realize GroundMem (CanonicalDecoder.decodesAt 0 6) (E p b q d) ↔
      ∃ y, CanonicalDecoder.decode enc inj d.1 = some y :=
    CanonicalDecoder.realize_decodesAt enc inj V hV M 0 6 _ D.complete D.exactCode
  have hMove (p b q d : GroundType C) {x y : Name P}
      (hx : CanonicalDecoder.decode enc inj b.1 = some x)
      (hy : CanonicalDecoder.decode enc inj d.1 = some y) :
      realize GroundMem (moveQueryAt 2 0 6 7 8 9) (E p b q d) ↔ g • x = y :=
    realize_moveQueryAt C M enc inj g D rfl 2 0 6 7 8 9 (E p b q d) rfl rfl rfl rfl hx hy
  simp only [moveEntryFormula,realize,ground_realize_pairAt C M,realize_innerPairAt C M]
  change (∃ p b q d : GroundType C, p.1 ∈ D.conditions.1 ∧ q.1 ∈ D.conditions.1 ∧
    z.1 = ZFSet.pair p.1 b.1 ∧ s.1 = ZFSet.pair q.1 d.1 ∧
    ZFSet.pair D.gCode.1 (ZFSet.pair p.1 q.1) ∈ D.actions.1 ∧
    realize GroundMem (CanonicalDecoder.decodesAt 2 6) (E p b q d) ∧
    realize GroundMem (CanonicalDecoder.decodesAt 0 6) (E p b q d) ∧
    realize GroundMem (moveQueryAt 2 0 6 7 8 9) (E p b q d)) ↔ _
  constructor
  · rintro ⟨p,b,q,d,hp,hq,hz,hs,hg,hb,hd,hm⟩
    obtain ⟨r,hr⟩ := D.exactCode p.1 hp
    obtain ⟨t,ht⟩ := D.exactCode q.1 hq
    have hh : g • r = t := (D.actionCorrect r t).mp (hr.symm ▸ ht.symm ▸ hg)
    obtain ⟨x,hx⟩ := (decodeB p b q d).mp hb
    obtain ⟨y,hy⟩ := (decodeD p b q d).mp hd
    have hxy := (hMove p b q d hx hy).mp hm
    exact ⟨r,b.1,d.1,x,hr.symm ▸ hz,hh.symm ▸ ht.symm ▸ hs,hx,hxy.symm ▸ hy⟩
  · rintro ⟨r,b,d,x,hz,hs,hx,hy⟩
    have hright {p t : ZFSet.{u}} (hg : ZFSet.pair p t ∈ C.ground) : t ∈ C.ground :=
      C.transitive (ZFSet.mem_pair.mpr (.inr rfl))
        (C.transitive (ZFSet.mem_pair.mpr (.inr rfl) : ({p,t} : ZFSet.{u}) ∈ ZFSet.pair p t) hg)
    let rc : GroundType C := ⟨enc r,C.transitive (D.complete r) D.conditions.2⟩
    let tc : GroundType C := ⟨enc (g • r),C.transitive (D.complete (g • r)) D.conditions.2⟩
    let bc : GroundType C := ⟨b,hright (hz ▸ z.2)⟩
    let dc : GroundType C := ⟨d,hright (hs ▸ s.2)⟩
    exact ⟨rc,bc,tc,dc,D.complete r,D.complete (g • r),hz,hs,
      (D.actionCorrect r (g • r)).mpr rfl,(decodeB rc bc tc dc).mpr ⟨x,hx⟩,
      (decodeD rc bc tc dc).mpr ⟨g • x,hy⟩,(hMove rc bc tc dc hx hy).mpr rfl⟩

theorem entryMoves_unique (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (g : G)
    {z s t : ZFSet.{u}} (hs : EntryMoves enc inj g z s) (ht : EntryMoves enc inj g z t) : s = t := by
  obtain ⟨p,b,d,x,hez,rfl,hbx,hdx⟩ := hs
  obtain ⟨q,c,e,y,hzt,rfl,hcy,hey⟩ := ht
  obtain ⟨hp,hb⟩ := ZFSet.pair_inj.mp (hez.symm.trans hzt)
  have hpq : p = q := inj hp
  subst q
  subst c
  have hexy : x = y := Option.some.inj (hbx.symm.trans hcy)
  subst y
  rw [CanonicalDecoder.decode_unique enc inj d e (g • x) hdx hey]

/-- Every translated ground name is again admitted: internal replacement
collects the unique moved entry for each original entry. -/
theorem canonicalGround_smul_admitted (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (g : G) (D : ConditionActionCodes (CanonicalDecoder.codedGround enc inj V hV) enc g)
    (x : Name P) (hx : (CanonicalDecoder.codedGround enc inj V hV).arena.admits x) :
    (CanonicalDecoder.codedGround enc inj V hV).arena.admits (g • x) := by
  let C := CanonicalDecoder.codedGround enc inj V hV
  let R := CanonicalDecoder.rootCoding enc inj V hV D.conditions.1 D.conditions.2 D.complete
  have total (a : ZFSet.{u}) : a ∈ C.ground → ∀ x : Name P, CanonicalDecoder.decode enc inj a = some x →
      ∃ a' ∈ C.ground, CanonicalDecoder.decode enc inj a' = some (g • x) := by
    induction a using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
    | h a ih =>
      intro hag x hax
      let ac : GroundType C := ⟨a,hag⟩
      have moved (z : GroundType C) (hz : z.1 ∈ a) :
          ∃ s, realize GroundMem moveEntryFormula (extend s (extend z (entryParams C M enc g D))) ∧
            ∀ t, realize GroundMem moveEntryFormula (extend t (extend z (entryParams C M enc g D))) → t = s := by
        obtain ⟨p,b,y,hzb,hby⟩ :=
          ((CanonicalDecoder.decode_complete_iff enc inj a).mp ⟨x,hax⟩) z.1 hz
        have hPairG : ZFSet.pair (enc p) b ∈ C.ground := by rw [← hzb]; exact z.2
        have hb : ZFSet.pair (enc p) b ∈ a := by rwa [← hzb]
        have hbG : b ∈ C.ground := C.transitive (ZFSet.mem_pair.mpr (.inr rfl))
          (C.transitive (ZFSet.mem_pair.mpr (.inr rfl) : ({enc p,b} : ZFSet.{u}) ∈ ZFSet.pair (enc p) b)
            hPairG)
        obtain ⟨d,hd,hdy⟩ := ih b (CanonicalDecoder.child_rank_lt hb) hbG y hby
        have hqG := C.transitive (D.complete (g • p)) D.conditions.2
        let s : GroundType C := ⟨ZFSet.pair (enc (g • p)) d,rawPair_ground C M hqG hd⟩
        have hs : EntryMoves enc inj g z.1 s.1 := ⟨p,b,d,y,hzb,rfl,hby,hdy⟩
        refine ⟨s,(realize_moveEntryFormula enc inj V hV M g D z s).mpr hs,?_⟩
        intro t ht
        exact Subtype.ext (entryMoves_unique enc inj g
          ((realize_moveEntryFormula enc inj V hV M g D z t).mp ht) hs)
      obtain ⟨a',ha',hm⟩ := replace_ground_range C M ac moveEntryFormula (entryParams C M enc g D) moved
      have hmem (s : GroundType C) : s.1 ∈ a' ↔ ∃ z : GroundType C, z.1 ∈ a ∧
          EntryMoves enc inj g z.1 s.1 := (hm s).trans (exists_congr fun z ↦
            Iff.rfl.and (realize_moveEntryFormula enc inj V hV M g D z s))
      refine ⟨a',ha',?_⟩
      refine decode_literal_root C R ha' ?_ (g • x) ?_
      · intro d hd
        obtain ⟨z,_,p,b,c,y,_,hds,_,hcy⟩ := (hmem ⟨d,C.transitive hd ha'⟩).mp hd
        exact ⟨g • p,c,g • y,hds,hcy⟩
      · intro q y
        constructor
        · intro hy
          rw [Name.entries_smul] at hy
          obtain ⟨⟨p,w⟩,hw,hpq⟩ := hy
          obtain ⟨b,hb,hdw⟩ := (CanonicalDecoder.decode_entries enc inj hax p w).mp hw
          let z : GroundType C := ⟨ZFSet.pair (enc p) b,C.transitive hb hag⟩
          obtain ⟨s,hs,_⟩ := moved z hb
          have hs' := (hmem s).mpr ⟨z,hb,(realize_moveEntryFormula enc inj V hV M g D z s).mp hs⟩
          obtain ⟨p',b',d,x',he,hsp,hb',hdy⟩ := (realize_moveEntryFormula enc inj V hV M g D z s).mp hs
          have hpb : p = p' ∧ b = b' := ⟨inj (ZFSet.pair_inj.mp he).1,(ZFSet.pair_inj.mp he).2⟩
          obtain ⟨rfl,rfl⟩ := hpb
          have hww : w = x' := Option.some.inj (hdw.symm.trans hb')
          subst x'
          obtain ⟨hq,hy'⟩ := Prod.mk.inj hpq
          exact ⟨d,hq ▸ hsp ▸ hs',hy' ▸ hdy⟩
        · rintro ⟨d,hd,hdy⟩
          let s : GroundType C := ⟨ZFSet.pair (enc q) d,C.transitive hd ha'⟩
          obtain ⟨z,hz,p,b,d',w,hzb,hs,hbw,hdw⟩ := (hmem s).mp hd
          have eqs : q = g • p ∧ d = d' := ⟨inj (ZFSet.pair_inj.mp hs).1,(ZFSet.pair_inj.mp hs).2⟩
          obtain ⟨rfl,rfl⟩ := eqs
          have he : y = g • w := Option.some.inj (hdy.symm.trans hdw)
          subst y
          rw [Name.entries_smul]
          exact ⟨(p,w),(CanonicalDecoder.decode_entries enc inj hax p w).mpr ⟨b,hzb ▸ hz,hbw⟩,rfl⟩
  obtain ⟨a,ha,hx'⟩ := hx
  exact total a ha x hx'

#print axioms realize_moveEntryFormula
#print axioms canonicalGround_smul_admitted

end KYGroundModel.GroundNameAction
