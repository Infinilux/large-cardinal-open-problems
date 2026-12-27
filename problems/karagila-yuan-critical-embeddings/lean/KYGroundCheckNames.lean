
import KYGroundRank
import KYGroundNatCheckTable

/-! Actual ground check name formation for arbitrary ground sets.
A finite formula specifies the labeled child-code graph, and internal
Replacement collects compatible child certificates. -/
namespace KYGroundModel.GroundCheck

open KYForcingNames GroundDischarge GroundHS GroundOrbit GroundRank
open KaragilaYuan.InternalLos
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

noncomputable def checkCode (q : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  ZFSet.mem_wf.fix (fun x rec => ZFSet.range (fun y : {y // y∈x} =>
    ZFSet.pair q (rec y.val y.property)))

theorem mem_checkCode (q x z : ZFSet.{u}) :
    z∈checkCode q x ↔ ∃ y∈x, z=ZFSet.pair q (checkCode q y) := by
  conv_lhs => rw [checkCode,WellFounded.fix_eq]
  rw [ZFSet.mem_range]
  exact ⟨fun ⟨y,h⟩ => ⟨y.val,y.property,h.symm⟩,fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,h.symm⟩⟩

private def graphAt {n : ℕ} (d f q : Fin n) : Formula n :=
  .and (Axioms.all (Axioms.imp (.mem 0 d.succ) (.ex (pairMemAt f.succ.succ 1 0))))
    (.and (Axioms.all (Axioms.imp (.mem 0 f.succ)
      (.ex (.ex (.and (.mem 1 d.succ.succ.succ) (pairAt 2 1 0))))))
    (Axioms.all (Axioms.all (Axioms.imp (pairMemAt f.succ.succ 1 0)
      (Axioms.all (Axioms.equiv (.mem 0 1)
        (.ex (.ex (.and (.mem 1 4) (.and
          (pairMemAt f.succ.succ.succ.succ.succ 1 0)
          (pairAt 2 q.succ.succ.succ.succ.succ 0)))))))))))

def GraphExact (q d f : ZFSet.{u}) : Prop :=
  ∀ p : ZFSet.{u}, p∈f ↔ ∃ a∈d, p=ZFSet.pair a (checkCode q a)

include M in
private theorem realize_graphAt {n : ℕ} (d f q : Fin n) (ρ : Fin n → GroundType C)
    (ht : (ρ d).val.IsTransitive) :
    realize GroundMem (graphAt d f q) ρ ↔ GraphExact (ρ q).val (ρ d).val (ρ f).val := by
  simp only [graphAt,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,
    realize_pairMemAt C M,ground_realize_pairAt C M,realize]
  let D := (ρ d).val
  let F := (ρ f).val
  let Q := (ρ q).val
  change ((∀ a : GroundType C, a.val∈D → ∃ r : GroundType C, ZFSet.pair a.val r.val∈F) ∧
    (∀ p : GroundType C, p.val∈F → ∃ a r : GroundType C,
      a.val∈D ∧ p.val=ZFSet.pair a.val r.val) ∧
    (∀ a r : GroundType C, ZFSet.pair a.val r.val∈F → ∀ t : GroundType C,
      t.val∈r.val ↔ ∃ b s : GroundType C, b.val∈a.val ∧ ZFSet.pair b.val s.val∈F ∧
        t.val=ZFSet.pair Q s.val)) ↔ GraphExact Q D F
  have hFg : F∈C.ground := (ρ f).property
  have hDg : D∈C.ground := (ρ d).property
  constructor
  · rintro ⟨htot,hparts,hrec⟩
    have hex (a : ZFSet.{u}) (ha : a∈D) (r : ZFSet.{u})
        (hf : ZFSet.pair a r∈F) : r=checkCode Q a := by
      induction a using ZFSet.mem_wf.induction generalizing r with
      | h a ih =>
        let ac : GroundType C := ⟨a,C.transitive ha hDg⟩
        let rc : GroundType C := ⟨r,(pair_components_ground C hFg hf).2⟩
        apply ZFSet.ext
        intro t
        rw [mem_checkCode]
        constructor
        · intro hr
          obtain ⟨b,s,hb,hs,he⟩ := (hrec ac rc hf ⟨t,C.transitive hr rc.property⟩).mp hr
          have e := ih b.val hb (ht.mem_trans hb ha) s.val hs
          exact ⟨b.val,hb,by rwa [e] at he⟩
        · rintro ⟨b,hb,he⟩
          have hbD := ht.mem_trans hb ha
          let bc : GroundType C := ⟨b,C.transitive hbD hDg⟩
          obtain ⟨s,hs⟩ := htot bc hbD
          have es := ih b hb hbD s.val hs
          have he' : t=ZFSet.pair Q s.val := by rwa [es]
          have htg : t∈C.ground := he'.symm ▸ rawPair_ground C M (ρ q).property s.property
          exact (hrec ac rc hf ⟨t,htg⟩).mpr ⟨bc,s,hb,hs,he'⟩
    intro z
    constructor
    · intro hz
      obtain ⟨a,r,ha,hr⟩ := hparts ⟨z,C.transitive hz hFg⟩ hz
      exact ⟨a.val,ha,hr.trans (congrArg (ZFSet.pair a.val) (hex a.val ha r.val (hr ▸ hz)))⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨s,hs⟩ := htot ⟨a,C.transitive ha hDg⟩ ha
      exact (hex a ha s.val hs) ▸ hs
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro a ha
      have hp := (h _).mpr ⟨a.val,ha,rfl⟩
      exact ⟨⟨_,(pair_components_ground C hFg hp).2⟩,hp⟩
    · intro z hz
      obtain ⟨a,ha,he⟩ := (h _).mp hz
      exact ⟨⟨a,C.transitive ha hDg⟩,⟨_,(pair_components_ground C hFg (he ▸ hz)).2⟩,ha,he⟩
    · intro a r har t
      have hval {b s : ZFSet.{u}} (hbs : ZFSet.pair b s∈F) : s=checkCode Q b := by
        obtain ⟨x,_,he⟩ := (h _).mp hbs
        obtain ⟨rfl,hs⟩ := ZFSet.pair_injective he
        exact hs
      rw [hval har,mem_checkCode]
      constructor
      · rintro ⟨b,hb,he⟩
        obtain ⟨x,hx,hxa⟩ := (h _).mp har
        have hbD := ht.mem_trans hb ((ZFSet.pair_injective hxa).1.symm ▸ hx)
        have hp := (h _).mpr ⟨b,hbD,rfl⟩
        exact ⟨⟨b,C.transitive hbD hDg⟩,⟨_,(pair_components_ground C hFg hp).2⟩,hb,hp,he⟩
      · rintro ⟨b,s,hb,hs,he⟩
        exact ⟨b.val,hb,(hval hs) ▸ he⟩

private def graphOut : Formula 3 := .ex (.and (leastTransAt 2 0) (graphAt 0 1 3))

private def childOut : Formula 3 :=
  .ex (.ex (.ex (.and (leastTransAt 4 2) (.and (graphAt 2 1 5)
    (.and (pairMemAt 1 4 0) (pairAt 3 5 0))))))

private def queryOut : Formula 3 :=
  .ex (.ex (.and (leastTransAt 3 1) (.and (graphAt 1 0 4) (pairMemAt 0 3 2))))

private def parameter (q : GroundType C) : Fin 1 → GroundType C := extend q Fin.elim0

include M in
private theorem realize_graphOut (q x f : GroundType C) :
    realize GroundMem graphOut (extend f (extend x (parameter C q))) ↔
      ∃ d : GroundType C, rootExact C x d ∧ GraphExact q.val d.val f.val := by
  simp only [graphOut,realize,realize_leastTransAt C]
  apply exists_congr
  intro d
  exact and_congr_right fun hd => realize_graphAt C M 0 1 3 _ hd.2.1

include M in
private theorem realize_childOut (q x z : GroundType C) :
    realize GroundMem childOut (extend z (extend x (parameter C q))) ↔
      ∃ d f : GroundType C, rootExact C x d ∧ GraphExact q.val d.val f.val ∧
        z.val=ZFSet.pair q.val (checkCode q.val x.val) := by
  simp only [childOut,realize,realize_leastTransAt C,realize_pairMemAt C M,ground_realize_pairAt C M]
  constructor
  · rintro ⟨d,f,r,hd,hf,hr,hz⟩
    have hf' : GraphExact q.val d.val f.val := (realize_graphAt C M 2 1 5 _ hd.2.1).mp hf
    obtain ⟨y,_,hy⟩ := (hf' _).mp hr
    obtain ⟨rfl,he⟩ := ZFSet.pair_injective hy
    change z.val=ZFSet.pair q.val r.val at hz
    change r.val=checkCode q.val x.val at he
    exact ⟨d,f,hd,hf',by rwa [he] at hz⟩
  · rintro ⟨d,f,hd,hf,hz⟩
    have hr := (hf _).mpr ⟨x.val,hd.1,rfl⟩
    let r : GroundType C := ⟨_,(pair_components_ground C f.property hr).2⟩
    exact ⟨d,f,r,hd,(realize_graphAt C M 2 1 5 _ hd.2.1).mpr hf,hr,hz⟩

private theorem hull_unique {x d e : GroundType C} (hd : rootExact C x d) (he : rootExact C x e) :
    d=e := Subtype.ext (ZFSet.ext fun _ => ⟨fun h => hd.2.2 e he.1 he.2.1 h,
      fun h => he.2.2 d hd.1 hd.2.1 h⟩)

include M in
private theorem insert_ground {a b : ZFSet.{u}} (ha : a∈C.ground) (hb : b∈C.ground) :
    insert a b∈C.ground := by
  have h := sUnion_ground C M (pair_ground C M (singleton_ground C M ha) hb)
  convert h using 1
  apply ZFSet.ext
  intro b
  simp [ZFSet.mem_insert_iff,ZFSet.mem_singleton]

include M in
private theorem mem_hull (x d : GroundType C) (hd : rootExact C x d) (z : ZFSet.{u}) :
    z∈d.val ↔ z=x.val ∨
      ∃ y e : GroundType C, y.val∈x.val ∧ rootExact C y e ∧ z∈e.val := by
  obtain ⟨B,hBg,hB'⟩ := replace_ground_range C M x GroundRank.rootOut Fin.elim0 (by
    intro y _
    obtain ⟨e,he⟩ := exists_least_ground_transitive C M y
    have H (e : GroundType C) :
        realize GroundMem GroundRank.rootOut (extend e (extend y Fin.elim0)) ↔ rootExact C y e :=
      realize_leastTransAt C 1 0 _
    exact ⟨e,(H e).mpr he,fun f hf => hull_unique C ((H f).mp hf) he⟩)
  have hB (r : GroundType C) : r.val∈B ↔
      ∃ y : GroundType C, y.val∈x.val ∧ rootExact C y r :=
    (hB' r).trans (exists_congr fun y => Iff.rfl.and (realize_leastTransAt C 1 0 _))
  let T := ZFSet.sUnion B
  let D : GroundType C := ⟨insert x.val T,
    insert_ground C M x.property (sUnion_ground C M hBg)⟩
  have hxD : x.val∈D.val := ZFSet.mem_insert_iff.mpr (.inl rfl)
  have hDT : D.val.IsTransitive := by
    intro b hb c hc
    change b∈insert x.val T at hb
    change c∈insert x.val T
    apply ZFSet.mem_insert_iff.mpr
    right
    rcases ZFSet.mem_insert_iff.mp hb with h|hb
    · rw [h] at hc
      let y : GroundType C := ⟨c,C.transitive hc x.property⟩
      obtain ⟨e,he⟩ := exists_least_ground_transitive C M y
      exact ZFSet.mem_sUnion.mpr ⟨e.val,(hB e).mpr ⟨y,hc,he⟩,he.1⟩
    · obtain ⟨e,he,hb'⟩ := ZFSet.mem_sUnion.mp hb
      obtain ⟨y,_,hroot⟩ := (hB ⟨e,C.transitive he hBg⟩).mp he
      exact ZFSet.mem_sUnion.mpr ⟨e,he,hroot.2.1.mem_trans hc hb'⟩
  constructor
  · intro hz
    have h := hd.2.2 D hxD hDT hz
    change z∈insert x.val T at h
    rcases ZFSet.mem_insert_iff.mp h with h|h
    · exact .inl h
    · obtain ⟨e,he,hze⟩ := ZFSet.mem_sUnion.mp h
      let g : GroundType C := ⟨e,C.transitive he hBg⟩
      obtain ⟨y,hy,hroot⟩ := (hB g).mp he
      exact .inr ⟨y,g,hy,hroot,hze⟩
  · rintro (rfl|⟨y,e,hy,he,hze⟩)
    · exact hd.1
    · exact he.2.2 d (hd.2.1.mem_trans hy hd.1) hd.2.1 hze

include M in
/-- The actual check-code graph is a ground set, not an external
recursive assignment assumed to be ground. -/
theorem exists_ground_check_graph (q x : GroundType C) :
    ∃ d f : GroundType C, rootExact C x d ∧ GraphExact q.val d.val f.val := by
  have H (a : ZFSet.{u}) : ∀ ha : a∈C.ground,
      ∃ d f : GroundType C, rootExact C ⟨a,ha⟩ d ∧ GraphExact q.val d.val f.val := by
    induction a using ZFSet.mem_wf.induction with
    | h a ih =>
      intro ha
      let x : GroundType C := ⟨a,ha⟩
      obtain ⟨d,hd⟩ := exists_least_ground_transitive C M x
      obtain ⟨F,hFg,hF'⟩ := replace_ground_range C M x graphOut (parameter C q) (by
        intro y hy
        obtain ⟨e,f,he,hf⟩ := ih y.val hy y.property
        refine ⟨f,(realize_graphOut C M q y f).mpr ⟨e,he,hf⟩,?_⟩
        intro g hg
        obtain ⟨e',he',hg'⟩ := (realize_graphOut C M q y g).mp hg
        rw [hull_unique C he' he] at hg'
        exact Subtype.ext (ZFSet.ext fun z => (hg' z).trans (hf z).symm))
      obtain ⟨S,hSg,hS'⟩ := replace_ground_range C M x childOut (parameter C q) (by
        intro y hy
        obtain ⟨e,f,he,hf⟩ := ih y.val hy y.property
        have hp := (hf _).mpr ⟨y.val,he.1,rfl⟩
        let s : GroundType C := ⟨_,rawPair_ground C M q.property (pair_components_ground C f.property hp).2⟩
        refine ⟨s,(realize_childOut C M q y s).mpr ⟨e,f,he,hf,rfl⟩,?_⟩
        intro g hg
        obtain ⟨_,_,_,_,hg'⟩ := (realize_childOut C M q y g).mp hg
        exact Subtype.ext hg')
      have hF (g : GroundType C) : g.val∈F ↔ ∃ y : GroundType C, y.val∈a ∧
          ∃ e : GroundType C, rootExact C y e ∧ GraphExact q.val e.val g.val :=
        (hF' g).trans (exists_congr fun y => Iff.rfl.and (realize_graphOut C M q y g))
      have hS (g : GroundType C) : g.val∈S ↔ ∃ y : GroundType C, y.val∈a ∧
          ∃ e f : GroundType C, rootExact C y e ∧ GraphExact q.val e.val f.val ∧
            g.val=ZFSet.pair q.val (checkCode q.val y.val) :=
        (hS' g).trans (exists_congr fun y => Iff.rfl.and (realize_childOut C M q y g))
      have hR : S=checkCode q.val a := by
        ext z
        rw [mem_checkCode]
        constructor
        · intro hz
          obtain ⟨y,hy,_,_,_,_,he⟩ := (hS ⟨z,C.transitive hz hSg⟩).mp hz
          exact ⟨y.val,hy,he⟩
        · rintro ⟨y,hy,rfl⟩
          let b : GroundType C := ⟨y,C.transitive hy ha⟩
          obtain ⟨e,f,he,hf⟩ := ih y hy b.property
          have hp := (hf _).mpr ⟨b.val,he.1,rfl⟩
          let g : GroundType C := ⟨_,rawPair_ground C M q.property (pair_components_ground C f.property hp).2⟩
          exact (hS g).mpr ⟨b,hy,e,f,he,hf,rfl⟩
      let f : GroundType C := ⟨insert (ZFSet.pair a (checkCode q.val a)) (ZFSet.sUnion F),
        insert_ground C M (rawPair_ground C M ha (hR ▸ hSg)) (sUnion_ground C M hFg)⟩
      refine ⟨d,f,hd,?_⟩
      intro z
      change z∈insert (ZFSet.pair a (checkCode q.val a)) (ZFSet.sUnion F) ↔ _
      rw [ZFSet.mem_insert_iff,ZFSet.mem_sUnion]
      constructor
      · rintro (rfl|⟨g,hg,hzg⟩)
        · exact ⟨a,hd.1,rfl⟩
        · obtain ⟨y,hy,e,he,hgr⟩ := (hF ⟨g,C.transitive hg hFg⟩).mp hg
          obtain ⟨b,hbe,hzb⟩ := (hgr z).mp hzg
          exact ⟨b,(mem_hull C M x d hd b).mpr (.inr ⟨y,e,hy,he,hbe⟩),hzb⟩
      · rintro ⟨b,hbd,rfl⟩
        rcases (mem_hull C M x d hd b).mp hbd with h|⟨y,e,hy,he,hbe⟩
        · exact .inl (congrArg (fun z : ZFSet.{u} => ZFSet.pair z (checkCode q.val z)) h)
        · obtain ⟨e',g,he',hg⟩ := ih y.val hy y.property
          have h := hull_unique C he' he
          subst e'
          exact .inr ⟨g.val,(hF g).mpr ⟨y,hy,e,he,hg⟩,(hg _).mpr ⟨b,hbe,rfl⟩⟩
  exact H x.val x.property

include M in
theorem checkCode_ground (q x : GroundType C) : checkCode q.val x.val∈C.ground := by
  obtain ⟨d,f,hd,hf⟩ := exists_ground_check_graph C M q x
  have hp := (hf _).mpr ⟨x.val,hd.1,rfl⟩
  exact (pair_components_ground C f.property hp).2

/-- One pure formula for the exact output code of any ground check
name, with only the fixed top-condition code as parameter. -/
def checkCodeFormula : Formula 3 := queryOut

include M in
theorem realize_checkCodeFormula (q x z : GroundType C) :
    realize GroundMem checkCodeFormula (extend z (extend x (parameter C q))) ↔
      z.val=checkCode q.val x.val := by
  simp only [checkCodeFormula,queryOut,realize,realize_leastTransAt C,realize_pairMemAt C M]
  constructor
  · rintro ⟨d,f,hd,hf,hr⟩
    have hf' : GraphExact q.val d.val f.val := (realize_graphAt C M 1 0 4 _ hd.2.1).mp hf
    obtain ⟨y,_,hy⟩ := (hf' _).mp hr
    obtain ⟨rfl,he⟩ := ZFSet.pair_injective hy
    exact he
  · intro hz
    obtain ⟨d,f,hd,hf⟩ := exists_ground_check_graph C M q x
    refine ⟨d,f,hd,(realize_graphAt C M 1 0 4 _ hd.2.1).mpr hf,(hf _).mpr ⟨x.val,hd.1,?_⟩⟩
    change ZFSet.pair x.val z.val=ZFSet.pair x.val (checkCode q.val x.val)
    rw [hz]

variable [Preorder P]

omit [Preorder P] in
include M in
theorem checkCode_decodes (D : RootCoding C) (top : P) (x : GroundType C) :
    C.decode (checkCode (C.condCode top) x.val)=some (Name.check top x.val) := by
  have hq := C.transitive (D.conditionMem top) D.conditionGround
  let q : GroundType C := ⟨C.condCode top,hq⟩
  have H (a : ZFSet.{u}) : ∀ ha : a∈C.ground,
      C.decode (checkCode q.val a)=some (Name.check top a) := by
    induction a using ZFSet.mem_wf.induction with
    | h a ih =>
      intro ha
      apply decode_literal_root C D (checkCode_ground C M q ⟨a,ha⟩)
      · intro z hz
        obtain ⟨b,hb,he⟩ := (mem_checkCode q.val a z).mp hz
        exact ⟨top,checkCode q.val b,Name.check top b,he,ih b hb (C.transitive hb ha)⟩
      · intro p y
        rw [generic_check_entry_iff]
        constructor
        · rintro ⟨rfl,b,hb,rfl⟩
          exact ⟨checkCode q.val b,(mem_checkCode _ _ _).mpr ⟨b,hb,rfl⟩,
            ih b hb (C.transitive hb ha)⟩
        · rintro ⟨b,hb,hdec⟩
          obtain ⟨c,hc,he⟩ := (mem_checkCode _ _ _).mp hb
          obtain ⟨hp,rfl⟩ := ZFSet.pair_injective he
          exact ⟨D.conditionInjective hp,c,hc,
            Option.some.inj (hdec.symm.trans (ih c hc (C.transitive hc ha)))⟩
  exact H x.val x.property

omit [Preorder P] in
include M in
theorem arbitrary_checkName_admitted (D : RootCoding C) (top : P) {x : ZFSet.{u}}
    (hx : x∈C.ground) : C.arena.admits (Name.check top x) :=
  ⟨checkCode (C.condCode top) x,checkCode_ground C M
    ⟨_,C.transitive (D.conditionMem top) D.conditionGround⟩ ⟨x,hx⟩,
    checkCode_decodes C M D top ⟨x,hx⟩⟩

#print axioms KYGroundModel.GroundCheck.exists_ground_check_graph
#print axioms KYGroundModel.GroundCheck.realize_checkCodeFormula
#print axioms KYGroundModel.GroundCheck.arbitrary_checkName_admitted
end KYGroundModel.GroundCheck

