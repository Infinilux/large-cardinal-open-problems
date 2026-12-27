import KYGroundOrbitReplacement
import KYBoundedUltrapower

/-! Actual set-coded well-founded recursion in a transitive model of ZF. -/

namespace KYGroundModel.SetRecursion

open GroundDischarge GroundHS GroundOrbit KaragilaYuan.InternalLos
open scoped Classical
universe u

variable {P : Type u} (C : CodedGround P)

abbrev Carrier (Q : GroundType C) := {x : GroundType C // x.val∈Q.val}

def Edge (S : GroundType C) (a b : GroundType C) : Prop :=
  ZFSet.pair a.val b.val ∈ S.val

def Rel (Q S : GroundType C) (a b : Carrier C Q) : Prop :=
  Edge C S a.val b.val

variable {Q S : GroundType C}

instance carrier_small : Small.{u} (Carrier C Q) :=
  small_of_injective (f := fun a : Carrier C Q => (⟨a.val.val,a.property⟩ : Q.val))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : Q.val => (z : ZFSet.{u})) h)))

noncomputable def value (h : WellFounded (Rel C Q S)) : Carrier C Q → ZFSet.{u} :=
  h.fix (fun a f => ZFSet.range (fun b : {b : Carrier C Q // Rel C Q S b a} => f b.val b.property))

theorem mem_value (h : WellFounded (Rel C Q S)) (a : Carrier C Q) (z : ZFSet.{u}) :
    z ∈ value C h a ↔ ∃ b : Carrier C Q, Rel C Q S b a ∧ value C h b=z := by
  conv_lhs => rw [value, WellFounded.fix_eq]
  rw [ZFSet.mem_range]
  exact ⟨fun ⟨b,hb⟩ => ⟨b.val,b.property,hb⟩,fun ⟨b,hb,he⟩ => ⟨⟨b,hb⟩,he⟩⟩

def closedAt {n : ℕ} (Q S d : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 d.succ) (.and (.mem 0 Q.succ)
    (Axioms.all (Axioms.imp (.and (.mem 0 Q.succ.succ) (pairMemAt S.succ.succ 0 1))
      (.mem 0 d.succ.succ)))))

def subAt {n : ℕ} (a b : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 a.succ) (.mem 0 b.succ))

def rootAt {n : ℕ} (Q S x d : Fin n) : Formula n :=
  .and (.mem x d) (.and (closedAt Q S d)
    (Axioms.all (Axioms.imp (.and (.mem x.succ 0) (closedAt Q.succ S.succ 0))
      (subAt d.succ 0))))

def ClosedDomain (Q S d : GroundType C) : Prop :=
  ∀ a : GroundType C, a.val∈d.val → a.val∈Q.val ∧
    ∀ b : GroundType C, b.val∈Q.val → Edge C S b a → b.val∈d.val

def RootExact (Q S x d : GroundType C) : Prop :=
  x.val∈d.val ∧ ClosedDomain C Q S d ∧
    ∀ e : GroundType C, x.val∈e.val → ClosedDomain C Q S e → d.val⊆e.val

variable (M : GroundModelZF C)

include M in
theorem realize_closedAt {n : ℕ} (Q S d : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (closedAt Q S d) ρ ↔ ClosedDomain C (ρ Q) (ρ S) (ρ d) := by
  simp only [closedAt, ClosedDomain, Edge, realize, Axioms.realize_all, Axioms.realize_imp,
    realize_pairMemAt C M]
  change (∀ a : GroundType C, a.val∈(ρ d).val → a.val∈(ρ Q).val ∧
    ∀ b : GroundType C, b.val∈(ρ Q).val ∧ ZFSet.pair b.val a.val∈(ρ S).val →
      b.val∈(ρ d).val) ↔ _
  exact ⟨fun h a ha => ⟨(h a ha).1,fun b hb hr => (h a ha).2 b ⟨hb,hr⟩⟩,
    fun h a ha => ⟨(h a ha).1,fun b hb => (h a ha).2 b hb.1 hb.2⟩⟩

theorem realize_subAt {n : ℕ} (a b : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (subAt a b) ρ ↔ (ρ a).val⊆(ρ b).val := by
  simp only [subAt, realize, Axioms.realize_all, Axioms.realize_imp]
  change (∀ x : GroundType C, x.val∈(ρ a).val → x.val∈(ρ b).val) ↔ _
  exact ⟨fun h z hz => h ⟨z,C.transitive hz (ρ a).property⟩ hz,fun h _ hz => h hz⟩

include M in
theorem realize_rootAt {n : ℕ} (Q S x d : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (rootAt Q S x d) ρ ↔ RootExact C (ρ Q) (ρ S) (ρ x) (ρ d) := by
  simp only [rootAt, RootExact, realize, Axioms.realize_all, Axioms.realize_imp,
    realize_closedAt C M, realize_subAt C]
  exact and_congr_right' (and_congr_right' ⟨fun h a ha hc => h a ⟨ha,hc⟩,
    fun h a ha => h a ha.1 ha.2⟩)

private theorem root_unique {x d e : GroundType C}
    (hd : RootExact C Q S x d) (he : RootExact C Q S x e) : d = e :=
  Subtype.ext (ZFSet.ext (fun _ =>
    ⟨fun h => hd.2.2 e he.1 he.2.1 h,fun h => he.2.2 d hd.1 hd.2.1 h⟩))

def graphAt {n : ℕ} (S d f : Fin n) : Formula n :=
  .and (Axioms.all (Axioms.imp (.mem 0 d.succ) (.ex (pairMemAt f.succ.succ 1 0))))
    (.and (Axioms.all (Axioms.imp (.mem 0 f.succ)
      (.ex (.ex (.and (.mem 1 d.succ.succ.succ) (pairAt 2 1 0))))))
    (Axioms.all (Axioms.all (Axioms.imp (pairMemAt f.succ.succ 1 0)
      (Axioms.all (Axioms.equiv (.mem 0 1) (.ex (.and (.mem 0 d.succ.succ.succ.succ)
        (.and (pairMemAt S.succ.succ.succ.succ 0 3) (pairMemAt f.succ.succ.succ.succ 0 1))))))))))

def GraphExact (h : WellFounded (Rel C Q S)) (d f : GroundType C) : Prop :=
  ∀ p : ZFSet.{u}, p∈f.val ↔
    ∃ a : Carrier C Q, a.val.val∈d.val ∧ p=ZFSet.pair a.val.val (value C h a)

private theorem pair_right_ground {a b f : ZFSet.{u}} (hf : f ∈ C.ground)
    (hp : ZFSet.pair a b ∈ f) : b ∈ C.ground :=
  C.transitive (ZFSet.mem_pair.mpr (.inr rfl))
    (C.transitive (ZFSet.mem_pair.mpr (.inr rfl) :
      ({a,b} : ZFSet.{u}) ∈ ZFSet.pair a b) (C.transitive hp hf))

include M in
theorem realize_graphAt {n : ℕ} (Q S d f : Fin n) (ρ : Fin n → GroundType C)
    (h : WellFounded (Rel C (ρ Q) (ρ S))) (hc : ClosedDomain C (ρ Q) (ρ S) (ρ d)) :
    realize GroundMem (graphAt S d f) ρ ↔ GraphExact C h (ρ d) (ρ f) := by
  simp only [graphAt, Axioms.realize_all, Axioms.realize_imp, Axioms.realize_equiv,
    realize_pairMemAt C M, ground_realize_pairAt C M, realize]
  let D := (ρ d).val
  let F := (ρ f).val
  let Q' := ρ Q
  let S' := ρ S
  change ((∀ a : GroundType C, a.val∈D → ∃ r : GroundType C, ZFSet.pair a.val r.val∈F) ∧
    (∀ p : GroundType C, p.val∈F → ∃ a r : GroundType C,
      a.val∈D ∧ p.val=ZFSet.pair a.val r.val) ∧
    (∀ a r : GroundType C, ZFSet.pair a.val r.val∈F → ∀ t : GroundType C,
      t.val∈r.val ↔ ∃ b : GroundType C, b.val∈D ∧ Edge C S' b a ∧
        ZFSet.pair b.val t.val∈F)) ↔ _
  have hFg : F ∈ C.ground := (ρ f).property
  constructor
  · rintro ⟨htot, hparts, hrec⟩
    have hval (a : Carrier C Q') (ha : a.val.val∈D) (r : ZFSet.{u})
        (hf : ZFSet.pair a.val.val r∈F) : r=value C h a := by
      induction a using h.induction generalizing r with
      | h a ih =>
        let rc : GroundType C := ⟨r,pair_right_ground C hFg hf⟩
        apply ZFSet.ext
        intro t
        rw [mem_value C]
        constructor
        · intro ht
          let tc : GroundType C := ⟨t,C.transitive ht rc.property⟩
          obtain ⟨b,hb,heb,hpair⟩ := (hrec a.val rc hf tc).mp ht
          let bc : Carrier C Q' := ⟨b,(hc b hb).1⟩
          exact ⟨bc,heb,(ih bc heb hb t hpair).symm⟩
        · rintro ⟨b,hb,rfl⟩
          have hbd := (hc a.val ha).2 b.val b.property hb
          obtain ⟨t,ht⟩ := htot b.val hbd
          have he := ih b hb hbd t.val ht
          rw [← he]
          exact (hrec a.val rc hf t).mpr ⟨b.val,hbd,hb,ht⟩
    intro p
    constructor
    · intro hp
      obtain ⟨a,r,ha,hr⟩ := hparts ⟨p,C.transitive hp hFg⟩ hp
      let ac : Carrier C Q' := ⟨a,(hc a ha).1⟩
      exact ⟨ac,ha,hr.trans (congrArg (ZFSet.pair a.val) (hval ac ha r.val (hr ▸ hp)))⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨r,hr⟩ := htot a.val ha
      exact (hval a ha r.val hr) ▸ hr
  · intro hE
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      have hp := (hE _).mpr ⟨⟨a,(hc a ha).1⟩,ha,rfl⟩
      exact ⟨⟨_,pair_right_ground C hFg hp⟩,hp⟩
    · intro p hp
      obtain ⟨a,ha,he⟩ := (hE p.val).mp hp
      exact ⟨a.val,⟨_,pair_right_ground C hFg (he ▸ hp)⟩,ha,he⟩
    · intro a r har t
      obtain ⟨ac,ha,he⟩ := (hE _).mp har
      obtain ⟨hea,her⟩ := ZFSet.pair_injective he
      have ha' : a=ac.val := Subtype.ext hea
      subst a
      rw [her,mem_value C h]
      constructor
      · rintro ⟨b,hb,he⟩
        have hbd := (hc ac.val ha).2 b.val b.property hb
        exact ⟨b.val,hbd,hb,(hE _).mpr ⟨b,hbd,congrArg (ZFSet.pair b.val.val) he.symm⟩⟩
      · rintro ⟨b,_,heb,hbt⟩
        obtain ⟨bc,_,hbc⟩ := (hE _).mp hbt
        obtain ⟨hbe,hte⟩ := ZFSet.pair_injective hbc
        have hbb : b=bc.val := Subtype.ext hbe
        subst b
        exact ⟨bc,heb,hte.symm⟩


def certificateAt {n : ℕ} (Q S x d f : Fin n) : Formula n :=
  .and (rootAt Q S x d) (graphAt S d f)

include M in
theorem realize_certificateAt {n : ℕ} (Q S x d f : Fin n) (ρ : Fin n → GroundType C)
    (h : WellFounded (Rel C (ρ Q) (ρ S))) :
    realize GroundMem (certificateAt Q S x d f) ρ ↔
      RootExact C (ρ Q) (ρ S) (ρ x) (ρ d) ∧ GraphExact C h (ρ d) (ρ f) := by
  simp only [certificateAt, realize, realize_rootAt C M]
  exact and_congr_right (fun hd => realize_graphAt C M Q S d f ρ h hd.2.1)

def domainFormula : Formula 4 := .ex (certificateAt 3 4 2 1 0)
def graphFormula : Formula 4 := .ex (certificateAt 3 4 2 0 1)
def valueFormula : Formula 4 :=
  .ex (.ex (.and (certificateAt 4 5 3 1 0) (pairMemAt 0 3 2)))

private def env (Q S : GroundType C) : Fin 2 → GroundType C :=
  extend Q (extend S Fin.elim0)

private def HasDomain (h : WellFounded (Rel C Q S)) (a d : GroundType C) : Prop :=
  ∃ f : GroundType C, RootExact C Q S a d ∧ GraphExact C h d f

private def HasGraph (h : WellFounded (Rel C Q S)) (a f : GroundType C) : Prop :=
  ∃ d : GroundType C, RootExact C Q S a d ∧ GraphExact C h d f

private def HasValue (h : WellFounded (Rel C Q S)) (a z : GroundType C) : Prop :=
  ∃ d f : GroundType C, RootExact C Q S a d ∧ GraphExact C h d f ∧ ZFSet.pair a.val z.val∈f.val

include M in
private theorem realize_domainFormula (h : WellFounded (Rel C Q S)) (a d : GroundType C) :
    realize GroundMem domainFormula (extend d (extend a (env C Q S))) ↔ HasDomain C h a d := by
  simp only [domainFormula, HasDomain, realize]
  exact exists_congr (fun _ => realize_certificateAt C M 3 4 2 1 0 _ h)

include M in
private theorem realize_graphFormula (h : WellFounded (Rel C Q S)) (a f : GroundType C) :
    realize GroundMem graphFormula (extend f (extend a (env C Q S))) ↔ HasGraph C h a f := by
  simp only [graphFormula, HasGraph, realize]
  exact exists_congr (fun _ => realize_certificateAt C M 3 4 2 0 1 _ h)

include M in
private theorem realize_valueFormula (h : WellFounded (Rel C Q S)) (a z : GroundType C) :
    realize GroundMem valueFormula (extend z (extend a (env C Q S))) ↔ HasValue C h a z := by
  simp only [valueFormula, HasValue, realize, realize_pairMemAt C M]
  exact exists_congr (fun d => exists_congr fun f =>
    ((realize_certificateAt C M 4 5 3 1 0 (extend f (extend d
      (extend z (extend a (env C Q S))))) h).and Iff.rfl).trans and_assoc)

private theorem value_unique (h : WellFounded (Rel C Q S)) (a : Carrier C Q)
    {d f : GroundType C} (hg : GraphExact C h d f) {z : ZFSet.{u}}
    (hz : ZFSet.pair a.val.val z∈f.val) : z=value C h a := by
  obtain ⟨b,_,hb⟩ := (hg _).mp hz
  obtain ⟨he,hv⟩ := ZFSet.pair_injective hb
  have hab : a=b := Subtype.ext (Subtype.ext he)
  exact hv.trans (congrArg (value C h) hab.symm)

include M in
private theorem collect (B : GroundType C) (φ : Formula 4)
    (R : GroundType C → GroundType C → Prop)
    (hr : ∀ a b, realize GroundMem φ (extend b (extend a (env C Q S))) ↔ R a b)
    (hs : ∀ a : GroundType C, a.val∈B.val → ∃ b, R a b ∧ ∀ b', R a b' → b'=b) :
    ∃ Y : GroundType C, ∀ z : GroundType C, z.val∈Y.val ↔
      ∃ a : GroundType C, a.val∈B.val ∧ R a z := by
  obtain ⟨Y,hY,hmem⟩ := replace_ground_range C M B φ (env C Q S) (by
    intro a ha
    obtain ⟨b,hb,huniq⟩ := hs a ha
    exact ⟨b,(hr a b).mpr hb,fun b' hb' => huniq b' ((hr a b').mp hb')⟩)
  exact ⟨⟨Y,hY⟩,fun z => (hmem z).trans (exists_congr fun a =>
    and_congr_right' (hr a z))⟩

include M in
private theorem insert_ground {a T : ZFSet.{u}} (ha : a∈C.ground) (hT : T∈C.ground) :
    insert a T∈C.ground := by
  have hh := sUnion_ground C M (pair_ground C M (singleton_ground C M ha) hT)
  convert hh using 1
  exact ZFSet.ext (fun _ => by simp [ZFSet.mem_insert_iff,ZFSet.mem_singleton])

include M in
private theorem pred_ground (a : GroundType C) :
    (Q.val.sep (fun b => ZFSet.pair b a.val∈S.val))∈C.ground := by
  apply sep_ground_of_definable C M Q.property
  refine ⟨2,pairMemAt (n:=3) 1 0 2,env C S a,?_⟩
  intro b _
  exact (realize_pairMemAt C M 1 0 2 (extend b (env C S a))).symm

include M in
/-- A set-coded local recursion graph on the least ground predecessor-closed
subdomain containing the given point. The defining formulas have no
external function parameters. -/
theorem exists_local_graph (h : WellFounded (Rel C Q S)) (x : Carrier C Q) :
    ∃ f : GroundType C, HasGraph C h x.val f := by
  induction x using h.induction with
  | h x ih =>
    let B : GroundType C := ⟨Q.val.sep (fun b => ZFSet.pair b x.val.val∈S.val),
      pred_ground C M (Q:=Q) (S:=S) x.val⟩
    have hB (a : GroundType C) : a.val∈B.val ↔ a.val∈Q.val ∧ Edge C S a x.val := by
      change a.val∈Q.val.sep (fun b => ZFSet.pair b x.val.val∈S.val) ↔
        a.val∈Q.val ∧ ZFSet.pair a.val x.val.val∈S.val
      exact ZFSet.mem_sep
    have hchild (a : GroundType C) (ha : a.val∈B.val) :
        ∃ d f : GroundType C, RootExact C Q S a d ∧ GraphExact C h d f := by
      obtain ⟨f,d,hd,hf⟩ := ih ⟨a,((hB a).mp ha).1⟩ ((hB a).mp ha).2
      exact ⟨d,f,hd,hf⟩
    obtain ⟨DS,hDS⟩ := collect C M B domainFormula (HasDomain C h)
      (realize_domainFormula C M h) (by
        intro a ha
        obtain ⟨d,f,hd,hf⟩ := hchild a ha
        exact ⟨d,⟨f,hd,hf⟩,fun e ⟨_,he,_⟩ => root_unique C he hd⟩)
    obtain ⟨FS,hFS⟩ := collect C M B graphFormula (HasGraph C h)
      (realize_graphFormula C M h) (by
        intro a ha
        obtain ⟨d,f,hd,hf⟩ := hchild a ha
        refine ⟨f,⟨d,hd,hf⟩,?_⟩
        rintro g ⟨e,he,hg⟩
        have heq := root_unique C he hd
        subst e
        exact Subtype.ext (ZFSet.ext fun p => (hg p).trans (hf p).symm))
    obtain ⟨YS,hYS⟩ := collect C M B valueFormula (HasValue C h)
      (realize_valueFormula C M h) (by
        intro a ha
        let ac : Carrier C Q := ⟨a,((hB a).mp ha).1⟩
        obtain ⟨d,f,hd,hf⟩ := hchild a ha
        have hp := (hf _).mpr ⟨ac,hd.1,rfl⟩
        let z : GroundType C := ⟨_,pair_right_ground C f.property hp⟩
        refine ⟨z,⟨d,f,hd,hf,hp⟩,?_⟩
        rintro w ⟨dw,fw,_,hw,he⟩
        exact Subtype.ext (value_unique C h ac hw he))
    have hYval : YS.val = value C h x := by
      apply ZFSet.ext
      intro z
      rw [mem_value C h]
      constructor
      · intro hz
        obtain ⟨a,ha,d,f,_,hf,hp⟩ := (hYS ⟨z,C.transitive hz YS.property⟩).mp hz
        let ac : Carrier C Q := ⟨a,((hB a).mp ha).1⟩
        exact ⟨ac,((hB a).mp ha).2,(value_unique C h ac hf hp).symm⟩
      · rintro ⟨a,ha,rfl⟩
        have haB := (hB a.val).mpr ⟨a.property,ha⟩
        obtain ⟨d,f,hd,hf⟩ := hchild a.val haB
        have hp := (hf _).mpr ⟨a,hd.1,rfl⟩
        exact (hYS ⟨_,pair_right_ground C f.property hp⟩).mpr ⟨a.val,haB,d,f,hd,hf,hp⟩
    have hvx : value C h x∈C.ground := hYval ▸ YS.property
    let D : GroundType C := ⟨insert x.val.val (ZFSet.sUnion DS.val),
      insert_ground C M x.val.property (sUnion_ground C M DS.property)⟩
    have hD (p : GroundType C) : p.val∈D.val ↔ p=x.val ∨
        ∃ a e : GroundType C, a.val∈B.val ∧ HasDomain C h a e ∧ p.val∈e.val := by
      change p.val∈insert x.val.val (ZFSet.sUnion DS.val) ↔ _
      rw [ZFSet.mem_insert_iff,ZFSet.mem_sUnion]
      constructor
      · rintro (he|⟨e,he,hpe⟩)
        · exact .inl (Subtype.ext he)
        · let ec : GroundType C := ⟨e,C.transitive he DS.property⟩
          obtain ⟨a,ha,hcert⟩ := (hDS ec).mp he
          exact .inr ⟨a,ec,ha,hcert,hpe⟩
      · rintro (rfl|⟨a,e,ha,hcert,hpe⟩)
        · exact .inl rfl
        · exact .inr ⟨e.val,(hDS e).mpr ⟨a,ha,hcert⟩,hpe⟩
    have hxD := (hD x.val).mpr (.inl rfl)
    have hroot : RootExact C Q S x.val D := by
      refine ⟨hxD,?_,?_⟩
      · intro a ha
        rcases (hD a).mp ha with rfl|⟨y,e,hy,⟨f,he,hf⟩,hae⟩
        · refine ⟨x.property,?_⟩
          intro b hb hr
          have hbB := (hB b).mpr ⟨hb,hr⟩
          obtain ⟨e,f,he,hf⟩ := hchild b hbB
          exact (hD b).mpr (.inr ⟨b,e,hbB,⟨f,he,hf⟩,he.1⟩)
        · refine ⟨(he.2.1 a hae).1,?_⟩
          intro b hb hr
          exact (hD b).mpr (.inr ⟨y,e,hy,⟨f,he,hf⟩,(he.2.1 a hae).2 b hb hr⟩)
      · intro e he hcl p hp
        let pc : GroundType C := ⟨p,C.transitive hp D.property⟩
        rcases (hD pc).mp hp with hh|⟨a,d,ha,⟨g,hd,_⟩,hpd⟩
        · change pc.val∈e.val
          exact (congrArg Subtype.val hh).symm ▸ he
        · have ha' := (hB a).mp ha
          exact hd.2.2 e ((hcl x.val he).2 a ha'.1 ha'.2) hcl hpd
    let G : GroundType C :=
      ⟨insert (ZFSet.pair x.val.val (value C h x)) (ZFSet.sUnion FS.val),
        insert_ground C M (rawPair_ground C M x.val.property hvx)
          (sUnion_ground C M FS.property)⟩
    refine ⟨G,D,hroot,?_⟩
    intro p
    change p∈insert (ZFSet.pair x.val.val (value C h x)) (ZFSet.sUnion FS.val) ↔ _
    rw [ZFSet.mem_insert_iff,ZFSet.mem_sUnion]
    constructor
    · rintro (rfl|⟨f,hf,hpf⟩)
      · exact ⟨x,hxD,rfl⟩
      · let fc : GroundType C := ⟨f,C.transitive hf FS.property⟩
        obtain ⟨a,ha,e,he,hgraph⟩ := (hFS fc).mp hf
        obtain ⟨y,hy,hp⟩ := (hgraph p).mp hpf
        exact ⟨y,(hD y.val).mpr (.inr ⟨a,e,ha,⟨fc,he,hgraph⟩,hy⟩),hp⟩
    · rintro ⟨a,ha,rfl⟩
      rcases (hD a.val).mp ha with he|⟨y,e,hy,⟨f,he,hGraph⟩,hae⟩
      · have hh : a=x := Subtype.ext he
        subst a
        exact .inl rfl
      · exact .inr ⟨f.val,(hFS f).mpr ⟨y,hy,e,he,hGraph⟩,(hGraph _).mpr ⟨a,hae,rfl⟩⟩


include M in
/-- Union of the internally collected local graphs gives the entire
well-founded-recursion graph on the ground-coded domain. -/
theorem exists_ground_graph (h : WellFounded (Rel C Q S)) :
    ∃ G : GroundType C, ∀ p : ZFSet.{u}, p∈G.val ↔
      ∃ a : Carrier C Q, p=ZFSet.pair a.val.val (value C h a) := by
  obtain ⟨B,hB⟩ := collect C M Q graphFormula (HasGraph C h)
    (realize_graphFormula C M h) (by
      intro a ha
      obtain ⟨f,d,hd,hf⟩ := exists_local_graph C M h ⟨a,ha⟩
      refine ⟨f,⟨d,hd,hf⟩,?_⟩
      rintro g ⟨e,he,hg⟩
      have heq := root_unique C he hd
      subst e
      exact Subtype.ext (ZFSet.ext fun p => (hg p).trans (hf p).symm))
  refine ⟨⟨ZFSet.sUnion B.val,sUnion_ground C M B.property⟩,?_⟩
  intro p
  change p∈ZFSet.sUnion B.val ↔ _
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨f,hf,hpf⟩
    obtain ⟨a,ha,d,hd,hg⟩ := (hB ⟨f,C.transitive hf B.property⟩).mp hf
    obtain ⟨b,_,hb⟩ := (hg p).mp hpf
    exact ⟨b,hb⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨f,d,hd,hf⟩ := exists_local_graph C M h a
    exact ⟨f.val,(hB f).mpr ⟨a.val,a.property,d,hd,hf⟩,(hf _).mpr ⟨a,hd.1,rfl⟩⟩

include M in
/-- The range of the ground-coded recursion graph is itself ground-coded
and transitive, even if the input relation is not extensional. -/
theorem exists_ground_transitive_range (h : WellFounded (Rel C Q S)) :
    ∃ T : GroundType C, T.val.IsTransitive ∧ ∀ z : ZFSet.{u},
      z∈T.val ↔ ∃ a : Carrier C Q, value C h a=z := by
  obtain ⟨T,hT⟩ := collect C M Q valueFormula (HasValue C h)
    (realize_valueFormula C M h) (by
      intro a ha
      let ac : Carrier C Q := ⟨a,ha⟩
      obtain ⟨f,d,hd,hf⟩ := exists_local_graph C M h ac
      have hp := (hf _).mpr ⟨ac,hd.1,rfl⟩
      let z : GroundType C := ⟨_,pair_right_ground C f.property hp⟩
      refine ⟨z,⟨d,f,hd,hf,hp⟩,?_⟩
      rintro w ⟨dw,fw,_,hw,he⟩
      exact Subtype.ext (value_unique C h ac hw he))
  have hmem (z : ZFSet.{u}) : z∈T.val ↔ ∃ a : Carrier C Q, value C h a=z := by
    constructor
    · intro hz
      obtain ⟨a,ha,d,f,_,hf,hp⟩ := (hT ⟨z,C.transitive hz T.property⟩).mp hz
      exact ⟨⟨a,ha⟩,(value_unique C h ⟨a,ha⟩ hf hp).symm⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨f,d,hd,hf⟩ := exists_local_graph C M h a
      have hp := (hf _).mpr ⟨a,hd.1,rfl⟩
      exact (hT ⟨_,pair_right_ground C f.property hp⟩).mpr ⟨a.val,a.property,d,f,hd,hf,hp⟩
  refine ⟨T,?_,hmem⟩
  intro x hx y hy
  obtain ⟨a,rfl⟩ := (hmem x).mp hx
  obtain ⟨b,_,hb⟩ := (mem_value C h a y).mp hy
  exact (hmem y).mpr ⟨b,hb⟩

theorem value_injective (h : WellFounded (Rel C Q S))
    (he : ∀ a b : Carrier C Q, (∀ p : Carrier C Q, Rel C Q S p a ↔ Rel C Q S p b) → a=b) :
    Function.Injective (value C h) := by
  intro a
  induction a using h.induction with
  | h a ih =>
    intro b hab
    apply he a b
    intro p
    constructor
    · intro hpa
      have hv := (mem_value C h a _).mpr ⟨p,hpa,rfl⟩
      rw [hab] at hv
      obtain ⟨q,hqb,hq⟩ := (mem_value C h b _).mp hv
      exact (ih p hpa hq.symm).symm ▸ hqb
    · intro hpb
      have hv := (mem_value C h b _).mpr ⟨p,hpb,rfl⟩
      rw [← hab] at hv
      obtain ⟨q,hqa,hq⟩ := (mem_value C h a _).mp hv
      exact (ih q hqa hq) ▸ hqa


include M in
/-- Mostowski collapse onto an actual transitive set of the ground, with
the exact graph itself also in the ground. Here extensionality is used
only for injectivity and the reverse membership implication. -/
theorem exists_ground_mostowski (h : WellFounded (Rel C Q S))
    (he : ∀ a b : Carrier C Q, (∀ p : Carrier C Q, Rel C Q S p a ↔ Rel C Q S p b) → a=b) :
    ∃ T G : GroundType C, ∃ e : Carrier C Q ≃ T.val,
      T.val.IsTransitive ∧
      (∀ a b : Carrier C Q, (e a).val ∈ (e b).val ↔ Rel C Q S a b) ∧
      ∀ p : ZFSet.{u}, p∈G.val ↔ ∃ a : Carrier C Q, p=ZFSet.pair a.val.val (e a).val := by
  obtain ⟨T,ht,hT⟩ := exists_ground_transitive_range C M h
  obtain ⟨G,hG⟩ := exists_ground_graph C M h
  have hinj := value_injective C h he
  let e₀ : Carrier C Q → T.val := fun a => ⟨value C h a,(hT _).mpr ⟨a,rfl⟩⟩
  have hb : Function.Bijective e₀ := by
    refine ⟨fun _ _ h' => hinj (congrArg Subtype.val h'),?_⟩
    intro z
    obtain ⟨a,ha⟩ := (hT z.val).mp z.property
    exact ⟨a,Subtype.ext ha⟩
  let e : Carrier C Q ≃ T.val := Equiv.ofBijective e₀ hb
  refine ⟨T,G,e,ht,?_,hG⟩
  intro a b
  change value C h a∈value C h b ↔ Rel C Q S a b
  rw [mem_value C h]
  constructor
  · rintro ⟨p,hp,hh⟩
    exact (hinj hh) ▸ hp
  · intro hr
    exact ⟨a,hr,rfl⟩

/-- A plain transitive set carrier, without any forcing names. The decoder
is unused: all results here concern its membership model only. -/
abbrev plainGround (X : Set ZFSet.{u}) (hX : BoundedUltrapower.Tr X) : CodedGround PUnit.{u+1} where
  ground := X
  transitive := fun ha hb => hX ha hb
  condCode := fun _ => ∅
  decode := fun _ => none
  decode_entries := fun h => nomatch h

/-- Discharges the precise set-recursion input of the bounded-quotient
construction, using pure first-order ZF on the actual transitive carrier. -/
theorem boundedUltrapower_setRecursion (X : Set ZFSet.{u})
    (ht : BoundedUltrapower.Tr X) (hZF : ZFSyntax.WModelOfZF (BoundedUltrapower.Mem (X:=X))) :
    BoundedUltrapower.SetRecursion X := by
  intro Q S _ h
  let C := plainGround X ht
  have M : GroundModelZF C := hZF
  change WellFounded (Rel C Q S) at h
  obtain ⟨G,hG⟩ := exists_ground_graph C M h
  refine ⟨G,value C h,?_,mem_value C h⟩
  intro q z
  rw [hG]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨he,hv⟩ := ZFSet.pair_injective ha
    have hh : q=a := Subtype.ext (Subtype.ext he)
    exact hv.trans (congrArg (value C h) hh.symm)
  · intro hz
    exact ⟨q,congrArg (ZFSet.pair q.val.val) hz⟩

#print axioms KYGroundModel.SetRecursion.realize_certificateAt
#print axioms KYGroundModel.SetRecursion.exists_local_graph
#print axioms KYGroundModel.SetRecursion.exists_ground_graph
#print axioms KYGroundModel.SetRecursion.exists_ground_transitive_range
#print axioms KYGroundModel.SetRecursion.value_injective
#print axioms KYGroundModel.SetRecursion.exists_ground_mostowski
#print axioms KYGroundModel.SetRecursion.boundedUltrapower_setRecursion

end KYGroundModel.SetRecursion

