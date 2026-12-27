import KYGroundWellorderLabels
import KYPriorGroundUltrapower
import KYSetRecursion

namespace KYGroundModel.GroundAbsoluteWellOrders
open GroundDischarge GroundHS GroundOrbit SetRecursion KaragilaYuan.InternalLos
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def GroundLeast (Q S : GroundType C) : Prop :=
  ∀ B : GroundType C, B.val ⊆ Q.val → (∃ a : GroundType C, a.val ∈ B.val) →
    ∃ x : GroundType C, x.val ∈ B.val ∧
      ∀ y : GroundType C, y.val ∈ B.val → ¬ Edge C S y x

def hasRanking : Formula 3 := .ex (.ex (certificateAt 3 4 2 1 0))

include M in
theorem realize_hasRanking (Q S x : GroundType C) :
    realize GroundMem hasRanking (vec3 x Q S) ↔
      ∃ d f : GroundType C, RootExact C Q S x d ∧
        realize GroundMem (graphAt (n:=3) 2 0 1) (vec3 d f S) := by
  simp only [hasRanking,certificateAt,realize,realize_rootAt C M]
  have hm (d f : GroundType C) :
      realize GroundMem (graphAt 4 1 0) (extend f (extend d (vec3 x Q S))) ↔
      realize GroundMem (graphAt (n:=3) 2 0 1) (vec3 d f S) := by
    simp only [graphAt,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,
      realize_pairMemAt C M,ground_realize_pairAt C M,realize]
    rfl
  exact exists_congr fun d => exists_congr fun f => Iff.rfl.and (hm d f)

include M in
theorem graph_edges_ground (S d f : GroundType C)
    (hg : realize GroundMem (graphAt (n:=3) 2 0 1) (vec3 d f S)) :
    (∀ a : Carrier C d, ∃ y : GroundType C, ZFSet.pair a.val.val y.val ∈ f.val) ∧
      ∀ a b : Carrier C d, ∀ x y : GroundType C,
        Rel C d S a b → ZFSet.pair a.val.val x.val ∈ f.val →
        ZFSet.pair b.val.val y.val ∈ f.val → x.val ∈ y.val := by
  simp only [graphAt,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,
    realize_pairMemAt C M,ground_realize_pairAt C M,realize] at hg
  obtain ⟨htot,_,hrec⟩ := hg
  refine ⟨fun a => htot a.val a.property,?_⟩
  intro a b x y hab hx hy
  exact (hrec b.val y hy x).2 ⟨a.val,a.property,hab,hx⟩

include M in
theorem acc_of_hasRanking {Q S : GroundType C} (a : Carrier C Q)
    (h : realize GroundMem hasRanking (vec3 a.val Q S)) :
    Acc (Rel C Q S) a := by
  obtain ⟨d,f,hroot,hf⟩ := (realize_hasRanking C M Q S a.val).1 h
  obtain ⟨ht,hr⟩ := graph_edges_ground C M S d f hf
  choose w hw using ht
  have wfD : WellFounded (Rel C d S) :=
    Subrelation.wf (fun {b c} hbc => hr b c (w b) (w c) hbc (hw b) (hw c))
      (InvImage.wf (fun b : Carrier C d => (w b).val) ZFSet.mem_wf)
  have lift (b : Carrier C d) (hb : Acc (Rel C d S) b) :
      ∀ b' : Carrier C Q, b'.val = b.val → Acc (Rel C Q S) b' := by
    induction hb with
    | intro x _ ih =>
      intro x' hx
      apply Acc.intro
      intro y hy
      change Edge C S y.val x'.val at hy
      have hy' : Edge C S y.val x.val := hx ▸ hy
      have hd := (hroot.2.1 x.val x.property).2 y.val y.property hy'
      exact ih ⟨y.val,hd⟩ hy' y rfl
  exact lift ⟨a.val,hroot.1⟩ (wfD.apply _) a rfl

include M in
private theorem insert_ground {a B : ZFSet.{u}} (ha : a∈C.ground) (hB : B∈C.ground) :
    insert a B∈C.ground := by
  have hh := sUnion_ground C M (pair_ground C M (singleton_ground C M ha) hB)
  convert hh using 1
  exact ZFSet.ext (fun _ => by simp [ZFSet.mem_insert_iff,ZFSet.mem_singleton])

include M in
theorem hasRanking_of_acc {Q S : GroundType C}
    (trans : ∀ a b c : Carrier C Q, Rel C Q S a b → Rel C Q S b c → Rel C Q S a c)
    (a : Carrier C Q) (h : Acc (Rel C Q S) a) :
    realize GroundMem hasRanking (vec3 a.val Q S) := by
  have hpred : (Q.val.sep (fun b => ZFSet.pair b a.val.val ∈ S.val)) ∈ C.ground := by
    apply sep_ground_of_definable C M Q.property
    refine ⟨2,pairMemAt (n:=3) 1 0 2,vec2 S a.val,?_⟩
    intro x _
    exact (realize_pairMemAt C M 1 0 2 (extend x (vec2 S a.val))).symm
  let D : GroundType C := ⟨insert a.val.val (Q.val.sep (fun b => ZFSet.pair b a.val.val ∈ S.val)),
    insert_ground C M a.val.property hpred⟩
  have hD (x : GroundType C) : x.val ∈ D.val ↔ x = a.val ∨ x.val ∈ Q.val ∧ Edge C S x a.val := by
    change x.val∈insert _ _ ↔ _
    rw [ZFSet.mem_insert_iff,ZFSet.mem_sep]
    exact or_congr ⟨Subtype.ext,congrArg Subtype.val⟩ Iff.rfl
  have hd : RootExact C Q S a.val D := by
    refine ⟨(hD a.val).2 (.inl rfl),?_,?_⟩
    · intro x hx
      rcases (hD x).1 hx with rfl | ⟨hx,hr⟩
      · exact ⟨a.property,fun y hy hyr => (hD y).2 (.inr ⟨hy,hyr⟩)⟩
      · exact ⟨hx,fun y hy hyr => (hD y).2 (.inr ⟨hy,trans ⟨y,hy⟩ ⟨x,hx⟩ a hyr hr⟩)⟩
    · intro E he hc z hz
      let z' : GroundType C := ⟨z,C.transitive hz D.property⟩
      rcases (hD z').1 hz with heq | ⟨hh,hr⟩
      · change z'.val ∈ E.val
        rw [heq]
        exact he
      · exact (hc a.val he).2 z' hh hr
  have allAcc (x : Carrier C D) : Acc (Rel C Q S) ⟨x.val,(hd.2.1 x.val x.property).1⟩ := by
    rcases (hD x.val).1 x.property with hEq | ⟨_,hx⟩
    · have he : (⟨x.val,(hd.2.1 x.val x.property).1⟩ : Carrier C Q) = a := Subtype.ext hEq
      exact he.symm ▸ h
    · exact h.inv hx
  have lift (x : Carrier C Q) (ha : Acc (Rel C Q S) x) :
      ∀ x' : Carrier C D, x'.val = x.val → Acc (Rel C D S) x' := by
    induction ha with
    | intro y _ ih =>
      intro y' he
      apply Acc.intro
      intro z hz
      change Edge C S z.val y'.val at hz
      have hz' : Edge C S z.val y.val := he ▸ hz
      exact ih ⟨z.val,(hd.2.1 z.val z.property).1⟩ hz' z rfl
  have wfD : WellFounded (Rel C D S) := ⟨fun x => lift _ (allAcc x) x rfl⟩
  obtain ⟨f,hf⟩ := exists_ground_graph C M wfD
  have hc : ClosedDomain C D S D := fun _ hx => ⟨hx,fun _ hy _ => hy⟩
  refine (realize_hasRanking C M Q S a.val).2 ⟨D,f,hd,?_⟩
  apply (realize_graphAt C M 0 2 0 1 (vec3 D f S) wfD hc).2
  intro z
  exact (hf z).trans ⟨fun ⟨b,hb⟩ => ⟨b,b.property,hb⟩,fun ⟨b,_,hb⟩ => ⟨b,hb⟩⟩

include M in
set_option maxHeartbeats 1200000 in
theorem wellFounded_of_groundLeast {Q S : GroundType C}
    (trans : ∀ a b c : Carrier C Q, Rel C Q S a b → Rel C Q S b c → Rel C Q S a c)
    (least : GroundLeast C Q S) : WellFounded (Rel C Q S) := by
  let bad : ZFSet.{u} → Prop := fun z =>
    ∃ hz : z∈C.ground, ¬ realize GroundMem hasRanking (vec3 ⟨z,hz⟩ Q S)
  have hbad : Q.val.sep bad ∈ C.ground := by
    apply sep_ground_of_definable C M Q.property
    refine ⟨2,Formula.not hasRanking,vec2 Q S,?_⟩
    intro x _
    change bad x.val ↔ ¬ realize GroundMem hasRanking (vec3 x Q S)
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨x.property,h⟩⟩
  let B : GroundType C := ⟨Q.val.sep bad,hbad⟩
  have hB (z : ZFSet.{u}) : z ∈ B.val ↔ z∈Q.val ∧ bad z := ZFSet.mem_sep
  constructor
  intro a
  by_contra h
  have hBa : a.val.val ∈ B.val := (hB _).2 ⟨a.property,a.val.property,
    fun hf => h (acc_of_hasRanking C M a hf)⟩
  obtain ⟨b,hb,hmin⟩ := least B (fun z hz => ((hB z).1 hz).1) ⟨a.val,hBa⟩
  let b' : Carrier C Q := ⟨b,((hB _).1 hb).1⟩
  have hacc : Acc (Rel C Q S) b' := by
    apply Acc.intro
    intro y hy
    by_contra hyacc
    have hybad : y.val.val ∈ B.val := (hB _).2 ⟨y.property,y.val.property,
      fun hf => hyacc (acc_of_hasRanking C M y hf)⟩
    exact hmin y.val hybad hy
  obtain ⟨_,hn⟩ := ((hB _).1 hb).2
  exact hn (hasRanking_of_acc C M trans b' hacc)

#print axioms wellFounded_of_groundLeast

/-- The least-member form of ground Choice for the fixed set Q. It is
tested only on internal subsets, exactly as in the prior ground ultrapower. -/
def InternalWellOrderingOn (Q R : GroundType C) : Prop :=
  ∀ A : GroundType C, A.val ⊆ Q.val → (∃ x : GroundType C, x.val ∈ A.val) →
    ∃! x : GroundType C, x.val ∈ A.val ∧
      ∀ y : GroundType C, y.val ∈ A.val → y = x ∨ ZFSet.pair x.val y.val ∈ R.val

def strictPair : Formula 1 :=
  .ex (.ex ((pairAt 2 1 0).and (.not (.eq 1 0))))

include M in
theorem strictification {Q R : GroundType C} (choice : InternalWellOrderingOn C Q R) :
    ∃ S : GroundType C,
      (∀ a b c : Carrier C Q, Rel C Q S a b → Rel C Q S b c → Rel C Q S a c) ∧
      GroundLeast C Q S ∧
      ∀ a b : Carrier C Q, Rel C Q S a b ∨ a = b ∨ Rel C Q S b a := by
  let test (p : ZFSet.{u}) := ∃ a b : GroundType C, p = ZFSet.pair a.val b.val ∧ a ≠ b
  have hs : R.val.sep test ∈ C.ground := by
    apply sep_ground_of_definable C M R.property
    refine ⟨0,strictPair,Fin.elim0,?_⟩
    intro z _
    simp only [test,strictPair,realize,ground_realize_pairAt C M]
    exact ⟨fun ⟨a,b,h,hab⟩ => ⟨a,b,h,hab⟩,fun ⟨a,b,h,hab⟩ => ⟨a,b,h,hab⟩⟩
  let S : GroundType C := ⟨R.val.sep test,hs⟩
  have se (a b : GroundType C) : Edge C S a b ↔ ZFSet.pair a.val b.val ∈ R.val ∧ a ≠ b := by
    change ZFSet.pair a.val b.val ∈ R.val.sep test ↔ _
    rw [ZFSet.mem_sep]
    refine and_congr_right' ⟨?_,fun h => ⟨a,b,rfl,h⟩⟩
    rintro ⟨c,d,h,he⟩
    obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 h
    exact fun heq => he ((Subtype.ext ha : a = c).symm.trans (heq.trans (Subtype.ext hb : b = d)))
  have asym (a b : Carrier C Q) : Rel C Q S a b → ¬ Rel C Q S b a := by
    intro hab hba
    let D : GroundType C := ⟨{a.val.val,b.val.val}, pair_ground C M a.val.property b.val.property⟩
    have hD (z : GroundType C) : z.val ∈ D.val ↔ z = a.val ∨ z = b.val :=
      ZFSet.mem_pair.trans (or_congr ⟨Subtype.ext,congrArg Subtype.val⟩ ⟨Subtype.ext,congrArg Subtype.val⟩)
    obtain ⟨d,hd,hu⟩ := choice D
      (fun z hz => (ZFSet.mem_pair.1 hz).elim (fun h => h.symm ▸ a.property) (fun h => h.symm ▸ b.property))
      ⟨a.val,(hD _).2 (.inl rfl)⟩
    have hh (x y : GroundType C) (hc : ZFSet.pair x.val y.val ∈ R.val)
        (shift : ∀ z : GroundType C, z.val ∈ D.val → z = x ∨ z = y) :
        ∀ z : GroundType C, z.val ∈ D.val → z = x ∨ ZFSet.pair x.val z.val ∈ R.val := by
      intro z hz
      rcases shift z hz with rfl | rfl
      · exact .inl rfl
      · exact .inr hc
    have haa := hu a.val ⟨(hD _).2 (.inl rfl),
      hh a.val b.val ((se _ _).1 hab).1 (fun z hz => (hD z).1 hz)⟩
    have hbb := hu b.val ⟨(hD _).2 (.inr rfl),
      hh b.val a.val ((se _ _).1 hba).1 (fun z hz => (hD z).1 hz |>.symm)⟩
    exact ((se _ _).1 hab).2 (haa.trans hbb.symm)
  have tri (a b : Carrier C Q) : Rel C Q S a b ∨ a = b ∨ Rel C Q S b a := by
    by_cases hEq : a = b
    · exact .inr (.inl hEq)
    have hab : a.val ≠ b.val := fun h => hEq (Subtype.ext h)
    let D : GroundType C := ⟨{a.val.val,b.val.val}, pair_ground C M a.val.property b.val.property⟩
    obtain ⟨z,hz,_⟩ := choice D
      (fun z hz => (ZFSet.mem_pair.1 hz).elim (fun h => h.symm ▸ a.property) (fun h => h.symm ▸ b.property))
      ⟨a.val,ZFSet.mem_pair.2 (.inl rfl)⟩
    rcases ZFSet.mem_pair.1 hz.1 with h | h
    · have hza : z = a.val := Subtype.ext h
      have hh := (hz.2 b.val (ZFSet.mem_pair.2 (.inr rfl))).resolve_left (fun he => hab (hza.symm.trans he.symm))
      exact .inl ((se _ _).2 ⟨hza ▸ hh,hab⟩)
    · have hzb : z = b.val := Subtype.ext h
      have hh := (hz.2 a.val (ZFSet.mem_pair.2 (.inl rfl))).resolve_left (fun he => hab (he.trans hzb))
      exact .inr (.inr ((se _ _).2 ⟨hzb ▸ hh,hab.symm⟩))
  have least : GroundLeast C Q S := by
    intro D hD hn
    obtain ⟨a,ha,_⟩ := choice D hD hn
    refine ⟨a,ha.1,?_⟩
    intro b hb hba
    obtain ⟨_,hba'⟩ := (se b a).1 hba
    have hab := (ha.2 b hb).resolve_left hba'
    exact asym ⟨b,hD hb⟩ ⟨a,hD ha.1⟩ hba ((se a b).2 ⟨hab,hba'.symm⟩)
  have trans (a b c : Carrier C Q) (hab : Rel C Q S a b) (hbc : Rel C Q S b c) :
      Rel C Q S a c := by
    by_contra hn
    rcases (tri a c).resolve_left hn with rfl | hca
    · exact asym a b hab hbc
    · let D : GroundType C := ⟨insert a.val.val ({b.val.val,c.val.val} : ZFSet.{u}),
        insert_ground C M a.val.property (pair_ground C M b.val.property c.val.property)⟩
      have hd (z : ZFSet.{u}) : z ∈ D.val ↔ z = a.val.val ∨ z = b.val.val ∨ z = c.val.val := by
        change z ∈ insert a.val.val _ ↔ _
        rw [ZFSet.mem_insert_iff,ZFSet.mem_pair]
      obtain ⟨x,hx,hmin⟩ := least D
        (fun z hz => ((hd z).1 hz).elim (fun h => h.symm ▸ a.property)
          (fun h => h.elim (fun hh => hh.symm ▸ b.property) (fun hh => hh.symm ▸ c.property)))
        ⟨a.val,(hd _).2 (.inl rfl)⟩
      rcases (hd _).1 hx with h | h | h
      · have hx' : x = a.val := Subtype.ext h
        exact hmin c.val ((hd _).2 (.inr (.inr rfl))) (hx'.symm ▸ hca)
      · have hx' : x = b.val := Subtype.ext h
        exact hmin a.val ((hd _).2 (.inl rfl)) (hx'.symm ▸ hab)
      · have hx' : x = c.val := Subtype.ext h
        exact hmin b.val ((hd _).2 (.inr (.inl rfl))) (hx'.symm ▸ hbc)
  exact ⟨S,trans,least,tri⟩

include M in
theorem externalWellOrder_of_internal {Q R : GroundType C} (choice : InternalWellOrderingOn C Q R) :
    ∃ S : GroundType C, WellFounded (Rel C Q S) ∧
      ∀ a b : Carrier C Q, Rel C Q S a b ∨ a = b ∨ Rel C Q S b a := by
  obtain ⟨S,hTrans,hLeast,hTri⟩ := strictification C M choice
  exact ⟨S,wellFounded_of_groundLeast C M hTrans hLeast,hTri⟩

#print axioms externalWellOrder_of_internal


include M in
/-- Use exactly the same internal Choice input as the prior-ground ultrapower:
no extra equation selecting an ambient ordinal enumeration is required. -/
theorem ordinalLabellings_of_internalGroundChoice
    (wo : PriorGroundUltrapower.GroundWellOrdering C) :
    GroundBucketEnumeration.GroundOrdinalLabellings C := by
  apply GroundBucketEnumeration.ordinalLabellings_of_groundWellOrders C M
  intro Q
  obtain ⟨R,hR⟩ := wo Q
  exact externalWellOrder_of_internal C M (Q:=Q) (R:=R) hR

#print axioms ordinalLabellings_of_internalGroundChoice

end KYGroundModel.GroundAbsoluteWellOrders
