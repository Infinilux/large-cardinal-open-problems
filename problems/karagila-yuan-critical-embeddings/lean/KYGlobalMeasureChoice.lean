import KYGlobalChartFormation

/-! Literal family of fibers of a W-coded set relation, formed by
Separation and Replacement. No choice of fiber elements is used. -/

namespace KYGroundModel.GlobalMeasureChoice

open GroundDischarge GroundHS GroundOrbit GroundRank CriticalSentenceParts UltrapowerSentence
  UltrapowerChoiceSentence GlobalUltrapowerSentence GlobalChartComparison
  KaragilaYuan.InternalLos
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
variable {K U : GroundType C}

def fiberAt {n} (R i a : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 a.succ) (pairMemAt R.succ i.succ 0))

def FiberOf (R i a : GroundType C) : Prop :=
  ∀ y : GroundType C, y.val∈a.val ↔ ZFSet.pair i.val y.val∈R.val

include M in
theorem realize_fiberAt {n} (R i a : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (fiberAt R i a) ρ ↔ FiberOf C (ρ R) (ρ i) (ρ a) := by
  simp only [fiberAt,FiberOf,Axioms.realize_all,Axioms.realize_equiv,realize_pairMemAt C M,realize]
  rfl

theorem fiber_unique {R i a b : GroundType C} (ha : FiberOf C R i a) (hb : FiberOf C R i b) : a=b := by
  apply Subtype.ext
  ext z
  constructor
  · intro hz
    let z' : GroundType C := ⟨z,C.transitive hz a.property⟩
    exact (hb z').mpr ((ha z').mp hz)
  · intro hz
    let z' : GroundType C := ⟨z,C.transitive hz b.property⟩
    exact (ha z').mpr ((hb z').mp hz)

theorem pair_right_in_transCover {t R : GroundType C} (ht : t.val.IsTransitive)
    (hR : R.val∈t.val) {i y : ZFSet.{u}} (h : ZFSet.pair i y∈R.val) : y∈t.val := by
  have h₁ := ht _ hR h
  have h₂ : ({i,y} : ZFSet.{u})∈t.val := ht _ h₁ (ZFSet.mem_pair.mpr (.inr rfl))
  exact ht _ h₂ (ZFSet.mem_pair.mpr (.inr rfl))

include M in
theorem exists_fiber (R i : GroundType C) : ∃ a : GroundType C, FiberOf C R i a := by
  obtain ⟨t,ht⟩ := exists_least_ground_transitive C M R
  let p (y : ZFSet.{u}) := ZFSet.pair i.val y∈R.val
  obtain ⟨a,ha⟩ := TarskiAssignment.form_separated_table C M t.property p
    ⟨2,pairMemAt 1 2 0,vec2 R i,fun y _ =>
      (realize_pairMemAt C M 1 2 0 (extend y (vec2 R i))).symm⟩
    (fun _ hy => pair_right_in_transCover C ht.2.1 ht.1 hy)
  exact ⟨a,fun y => ha y.val⟩

def familyPairAt {n} (p i R : Fin n) : Formula n :=
  .ex (.and (fiberAt R.succ i.succ 0) (pairAt p.succ i.succ 0))

include M in
theorem realize_familyPairAt {n} (p i R : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (familyPairAt p i R) ρ ↔
      ∃ a : GroundType C, FiberOf C (ρ R) (ρ i) a ∧ (ρ p).val=ZFSet.pair (ρ i).val a.val := by
  simp only [familyPairAt,realize_fiberAt C M,ground_realize_pairAt C M,realize]
  rfl

def FiberFamily (K R g : GroundType C) : Prop :=
  ∀ p : GroundType C, p.val∈g.val ↔
    ∃ i : GroundType C, i.val∈K.val ∧ ∃ a : GroundType C, FiberOf C R i a ∧
      p.val=ZFSet.pair i.val a.val

include M in
theorem exists_fiber_family (K R : GroundType C) :
    ∃ g : GroundType C, FiberFamily C K R g := by
  let φ : Formula 3 := familyPairAt 0 1 2
  let r : Fin 1 → GroundType C := fun _ => R
  have htot (i : GroundType C) (_ : i.val∈K.val) :
      ∃! p : GroundType C, realize GroundMem φ (extend p (extend i r)) := by
    obtain ⟨a,ha⟩ := exists_fiber C M R i
    let p : GroundType C := ⟨ZFSet.pair i.val a.val,rawPair_ground C M i.property a.property⟩
    refine ⟨p,(realize_familyPairAt C M 0 1 2 (extend p (extend i r))).mpr ⟨a,ha,rfl⟩,?_⟩
    intro q hq
    obtain ⟨b,hb,he⟩ := (realize_familyPairAt C M 0 1 2 (extend q (extend i r))).mp hq
    have hab := fiber_unique C hb ha
    apply Subtype.ext
    change q.val=ZFSet.pair i.val a.val
    change q.val=ZFSet.pair i.val b.val at he
    rw [he,hab]
  obtain ⟨g,hg⟩ := BoundedUltrapower.repl_of_zf (X:=C.ground) M φ r K htot
  refine ⟨g,fun p => (hg p).trans ?_⟩
  exact exists_congr fun i => Iff.rfl.and (realize_familyPairAt C M 0 1 2 (extend p (extend i r)))

include M in
theorem fiber_family_pair {K R g i a : GroundType C} (h : FiberFamily C K R g) :
    ZFSet.pair i.val a.val∈g.val ↔ i.val∈K.val ∧ FiberOf C R i a := by
  let p : GroundType C := ⟨_,rawPair_ground C M i.property a.property⟩
  change p.val∈g.val ↔ _
  rw [h]
  constructor
  · rintro ⟨j,hj,b,hb,hp⟩
    obtain ⟨he₁,he₂⟩ := ZFSet.pair_injective hp
    have h₁ : i=j := Subtype.ext he₁
    have h₂ : a=b := Subtype.ext he₂
    exact h₁.symm ▸ h₂.symm ▸ ⟨hj,hb⟩
  · exact fun ⟨hi,ha⟩ => ⟨i,hi,a,ha,rfl⟩

include M in
theorem fiber_family_owned {K R g : GroundType C} (h : FiberFamily C K R g) :
    OwnedFunction C K g := by
  obtain ⟨t,ht⟩ := exists_least_ground_transitive C M g
  refine ⟨t,⟨?_,?_,?_⟩⟩
  · intro i hi
    let i' : GroundType C := ⟨i,C.transitive hi K.property⟩
    obtain ⟨a,ha⟩ := exists_fiber C M R i'
    have hp := (fiber_family_pair C M h).mpr ⟨hi,ha⟩
    exact ⟨a.val,pair_right_in_transCover C ht.2.1 ht.1 hp,hp⟩
  · intro p hp
    obtain ⟨i,hi,a,_,he⟩ := (h ⟨p,C.transitive hp g.property⟩).mp hp
    change p=ZFSet.pair i.val a.val at he
    exact ⟨i.val,hi,a.val,pair_right_in_transCover C ht.2.1 ht.1 (he ▸ hp),he⟩
  · intro i x y hx hy
    obtain ⟨hi,hxg⟩ := pair_components_ground C g.property hx
    obtain ⟨_,hyg⟩ := pair_components_ground C g.property hy
    have hx' := (fiber_family_pair C M (i:=⟨i,hi⟩) (a:=⟨x,hxg⟩) h).mp hx
    have hy' := (fiber_family_pair C M (i:=⟨i,hi⟩) (a:=⟨y,hyg⟩) h).mp hy
    exact congrArg Subtype.val (fiber_unique C hx'.2 hy'.2)

#print axioms KYGroundModel.GlobalMeasureChoice.fiber_family_owned


def restrictEntryAt {n} (p s : Fin n) : Formula n :=
  boundedEx s (.ex (pairAt p.succ.succ 1 0))

def IsRestrictedEntry (s : GroundType C) (p : ZFSet.{u}) : Prop :=
  ∃ i : GroundType C, i.val∈s.val ∧ ∃ y : GroundType C, p=ZFSet.pair i.val y.val

include M in
theorem realize_restrictEntryAt {n} (p s : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (restrictEntryAt p s) ρ ↔ IsRestrictedEntry C (ρ s) (ρ p).val := by
  simp only [restrictEntryAt,IsRestrictedEntry,realize_boundedEx C,realize,ground_realize_pairAt C M]
  rfl

include M in
theorem restrict_graph (f K t s : GroundType C) (hf : GraphFunction f.val K.val t.val) (hs : s.val⊆K.val) :
    ∃ g : GroundType C, GraphFunction g.val s.val t.val ∧ g.val⊆f.val ∧
      ∀ i y : ZFSet.{u}, ZFSet.pair i y∈g.val ↔ ZFSet.pair i y∈f.val ∧ i∈s.val := by
  let test := IsRestrictedEntry C s
  let p (z : ZFSet.{u}) := z∈f.val ∧ test z
  have hg := sep_ground_of_definable C M f.property (R:=test)
    ⟨1,restrictEntryAt 0 1,fun _ => s,fun z _ => by
      let env := extend z (fun _ : Fin 1 => s)
      have h₀ : env 0=z := rfl
      have h₁ : env 1=s := rfl
      simpa only [h₀,h₁,test] using (realize_restrictEntryAt C M 0 1 env).symm⟩
  let g : GroundType C := ⟨_,hg⟩
  have hg' (q : ZFSet.{u}) : q∈g.val ↔ p q := ZFSet.mem_sep
  have sub : g.val⊆f.val := fun _ h => ((hg' _).mp h).1
  have hex (i y : ZFSet.{u}) : ZFSet.pair i y∈g.val ↔ ZFSet.pair i y∈f.val ∧ i∈s.val := by
    rw [hg']
    constructor
    · rintro ⟨h,ii,hi,yy,he⟩
      exact ⟨h,(ZFSet.pair_injective he).1.symm ▸ hi⟩
    · rintro ⟨h,hi⟩
      obtain ⟨hiG,hyG⟩ := pair_components_ground C f.property h
      exact ⟨h,⟨i,hiG⟩,hi,⟨y,hyG⟩,rfl⟩
  refine ⟨g,⟨?_,?_,?_⟩,sub,hex⟩
  · intro i hi
    obtain ⟨y,hy,hp⟩ := hf.total i (hs hi)
    exact ⟨y,hy,(hex i y).mpr ⟨hp,hi⟩⟩
  · intro q hq
    obtain ⟨i,_,y,hy,he⟩ := hf.entries q (sub hq)
    have h := (hex i y).mp (he ▸ hq)
    exact ⟨i,h.2,y,hy,he⟩
  · intro i x y hx hy
    exact hf.single i x y (sub hx) (sub hy)

include M in
theorem ambient_predecessor (A : AmbientValues C K U) (g : Representative C K)
    {z : ZFSet.{u}} (hz : z∈A.value g) :
    ∃ f : Representative C K, A.value f=z := by
  obtain ⟨t,ht⟩ := g.property
  obtain ⟨t',ht'⟩ := exists_least_ground_transitive C M t
  obtain ⟨f,_,he⟩ := A.predecessor_bound t' ht'.2.1 g
    (graph_codomain_mono ht (ht'.2.1 _ ht'.1)) z hz
  exact ⟨f,he⟩

include M in
theorem ambient_constant_empty (A : AmbientValues C K U) (hU : ProperUltrafilterOn C K U)
    (g : Representative C K) (e₀ : GroundType C) (he : e₀.val=∅) (hg : IsConstant C K e₀ g.val) :
    A.value g=∅ := by
  apply (ZFSet.eq_empty _).mpr
  intro z hz
  obtain ⟨f,heq⟩ := ambient_predecessor C M A g hz
  obtain ⟨s,hs,htrace⟩ := (A.membership f g).mpr (heq.symm ▸ hz)
  have hs₀ := (hU.proper.2 s hs).2
  obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun hh => hs₀ ((ZFSet.eq_empty _).mpr hh))
  have hi' : i∈s.val := Classical.not_not.mp hi
  let ii : GroundType C := ⟨i,C.transitive hi' s.property⟩
  obtain ⟨hiK,x,y,_,hy,hxy⟩ := (htrace ii).mp hi'
  obtain ⟨t,ht⟩ := g.property
  have hy₀ := ht.single _ _ _ hy (hg ii hiK)
  exact ZFSet.notMem_empty x.val (he ▸ hy₀ ▸ hxy)

include M in
/-- Spector's extensional/transitive-collapse direction, stated for the
literal relational U-choice required by the pure formula. The proof
requires an actual transitive-collapse representation of predecessors,
not just abstract well-foundedness. -/
theorem relationalChoice_of_transitive_collapse (A : AmbientValues C K U)
    (hU : ProperUltrafilterOn C K U) : RelationalChoice C K U := by
  intro R htotal
  obtain ⟨g,hg⟩ := exists_fiber_family C M K R
  let fam : Representative C K := ⟨g,fiber_family_owned C M hg⟩
  let e₀ : GroundType C := ⟨∅,empty_ground C M⟩
  obtain ⟨empty,hE,hEmp⟩ := exists_constant_graph C M K e₀
  let zero : Representative C K := ⟨empty,hEmp⟩
  have hz : A.value zero=∅ := ambient_constant_empty C M A hU zero e₀ rfl hE
  have hn : A.value fam≠∅ := by
    intro h0
    obtain ⟨s,hs,htrace⟩ := (A.equality fam zero).mpr (h0.trans hz.symm)
    have hs₀ := (hU.proper.2 s hs).2
    obtain ⟨i,hi⟩ := Classical.not_forall.mp (fun hh => hs₀ ((ZFSet.eq_empty _).mpr hh))
    have hi' : i∈s.val := Classical.not_not.mp hi
    let ii : GroundType C := ⟨i,C.transitive hi' s.property⟩
    obtain ⟨hiK,x,y,hx,hy,hxy⟩ := (htrace ii).mp hi'
    obtain ⟨cod,hcod⟩ := hEmp
    have hy0 := hcod.single _ _ _ hy (hE ii hiK)
    obtain ⟨b,hb⟩ := htotal ii hiK
    have hfi := (fiber_family_pair C M hg).mp hx
    have hm := (hfi.2 b).mpr hb
    have hxe : x.val=∅ := (congrArg Subtype.val hxy).trans hy0
    exact ZFSet.notMem_empty b.val (hxe ▸ hm)
  obtain ⟨z,hz⟩ := Classical.not_forall.mp (fun hh => hn ((ZFSet.eq_empty _).mpr hh))
  have hz' : z∈A.value fam := Classical.not_not.mp hz
  obtain ⟨f,hf⟩ := ambient_predecessor C M A fam hz'
  obtain ⟨s,hs,htrace⟩ := (A.membership f fam).mpr (hf.symm ▸ hz')
  obtain ⟨t,ht⟩ := f.property
  obtain ⟨small,hsmall,sub,ex⟩ := restrict_graph C M f.val K t s ht (hU.proper.2 s hs).1
  refine ⟨s,hs,t,small,hsmall,?_⟩
  intro p hp
  obtain ⟨i,hi,y,hy,rfl⟩ := hsmall.entries p hp
  let ii : GroundType C := ⟨i,C.transitive hi s.property⟩
  let yy : GroundType C := ⟨y,C.transitive hy t.property⟩
  obtain ⟨_,x,a,hx,ha,hxa⟩ := (htrace ii).mp hi
  have hyeq := ht.single _ _ _ (sub hp) hx
  have hyset : y∈a.val := by rw [hyeq]; exact hxa
  have hp' : ZFSet.pair ii.val yy.val∈R.val :=
    ((fiber_family_pair C M hg).mp ha).2 yy |>.mp hyset
  exact hp'

#print axioms KYGroundModel.GlobalMeasureChoice.relationalChoice_of_transitive_collapse

end
end KYGroundModel.GlobalMeasureChoice
