import KYPriorEastonTransposition
import KYPriorInternalInjection

set_option maxHeartbeats 800000

/-! Fresh columns and rows in the internally small literal condition
slice. The injection contradiction is entirely relative to the prior
model, including the chosen least-image graph. -/
namespace KYGroundModel.PriorEastonFresh

open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open UltrapowerSentence CriticalSentenceParts
open PriorEastonConditions PriorEastonAction PriorEastonStages
open PriorInternalInjection
open WBaseClosure (modelSep)
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

/-- Select a tuple's row (false) or column (true). -/
def field (column : Bool) (i d : T) := if column then d else i

def projectAt {k} (column : Bool) (z x : Fin k) : Formula k :=
  .ex (.ex (.ex (.ex (.ex ((tupleAt (up5 z) 4 3 2 1 0).and
    (.eq (up5 x) (if column then 1 else 2)))))))

def Projects (column : Bool) (z x : T) : Prop :=
  ∃ a n i d b : T, z.val=tuple a.val n.val i.val d.val b.val ∧ x=field C column i d

include M in
theorem realize_projectAt {k} (column : Bool) (z x : Fin k) (ρ : Fin k → T) :
    realize GroundMem (projectAt column z x) ρ ↔ Projects C column (ρ z) (ρ x) := by
  cases column <;>
    simp only [projectAt,Projects,field,realize,realize_tupleAt (M:=M),up5] <;> rfl

theorem projects_single (column : Bool) {z x y : T}
    (hx : Projects C column z x) (hy : Projects C column z y) : x=y := by
  obtain ⟨a,n,i,d,b,h,rfl⟩ := hx
  obtain ⟨a',n',i',d',b',h',rfl⟩ := hy
  obtain ⟨_,_,hi,hd,_⟩ := tuple_inj C (h.symm.trans h')
  rw [hi,hd]

def hitAt {k} (column : Bool) (D I x t : Fin k) : Formula k :=
  boundedEx D ((projectAt column 0 x.succ).and (pairMemAt I.succ 0 t.succ))

def Hit (column : Bool) (D I x t : T) : Prop :=
  ∃ z : T, z.val∈D.val ∧ Projects C column z x ∧ ZFSet.pair z.val t.val ∈ I.val

include M in
theorem realize_hitAt {k} (column : Bool) (D I x t : Fin k) (ρ : Fin k → T) :
    realize GroundMem (hitAt column D I x t) ρ ↔ Hit C column (ρ D) (ρ I) (ρ x) (ρ t) := by
  simp only [hitAt,Hit,realize_boundedEx C,realize_projectAt C M,realize_pairMemAt C M,realize]
  rfl

def leastHitAt {k} (column : Bool) (D I B x t : Fin k) : Formula k :=
  (hitAt column D I x t).and (boundedAll B
    (Axioms.imp (.mem 0 t.succ) (.not (hitAt column D.succ I.succ x.succ 0))))

def LeastHit (column : Bool) (D I B x t : T) : Prop :=
  Hit C column D I x t ∧ ∀ y : T, y.val∈B.val → y.val∈t.val → ¬ Hit C column D I x y

include M in
theorem realize_leastHitAt {k} (column : Bool) (D I B x t : Fin k) (ρ : Fin k → T) :
    realize GroundMem (leastHitAt column D I B x t) ρ ↔
      LeastHit C column (ρ D) (ρ I) (ρ B) (ρ x) (ρ t) := by
  simp only [leastHitAt,LeastHit,realize_boundedAll C,realize_hitAt C M,Axioms.realize_imp,realize]
  rfl

def leastGraphAt {k} (column : Bool) (p D I B : Fin k) : Formula k :=
  .ex (.ex ((pairAt p.succ.succ 1 0).and (leastHitAt column D.succ.succ I.succ.succ B.succ.succ 1 0)))

include M in
theorem realize_leastGraphAt {k} (column : Bool) (p D I B : Fin k) (ρ : Fin k → T) :
    realize GroundMem (leastGraphAt column p D I B) ρ ↔ ∃ x t : T,
      (ρ p).val=ZFSet.pair x.val t.val ∧ LeastHit C column (ρ D) (ρ I) (ρ B) x t := by
  simp only [leastGraphAt,realize,ground_realize_pairAt C M,realize_leastHitAt C M]
  rfl

include M in
/-- A projection of a genuinely small slice cannot cover its internal
cardinal α. All ordinal minimizations below produce admitted graphs. -/
theorem projection_not_surjective (column : Bool) {α D I β : T}
    (hα : Cardinal C α) (hβ : β.val∈α.val) (hI : Injection C I D β) :
    ∃ x : T, x.val∈α.val ∧ ¬∃ z : T, z.val∈D.val ∧ Projects C column z x := by
  by_contra! h
  have hβo := hα.1.mem hβ
  let Bound : T := ⟨ZFSet.prod α.val β.val,prod_ground C M α.property β.property⟩
  obtain ⟨J,hJ⟩ := modelSep (n:=3) C M (leastGraphAt column 0 1 2 3) ![D,I,β] Bound
  have hj (p : T) : p.val∈J.val ↔ p.val∈Bound.val ∧
      ∃ x t : T, p.val=ZFSet.pair x.val t.val ∧ LeastHit C column D I β x t :=
    (hJ p).trans (Iff.rfl.and (realize_leastGraphAt C M column 0 1 2 3 (extend p ![D,I,β])))
  have edge (x t : T) : ZFSet.pair x.val t.val∈J.val ↔
      x.val∈α.val ∧ t.val∈β.val ∧ LeastHit C column D I β x t := by
    let p : T := ⟨_,rawPair_ground C M x.property t.property⟩
    change p.val∈J.val ↔ _
    rw [hj p]
    constructor
    · rintro ⟨hxt,x',t',he,hle⟩
      obtain ⟨hx,ht⟩ := ZFSet.pair_mem_prod.mp hxt
      obtain ⟨he₀,he₁⟩ := ZFSet.pair_injective he
      exact ⟨hx,ht,(Subtype.ext he₀ : x=x').symm ▸ (Subtype.ext he₁ : t=t').symm ▸ hle⟩
    · exact fun ⟨hx,ht,hl⟩ => ⟨ZFSet.pair_mem_prod.mpr ⟨hx,ht⟩,x,t,rfl,hl⟩
  refine no_injection_to_member C M hα hβ (F:=J) ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    let x' : T := ⟨x,C.transitive hx α.property⟩
    let hits : Set T := {y | y.val∈β.val ∧ Hit C column D I x' y}
    have nonempty : hits.Nonempty := by
      obtain ⟨z,hz,hzx⟩ := h x' hx
      obtain ⟨y,hy,hzy⟩ := hI.1.total z.val hz
      exact ⟨⟨y,C.transitive hy β.property⟩,hy,z,hz,hzx,hzy⟩
    obtain ⟨t,ht,hmin⟩ := (InvImage.wf (fun y : T => y.val) ZFSet.mem_wf).has_min hits nonempty
    exact ⟨t.val,ht.1,(edge x' t).mpr ⟨hx,ht.1,ht.2,fun y hy hyt hyP => hmin y ⟨hy,hyP⟩ hyt⟩⟩
  · intro z hz
    exact ZFSet.mem_prod.mp ((hj ⟨z,C.transitive hz J.property⟩).mp hz).1
  · intro x t s hxt hxs
    obtain ⟨hx,ht⟩ := ZFSet.pair_mem_prod.mp
      ((hj ⟨_,C.transitive hxt J.property⟩).mp hxt).1
    obtain ⟨_,hs⟩ := ZFSet.pair_mem_prod.mp
      ((hj ⟨_,C.transitive hxs J.property⟩).mp hxs).1
    let x' : T := ⟨x,C.transitive hx α.property⟩
    let t' : T := ⟨t,C.transitive ht β.property⟩
    let s' : T := ⟨s,C.transitive hs β.property⟩
    have ht' := ((edge x' t').mp hxt).2.2
    have hs' := ((edge x' s').mp hxs).2.2
    rcases ZFSet.IsOrdinal.mem_trichotomous (hβo.mem ht) (hβo.mem hs) with hlt|he|hgt
    · exact (hs'.2 t' ht hlt ht'.1).elim
    · exact he
    · exact (ht'.2 s' hs hgt hs'.1).elim
  · intro x hx y hy t ht ⟨hxt,hyt⟩
    obtain ⟨z,hz,hzx,hzt⟩ := ((edge x t).mp hxt).2.2.1
    obtain ⟨w,hw,hwy,hwt⟩ := ((edge y t).mp hyt).2.2.1
    have he := hI.2 z hz w hw t ht ⟨hzt,hwt⟩
    exact projects_single C column hzx (he.symm ▸ hwy)

include M in
theorem fresh_at_stage (column : Bool) {p A W L Bit R K a α : T}
    (hP : Condition C p A W L Bit R) (hL : GraphFunction L.val A.val K.val)
    (ha : a.val∈A.val) (hLα : ZFSet.pair a.val α.val∈L.val)
    (hα : Cardinal C α) :
    ∃ x : T, x.val∈α.val ∧
      ∀ n i d b : T, x=field C column i d → tuple a.val n.val i.val d.val b.val ∉ p.val := by
  obtain ⟨α',D,I,β,hβ,hLα',hD,hFn,hInj⟩ := hP.size a ha
  have eq : α'=α := Subtype.ext (hL.single _ _ _ hLα' hLα)
  have hβ' : β.val∈α.val := eq ▸ hβ
  obtain ⟨x,hx,hfresh⟩ := projection_not_surjective C M column hα hβ' ⟨hFn,hInj⟩
  refine ⟨x,hx,fun n i d b he hp => hfresh ?_⟩
  let z := PriorEastonTransposition.entry C M a n i d b
  let tail : T := ⟨_,rawPair_ground C M n.property
    (rawPair_ground C M i.property (rawPair_ground C M d.property b.property))⟩
  exact ⟨z,(hD z).mpr ⟨hp,tail,rfl⟩,a,n,i,d,b,rfl,he⟩

/-- Adjoin one new input and one new terminal value to an actual
admitted injective graph. It remains an actual admitted graph. -/
theorem injection_insert {I D β z : T} (hI : Injection C I D β)
    (hz : z.val∉D.val) :
    let D' : T := ⟨insert z.val D.val,insert_ground C M z.property D.property⟩
    let β' : T := ⟨insert β.val β.val,insert_ground C M β.property β.property⟩
    ∃ J : T, Injection C J D' β' := by
  intro D' β'
  let J : T := ⟨insert (ZFSet.pair z.val β.val) I.val,
    insert_ground C M (rawPair_ground C M z.property β.property) I.property⟩
  have no_self : β.val∉β.val := ZFSet.mem_wf.irrefl.irrefl β.val
  have edge (x y : ZFSet.{u}) :
      ZFSet.pair x y∈J.val ↔
        (x=z.val ∧ y=β.val) ∨ ZFSet.pair x y∈I.val :=
    ZFSet.mem_insert_iff.trans (or_congr ZFSet.pair_inj Iff.rfl)
  have old (x y : ZFSet.{u}) (h : ZFSet.pair x y∈I.val) : x∈D.val ∧ y∈β.val := by
    obtain ⟨s,hs,t,ht,he⟩ := hI.1.entries _ h
    obtain ⟨hx,hy⟩ := ZFSet.pair_injective he
    exact ⟨hx.symm ▸ hs,hy.symm ▸ ht⟩
  refine ⟨J,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro x hx
    rcases ZFSet.mem_insert_iff.mp hx with he|h
    · exact ⟨β.val,ZFSet.mem_insert_iff.mpr (.inl rfl),(edge x β.val).mpr (.inl ⟨he,rfl⟩)⟩
    · obtain ⟨y,hy,hxy⟩ := hI.1.total x h
      exact ⟨y,ZFSet.mem_insert_iff.mpr (.inr hy),(edge x y).mpr (.inr hxy)⟩
  · intro p hp
    rcases ZFSet.mem_insert_iff.mp hp with he|h
    · exact ⟨z.val,ZFSet.mem_insert_iff.mpr (.inl rfl),β.val,ZFSet.mem_insert_iff.mpr (.inl rfl),he⟩
    · obtain ⟨x,hx,y,hy,hxy⟩ := hI.1.entries _ h
      exact ⟨x,ZFSet.mem_insert_iff.mpr (.inr hx),y,ZFSet.mem_insert_iff.mpr (.inr hy),hxy⟩
  · intro x y w hy hw
    rcases (edge x y).mp hy with ⟨hx,he⟩|h₁ <;> rcases (edge x w).mp hw with ⟨hx',he'⟩|h₂
    · exact he.trans he'.symm
    · exact (hz (hx ▸ (old x w h₂).1)).elim
    · exact (hz (hx' ▸ (old x y h₁).1)).elim
    · exact hI.1.single _ _ _ h₁ h₂
  · intro x _ y _ w _ ⟨hw₁,hw₂⟩
    rcases (edge x.val w.val).mp hw₁ with ⟨hx,he⟩|h₁ <;>
      rcases (edge y.val w.val).mp hw₂ with ⟨hy,he'⟩|h₂
    · exact Subtype.ext (hx.trans hy.symm)
    · exact (no_self (he ▸ (old y.val w.val h₂).2)).elim
    · exact (no_self (he' ▸ (old x.val w.val h₁).2)).elim
    · exact hI.2 x (old x.val w.val h₁).1 y (old y.val w.val h₂).1 w
        (old x.val w.val h₁).2 ⟨h₁,h₂⟩

include M in
/-- Find an unused projection which is also different from a nominated
one. The proof enlarges only the actual slice witness by one ground
tuple, not the original forcing condition. -/
theorem fresh_other_at_stage (column : Bool) {p A W L Bit R K a α fixed : T}
    (hP : Condition C p A W L Bit R) (hL : GraphFunction L.val A.val K.val)
    (ha : a.val∈A.val) (hLα : ZFSet.pair a.val α.val∈L.val)
    (hα : Cardinal C α)
    (hsucc : ∀ β : T, β.val∈α.val → insert β.val β.val∈α.val) :
    ∃ x : T, x.val∈α.val ∧ x≠fixed ∧
      ∀ n i d b : T, x=field C column i d → tuple a.val n.val i.val d.val b.val ∉ p.val := by
  obtain ⟨α',D,I,β,hβ,hLα',hD,hFn,hInj⟩ := hP.size a ha
  have eq : α'=α := Subtype.ext (hL.single _ _ _ hLα' hLα)
  have hβ' : β.val∈α.val := eq ▸ hβ
  let z := PriorEastonTransposition.entry C M a fixed fixed fixed fixed
  have hz : Projects C column z fixed := by
    exact ⟨a,fixed,fixed,fixed,fixed,rfl,by cases column <;> rfl⟩
  have better : ∃ x : T, x.val∈α.val ∧ x≠fixed ∧
      ¬∃ w : T, w.val∈D.val ∧ Projects C column w x := by
    by_cases h : z.val∈D.val
    · obtain ⟨x,hx,hfresh⟩ := projection_not_surjective C M column hα hβ' ⟨hFn,hInj⟩
      exact ⟨x,hx,fun he => hfresh ⟨z,h,he.symm ▸ hz⟩,hfresh⟩
    · obtain ⟨J,hJ⟩ := injection_insert C M ⟨hFn,hInj⟩ h
      obtain ⟨x,hx,hfresh⟩ := projection_not_surjective C M column hα (hsucc β hβ') hJ
      exact ⟨x,hx,fun he => hfresh ⟨z,ZFSet.mem_insert_iff.mpr (.inl rfl),he.symm ▸ hz⟩,
        fun ⟨w,hw,hp⟩ => hfresh ⟨w,ZFSet.mem_insert_iff.mpr (.inr hw),hp⟩⟩
  obtain ⟨x,hx,hne,hfresh⟩ := better
  refine ⟨x,hx,hne,fun n i d b he hp => hfresh ?_⟩
  let w := PriorEastonTransposition.entry C M a n i d b
  let tail : T := ⟨_,rawPair_ground C M n.property
    (rawPair_ground C M i.property (rawPair_ground C M d.property b.property))⟩
  exact ⟨w,(hD w).mpr ⟨hp,tail,rfl⟩,a,n,i,d,b,rfl,he⟩


#print axioms projection_not_surjective
#print axioms fresh_at_stage
#print axioms fresh_other_at_stage

end
end KYGroundModel.PriorEastonFresh
