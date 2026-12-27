import KYPriorEastonStages
import KYGroundNatCheckTable

set_option maxHeartbeats 550000
set_option Elab.async false

/-! Every uncountable internal cardinal is a true limit ordinal in the
ambient membership order. The proof builds its potentially contradictory
bijection in the prior ground itself; ambient cardinality is irrelevant. -/
namespace KYGroundModel.PriorOrdinalShift
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonStages
open KYGroundModel.WBaseClosure (modelSep)
open KYFinalRank (ωSet natSet mem_ωSet natSet_inj)
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def shiftF : Formula 4 :=
  .ex (.ex ((pairAt 2 1 0).and
    (Axioms.disj ((Formula.eq 1 3).and (Formula.eq 0 5))
      (Axioms.disj ((Formula.mem 1 4).and (insertAt 0 1 1))
        ((Formula.not (.mem 1 4)).and ((Formula.not (.eq 1 3)).and (.eq 0 1)))))))

def Shift (β Ω Zero x y : T) : Prop :=
  (x=β ∧ y=Zero) ∨
    (x.val ∈ Ω.val ∧ y.val = insert x.val x.val) ∨
      (x.val ∉ Ω.val ∧ x≠β ∧ y=x)

include M in
theorem realize_shiftF (p β Ω Zero x y : T) (hp : p.val = ZFSet.pair x.val y.val) :
    realize GroundMem shiftF (extend p ![β,Ω,Zero]) ↔ Shift C β Ω Zero x y := by
  simp only [shiftF,Shift,realize,ground_realize_pairAt C M,Axioms.realize_disj,realize_insertAt C]
  change (∃ x' y' : T, p.val=ZFSet.pair x'.val y'.val ∧
    ((x'=β ∧ y'=Zero) ∨ (x'.val ∈ Ω.val ∧ y'.val=insert x'.val x'.val) ∨
      (x'.val ∉ Ω.val ∧ x'≠β ∧ y'=x'))) ↔ _
  constructor
  · rintro ⟨x',y',he,h⟩
    obtain ⟨hx,hy⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
    rwa [show x'=x from Subtype.ext hx,show y'=y from Subtype.ext hy] at h
  · exact fun h => ⟨x,y,hp,h⟩

noncomputable def shift (β Ω x : ZFSet.{u}) : ZFSet.{u} :=
  if x=β then ∅ else if x∈Ω then insert x x else x

theorem Shift.val_eq {β Ω Zero x y : T}
    (hβ : β.val ∉ Ω.val) (h0 : Zero.val=∅) :
    Shift C β Ω Zero x y ↔ y.val = shift β.val Ω.val x.val := by
  by_cases heq : x=β
  · subst x
    simp [Shift,hβ,shift,h0,Subtype.ext_iff]
  by_cases hxΩ : x.val ∈ Ω.val
  · have hne : x.val ≠ β.val := fun h => heq (Subtype.ext h)
    simp [Shift,heq,hxΩ,shift,hne]
  · have hne : x.val ≠ β.val := fun h => heq (Subtype.ext h)
    simp [Shift,heq,hxΩ,shift,hne,Subtype.ext_iff]

theorem finite_successor_mem {Ω : ZFSet.{u}} (hΩ : Ω=ωSet) {x : ZFSet.{u}} (hx : x∈Ω) :
    insert x x ∈ Ω := by
  obtain ⟨n,rfl⟩ := (mem_ωSet _).1 (hΩ ▸ hx)
  rw [hΩ,←natSet_succ]
  exact (mem_ωSet _).2 ⟨n+1,rfl⟩

theorem finite_successor_nonempty {x : ZFSet.{u}} :
    insert x x ≠ ∅ := by
  intro h
  have hmem : x ∈ insert x x := ZFSet.mem_insert_iff.2 (.inl rfl)
  exact ZFSet.notMem_empty _ (h ▸ hmem)

theorem injective_finite_succ {Ω : ZFSet.{u}} (hΩ : Ω=ωSet) {x y : ZFSet.{u}}
    (hx : x∈Ω) (hy : y∈Ω) (he : insert x x = insert y y) : x=y := by
  obtain ⟨n,rfl⟩ := (mem_ωSet _).1 (hΩ ▸ hx)
  obtain ⟨m,rfl⟩ := (mem_ωSet _).1 (hΩ ▸ hy)
  rw [←natSet_succ,←natSet_succ] at he
  exact congrArg natSet (Nat.succ.inj (natSet_inj he))

include M in
theorem true_successor_bij (α β Ω : T) (hΩ : Ω.val=ωSet)
    (hα : α.val=insert β.val β.val) (hle : Ω.val⊆β.val) :
    ∃ F : T, Bij C F α β := by
  let Zero : T := ⟨∅,empty_ground C M⟩
  have hβ : β.val ∉ Ω.val := fun h => ZFSet.mem_wf.irrefl.irrefl _ (hle h)
  have h0Ω : (∅ : ZFSet.{u}) ∈ Ω.val := hΩ.symm ▸ (mem_ωSet _).2 ⟨0,natSet_zero.symm⟩
  have h0β := hle h0Ω
  have hβa : β.val ∈ α.val := hα.symm ▸ (ZFSet.mem_insert_iff.2 (.inl rfl))
  have sub : β.val⊆α.val := fun _ h => hα.symm ▸ ZFSet.mem_insert_iff.2 (.inr h)
  have hcase {x : ZFSet.{u}} (hx : x∈α.val) : x=β.val ∨ x∈β.val :=
    ZFSet.mem_insert_iff.1 (hα ▸ hx)
  have means {x : ZFSet.{u}} (hx : x∈α.val) : shift β.val Ω.val x ∈ β.val := by
    by_cases he : x=β.val
    · simpa [shift,he] using h0β
    · by_cases hw : x∈Ω.val
      · simpa only [shift,he,hw,ite_false,ite_true] using hle (finite_successor_mem hΩ hw)
      · have hh := (hcase hx).resolve_left he
        simpa only [shift,he,hw,ite_false] using hh
  let bound : T := ⟨ZFSet.prod α.val β.val,prod_ground C M α.property β.property⟩
  obtain ⟨F,hF⟩ := modelSep (n:=3) C M shiftF ![β,Ω,Zero] bound
  have edge (x y : T) : ZFSet.pair x.val y.val ∈ F.val ↔
      x.val ∈ α.val ∧ y.val ∈ β.val ∧ y.val=shift β.val Ω.val x.val := by
    constructor
    · intro h
      let p : T := ⟨_,C.transitive h F.property⟩
      obtain ⟨hb,hs⟩ := (hF p).1 h
      have hb' : ZFSet.pair x.val y.val ∈ ZFSet.prod α.val β.val := hb
      obtain ⟨hx,hy⟩ := ZFSet.pair_mem_prod.1 hb'
      exact ⟨hx,hy,(Shift.val_eq C hβ rfl).1 ((realize_shiftF C (M:=M) p β Ω Zero x y rfl).1 hs)⟩
    · rintro ⟨hx,hy,he⟩
      have hp : ZFSet.pair x.val y.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨hx,hy⟩
      let p : T := ⟨_,C.transitive hp bound.property⟩
      exact (hF p).2 ⟨hp,(realize_shiftF C (M:=M) p β Ω Zero x y rfl).2 ((Shift.val_eq C hβ rfl).2 he)⟩
  have nozero {x : ZFSet.{u}} (hx : x≠β.val) : shift β.val Ω.val x ≠ ∅ := by
    by_cases hw : x∈Ω.val
    · simpa only [shift,hx,hw,ite_false,ite_true] using finite_successor_nonempty
    · have hq : x ≠ ∅ := fun h => hw (h.symm ▸ h0Ω)
      simpa only [shift,hx,hw,ite_false] using hq
  have inject : Function.Injective (shift β.val Ω.val) := by
    intro x y he
    by_cases hx : x=β.val
    · subst x
      by_contra hy
      exact nozero (Ne.symm hy) (he.symm.trans (by simp [shift]))
    by_cases hy : y=β.val
    · subst y
      exact (nozero hx (he.trans (by simp [shift]))).elim
    by_cases hxΩ : x∈Ω.val <;> by_cases hyΩ : y∈Ω.val
    · apply injective_finite_succ hΩ hxΩ hyΩ
      simpa only [shift,hx,hy,hxΩ,hyΩ,ite_false,ite_true] using he
    · have h' : insert x x = y := by simpa only [shift,hx,hy,hxΩ,hyΩ,ite_false,ite_true] using he
      exact (hyΩ (h' ▸ finite_successor_mem hΩ hxΩ)).elim
    · have h' : x = insert y y := by simpa only [shift,hx,hy,hxΩ,hyΩ,ite_false,ite_true] using he
      exact (hxΩ (h'.symm ▸ finite_successor_mem hΩ hyΩ)).elim
    · simpa only [shift,hx,hy,hxΩ,hyΩ,ite_false] using he
  have onto (y : T) (hy : y.val∈β.val) : ∃ x : T, x.val∈α.val ∧
      y.val = shift β.val Ω.val x.val := by
    by_cases he : y.val=∅
    · exact ⟨β,hβa,he.trans (show shift β.val Ω.val β.val = ∅ by simp [shift]).symm⟩
    · by_cases hw : y.val∈Ω.val
      · obtain ⟨n,hn⟩ := (mem_ωSet _).1 (hΩ ▸ hw)
        cases n with
        | zero => exact (he (hn.trans natSet_zero)).elim
        | succ n =>
          have hnΩ : natSet n∈Ω.val := hΩ.symm ▸ (mem_ωSet _).2 ⟨n,rfl⟩
          let x : T := ⟨natSet n,C.transitive hnΩ Ω.property⟩
          have he' : x.val≠β.val := fun h => hβ (h ▸ hnΩ)
          have hs : shift β.val Ω.val x.val = natSet (n+1) := by
            unfold shift
            rw [ite_eq_right he',ite_eq_left (show x.val ∈ Ω.val from hnΩ)]
            exact (natSet_succ n).symm
          exact ⟨x,sub (hle hnΩ),hn.trans hs.symm⟩
      · have he' : y.val≠β.val := fun h => ZFSet.mem_wf.irrefl.irrefl _ (h ▸ hy)
        exact ⟨y,sub hy,by simp only [shift,he',hw,ite_false]⟩
  refine ⟨F,⟨⟨?_,?_,?_⟩,?_,?_⟩⟩
  · intro x hx
    let x' : T := ⟨x,C.transitive hx α.property⟩
    have hy := means hx
    let y : T := ⟨_,C.transitive hy β.property⟩
    exact ⟨_,hy,(edge x' y).2 ⟨hx,hy,rfl⟩⟩
  · intro p hp
    exact ZFSet.mem_prod.1 (((hF ⟨p,C.transitive hp F.property⟩).1 hp).1)
  · intro x y z hy hz
    have hY : ZFSet.pair x y ∈ ZFSet.prod α.val β.val :=
      ((hF ⟨_,C.transitive hy F.property⟩).1 hy).1
    have hZ : ZFSet.pair x z ∈ ZFSet.prod α.val β.val :=
      ((hF ⟨_,C.transitive hz F.property⟩).1 hz).1
    let x' : T := ⟨x,C.transitive (ZFSet.pair_mem_prod.1 hY).1 α.property⟩
    let y' : T := ⟨y,C.transitive (ZFSet.pair_mem_prod.1 hY).2 β.property⟩
    let z' : T := ⟨z,C.transitive (ZFSet.pair_mem_prod.1 hZ).2 β.property⟩
    exact ((edge x' y').1 hy).2.2.trans (((edge x' z').1 hz).2.2.symm)
  · intro y hy
    obtain ⟨x,hx,he⟩ := onto y hy
    exact ⟨x,hx,(edge x y).2 ⟨hx,hy,he⟩⟩
  · intro x _ y _ z _ h
    exact Subtype.ext (inject (((edge x z).1 h.1).2.2.symm.trans ((edge y z).1 h.2).2.2))


def inverseF : Formula 2 :=
  .ex (.ex ((pairAt 2 1 0).and (pairMemAt 3 0 1)))

include M in
theorem inverse_bij {A B F : T} (h : Bij C F A B) : ∃ R : T, Bij C R B A := by
  let bound : T := ⟨ZFSet.prod B.val A.val,prod_ground C M B.property A.property⟩
  obtain ⟨R,hR⟩ := modelSep (n:=1) C M inverseF (fun _ => F) bound
  have hExact (p : T) : p.val ∈ R.val ↔
      p.val ∈ bound.val ∧ ∃ y x : T, p.val=ZFSet.pair y.val x.val ∧ ZFSet.pair x.val y.val∈F.val := by
    have hh := hR p
    simp only [inverseF,realize,ground_realize_pairAt C M,realize_pairMemAt C M] at hh
    exact hh
  have edge (y x : T) : ZFSet.pair y.val x.val ∈ R.val ↔
      y.val ∈ B.val ∧ x.val ∈ A.val ∧ ZFSet.pair x.val y.val∈F.val := by
    constructor
    · intro hr
      let p : T := ⟨_,C.transitive hr R.property⟩
      obtain ⟨hp,y',x',he,hf⟩ := (hExact p).1 hr
      have hp' : ZFSet.pair y.val x.val ∈ ZFSet.prod B.val A.val := hp
      obtain ⟨hy,hx⟩ := ZFSet.pair_inj.1 he
      change ZFSet.pair y.val x.val = ZFSet.pair y'.val x'.val at he
      exact ⟨(ZFSet.pair_mem_prod.1 hp').1,(ZFSet.pair_mem_prod.1 hp').2,hx.symm ▸ hy.symm ▸ hf⟩
    · rintro ⟨hy,hx,hp⟩
      have hb : ZFSet.pair y.val x.val ∈ bound.val := ZFSet.pair_mem_prod.2 ⟨hy,hx⟩
      let p : T := ⟨_,C.transitive hb bound.property⟩
      exact (hExact p).2 ⟨hb,y,x,rfl,hp⟩
  refine ⟨R,⟨⟨?_,?_,?_⟩,?_,?_⟩⟩
  · intro y hy
    let y' : T := ⟨y,C.transitive hy B.property⟩
    obtain ⟨x,hx,hf⟩ := h.onto y' hy
    exact ⟨x.val,hx,(edge y' x).2 ⟨hy,hx,hf⟩⟩
  · intro p hp
    exact ZFSet.mem_prod.1 ((hExact ⟨p,C.transitive hp R.property⟩).1 hp).1
  · intro y x x' hr hr'
    obtain ⟨hY,hX⟩ := ZFSet.pair_mem_prod.1
      ((hExact ⟨_,C.transitive hr R.property⟩).1 hr).1
    obtain ⟨_,hX'⟩ := ZFSet.pair_mem_prod.1
      ((hExact ⟨_,C.transitive hr' R.property⟩).1 hr').1
    let y₀ : T := ⟨y,C.transitive hY B.property⟩
    let x₀ : T := ⟨x,C.transitive hX A.property⟩
    let x₁ : T := ⟨x',C.transitive hX' A.property⟩
    exact congrArg Subtype.val (h.one x₀ hX x₁ hX' y₀ hY
      ⟨((edge y₀ x₀).1 hr).2.2,((edge y₀ x₁).1 hr').2.2⟩)
  · intro x hx
    obtain ⟨y,hy,hf⟩ := h.fn.total x.val hx
    let y' : T := ⟨y,C.transitive hy B.property⟩
    exact ⟨y',hy,(edge y' x).2 ⟨hy,hx,hf⟩⟩
  · intro y _ y' _ x _ ⟨hy,hy'⟩
    exact Subtype.ext (h.fn.single _ _ _ ((edge y x).1 hy).2.2 ((edge y' x).1 hy').2.2)

include M in
/-- Internal initial ordinals strictly above ω are closed under true
von Neumann successor, though they may be externally countable. -/
theorem internal_cardinal_succ_closed (Ω α : T) (hΩ : Ω.val = ωSet)
    (hΩα : Ω.val ∈ α.val) (hα : Cardinal C α) :
    ∀ β : T, β.val ∈ α.val → insert β.val β.val ∈ α.val := by
  intro β hβα
  have hβ := hα.1.mem hβα
  have hSuccOrdinal : (insert β.val β.val).IsOrdinal := by
    rw [←hβ.toZFSet_rank_eq,←Ordinal.toZFSet_add_one]
    exact ZFSet.isOrdinal_toZFSet _
  rcases ZFSet.IsOrdinal.mem_trichotomous hSuccOrdinal hα.1 with h|h|h
  · exact h
  · have hΩβ : Ω.val ⊆ β.val := by
      rcases ZFSet.mem_insert_iff.1 (h.symm ▸ hΩα) with he|he
      · exact he.symm ▸ fun _ h => h
      · exact fun _ hw => hβ.isTransitive.mem_trans hw he
    obtain ⟨F,hF⟩ := true_successor_bij C (M:=M) α β Ω hΩ h.symm hΩβ
    exact (hα.2 β hβα (inverse_bij C (M:=M) hF)).elim
  · rcases ZFSet.mem_insert_iff.1 h with he|he
    · exact (ZFSet.mem_wf.irrefl.irrefl _ (he ▸ hβα)).elim
    · exact (ZFSet.mem_wf.asymmetric _ _ he hβα).elim

#print axioms true_successor_bij
#print axioms internal_cardinal_succ_closed
end KYGroundModel.PriorOrdinalShift
