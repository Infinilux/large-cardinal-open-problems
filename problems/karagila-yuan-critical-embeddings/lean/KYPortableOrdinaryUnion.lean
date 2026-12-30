import KYPortableBasicZF

/-! Literal union names for the actual ordinary preparatory frame. The
root code and its evaluation are built without any external name-height
recursion. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open PortableSlice (localOK_of_rows closedHS_of_local_children native_iff_closedHS)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (Q : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => ordinaryValues R M Q
local notation "Laws" => ordinaryLaws R M Q
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩

def UnionEntry (x q b : A) : Prop := R q Q ∧
  ∃ r y s, R r Q ∧ R s Q ∧ R (pair R M r y) x ∧ R (pair R M s b) y ∧ sub R r q ∧ sub R s q

private def unionRootF : Formula 3 :=
  .ex (.ex (.ex (.ex (.ex ((pairAt 5 4 3).and ((Formula.mem 4 6).and
    ((Formula.mem 2 6).and ((Formula.mem 0 6).and ((pairMemAt 7 2 1).and
      ((pairMemAt 1 0 3).and ((subAt 2 4).and (subAt 0 4))))))))))))

private theorem realize_unionRootF (w x : A) :
    realize R unionRootF (extend w (extend Q (extend x Axioms.emptyEnv))) ↔
      ∃ q b, w=pair R M q b ∧ UnionEntry R M Q x q b := by
  simp only [unionRootF,UnionEntry,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,
    realize_subAt R]
  exact ⟨by rintro ⟨q,b,r,y,s,h,hq,hr,hs,hx,hy,hqr,hqs⟩
            exact ⟨q,b,h,hq,r,y,s,hr,hs,hx,hy,hqr,hqs⟩,
         by rintro ⟨q,b,h,hq,r,y,s,hr,hs,hx,hy,hqr,hqs⟩
            exact ⟨q,b,r,y,s,h,hq,hr,hs,hx,hy,hqr,hqs⟩⟩

theorem exists_ordinary_union_name (x : A₀) :
    ∃ u : A₀, ∀ q b, R (pair R M q b) u.val ↔ UnionEntry R M Q x.val q b := by
  obtain ⟨D,hD,hxD,_⟩ := childCover_of_ZF R M Q x.val x.val
  let p : Def R (fun w => ∃ q b, w=pair R M q b ∧ UnionEntry R M Q x.val q b) :=
    ⟨2,unionRootF,extend Q (extend x.val Axioms.emptyEnv),fun w => realize_unionRootF R M Q w x.val⟩
  let u := sep R M (product R M Q D) p
  have entry (q b : A) : R (pair R M q b) u ↔ UnionEntry R M Q x.val q b := by
    rw [mem_sep R M,pair_mem_product R M]
    constructor
    · rintro ⟨_,q',b',he,he'⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M he
      exact he'
    · intro he
      have hWhole := he
      obtain ⟨hq,r,y,s,hr,hs,hx,hy,_,_⟩ := he
      have hyD := hD x.val hxD y ⟨r,hr,hx⟩
      exact ⟨⟨hq,hD y hyD b ⟨s,hs,hy⟩⟩,q,b,rfl,hWhole⟩
  have hHS := closedHS_of_local_children R M
    (localOK_of_rows R M (x:=u) (Q:=Q) (G:=unitGroup R M) (I:=unitIndex R M)
      (C:=unitIncidence R M) (Act:=identityAction R M Q) (z:=z₀)
      (fun z hz => by
        obtain ⟨_,q,b,h,hq,_⟩ := (mem_sep R M _ p z).1 hz
        exact ⟨q,hq,b,h⟩)
      ⟨z₀,unitIndex_nonempty R M,fun g hg _ => identityAction_name_self R M Q g z₀ u hg⟩)
    (fun b hb => by
      obtain ⟨q,hq,h⟩ := hb
      obtain ⟨_,r,y,s,hr,hs,hx,hy,_,_⟩ := (entry q b).1 h
      let y' : A₀ := ⟨y,native_HSCode_child R M Q (unitGroup R M) (unitIndex R M)
        (unitIncidence R M) (identityAction R M Q) x y ⟨r,hr,hx⟩⟩
      exact (native_iff_closedHS R M Q (unitGroup R M) (unitIndex R M)
        (unitIncidence R M) (identityAction R M Q) b).1
        (native_HSCode_child R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M)
          (identityAction R M Q) y' b ⟨s,hs,hy⟩))
  exact ⟨⟨u,(native_iff_closedHS R M Q (unitGroup R M) (unitIndex R M)
    (unitIncidence R M) (identityAction R M Q) u).2 hHS⟩,entry⟩

theorem ordinary_generic_union
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    realize (genericMem B₀ F hF) Axioms.axUnion Axioms.emptyEnv := by
  let S := genericMem B₀ F hF
  let ev := classOf B₀ F hF
  have le_iff (p q : P₀) : p≤q ↔ sub R q.val p.val :=
    code_below R nativeHSGuard Q (canonicalTags R M)
      ![unitGroup R M,unitIndex R M,unitIncidence R M,identityAction R M Q,z₀] p q
  have read (a : A₀) (z : GenericModel B₀ F hF) :
      S z (ev a) ↔ ∃ r∈F, ∃ b : A₀, R (pair R M r.val b.val) a.val ∧ z=ev b :=
    @root_eval_atomic_ground A R M 5 nativeHSGuard Q (canonicalTags R M)
      ![unitGroup R M,unitIndex R M,unitIncidence R M,identityAction R M Q,z₀] ⟨Laws⟩ a
      (fun r b h => native_HSCode_child R M Q (unitGroup R M) (unitIndex R M)
        (unitIncidence R M) (identityAction R M Q) a b ⟨r.val,r.property,h⟩) F hF meet z
  apply (Axioms.realize_axUnion S).2
  intro a
  refine Quotient.inductionOn a ?_
  intro x
  obtain ⟨u,hu⟩ := exists_ordinary_union_name R M Q x
  refine ⟨ev u,fun v => ?_⟩
  constructor
  · intro hv
    obtain ⟨q,hq,b,hb,rfl⟩ := (read u v).1 hv
    obtain ⟨_,r,y,s,hr,hs,hx,hy,hqr,hqs⟩ := (hu _ _).1 hb
    let r₀ : P₀ := ⟨r,hr⟩
    let s₀ : P₀ := ⟨s,hs⟩
    have yr : realize R nativeLanguage.hs (extend y d) :=
      native_HSCode_child R M Q (unitGroup R M) (unitIndex R M)
        (unitIncidence R M) (identityAction R M Q) x y ⟨r,hr,hx⟩
    let y₀ : A₀ := ⟨y,yr⟩
    exact ⟨ev y₀,(read x _).2 ⟨r₀,hF.up hq ((le_iff q r₀).2 hqr),y₀,hx,rfl⟩,
      (read y₀ _).2 ⟨s₀,hF.up hq ((le_iff q s₀).2 hqs),b,hy,rfl⟩⟩
  · rintro ⟨w,hw,hv⟩
    obtain ⟨r,hr,y,hx,rfl⟩ := (read x w).1 hw
    obtain ⟨s,hs,b,hy,rfl⟩ := (read y v).1 hv
    obtain ⟨q,hq,hqr,hqs⟩ := hF.directed hr hs
    exact (read u _).2 ⟨q,hq,b,(hu _ _).2 ⟨q.property,r.val,y.val,s.val,
      r.property,s.property,hx,hy,(le_iff q r).1 hqr,(le_iff q s).1 hqs⟩,rfl⟩

theorem ordinary_force_union [Countable A] (p : P₀) :
    Force B₀ Axioms.axUnion p Axioms.emptyEnv := by
  apply PortableCheck.native_force_of_all_ground_meeting R M Q (unitGroup R M)
    (unitIndex R M) (unitIncidence R M) (identityAction R M Q) Axioms.axUnion p _
  intro F hF _ meet
  have he : classOf B₀ F hF ∘ (Axioms.emptyEnv : Fin 0 → A₀) =
    Axioms.emptyEnv := Subsingleton.elim _ _
  exact he ▸ ordinary_generic_union R M Q F hF meet

#print axioms exists_ordinary_union_name
#print axioms ordinary_force_union
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
