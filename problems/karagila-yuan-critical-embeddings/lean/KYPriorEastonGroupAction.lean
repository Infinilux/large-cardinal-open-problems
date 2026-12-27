import KYPriorEastonGroup
import KYPriorEastonForcingCodes
import KYPriorEastonActionOrder

set_option maxHeartbeats 750000
set_option Elab.async false

/-! The actual prior row group acts on the actual prior condition pool.
The action is determined by the admitted literal image relation. -/
namespace KYGroundModel.PriorEastonGroupAction
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonRows
open KYGroundModel.PriorEastonAction
open KYGroundModel.PriorEastonGroup
open KYGroundModel.PriorEastonRowProduct
open KYGroundModel.PriorEastonAssembly (zero bits)
open KYGroundModel.PriorEastonForcingCodes
universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C} (S : System C M)
local notation "T" => GroundType C

theorem group_condition (g : group S) : Condition C (groupCode S g) S.A S.Ω S.L (bits C M) S.R :=
  ((S.pool _).1 (groupCode_mem S g)).1

theorem group_rows (g : group S) : Rows C (groupCode S g) S.A S.Ω S.L (zero C M) :=
  ((S.pool _).1 (groupCode_mem S g)).2

theorem image_one {p : T} (hP : Condition C p S.A S.Ω S.L (bits C M) S.R) : Image C (groupCode S 1) (zero C M) p p := by
  rw [groupCode_one S]
  intro y
  constructor
  · intro hy
    obtain ⟨a,n,i,d,b,he,_,_,_,_⟩ := hP.valid y hy
    exact ⟨y,hy,a,n,i,i,d,b,he,he,Or.inr ⟨rfl,by simp [zero]⟩⟩
  · rintro ⟨x,hx,a,n,i,j,d,b,he,he',hval|⟨hEq,_⟩⟩
    · exact (ZFSet.notMem_empty _ hval).elim
    · subst j
      exact he'.trans he.symm ▸ hx

theorem move_mul {p x y : T} (g h : group S)
    (hp : Condition C p S.A S.Ω S.L (bits C M) S.R) (hx : x.val∈p.val) :
    Move C (groupCode S (g*h)) (zero C M) x y ↔
      ∃ t : T, Move C (groupCode S h) (zero C M) x t ∧
        Move C (groupCode S g) (zero C M) t y := by
  have exactRow {a n α i j : T} (ha : a.val∈S.A.val) (hn : n.val∈S.Ω.val)
      (hα : ZFSet.pair a.val α.val∈S.L.val) (hi : i.val∈α.val) (hj : j.val∈α.val) :=
    exact_product_row C (M:=M) S.stages.graph (group_rows S g) (group_rows S h) (groupCode_mul S g h)
      ha hn hα hi hj
  constructor
  · rintro ⟨a,n,i,j,d,b,he,hy,hr⟩
    obtain ⟨ha,hn,_,α,hα,hi,_⟩ := legal_of_tuple C hp (he ▸ hx)
    have hj := value_in_bound C (group_condition S (g*h)) S.stages.graph hα hi hr
    obtain ⟨t,_,hh,hg⟩ := (exactRow ha hn hα hi hj).1 hr
    let z : T := ⟨_,rawPair_ground C M a.property
      (rawPair_ground C M n.property (rawPair_ground C M t.property
        (rawPair_ground C M d.property b.property)))⟩
    exact ⟨z,⟨a,n,i,t,d,b,he,rfl,hh⟩,⟨a,n,t,j,d,b,rfl,hy,hg⟩⟩
  · rintro ⟨z,⟨a,n,i,t,d,b,he,hz,hh⟩,⟨a',n',t',j,d',b',hz',hy,hg⟩⟩
    obtain ⟨ha,hn,ht,hd,hb⟩ := tuple_inj C (hz.symm.trans hz')
    subst a'; subst n'; subst t'; subst d'; subst b'
    obtain ⟨ha,hn,_,α,hα,hi,_⟩ := legal_of_tuple C hp (he ▸ hx)
    have ht := value_in_bound C (group_condition S h) S.stages.graph hα hi hh
    have hj := value_in_bound C (group_condition S g) S.stages.graph hα ht hg
    exact ⟨a,n,i,j,d,b,he,hy,(exactRow ha hn hα hi hj).2 ⟨t,ht,hh,hg⟩⟩

include M in
theorem image_mul {p q r : T} (g h : group S)
    (hp : Condition C p S.A S.Ω S.L (bits C M) S.R)
    (hq : Image C (groupCode S h) (zero C M) p q)
    (hr : Image C (groupCode S g) (zero C M) q r) :
    Image C (groupCode S (g*h)) (zero C M) p r := by
  intro y
  constructor
  · intro hy
    obtain ⟨z,hz,hzy⟩ := (hr y).1 hy
    obtain ⟨x,hx,hxz⟩ := (hq z).1 hz
    exact ⟨x,hx,(move_mul S g h hp hx).2 ⟨z,hxz,hzy⟩⟩
  · rintro ⟨x,hx,hxy⟩
    obtain ⟨z,hxz,hzy⟩ := (move_mul S g h hp hx).1 hxy
    exact (hr y).2 ⟨z,(hq z).2 ⟨x,hx,hxz⟩,hzy⟩

structure PosetPool where
  Q : T
  exactPool : ∀ p : T, p.val∈Q.val ↔ Condition C p S.A S.Ω S.L (bits C M) S.R

variable (X : PosetPool S)

noncomputable def groundCondition (p : Typed X.Q.val) : T := ⟨code p,C.transitive (code_mem p) X.Q.property⟩

theorem groundCondition_good (p : Typed X.Q.val) :
    Condition C (groundCondition S X p) S.A S.Ω S.L (bits C M) S.R :=
  (X.exactPool _).1 (code_mem p)

theorem exists_typed_image (g : group S) (p : Typed X.Q.val) :
    ∃ q : Typed X.Q.val, Image C (groupCode S g) (zero C M)
      (groundCondition S X p) (groundCondition S X q) := by
  obtain ⟨r,⟨hc,hi⟩,_⟩ := action_closure C (M:=M) S.stages.graph S.ordinal
    (group_condition S g) (group_rows S g) (groundCondition_good S X p)
  obtain ⟨q,hq⟩ := code_surjective ((X.exactPool r).2 hc)
  have he : groundCondition S X q=r := Subtype.ext hq
  exact ⟨q,he.symm ▸ hi⟩

noncomputable def nativeAction (g : group S) (p : Typed X.Q.val) : Typed X.Q.val :=
  Classical.choose (exists_typed_image S X g p)

theorem nativeAction_spec (g : group S) (p : Typed X.Q.val) :
    Image C (groupCode S g) (zero C M) (groundCondition S X p) (groundCondition S X (nativeAction S X g p)) :=
  Classical.choose_spec (exists_typed_image S X g p)

theorem nativeAction_iff (g : group S) (p q : Typed X.Q.val) :
    nativeAction S X g p=q ↔ Image C (groupCode S g) (zero C M)
      (groundCondition S X p) (groundCondition S X q) := by
  constructor
  · intro h
    exact h ▸ nativeAction_spec S X g p
  · intro h
    apply code_injective
    exact congrArg (fun z : T => z.val) (image_unique C (nativeAction_spec S X g p) h)

@[instance_reducible] noncomputable def actualMulAction : MulAction (group S) (Typed X.Q.val) where
  smul := nativeAction S X
  one_smul p := (nativeAction_iff S X 1 p p).2 (image_one S (groundCondition_good S X p))
  mul_smul g h p := (nativeAction_iff S X (g*h) p _).2
    (image_mul S g h (groundCondition_good S X p) (nativeAction_spec S X h p)
      (nativeAction_spec S X g (nativeAction S X h p)))

theorem nativeAction_order (g : group S) (p q : Typed X.Q.val) :
    nativeAction S X g p ≤ nativeAction S X g q ↔ p≤q := by
  exact image_order_iff C (M:=M) S.stages.graph (group_condition S g) (group_rows S g)
    (groundCondition_good S X q) (groundCondition_good S X p)
    (nativeAction_spec S X g q) (nativeAction_spec S X g p)

#print axioms actualMulAction
#print axioms nativeAction_order

end KYGroundModel.PriorEastonGroupAction
