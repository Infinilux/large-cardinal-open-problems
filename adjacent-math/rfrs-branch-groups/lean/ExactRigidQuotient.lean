import TreeAction

namespace RigidQuotient

/-- Exact consequence of source Lemma 22 together with Corollary 20:
every section word of exponent zero has a lift supported in any one
first-level subtree. This is a source lemma, not the quotient theorem. -/
def RigidLiftInput : Prop :=
  ∀ u : Word,exponents u=Z3.zero → ∀ p : Pos,
    ∃ w,RigidAt p w ∧ ActionEq (sect p w) u

theorem action_trivial_left {u : Word} (h : Trivial u) (v : Word) :
    ActionEq (u++v) v := by
  have hh := action_append h (action_refl v)
  exact hh

theorem action_trivial_right {u : Word} (h : Trivial u) (v : Word) :
    ActionEq (v++u) v := by
  have hh := action_append (action_refl v) h
  simpa using hh

theorem trivial_append {u v : Word} (hu : Trivial u) (hv : Trivial v) :
    Trivial (u++v) := action_append hu hv

theorem section_stable_append {u v : Word} (h : Stabilizes u) (p : Pos) :
    sect p (u++v)=sect p u++sect p v := by
  rw [section_append,stabilizes_all h p]

theorem rigid_append {p : Pos} {u v : Word} (hu : RigidAt p u) (hv : RigidAt p v) :
    RigidAt p (u++v) := by
  refine ⟨stabilizes_append hu.1 hv.1,?_⟩
  intro q hq
  rw [section_stable_append hu.1]
  exact trivial_append (hu.2 q hq) (hv.2 q hq)

theorem exponent_same_diff {u v : Word} (h : exponents u=exponents v) :
    exponents (wordInv u++v)=Z3.zero := by
  rw [exponent_append,exponent_inverse,h,Z3.neg_add]

theorem action_cancel_left (u v : Word) : ActionEq (u++(wordInv u++v)) v := by
  rw [← List.append_assoc]
  exact action_trivial_left (trivial_product_inverse u) v

theorem rigid_target (hl : RigidLiftInput) {p : Pos} {v : Word}
    (hv : RigidAt p v) (u : Word) (he : exponents (sect p v)=exponents u) :
    ∃ w,RigidAt p w ∧ ActionEq (sect p w) u := by
  obtain ⟨z,hz,hze⟩ := hl (wordInv (sect p v)++u) (exponent_same_diff he) p
  refine ⟨v++z,rigid_append hv hz,?_⟩
  rw [section_stable_append hv.1]
  exact action_trans (action_append (action_refl _) hze) (action_cancel_left _ _)

def blockAt (b : Blocks) : Pos → Z3
  | .zero => b.x | .one => b.y | .two => b.z

theorem blockAt_section (w : Word) (p : Pos) :
    blockAt (sectionBlocks w) p=exponents (sect p w) := by cases p <;> rfl

theorem rigid_zero_other (ha : AbelianizationInput) {p : Pos} {w : Word}
    (h : RigidAt p w) {q : Pos} (hq : q≠p) :
    blockAt (sectionBlocks w) q=Z3.zero := by
  rw [blockAt_section]
  exact ha _ (h.2 q hq)

theorem rigid_axis0 (ha : AbelianizationInput) {w : Word} (h : RigidAt .zero w) :
    Axis0 (sectionBlocks w) :=
  ⟨rigid_zero_other ha h (by decide : Pos.one≠.zero),
   rigid_zero_other ha h (by decide : Pos.two≠.zero)⟩

theorem rigid_axis1 (ha : AbelianizationInput) {w : Word} (h : RigidAt .one w) :
    Axis1 (sectionBlocks w) :=
  ⟨rigid_zero_other ha h (by decide : Pos.zero≠.one),
   rigid_zero_other ha h (by decide : Pos.two≠.one)⟩

theorem rigid_axis2 (ha : AbelianizationInput) {w : Word} (h : RigidAt .two w) :
    Axis2 (sectionBlocks w) :=
  ⟨rigid_zero_other ha h (by decide : Pos.zero≠.two),
   rigid_zero_other ha h (by decide : Pos.one≠.two)⟩

/-- Cancellation of the unwanted sections in an axis-supported exponent
vector is performed by actual rigid lifts of their inverses. -/
theorem eliminate_other (hl : RigidLiftInput) {u : Word} (hu : Stabilizes u)
    (q : Pos) (hzero : exponents (sect q u)=Z3.zero) :
    ∃ v,Stabilizes v ∧ Trivial (sect q v) ∧
      (∀ r,r≠q → ActionEq (sect r v) (sect r u)) := by
  obtain ⟨z,hz,hze⟩ := hl (wordInv (sect q u)) (by rw [exponent_inverse,hzero]; rfl) q
  refine ⟨u++z,stabilizes_append hu hz.1,?_,?_⟩
  · rw [section_stable_append hu]
    exact action_trans (action_append (action_refl _) hze) (trivial_product_inverse _)
  · intro r hr
    rw [section_stable_append hu]
    exact action_trivial_right (hz.2 r hr) _

theorem axis_realized (ha : AbelianizationInput) (hl : RigidLiftInput)
    {b : Blocks} (hb : Lattice b) (p q r : Pos)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (hq : blockAt b q=Z3.zero) (hr : blockAt b r=Z3.zero) :
    ∃ u,RigidAt p u ∧ sectionBlocks u=b := by
  obtain ⟨w,hw,he⟩ := (image_iff b).mpr hb
  have hq' : exponents (sect q w)=Z3.zero := by rw [← blockAt_section,he,hq]
  have hr' : exponents (sect r w)=Z3.zero := by rw [← blockAt_section,he,hr]
  obtain ⟨v,hv,hvq,hv'⟩ := eliminate_other hl hw q hq'
  obtain ⟨u,hu,hur,hu'⟩ := eliminate_other hl hv r
    ((exponent_action_eq ha (hv' r (Ne.symm hqr))).trans hr')
  have huq : Trivial (sect q u) := action_trans (hu' q hqr) hvq
  have hRigid : RigidAt p u := by
    refine ⟨hu,?_⟩
    intro s hs
    have hh : s=q ∨ s=r := by cases p <;> cases q <;> cases r <;> cases s <;> simp_all
    rcases hh with rfl | rfl
    · exact huq
    · exact hur
  have hp : blockAt (sectionBlocks u) p=blockAt b p := by
    rw [← he,blockAt_section,blockAt_section]
    exact exponent_action_eq ha (action_trans (hu' p hpr) (hv' p hpq))
  have hq' : blockAt (sectionBlocks u) q=blockAt b q := by
    rw [hq,blockAt_section]; exact ha _ huq
  have hr' : blockAt (sectionBlocks u) r=blockAt b r := by
    rw [hr,blockAt_section]; exact ha _ hur
  refine ⟨u,hRigid,?_⟩
  have hall : ∀ s,blockAt (sectionBlocks u) s=blockAt b s := by
    intro s
    have hh : s=p ∨ s=q ∨ s=r := by cases p <;> cases q <;> cases r <;> cases s <;> simp_all
    rcases hh with rfl|rfl|rfl
    · exact hp
    · exact hq'
    · exact hr'
  generalize hbu : sectionBlocks u=bu at hall ⊢
  cases bu; cases b
  have h0 := hall .zero
  have h1 := hall .one
  have h2 := hall .two
  simp only [blockAt] at h0 h1 h2
  simp [h0,h1,h2]

theorem blockAt_add (a b : Blocks) (p : Pos) : blockAt (a.add b) p=(blockAt a p).add (blockAt b p) := by
  cases p <;> rfl

theorem section_product_rigid (x y z : Word) (hx : RigidAt .zero x)
    (hy : RigidAt .one y) (hz : RigidAt .two z) :
    ActionEq (sect .zero (x++y++z)) (sect .zero x) ∧
    ActionEq (sect .one (x++y++z)) (sect .one y) ∧
    ActionEq (sect .two (x++y++z)) (sect .two z) := by
  simp only [List.append_assoc,section_stable_append hx.1,section_stable_append hy.1]
  exact ⟨action_trivial_right (trivial_append (hy.2 _ (by decide)) (hz.2 _ (by decide))) _,
    action_trans (action_trivial_left (hx.2 _ (by decide)) _) (action_trivial_right (hz.2 _ (by decide)) _),
    action_trans (action_trivial_left (hx.2 _ (by decide)) _) (action_trivial_left (hy.2 _ (by decide)) _)⟩

/-- The negative answer alone only uses the labelled abelianization
input, not the weak regular branching lemma. -/
theorem rigid_product_image (ha : AbelianizationInput) {w : Word} (h : RigidProduct w) :
    AxisSum (sectionBlocks w) := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  refine ⟨sectionBlocks x,sectionBlocks y,sectionBlocks z,
    stabilizer_image hx.1,rigid_axis0 ha hx,stabilizer_image hy.1,rigid_axis1 ha hy,
    stabilizer_image hz.1,rigid_axis2 ha hz,?_⟩
  rw [blocks_action_eq ha he,List.append_assoc,blocks_append hx.1,blocks_append hy.1]

/-- The actual rigid product equals the preimage of the sum of the
three lattice axes: both directions, with actual adjustment of sections. -/
theorem rigid_product_iff (ha : AbelianizationInput) (hl : RigidLiftInput)
    {w : Word} (hw : Stabilizes w) :
    RigidProduct w ↔ AxisSum (sectionBlocks w) := by
  constructor
  · exact rigid_product_image ha
  · rintro ⟨a,b,c,ha',ha0,hb',hb1,hc',hc2,he⟩
    obtain ⟨x,hx,hex⟩ := axis_realized ha hl ha' .zero .one .two (by decide) (by decide) (by decide) ha0.1 ha0.2
    obtain ⟨y,hy,hey⟩ := axis_realized ha hl hb' .one .zero .two (by decide) (by decide) (by decide) hb1.1 hb1.2
    obtain ⟨z,hz,hez⟩ := axis_realized ha hl hc' .two .zero .one (by decide) (by decide) (by decide) hc2.1 hc2.2
    have e0 : exponents (sect .zero x)=exponents (sect .zero w) := by
      rw [← blockAt_section,← blockAt_section,hex,he,blockAt_add,blockAt_add]
      change a.x=a.x.add (b.x.add c.x)
      rw [hb1.1,hc2.1,Z3.add_zero,Z3.add_zero]
    have e1 : exponents (sect .one y)=exponents (sect .one w) := by
      rw [← blockAt_section,← blockAt_section,hey,he,blockAt_add,blockAt_add]
      change b.y=a.y.add (b.y.add c.y)
      rw [ha0.1,hc2.2,Z3.add_zero,Z3.zero_add]
    have e2 : exponents (sect .two z)=exponents (sect .two w) := by
      rw [← blockAt_section,← blockAt_section,hez,he,blockAt_add,blockAt_add]
      change c.z=a.z.add (b.z.add c.z)
      rw [ha0.2,hb1.2,Z3.zero_add,Z3.zero_add]
    obtain ⟨x',hx',ex⟩ := rigid_target hl hx (sect .zero w) e0
    obtain ⟨y',hy',ey⟩ := rigid_target hl hy (sect .one w) e1
    obtain ⟨z',hz',ez⟩ := rigid_target hl hz (sect .two w) e2
    have hprod := stabilizes_append (stabilizes_append hx'.1 hy'.1) hz'.1
    have hsect := section_product_rigid x' y' z' hx' hy' hz'
    refine ⟨x',y',z',hx',hy',hz',action_from_sections ?_ ?_⟩
    · intro p; rw [stabilizes_all hw,stabilizes_all hprod]
    · intro p
      cases p
      · exact action_symm (action_trans hsect.1 ex)
      · exact action_symm (action_trans hsect.2.1 ey)
      · exact action_symm (action_trans hsect.2.2 ez)

theorem schreier_correct {w : Word} (h : Stabilizes w) :
    matrix (schreier .zero w)=sectionBlocks w := by
  have hh := schreier_telescopes .zero w
  change Blocks.zero.add (sectionBlocks w)=
    (matrix (schreier .zero w)).add (potential (rootWord .zero w)) at hh
  rw [h] at hh
  change Blocks.zero.add (sectionBlocks w)=(matrix (schreier .zero w)).add Blocks.zero at hh
  rw [Blocks.zero_add,Blocks.add_zero] at hh
  exact hh.symm

theorem blocks_inverse (ha : AbelianizationInput) {w : Word} (hw : Stabilizes w) :
    sectionBlocks (wordInv w)=(sectionBlocks w).neg := by
  have h := blocks_action_eq ha (trivial_product_inverse w)
  rw [blocks_append hw] at h
  change (sectionBlocks w).add (sectionBlocks (wordInv w))=Blocks.zero at h
  have hh := congrArg ((sectionBlocks w).neg.add) h
  rw [← Blocks.add_assoc,Blocks.neg_add,Blocks.zero_add,Blocks.add_zero] at hh
  exact hh

theorem schreier_mul {u w : Word} (hu : Stabilizes u) (hw : Stabilizes w) :
    schreier .zero (u++w)=(schreier .zero u).add (schreier .zero w) := by
  apply matrix_injective
  rw [schreier_correct (stabilizes_append hu hw),matrix_add,schreier_correct hu,schreier_correct hw,blocks_append hu]

theorem schreier_inv (ha : AbelianizationInput) {u : Word} (hu : Stabilizes u) :
    schreier .zero (wordInv u)=(schreier .zero u).neg := by
  apply matrix_injective
  rw [schreier_correct (stabilizes_inv hu),matrix_neg,schreier_correct hu,blocks_inverse ha hu]

def cosetValue (w : StWord) : QuotData := invariants (schreier .zero w.val)

/-- The normal form is exactly the actual rigid-stabilizer coset relation
in the pointwise stabilizer; no extra relations are added or omitted. -/
theorem coset_iff (ha : AbelianizationInput) (hl : RigidLiftInput) (u w : StWord) :
    RigidProduct (u.val++wordInv w.val) ↔ cosetValue u=cosetValue w := by
  have h := stabilizes_append u.property (stabilizes_inv w.property)
  rw [rigid_product_iff ha hl h,← schreier_correct h,axisSum_iff,
    schreier_mul u.property (stabilizes_inv w.property),schreier_inv ha w.property]
  unfold cosetValue
  exact (same_invariants_iff _ _).symm

def rigidCosetSetoid (ha : AbelianizationInput) (hl : RigidLiftInput) : Setoid StWord where
  r u w := RigidProduct (u.val++wordInv w.val)
  iseqv := by
    constructor
    · intro a
      exact (coset_iff ha hl a a).mpr rfl
    · intro a b h
      exact (coset_iff ha hl b a).mpr ((coset_iff ha hl a b).mp h).symm
    · intro a b c h h'
      exact (coset_iff ha hl a c).mpr (((coset_iff ha hl a b).mp h).trans ((coset_iff ha hl b c).mp h'))

abbrev ActualRigidQuotient (ha : AbelianizationInput) (hl : RigidLiftInput) :=
  Quotient (rigidCosetSetoid ha hl)

def actualNormal (ha : AbelianizationInput) (hl : RigidLiftInput) :
    ActualRigidQuotient ha hl → NormalForm :=
  Quotient.lift (fun w => ⟨cosetValue w,invariants_valid _⟩)
    (fun a b h => Subtype.ext ((coset_iff ha hl a b).mp h))

/-- Every normal form is realized by an actual stabilizer element.
This is the explicit witness from the seven-generator word construction. -/
theorem actual_surjective (ha : AbelianizationInput) (hl : RigidLiftInput) (a : NormalForm) :
    ∃ w : ActualRigidQuotient ha hl,actualNormal ha hl w=a := by
  obtain ⟨w,hw,he⟩ := lattice_realized (lift a.val)
  refine ⟨Quotient.mk _ ⟨w,hw⟩,?_⟩
  apply Subtype.ext
  change invariants (schreier .zero w)=a.val
  rw [show schreier .zero w=lift a.val from matrix_injective ((schreier_correct hw).trans he),
    lift_invariants _ a.property]

theorem actual_injective (ha : AbelianizationInput) (hl : RigidLiftInput)
    {a b : ActualRigidQuotient ha hl} (h : actualNormal ha hl a=actualNormal ha hl b) : a=b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      exact (coset_iff ha hl a b).mpr (congrArg Subtype.val h)

noncomputable def actualInverse (ha : AbelianizationInput) (hl : RigidLiftInput) (a : NormalForm) :
    ActualRigidQuotient ha hl := Classical.choose (actual_surjective ha hl a)

theorem actual_bijection (ha : AbelianizationInput) (hl : RigidLiftInput) :
    (∀ a,actualNormal ha hl (actualInverse ha hl a)=a) ∧
    (∀ a,actualInverse ha hl (actualNormal ha hl a)=a) := by
  constructor
  · intro a; exact Classical.choose_spec (actual_surjective ha hl a)
  · intro a; apply actual_injective ha hl; exact Classical.choose_spec (actual_surjective ha hl _)

theorem cosetValue_mul (u w : StWord) :
    cosetValue ⟨u.val++w.val,stabilizes_append u.property w.property⟩=
      (cosetValue u).add (cosetValue w) := by
  unfold cosetValue
  rw [schreier_mul u.property w.property,invariants_add]

def actualMul (ha : AbelianizationInput) (hl : RigidLiftInput)
    (a b : ActualRigidQuotient ha hl) : ActualRigidQuotient ha hl :=
  Quotient.liftOn₂ a b (fun u w => Quotient.mk _ ⟨u.val++w.val,stabilizes_append u.property w.property⟩) (by
    intro u w v z h h'
    apply Quotient.sound
    apply (coset_iff ha hl _ _).mpr
    rw [cosetValue_mul,cosetValue_mul,(coset_iff ha hl u v).mp h,(coset_iff ha hl w z).mp h'])

/-- The quotient isomorphism carries actual multiplication to addition
on four integers and two residues modulo 2. -/
theorem actual_isomorphism (ha : AbelianizationInput) (hl : RigidLiftInput)
    (a b : ActualRigidQuotient ha hl) :
    (actualNormal ha hl (actualMul ha hl a b)).val=
      (actualNormal ha hl a).val.add (actualNormal ha hl b).val :=
  Quotient.inductionOn₂ a b cosetValue_mul

noncomputable def actualInfiniteCosets (ha : AbelianizationInput) (hl : RigidLiftInput) (n : Nat) :
    ActualRigidQuotient ha hl := actualInverse ha hl ⟨⟨n,0,0,0,0,0⟩,by simp [QuotData.valid]⟩

/-- The first-level rigid stabilizer has infinite index, witnessed by
one distinct actual coset for every natural number. -/
theorem first_level_infinite (ha : AbelianizationInput) (hl : RigidLiftInput)
    {m n : Nat} (h : actualInfiniteCosets ha hl m=actualInfiniteCosets ha hl n) : m=n := by
  have he := congrArg (actualNormal ha hl) h
  unfold actualInfiniteCosets at he
  rw [(actual_bijection ha hl).1,(actual_bijection ha hl).1] at he
  exact Int.ofNat.inj (congrArg (fun (a : NormalForm) => a.val.u) he)

/-- The natural projection factors through equality of tree actions:
the word quotient really is a quotient of St, not of a free word monoid. -/
def stToRigidQuotient (ha : AbelianizationInput) (hl : RigidLiftInput) :
    Stabilizer → ActualRigidQuotient ha hl :=
  Quotient.lift (fun w => Quotient.mk _ w) (by
    intro a b h
    apply Quotient.sound
    apply (coset_iff ha hl a b).mpr
    unfold cosetValue
    have he := matrix_injective ((schreier_correct a.property).trans
      ((blocks_action_eq ha h).trans (schreier_correct b.property).symm))
    rw [he])

theorem projection_surjective (ha : AbelianizationInput) (hl : RigidLiftInput)
    (a : ActualRigidQuotient ha hl) : ∃ w : Stabilizer,stToRigidQuotient ha hl w=a := by
  induction a using Quotient.ind with
  | _ a => exact ⟨Quotient.mk _ a,rfl⟩

theorem projection_mul (ha : AbelianizationInput) (hl : RigidLiftInput) (a b : Stabilizer) :
    stToRigidQuotient ha hl (stMul a b)=actualMul ha hl (stToRigidQuotient ha hl a) (stToRigidQuotient ha hl b) :=
  Quotient.inductionOn₂ a b (fun _ _ => rfl)

def witnesses (n : Nat) : StWord :=
  ⟨repeatWord wordA0 n,(repeat_spec wordA0 basis_words.1 n).1⟩

theorem witness_value (n : Nat) : (cosetValue (witnesses n)).u=n := by
  have h := (repeat_spec wordA0 basis_words.1 n).2
  rw [basis_words.2.1,← matrix_scale] at h
  have hh := matrix_injective ((schreier_correct (witnesses n).property).trans h)
  unfold cosetValue
  rw [hh]
  simp [invariants,Coeff.scale,A0]

theorem nonbranch_from_abelianization (ha : AbelianizationInput) {m n : Nat}
    (h : RigidProduct ((witnesses m).val++wordInv (witnesses n).val)) : m=n := by
  have he := rigid_product_image ha h
  have hs := stabilizes_append (witnesses m).property (stabilizes_inv (witnesses n).property)
  rw [← schreier_correct hs,axisSum_iff,schreier_mul (witnesses m).property
    (stabilizes_inv (witnesses n).property),schreier_inv ha (witnesses n).property] at he
  have hh := (same_invariants_iff _ _).mpr he
  change cosetValue (witnesses m)=cosetValue (witnesses n) at hh
  have h' := congrArg QuotData.u hh
  rw [witness_value,witness_value] at h'
  exact Int.ofNat.inj h'

/-- A literal product type with four integer coordinates and two
cyclic order-two coordinates. -/
abbrev DirectProduct := Int × Int × Int × Int × Fin 2 × Fin 2

def toDirectProduct (a : NormalForm) : DirectProduct :=
  (a.val.u,a.val.v,a.val.w,a.val.t,
    ⟨a.val.p.toNat,by have h := a.property; unfold QuotData.valid at h; omega⟩,
    ⟨a.val.q.toNat,by have h := a.property; unfold QuotData.valid at h; omega⟩)

def fromDirectProduct (a : DirectProduct) : NormalForm :=
  ⟨⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1.val,a.2.2.2.2.2.val⟩,by
    unfold QuotData.valid
    have hp := a.2.2.2.2.1.isLt
    have hq := a.2.2.2.2.2.isLt
    dsimp
    omega⟩

theorem direct_inverse (a : NormalForm) :
    fromDirectProduct (toDirectProduct a)=a := by
  apply Subtype.ext
  have h := a.property
  unfold QuotData.valid at h
  cases a with
  | mk a ha =>
    cases a
    simp [fromDirectProduct,toDirectProduct] at *
    omega

theorem direct_inverse' (a : DirectProduct) : toDirectProduct (fromDirectProduct a)=a := by
  rcases a with ⟨u,v,w,t,p,q⟩
  rfl

def normalAdd (a b : NormalForm) : NormalForm :=
  ⟨a.val.add b.val,by unfold QuotData.valid QuotData.add; dsimp; omega⟩

def directAdd (a b : DirectProduct) : DirectProduct :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2.1+b.2.2.2.1,
    a.2.2.2.2.1+b.2.2.2.2.1,a.2.2.2.2.2+b.2.2.2.2.2)

theorem direct_add (a b : NormalForm) :
    toDirectProduct (normalAdd a b)=directAdd (toDirectProduct a) (toDirectProduct b) := by
  have ha := a.property
  have hb := b.property
  unfold QuotData.valid at ha hb
  simp only [normalAdd,toDirectProduct,directAdd,QuotData.add,Prod.mk.injEq,true_and]
  constructor <;> apply Fin.ext <;> simp only [Fin.val_add] <;> omega

noncomputable def exactProductIso (ha : AbelianizationInput) (hl : RigidLiftInput) :
    ActualRigidQuotient ha hl → DirectProduct := fun a => toDirectProduct (actualNormal ha hl a)

noncomputable def exactProductInverse (ha : AbelianizationInput) (hl : RigidLiftInput) :
    DirectProduct → ActualRigidQuotient ha hl := fun a => actualInverse ha hl (fromDirectProduct a)

/-- Literal Z^4 × (Z/2)^2 isomorphism of the actual group quotient,
with its forward and inverse functions and compatibility with multiplication. -/
theorem exact_quotient (ha : AbelianizationInput) (hl : RigidLiftInput) :
    (∀ a,exactProductIso ha hl (exactProductInverse ha hl a)=a) ∧
    (∀ a,exactProductInverse ha hl (exactProductIso ha hl a)=a) ∧
    (∀ a b,exactProductIso ha hl (actualMul ha hl a b)=
      directAdd (exactProductIso ha hl a) (exactProductIso ha hl b)) := by
  refine ⟨?_,?_,?_⟩
  · intro a
    unfold exactProductIso exactProductInverse
    rw [(actual_bijection ha hl).1,direct_inverse']
  · intro a
    unfold exactProductIso exactProductInverse
    rw [direct_inverse,(actual_bijection ha hl).2]
  · intro a b
    unfold exactProductIso
    have he : actualNormal ha hl (actualMul ha hl a b)=
        normalAdd (actualNormal ha hl a) (actualNormal ha hl b) :=
      Subtype.ext (actual_isomorphism ha hl a b)
    rw [he,direct_add]

#print axioms exact_quotient
#print axioms nonbranch_from_abelianization
#print axioms direct_inverse
#print axioms rigid_product_iff
#print axioms coset_iff
#print axioms actual_bijection
#print axioms actual_isomorphism
#print axioms first_level_infinite
#print axioms projection_mul
end RigidQuotient
