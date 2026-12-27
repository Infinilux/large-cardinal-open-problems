import KYGroundForcingDefinability
import KYElementaryLift
import KYGroundGermClosure
import Mathlib.SetTheory.ZFC.VonNeumann

/-! Ground elementarity transports the exact decoded symmetric forcing
relation. The physical identification of the image condition with the
head condition and empty tail is isolated from this argument. -/

namespace KYGroundModel.ForcingTransfer

noncomputable section

open KYForcingNames GroundDischarge GroundForcing GroundNameAction
open KaragilaYuan.InternalLos
open scoped Classical

universe u v w
variable {P Q : Type u} {G : Type v} {K : Type w}
variable [Preorder P] [Preorder Q] [Group G] [Group K] [MulAction G P] [MulAction K Q]

/-- The actual codes of one canonical ground forcing presentation. -/
structure Presentation (P : Type u) (G : Type v) [Preorder P] [Group G] [MulAction G P] where
  enc : P → ZFSet.{u}
  injective : Function.Injective enc
  carrier : Set ZFSet.{u}
  transitive : ∀ {a b}, a∈b → b∈carrier → a∈carrier
  model : GroundModelZF (CanonicalDecoder.codedGround enc injective carrier transitive)
  chain : ℕ → Subgroup G
  context : Context (CanonicalDecoder.codedGround enc injective carrier transitive) enc chain

namespace Presentation

variable (A : Presentation P G)
abbrev codeGround := CanonicalDecoder.codedGround A.enc A.injective A.carrier A.transitive
abbrev Object := GroundType A.codeGround
abbrev Pool := admittedHS A.codeGround.arena (Generated A.chain)

def parameters : Fin 11 → A.Object := ctxParams A.codeGround A.model A.enc A.chain A.context

def condition (p : P) : A.Object :=
  ⟨A.enc p,A.transitive (A.context.poset.complete p) A.context.poset.conditions.property⟩

/-- Canonical formula evaluating the pool guard at the fixed parameter
positions. -/
private def guardFormula : Formula (1+11) :=
  admittedHSAt ((0 : Fin 1).castAdd 11) ((0 : Fin 11).natAdd 1)
    ((6 : Fin 11).natAdd 1) ((7 : Fin 11).natAdd 1) ((8 : Fin 11).natAdd 1)
    ((9 : Fin 11).natAdd 1) ((10 : Fin 11).natAdd 1)

private theorem guard_correct (a : A.Object) :
    realize GroundMem guardFormula (Fin.append (fun _ : Fin 1 => a) A.parameters) ↔
      ∃ x, CanonicalDecoder.decode A.enc A.injective a.val = some x ∧
        Name.HS (Generated A.chain) x := by
  unfold guardFormula
  apply realize_admittedHSAt A.enc A.injective A.carrier A.transitive A.model A.chain
    A.context.supports A.context.actions _ _ _ _ _ _ _
  · rw [Fin.append_right]
    exact A.context.conditions_agree.symm
  · rw [Fin.append_right]; rfl
  · rw [Fin.append_right]; rfl
  · rw [Fin.append_right]; rfl
  · rw [Fin.append_right]; rfl
  · rw [Fin.append_right]; rfl

private theorem decodes_correct (a : A.Object) :
    realize GroundMem (CanonicalDecoder.decodesAt (0 : Fin 2) 1)
      ![a,A.context.poset.conditions] ↔
      ∃ x, CanonicalDecoder.decode A.enc A.injective a.val = some x :=
  CanonicalDecoder.realize_decodesAt A.enc A.injective A.carrier A.transitive A.model
    0 1 ![a,A.context.poset.conditions] A.context.poset.complete A.context.poset.exactCode

end Presentation

variable (A : Presentation P G) (B : Presentation Q K)

/-- Ground elementarity and the actual equality of transported parameter
codes. No forcing, condition-surjectivity, or name transfer is assumed. -/
structure Transport where
  map : A.Object → B.Object
  elementary : ∀ {n} (φ : Formula n) (ρ : Fin n → A.Object),
    realize GroundMem φ ρ ↔ realize GroundMem φ (map ∘ ρ)
  parameters : ∀ i, map (A.parameters i) = B.parameters i

namespace Transport

variable {A B} (T : Transport A B)

theorem map_conditions : T.map A.context.poset.conditions = B.context.poset.conditions :=
  T.parameters 0

theorem map_order : T.map A.context.poset.order = B.context.poset.order :=
  T.parameters 1

theorem condition_image_exists (p : P) :
    ∃ q : Q, (T.map (A.condition p)).val = B.enc q := by
  have hp : realize GroundMem (.mem 0 1) ![A.condition p,A.context.poset.conditions] := by
    change A.enc p∈A.context.poset.conditions.val
    exact A.context.poset.complete p
  have h := (T.elementary (.mem 0 1) ![A.condition p,A.context.poset.conditions]).mp hp
  change (T.map (A.condition p)).val ∈ (T.map A.context.poset.conditions).val at h
  rw [T.map_conditions] at h
  obtain ⟨q,hq⟩ := B.context.poset.exactCode _ h
  exact ⟨q,hq.symm⟩

noncomputable def conditionImage (p : P) : Q :=
  (T.condition_image_exists p).choose

theorem conditionImage_code (p : P) :
    (T.map (A.condition p)).val = B.enc (T.conditionImage p) :=
  (T.condition_image_exists p).choose_spec


/-- The decoded image is itself an order embedding before any target
product factorization: order is just membership in the transported
Kuratowski graph. -/
theorem conditionImage_le_iff (p q : P) :
    T.conditionImage p ≤ T.conditionImage q ↔ p ≤ q := by
  let env : Fin 3 → A.Object := ![A.context.poset.order,A.condition p,A.condition q]
  have hsrc := GroundHS.realize_pairMemAt A.codeGround A.model 0 1 2 env
  have htgt := GroundHS.realize_pairMemAt B.codeGround B.model 0 1 2 (T.map ∘ env)
  change realize GroundMem (GroundHS.pairMemAt 0 1 2) env ↔
    ZFSet.pair (A.enc p) (A.enc q) ∈ A.context.poset.order.val at hsrc
  change realize GroundMem (GroundHS.pairMemAt 0 1 2) (T.map ∘ env) ↔
    ZFSet.pair (T.map (A.condition p)).val (T.map (A.condition q)).val ∈
      (T.map A.context.poset.order).val at htgt
  rw [T.map_order,T.conditionImage_code,T.conditionImage_code] at htgt
  exact (B.context.poset.correct _ _).symm.trans
    (htgt.symm.trans ((T.elementary _ env).symm.trans (hsrc.trans (A.context.poset.correct p q))))

private theorem map_append {m : ℕ} (f : Fin m → A.Object) :
    T.map ∘ Fin.append f A.parameters = Fin.append (T.map ∘ f) B.parameters := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [Function.comp_apply,Fin.append_left,Fin.append_right,T.parameters]

private theorem map_vec2 (a b : A.Object) :
    T.map ∘ (![a,b] : Fin 2 → A.Object) = ![T.map a,T.map b] := by
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i

/-- Pure decoder-domain elementarity gives existence of the decoded image;
there is no assumed recursive formula for j applied to a name object. -/
theorem image_decoder_exists (a : A.Object)
    (h : ∃ x, CanonicalDecoder.decode A.enc A.injective a.val = some x) :
    ∃ y, CanonicalDecoder.decode B.enc B.injective (T.map a).val = some y := by
  have h₁ := (A.decodes_correct a).mpr h
  have h₂ := (T.elementary (CanonicalDecoder.decodesAt 0 1) ![a,A.context.poset.conditions]).mp h₁
  rw [T.map_vec2,T.map_conditions] at h₂
  exact (B.decodes_correct (T.map a)).mp h₂

private theorem hasCode (x : Name P) (h : A.codeGround.arena.admits x) :
    ∃ a : A.Object, CanonicalDecoder.decode A.enc A.injective a.val = some x := by
  obtain ⟨a,ha,hx⟩ := h
  exact ⟨⟨a,ha⟩,hx⟩

noncomputable def nameImage (x : Name P) : Name Q :=
  if h : A.codeGround.arena.admits x then
    (T.image_decoder_exists (hasCode (A:=A) x h).choose
      ⟨x,(hasCode (A:=A) x h).choose_spec⟩).choose
  else Name.ofEntries (∅ : Set (Q × Name Q))

/-- Pointwise decoder naturality, derived from elementarity of the pure
decoder-domain guard and uniqueness of actual canonical codes. -/
theorem nameImage_decode (a : A.Object) (x : Name P)
    (h : CanonicalDecoder.decode A.enc A.injective a.val = some x) :
    CanonicalDecoder.decode B.enc B.injective (T.map a).val = some (T.nameImage x) := by
  have adm : A.codeGround.arena.admits x := ⟨a.val,a.property,h⟩
  rw [nameImage,dite_eq_left adm]
  have he : (hasCode (A:=A) x adm).choose = a :=
    Subtype.ext (CanonicalDecoder.decode_unique A.enc A.injective _ _ x
      (hasCode (A:=A) x adm).choose_spec h)
  conv_lhs => rw [← he]
  exact (T.image_decoder_exists (hasCode (A:=A) x adm).choose ⟨x,(hasCode (A:=A) x adm).choose_spec⟩).choose_spec

/-- Ground transport of the uniform HS predicate keeps name admission in
the actual target pool. -/
theorem mapsPool {x : Name P} (h : x∈A.Pool) : T.nameImage x∈B.Pool := by
  obtain ⟨a,ha,hdec⟩ := h.1
  let c : A.Object := ⟨a,ha⟩
  have hs := (A.guard_correct c).mpr ⟨x,hdec,h.2⟩
  have ht := (T.elementary Presentation.guardFormula
    (Fin.append (fun _ : Fin 1 => c) A.parameters)).mp hs
  rw [T.map_append] at ht
  obtain ⟨y,hy,hHS⟩ := (B.guard_correct (T.map c)).mp ht
  have he := Option.some.inj (hy.symm.trans (T.nameImage_decode c x hdec))
  subst y
  exact ⟨⟨_,(T.map c).property,T.nameImage_decode c x hdec⟩,hHS⟩

/-- The exact transport theorem for the existing forcing relation. The
condition may still be an abstract decoded condition of the target. -/
theorem forcing_iff {n : ℕ} (φ : FirstOrder.Formula n) (p : P) (ρ : Fin n → Name P)
    (hρ : FirstOrder.EnvIn A.Pool ρ) :
    FirstOrder.Forces A.Pool φ p ρ ↔
    FirstOrder.Forces B.Pool φ (T.conditionImage p) (T.nameImage ∘ ρ) := by
  choose c hc using fun i => hasCode (A:=A) (ρ i) (hρ i).1
  let pslot : Fin ((n+1)+11) := (0 : Fin (n+1)).castAdd 11
  let nslot (i : Fin n) : Fin ((n+1)+11) := i.succ.castAdd 11
  let cslot (i : Fin 11) : Fin ((n+1)+11) := i.natAdd (n+1)
  let asgn := Fin.append (Fin.cons (A.condition p) c) A.parameters
  let asgn' := T.map ∘ asgn
  have hparams (i : Fin 11) : asgn (cslot i) = A.parameters i := Fin.append_right _ _ _
  have hnames (i : Fin n) : asgn (nslot i) = c i := by
    simp only [asgn,nslot,Fin.append_left,Fin.cons_succ]
  have hp : asgn pslot = A.condition p := by
    simp only [asgn,pslot,Fin.append_left,Fin.cons_zero]
  have hleft := compile_correct A.enc A.injective A.carrier A.transitive A.model A.chain A.context
    φ pslot nslot cslot asgn hparams p (by rw [hp]; rfl) ρ
    (fun i => by rw [hnames]; exact hc i)
  have hright := compile_correct B.enc B.injective B.carrier B.transitive B.model B.chain B.context
    φ pslot nslot cslot asgn' (fun i => by
      change T.map (asgn (cslot i)) = _
      rw [hparams,T.parameters]
      rfl) (T.conditionImage p) (by
        change (T.map (asgn pslot)).val = _
        rw [hp,T.conditionImage_code])
    (T.nameImage ∘ ρ) (fun i => by
      change CanonicalDecoder.decode B.enc B.injective (T.map (asgn (nslot i))).val =
        some (T.nameImage (ρ i))
      rw [hnames]
      exact T.nameImage_decode (c i) (ρ i) (hc i))
  exact hleft.symm.trans ((T.elementary _ asgn).trans hright)


section Product

variable {R : Type u} [Preorder R] [MulAction K (P × R)]
variable {A : Presentation P G} {B : Presentation (P × R) K}

/-- The separate factorization check can be supplied directly as the
actual object-level equality of condition codes. -/
theorem conditionImage_eq_head_tail (T : Transport A B) (r₁ : R)
    (factorCode : ∀ p, (T.map (A.condition p)).val = B.enc (p,r₁)) (p : P) :
    T.conditionImage p = (p,r₁) :=
  B.injective ((T.conditionImage_code p).symm.trans (factorCode p))


/-- In the usual bounded-head argument, only two literal equalities
remain: these condition codes are fixed, and the exact product code
restricts to the old code when the tail is empty. -/
theorem factorCode_of_fixed_codes (T : Transport A B) (r₁ : R)
    (fixCond : ∀ p, (T.map (A.condition p)).val = A.enc p)
    (emptyTail : ∀ p, B.enc (p,r₁) = A.enc p) (p : P) :
    (T.map (A.condition p)).val = B.enc (p,r₁) :=
  (fixCond p).trans (emptyTail p).symm

/-- Construct the existing elementary lift data with its mapsForcing and
mapsPool fields proved, not assumed. The product is a supplied exact
target presentation; physical factoring of the ground image remains
the object-level factorCode condition. -/
def productLiftData (T : Transport A B) (r₁ : R)
    (factorCode : ∀ p, (T.map (A.condition p)).val = B.enc (p,r₁))
    (F : Set P) (H : Set R) (hr : r₁∈H)
    (hF : Atomic.GenericOver (FirstOrder.obligations A.Pool A.Pool) F)
    (hH : Atomic.GenericOver (FirstOrder.obligations B.Pool B.Pool) (F ×ˢ H)) :
    FirstOrder.LiftData (P:=P) (R:=R) where
  headNames := A.Pool
  productNames := B.Pool
  headFilter := F
  tailFilter := H
  tailOne := r₁
  tailOne_mem := hr
  jName := T.nameImage
  mapsPool := fun h => T.mapsPool h
  childHead := fun {_ _} hx hy => admittedHS_child hx hy
  childProduct := fun {_ _} hx hy => admittedHS_child hx hy
  genericHead := hF
  genericProduct := hH
  mapsForcing := by
    intro n φ p ρ hρ h
    have h' := (T.forcing_iff φ p ρ hρ).mp h
    rwa [T.conditionImage_eq_head_tail r₁ factorCode p] at h'

end Product

section ActualUltrapower

open Filter Cardinal Ordinal
open KaragilaYuan.GroundUltrapower
open KaragilaYuan.GroundUltrapower.Actual

variable {A : Presentation P G} {B : Presentation Q K}
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ)
variable (hc : CompleteBelow U κ)


include hc in
/-- A representative which is almost everywhere in a set of ground
cardinality <κ is almost everywhere one of its actual elements. -/
private theorem representative_constant_of_small_set {a : ZFSet.{u}} (ha : a.card < κ)
    (f : κ.ord.ToType → ZFSet.{u}) (hf : ∀ᶠ i in (U : Filter κ.ord.ToType), f i∈a) :
    ∃ b : a, ∀ᶠ i in (U : Filter κ.ord.ToType), f i=b.val := by
  let J := Shrink.{u} (a : Type (u+1))
  let e : (a : Type (u+1)) ≃ J := equivShrink a
  by_contra! hn
  have hJ : #J < κ := ha
  have hn' (j : J) : {i | f i ≠ (e.symm j).val} ∈ (U : Filter κ.ord.ToType) := hn (e.symm j)
  have hAll := hc J hJ (fun j => {i | f i ≠ (e.symm j).val}) hn'
  obtain ⟨i,hia,hi⟩ := Filter.nonempty_of_mem (Filter.inter_mem hf hAll)
  let b : a := ⟨f i,hia⟩
  exact (Set.mem_iInter.mp hi (e b)) (by simp [b])

/-- Literal fixation of all low-rank sets in the actual ground ultrapower,
not merely fixation of their ordinal ranks. The use of inaccessibility is
the true cardinal bound on each von Neumann stage. -/
theorem groundCollapse_fixes_lowRank (hI : κ.IsInaccessible)
    (a : ZFSet.{u}) (ha : a.rank < κ.ord) :
    groundCollapse U hκ hc (Germ.const a) = a := by
  induction a using ZFSet.mem_wf.induction with
  | h a ih =>
    have hsmall : a.card < κ := by
      have hle := ZFSet.card_mono (ZFSet.subset_vonNeumann_self a)
      rw [ZFSet.card_vonNeumann] at hle
      exact hle.trans_lt (hI.preBeth_ord ▸ preBeth_strictMono ha)
    apply ZFSet.ext
    intro z
    rw [mem_groundCollapse]
    constructor
    · rintro ⟨g,hg,he⟩
      obtain ⟨f,rfl⟩ := rep U g
      obtain ⟨b,hb⟩ := representative_constant_of_small_set U hc hsmall f
        ((rel_repr U f (fun _ => a)).mp hg)
      have hf : (Germ.ofFun f : G U) = Germ.const b.val := Germ.coe_eq.mpr hb
      rw [hf,ih b.val b.property ((ZFSet.rank_lt_of_mem b.property).trans ha)] at he
      exact he ▸ b.property
    · intro hz
      exact ⟨Germ.const z,(rel_repr U (fun _ => z) (fun _ => a)).mpr (Filter.Eventually.of_forall (fun _ => hz)),
        ih z hz ((ZFSet.rank_lt_of_mem hz).trans ha)⟩

/-- The map in Transport can be exactly the existing actual collapsed
ground ultrapower diagonal, rather than a supplied elementary function.
Only the identification of the parameter codes is kept external. -/
def ofGroundCollapse
    (hA : A.carrier = Set.univ) (hB : B.carrier = Set.range (groundCollapse U hκ hc))
    (hparams : ∀ i, groundCollapse U hκ hc (Germ.const (A.parameters i).val) =
      (B.parameters i).val) : Transport A B where
  map a := ⟨groundCollapse U hκ hc (Germ.const a.val),
    by
      change _ ∈ B.carrier
      rw [hB]
      exact Set.mem_range_self (Germ.const a.val)⟩
  elementary := by
    intro n φ ρ
    let diag (a : A.Object) : B.Object := ⟨groundCollapse U hκ hc (Germ.const a.val),
      by
      change _ ∈ B.carrier
      rw [hB]
      exact Set.mem_range_self (Germ.const a.val)⟩
    let toAmbient (a : A.Object) : ZFSet.{u} := a.val
    have hsrc : Function.Bijective toAmbient :=
      ⟨fun _ _ h => Subtype.ext h,fun x => ⟨⟨x,by
        change x∈A.carrier
        rw [hA]
        exact Set.mem_univ x⟩,rfl⟩⟩
    let toRange (a : B.Object) : BoundedUltrapower.Elem (Set.range (groundCollapse U hκ hc)) :=
      ⟨a.val,by
        rw [← hB]
        exact a.property⟩
    have htgt : Function.Bijective toRange :=
      ⟨fun _ _ h => Subtype.ext (congrArg
        (fun z : BoundedUltrapower.Elem (Set.range (groundCollapse U hκ hc)) => z.val) h),
        fun x => ⟨⟨x.val,by
          change x.val∈B.carrier
          rw [hB]
          exact x.property⟩,rfl⟩⟩
    have hs := realize_of_bijective_mem_map (R:=GroundMem (C:=A.codeGround))
      (S:=fun a b : ZFSet.{u} => a∈b) toAmbient hsrc (fun _ _ => Iff.rfl) φ ρ
    have ht := realize_of_bijective_mem_map (R:=GroundMem (C:=B.codeGround))
      (S:=BoundedUltrapower.Mem) toRange htgt (fun _ _ => Iff.rfl) φ (diag ∘ ρ)
    exact hs.symm.trans ((groundCollapse_elementary U hκ hc φ (toAmbient ∘ ρ)).symm.trans ht)
  parameters := fun i => Subtype.ext (hparams i)


/-- For the actual embedding, the head condition identification reduces
to a checked rank bound and literal equality of the empty-tail code. -/
theorem ofGroundCollapse_fixed_condition
    (hA : A.carrier = Set.univ) (hB : B.carrier = Set.range (groundCollapse U hκ hc))
    (hparams : ∀ i, groundCollapse U hκ hc (Germ.const (A.parameters i).val) =
      (B.parameters i).val)
    (hI : κ.IsInaccessible) (p : P) (hrank : (A.enc p).rank < κ.ord) :
    ((ofGroundCollapse U hκ hc hA hB hparams).map (A.condition p)).val = A.enc p :=
  groundCollapse_fixes_lowRank U hκ hc hI (A.enc p) hrank

end ActualUltrapower

#print axioms KYGroundModel.ForcingTransfer.Transport.conditionImage_le_iff
#print axioms KYGroundModel.ForcingTransfer.Transport.nameImage_decode
#print axioms KYGroundModel.ForcingTransfer.Transport.mapsPool
#print axioms KYGroundModel.ForcingTransfer.Transport.forcing_iff
#print axioms KYGroundModel.ForcingTransfer.Transport.productLiftData
#print axioms KYGroundModel.ForcingTransfer.Transport.groundCollapse_fixes_lowRank
#print axioms KYGroundModel.ForcingTransfer.Transport.ofGroundCollapse

end Transport
end
end KYGroundModel.ForcingTransfer

