import KYGroundGermClosure

/-! Actual internal dense-set cardinal bound in the transitive ground
normal ultrapower and correctness of its shorter ordinal prefixes. -/
namespace KaragilaYuan.GroundUltrapower.Actual

open Filter Cardinal Ordinal
open Set hiding Elem
open KaragilaYuan.InternalLos
open KYGroundModel.BoundedUltrapower
open KYGroundModel.ZFSyntax (axSeparation realize_axSeparation)
open scoped Classical

universe u v
variable {ι : Type u} (U : Ultrafilter ι) {κ : Cardinal.{u}}
variable (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
local notation "c" => groundCollapse U hκ hc
local notation "M" => Set.range c

def subsetFormula : Formula 2 :=
  Formula.all ((Formula.mem 0 1).imp (Formula.mem 0 2))

theorem realize_subsetFormula {A : Type*} (R : A → A → Prop) (x y : A) :
    realize R subsetFormula (vec2 x y) ↔ ∀ z, R z x → R z y := by
  simp only [subsetFormula,realize_all,realize_imp,realize]
  rfl

/-- Actual internal subsets of one set object in M, recorded as ZF sets. -/
abbrev ModelSubsets (X : Set ZFSet.{u}) (S : ZFSet.{u}) :=
  {D : ZFSet.{u} // D ∈ X ∧ D ⊆ S}

noncomputable def cutRepresentative (P : ZFSet.{u}) (f : ι → ZFSet.{u}) :
    ι → ZFSet.powerset P :=
  fun i => ⟨P.sep (fun z => z ∈ f i), ZFSet.mem_powerset.2 (fun _ hz => (ZFSet.mem_sep.1 hz).1)⟩

/-- Every actual M-subset of j(P) has a representative whose every
value is a ground subset of P; no powerset-closure hypothesis on M. -/
theorem actual_subset_code (P : ZFSet.{u}) (D : ModelSubsets M (c (Germ.const P))) :
    ∃ f : ι → ZFSet.powerset P, c (Germ.ofFun (fun i => (f i).val)) = D.val := by
  obtain ⟨x,hx⟩ := D.property.1
  obtain ⟨r,rfl⟩ := rep U x
  have hs : realize (Rel U) subsetFormula (vec2 (Germ.ofFun r) (Germ.const P)) := by
    apply (realize_subsetFormula _ _ _).2
    intro z hz
    exact (groundCollapse_mem U hκ hc _ _).1 (D.property.2 (hx ▸
      (groundCollapse_mem U hκ hc _ _).2 hz))
  have htyped : (fun i => Germ.ofFun (vec2 r (fun _ => P) i)) =
      (vec2 (Germ.ofFun r) (Germ.const P) : Fin 2 → G U) := by
    simp only [vec2,map_extend,map_empty]
    rfl
  rw [← htyped,los_germ] at hs
  have hsub : ∀ᶠ i in (U : Filter ι), r i ⊆ P := hs.mono (fun i hi => by
    have hEnv : (fun j => vec2 r (fun _ => P) j i) = vec2 (r i) P := by
      funext j
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) j
    rw [hEnv] at hi
    exact (realize_subsetFormula _ _ _).1 hi)
  refine ⟨cutRepresentative P r, ?_⟩
  have he : (Germ.ofFun (fun i => (cutRepresentative P r i).val) : G U) =
      Germ.ofFun r := by
    apply Germ.coe_eq.mpr
    filter_upwards [hsub] with i hi
    ext z
    simp only [cutRepresentative,ZFSet.mem_sep]
    exact ⟨fun h => h.2,fun hz => ⟨hi hz,hz⟩⟩
  exact (congrArg c he).trans hx

noncomputable def powersetTrace (P : ZFSet.{u}) (a : ZFSet.powerset P) :
    Set (Shrink.{u} P) := {i | ((equivShrink.{u} P).symm i).val ∈ a.val}

theorem powersetTrace_injective (P : ZFSet.{u}) :
    Function.Injective (powersetTrace P) := by
  intro A B h
  apply Subtype.ext
  ext z
  constructor
  · intro hA
    have hz : z ∈ P := (ZFSet.mem_powerset.1 A.property) hA
    let i := equivShrink.{u} P ⟨z,hz⟩
    have ha : i ∈ powersetTrace P A := by
      change ((equivShrink.{u} P).symm i).val ∈ A.val
      simpa only [i,Equiv.symm_apply_apply] using hA
    rw [h] at ha
    simpa only [powersetTrace,mem_ofPred_eq,i,Equiv.symm_apply_apply] using ha
  · intro hB
    have hz : z ∈ P := (ZFSet.mem_powerset.1 B.property) hB
    let i := equivShrink.{u} P ⟨z,hz⟩
    have hb : i ∈ powersetTrace P B := by
      change ((equivShrink.{u} P).symm i).val ∈ B.val
      simpa only [i,Equiv.symm_apply_apply] using hB
    rw [← h] at hb
    simpa only [powersetTrace,mem_ofPred_eq,i,Equiv.symm_apply_apply] using hb

theorem actual_subset_injection (P : ZFSet.{u}) :
    Nonempty (ModelSubsets M (c (Germ.const P)) ↪ (ι → Set (Shrink.{u} P))) := by
  choose r hr using actual_subset_code U hκ hc P
  refine ⟨⟨fun D i => powersetTrace P (r D i),?_⟩⟩
  intro A B h
  have hes : r A = r B := funext (fun i => powersetTrace_injective P (congrFun h i))
  exact Subtype.ext ((hr A).symm.trans (hes ▸ hr B))

theorem groundCollapse_separation : Sep M := by
  intro n φ ρ
  have b : ∀ ρ : Fin n → ZFSet.{u}, realize (fun a b : ZFSet.{u} => a ∈ b) (axSeparation φ) ρ := by
    intro ρ
    apply (realize_axSeparation _ φ ρ).2
    intro x
    refine ⟨x.sep (fun v => realize (fun a b : ZFSet.{u} => a ∈ b) φ (extend v ρ)),fun v => ?_⟩
    exact ZFSet.mem_sep
  let sentence := KYGroundModel.ZFSyntax.allClose n (axSeparation φ)
  have g : realize (fun a b : ZFSet.{u} => a ∈ b) sentence emptyEnv :=
    (KYGroundModel.ZFSyntax.realize_allClose _ _).2 b
  have t := (groundCollapse_elementary U hκ hc sentence emptyEnv).2 g
  have eq : (fun i : Fin 0 => germInModel U hκ hc (Germ.const (emptyEnv i))) = emptyEnv :=
    funext (fun i => Fin.elim0 i)
  rw [eq] at t
  exact (realize_axSeparation _ φ ρ).1 ((KYGroundModel.ZFSyntax.realize_allClose _ _).1 t ρ)

#print axioms actual_subset_code
#print axioms actual_subset_injection
#print axioms groundCollapse_separation


section Projection

/-- A real Kuratowski graph, interpreted on actual set objects. -/
structure OntoGraph (domain target graph : ZFSet.{u}) : Prop where
  totalUnique : ∀ p ∈ domain, ∃! y, ZFSet.pair p y ∈ graph
  onto : ∀ y ∈ target, ∃ p ∈ domain, ZFSet.pair p y ∈ graph

noncomputable def coordinateRange (P : ZFSet.{u}) (restrict : ι → P → ZFSet.{u}) (a : ι) :
    ZFSet.{u} := ZFSet.range (restrict a)

noncomputable def coordinateGraph (P : ZFSet.{u}) (restrict : ι → P → ZFSet.{u}) (a : ι) :
    ZFSet.{u} := ZFSet.range (fun p : P => ZFSet.pair p.val (restrict a p))

noncomputable def liftedTail (P : ZFSet.{u}) (restrict : ι → P → ZFSet.{u}) : Elem M :=
  germInModel U hκ hc (Germ.ofFun (coordinateRange P restrict))

noncomputable def liftedProjection
    (P : ZFSet.{u}) (restrict : ι → P → ZFSet.{u}) : Elem M :=
  germInModel U hκ hc (Germ.ofFun (coordinateGraph P restrict))

theorem liftedProjection_pair (P : ZFSet.{u}) (restrict : ι → P → ZFSet.{u})
    (f g : ι → ZFSet.{u}) :
    ZFSet.pair (c (Germ.ofFun f)) (c (Germ.ofFun g)) ∈
      (liftedProjection U hκ hc P restrict).val ↔
      ∀ᶠ a in (U : Filter ι), ∃ p : P, p.val = f a ∧ restrict a p = g a := by
  change _ ∈ c (Germ.ofFun (coordinateGraph P restrict)) ↔ _
  rw [← groundCollapse_pair,groundCollapse_mem,rel_repr]
  exact Filter.eventually_congr
    (Eventually.of_forall (fun a => ZFSet.mem_range.trans (exists_congr fun p => ZFSet.pair_inj)))

/-- Admit the actual projection by taking its coordinate graphs in the
ultrapower, not by assuming closure under arbitrary ambient functions. -/
theorem liftedProjection_onto (P : ZFSet.{u}) [Nonempty P]
    (restrict : ι → P → ZFSet.{u}) :
    OntoGraph (c (Germ.const P)) (liftedTail U hκ hc P restrict).val
      (liftedProjection U hκ hc P restrict).val := by
  constructor
  · intro x hx
    obtain ⟨X,hX,rfl⟩ := (mem_groundCollapse U hκ hc _ _).1 hx
    obtain ⟨f,rfl⟩ := rep U X
    have hf : ∀ᶠ a in (U : Filter ι), f a ∈ P := hX
    let y (a : ι) : ZFSet.{u} :=
      if hm : f a ∈ P then restrict a ⟨f a,hm⟩ else ∅
    refine ⟨c (Germ.ofFun y),(liftedProjection_pair U hκ hc P restrict f y).2 ?_,?_⟩
    · exact hf.mono (fun a hm => ⟨⟨f a,hm⟩,rfl,(show y a = _ from dite_eq_left hm).symm⟩)
    · intro z hz
      have zM : z ∈ M := by
        have hpair := groundCollapse_transitive U hκ hc hz (liftedProjection U hκ hc P restrict).property
        have hz1 : ({c (Germ.ofFun f),z} : ZFSet.{u}) ∈ M :=
          groundCollapse_transitive U hκ hc (ZFSet.mem_pair.2 (Or.inr rfl)) hpair
        exact groundCollapse_transitive U hκ hc (ZFSet.mem_pair.2 (Or.inr rfl)) hz1
      obtain ⟨Z,rfl⟩ := zM
      obtain ⟨g,rfl⟩ := rep U Z
      have hprob := (liftedProjection_pair U hκ hc P restrict f g).1 hz
      apply congrArg c
      apply Germ.coe_eq.2
      filter_upwards [hf,hprob] with a hm hprob
      obtain ⟨p,hp₁,hp₂⟩ := hprob
      have he : p = (⟨f a,hm⟩ : P) := Subtype.ext hp₁
      exact (show y a = _ from dite_eq_left hm).symm ▸ (he ▸ hp₂.symm)
  · intro y hy
    obtain ⟨Y,hY,rfl⟩ := (mem_groundCollapse U hκ hc _ _).1 hy
    obtain ⟨g,rfl⟩ := rep U Y
    have hg : ∀ᶠ a in (U : Filter ι), ∃ p : P, restrict a p = g a :=
      (rel_repr U g (coordinateRange P restrict)).1 hY |>.mono
        (fun _ h => ZFSet.mem_range.1 h)
    let p (a : ι) : P := if h : ∃ q : P, restrict a q = g a then h.choose else Classical.arbitrary P
    let f (a : ι) := (p a).val
    refine ⟨c (Germ.ofFun f), (groundCollapse_mem U hκ hc _ _).2
      (Eventually.of_forall (fun a => (p a).property)),?_⟩
    apply (liftedProjection_pair U hκ hc P restrict f g).2
    filter_upwards [hg] with a ha
    refine ⟨p a,rfl,?_⟩
    simp only [p,dite_eq_left ha]
    exact ha.choose_spec

def preimageFormula : Formula 3 :=
  .ex ((pairInF 1 0 2).and (.mem 0 3))

theorem realize_preimageFormula {X : Set ZFSet.{u}}
    (hTr : Tr X) (hP : Pairs X) (p graph D : Elem X) :
    realize Mem preimageFormula (vec3 p graph D) ↔
      ∃ y : Elem X, ZFSet.pair p.val y.val ∈ graph.val ∧ Mem y D := by
  simp only [preimageFormula,realize,realize_pairInF hTr hP]
  rfl

theorem internalPreimage {X : Set ZFSet.{u}} (hTr : Tr X) (hP : Pairs X) (hSep : Sep X)
    (dom graph D : Elem X) :
    ∃ B : Elem X, ∀ p : ZFSet.{u}, p ∈ B.val ↔
      p ∈ dom.val ∧ ∃ y, y ∈ D.val ∧ ZFSet.pair p y ∈ graph.val := by
  obtain ⟨B,hB⟩ := hSep preimageFormula (vec2 graph D) dom
  refine ⟨B,fun p => ?_⟩
  constructor
  · intro hp
    let a : Elem X := ⟨p,hTr hp B.property⟩
    have hb := (hB a).1 hp
    obtain ⟨y,hy,hd⟩ := (realize_preimageFormula hTr hP a graph D).1 hb.2
    exact ⟨hb.1,y.val,hd,hy⟩
  · rintro ⟨hp,y,hy,he⟩
    let a : Elem X := ⟨p,hTr hp dom.property⟩
    let b : Elem X := ⟨y,hTr hy D.property⟩
    exact (hB a).2 ⟨hp,(realize_preimageFormula hTr hP a graph D).2 ⟨b,he,hy⟩⟩

/-- Actual pullback injects all internal subsets of the tail set into
internal subsets of the entire lift, using only bounded Separation
and the admitted surjection. -/
theorem actual_projection_subset_injection {X : Set ZFSet.{u}}
    (hTr : Tr X) (hP : Pairs X) (hSep : Sep X)
    (dom R graph : Elem X) (proj : OntoGraph dom.val R.val graph.val) :
    Nonempty (ModelSubsets X R.val ↪ ModelSubsets X dom.val) := by
  choose pull hPull using fun D : ModelSubsets X R.val =>
    internalPreimage hTr hP hSep dom graph ⟨D.val,D.property.1⟩
  let m (D : ModelSubsets X R.val) : ModelSubsets X dom.val :=
    ⟨(pull D).val,(pull D).property,fun p hp => ((hPull D p).1 hp).1⟩
  refine ⟨⟨m,?_⟩⟩
  intro D E he
  have transfer (D E : ModelSubsets X R.val) (he : m D = m E)
      (x : ZFSet.{u}) (hx : x ∈ D.val) : x ∈ E.val := by
    obtain ⟨p,hp,hxg⟩ := proj.onto x (D.property.2 hx)
    have hpD : p ∈ (pull D).val := (hPull D p).2 ⟨hp,x,hx,hxg⟩
    have hpE : p ∈ (pull E).val :=
      (congrArg (fun B : ModelSubsets X dom.val => B.val) he : (pull D).val = (pull E).val) ▸ hpD
    obtain ⟨_,y,hy,hyg⟩ := (hPull E p).1 hpE
    exact ((proj.totalUnique p hp).unique hyg hxg) ▸ hy
  exact Subtype.ext (ZFSet.ext fun x => ⟨transfer D E he x,transfer E D he.symm x⟩)

end Projection

#print axioms liftedProjection_onto
#print axioms actual_projection_subset_injection

section Bound

open KaragilaYuan.Tail (DenseBelow)
variable (V : Ultrafilter κ.ord.ToType)
variable (hcomp : CompleteBelow V κ)
local notation "C" => groundCollapse V hκ hcomp
local notation "N" => Set.range C

theorem actual_lifted_tail_subset_injection (P : ZFSet.{u}) [Nonempty P]
    (restrict : κ.ord.ToType → P → ZFSet.{u}) :
    Nonempty (ModelSubsets N (liftedTail V hκ hcomp P restrict).val ↪
      (κ.ord.ToType → Set (Shrink.{u} P))) := by
  obtain ⟨p⟩ := actual_projection_subset_injection
    (groundCollapse_transitive V hκ hcomp)
    (groundCollapse_pairs V hκ hcomp)
    (groundCollapse_separation V hκ hcomp)
    (germInModel V hκ hcomp (Germ.const P))
    (liftedTail V hκ hcomp P restrict) (liftedProjection V hκ hcomp P restrict)
    (liftedProjection_onto V hκ hcomp P restrict)
  obtain ⟨s⟩ := actual_subset_injection V hκ hcomp P
  exact ⟨p.trans s⟩

/-- The family contains *every* actual M subset of R that is dense below p₀
in the poset represented by the specified identification e. -/
abbrev ActualDense (P : ZFSet.{u}) (restrict : κ.ord.ToType → P → ZFSet.{u})
    {T : Type v} [Preorder T] (e : T ≃ (liftedTail V hκ hcomp P restrict).val)
    (p₀ : T) :=
  {D : ModelSubsets N (liftedTail V hκ hcomp P restrict).val //
    DenseBelow p₀ {p | (e p).val ∈ D.val}}

theorem actual_dense_card_enum (P : ZFSet.{u}) [Nonempty P]
    (restrict : κ.ord.ToType → P → ZFSet.{u}) (hP : Cardinal.mk (Shrink.{u} P) ≤ κ)
    (hGCH : (2 : Cardinal.{u}) ^ κ = Order.succ κ)
    {T : Type v} [Preorder T] (e : T ≃ (liftedTail V hκ hcomp P restrict).val) (p₀ : T) :
    ∃ θ : Ordinal.{u}, θ ≤ (Order.succ κ).ord ∧ Nonempty (θ.ToType ≃ ActualDense (V := V) (hκ := hκ) (hcomp := hcomp) P restrict e p₀) := by
  let D := ActualDense (V := V) (hκ := hκ) (hcomp := hcomp) P restrict e p₀
  obtain ⟨j⟩ := actual_lifted_tail_subset_injection (V := V) (hκ := hκ) (hcomp := hcomp) P restrict
  have hs : Small.{u} D := small_of_injective
    (f := fun D₀ : D => j D₀.val) (j.injective.comp Subtype.val_injective)
  let shr := equivShrink.{u} D
  let code : Shrink.{u} D ↪ (κ.ord.ToType → Set (Shrink.{u} P)) :=
    shr.symm.toEmbedding.trans ((⟨Subtype.val,Subtype.val_injective⟩ :
      D ↪ ModelSubsets N (liftedTail V hκ hcomp P restrict).val).trans j)
  have card : Cardinal.mk (Shrink.{u} D) ≤ Order.succ κ := by
    calc
      _ ≤ Cardinal.mk (κ.ord.ToType → Set (Shrink.{u} P)) :=
        Cardinal.mk_le_of_injective code.injective
      _ = ((2 : Cardinal.{u}) ^ Cardinal.mk (Shrink.{u} P)) ^ κ := by
        rw [← Cardinal.power_def,Cardinal.mk_set,Cardinal.mk_ord_toType]
      _ ≤ ((2 : Cardinal.{u}) ^ κ) ^ κ := Cardinal.power_le_power_right
        (Cardinal.power_le_power_left (Nat.cast_ne_zero.2 (by decide : (2 : ℕ) ≠ 0)) hP)
      _ = Order.succ κ := by rw [← Cardinal.power_mul,Cardinal.mul_eq_self hκ.le,hGCH]
  let θ := (Cardinal.mk (Shrink.{u} D)).ord
  have eq : Cardinal.mk θ.ToType = Cardinal.mk (Shrink.{u} D) := Cardinal.mk_ord_toType _
  obtain ⟨w⟩ := Cardinal.eq.mp eq
  exact ⟨θ,Cardinal.ord_le_ord.mpr card,⟨w.trans shr.symm⟩⟩

/-- The exact external dense enumeration has its every proper prefix
coded inside M, even if the full enumeration has length κ⁺. -/
theorem actual_dense_enum_prefixes (hnorm : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (P : ZFSet.{u}) [Nonempty P]
    (restrict : κ.ord.ToType → P → ZFSet.{u}) (hP : Cardinal.mk (Shrink.{u} P) ≤ κ)
    (hGCH : (2 : Cardinal.{u}) ^ κ = Order.succ κ)
    {T : Type v} [Preorder T] (e : T ≃ (liftedTail V hκ hcomp P restrict).val) (p₀ : T) :
    ∃ (θ : Ordinal.{u}) (enum : θ.ToType ≃ ActualDense (V := V) (hκ := hκ) (hcomp := hcomp) P restrict e p₀),
      θ ≤ (Order.succ κ).ord ∧
      ∀ (γ) (hγ : γ < θ), ∃ g : Elem N, ∀ z : ZFSet.{u}, z ∈ g.val ↔
        ∃ i : γ.ToType, z = ZFSet.pair i.toOrd.val.toZFSet
          (enum (Ordinal.ToType.mk ⟨i.toOrd.val,i.toOrd.property.trans hγ⟩)).val.val := by
  obtain ⟨θ,hθ,⟨enum⟩⟩ := actual_dense_card_enum (V := V) (hκ := hκ) (hcomp := hcomp) P restrict hP hGCH e p₀
  refine ⟨θ,enum,hθ,?_⟩
  intro γ hγ
  let a (i : γ.ToType) := enum (Ordinal.ToType.mk ⟨i.toOrd.val,i.toOrd.property.trans hγ⟩)
  let s (i : γ.ToType) : Elem N := ⟨(a i).val.val,(a i).val.property.1⟩
  exact ground_short_ordinal_graph V hκ hcomp hn hnorm (hγ.trans_le hθ) s

/-- Every current descent chain below κ⁺ has its exact internal graph.
This is the required external-to-internal bridge of the tail recursion. -/
theorem actual_chain_coded (hnorm : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (P : ZFSet.{u})
    (restrict : κ.ord.ToType → P → ZFSet.{u})
    {T : Type v} (e : T → (liftedTail V hκ hcomp P restrict).val)
    {β : Ordinal.{u}} (hβ : β.card ≤ κ) (f : Set.Iio β → T) :
    ∃ g : Elem N, ∀ z : ZFSet.{u}, z ∈ g.val ↔
      ∃ i : Set.Iio β, z = ZFSet.pair i.val.toZFSet (e (f i)).val := by
  have hβ' : β < (Order.succ κ).ord := Cardinal.lt_ord.2 (Order.lt_succ_iff.2 hβ)
  let s (i : β.ToType) : Elem N :=
    ⟨(e (f i.toOrd)).val,
      groundCollapse_transitive V hκ hcomp (e (f i.toOrd)).property
        (liftedTail V hκ hcomp P restrict).property⟩
  obtain ⟨g,hg⟩ := ground_short_ordinal_graph V hκ hcomp hn hnorm hβ' s
  refine ⟨g,fun z => (hg z).trans ?_⟩
  constructor
  · rintro ⟨i,he⟩
    exact ⟨i.toOrd,he⟩
  · rintro ⟨i,he⟩
    use Ordinal.ToType.mk i
    change z = ZFSet.pair ((Ordinal.ToType.mk.symm (Ordinal.ToType.mk i)).val.toZFSet)
      (e (f (Ordinal.ToType.mk.symm (Ordinal.ToType.mk i)))).val
    rwa [Ordinal.ToType.mk.symm_apply_apply]

end Bound

#print axioms actual_lifted_tail_subset_injection
#print axioms actual_dense_card_enum
#print axioms actual_dense_enum_prefixes
#print axioms actual_chain_coded

section Generic

open KaragilaYuan.Tail (DenseBelow IsForcingFilter)
variable (V : Ultrafilter κ.ord.ToType)
variable (hcomp : CompleteBelow V κ)
local notation "N" => Set.range (groundCollapse V hκ hcomp)

/-- All model-owned dense sets are met once the actual lifted order is
identified with this T and internal short-chain closure is available.
The ground recursion's enumerator and chain admission are proved, not
premises. -/
theorem actual_dense_generic (hnorm : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (P : ZFSet.{u}) [Nonempty P]
    (restrict : κ.ord.ToType → P → ZFSet.{u}) (hP : Cardinal.mk (Shrink.{u} P) ≤ κ)
    (hGCH : (2 : Cardinal.{u}) ^ κ = Order.succ κ)
    {T : Type v} [Preorder T] (e : T ≃ (liftedTail V hκ hcomp P restrict).val) (p₀ : T)
    (internalClosure : ∀ (β : Ordinal.{u}), β.card ≤ κ → ∀ p : Set.Iio β → T,
      (∃ g : Elem N, ∀ z : ZFSet.{u}, z ∈ g.val ↔
        ∃ i : Set.Iio β, z = ZFSet.pair i.val.toZFSet (e (p i)).val) →
      Antitone p → (∀ i, p i ≤ p₀) → ∃ q ≤ p₀, ∀ i, q ≤ p i) :
    ∃ F : Set T, IsForcingFilter F ∧ p₀ ∈ F ∧
      ∀ D : ActualDense (V := V) (hκ := hκ) (hcomp := hcomp) P restrict e p₀,
        (F ∩ {p : T | (e p).val ∈ D.val.val}).Nonempty := by
  obtain ⟨θ,hθ,⟨d⟩⟩ := actual_dense_card_enum (V := V) (hκ := hκ) (hcomp := hcomp) P restrict hP hGCH e p₀
  let trace (D : ActualDense (V := V) (hκ := hκ) (hcomp := hcomp) P restrict e p₀) : Set T :=
    {p | (e p).val ∈ D.val.val}
  let ds (i : Set.Iio θ) := trace (d (Ordinal.ToType.mk i))
  have hd (i : Set.Iio θ) : DenseBelow p₀ (ds i) := (d (Ordinal.ToType.mk i)).property
  have henum (D : Set T) (hD : D ∈ Set.range trace) : ∃ i, ds i = D := by
    obtain ⟨D,rfl⟩ := hD
    exact ⟨Ordinal.ToType.mk.symm (d.symm D),by
      change trace (d (Ordinal.ToType.mk (Ordinal.ToType.mk.symm (d.symm D)))) = _
      rw [Ordinal.ToType.mk.apply_symm_apply,d.apply_symm_apply]⟩
  let model (β : Ordinal.{u}) (p : Set.Iio β → T) :=
    ∃ g : Elem N, ∀ z : ZFSet.{u}, z ∈ g.val ↔
      ∃ i : Set.Iio β, z = ZFSet.pair i.val.toZFSet (e (p i)).val
  obtain ⟨F,hF,hp,hmeet⟩ := KaragilaYuan.Tail.ordinal_generic_tail p₀ κ θ hθ model
    (fun _ hβ p => actual_chain_coded (V := V) (hκ := hκ) (hcomp := hcomp) (hnorm := hnorm) (hn := hn) P restrict e hβ p)
    internalClosure ds hd (Set.range trace) henum
  exact ⟨F,hF,hp,fun D => hmeet (trace D) ⟨D,rfl⟩⟩

end Generic

#print axioms actual_dense_generic

end KaragilaYuan.GroundUltrapower.Actual
