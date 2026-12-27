import InternalFactorCollapse
import Mathlib.SetTheory.ZFC.Basic

/-! Identify the derived-factor collapse's well-founded sets with the
same Mathlib ZF sets used by the symmetric forcing names. -/
namespace KaragilaYuan.InternalLos.Ambient
universe u

def Code.toPSet : Code.{u} → PSet.{u}
  | .sup I a => ⟨I, fun i => (a i).toPSet⟩

def ofPSet : PSet.{u} → Code.{u}
  | ⟨I,a⟩ => .sup I (fun i => ofPSet (a i))

theorem Code.toPSet_ofPSet (x : PSet.{u}) : (ofPSet x).toPSet = x := by
  induction x with
  | mk I a ih =>
    simp only [ofPSet, Code.toPSet]
    congr
    funext i
    exact ih i

theorem ofPSet_toPSet (x : Code.{u}) : ofPSet x.toPSet = x := by
  induction x with
  | sup I a ih =>
    simp only [ofPSet, Code.toPSet]
    congr
    funext i
    exact ih i

theorem Code.toPSet_equiv_iff (x y : Code.{u}) :
    PSet.Equiv x.toPSet y.toPSet ↔ x.Equiv y := by
  induction x generalizing y with
  | sup I a ih =>
    cases y with
    | sup J b =>
      rw [Code.toPSet, Code.toPSet, PSet.equiv_iff]
      change ((∀ i, ∃ j, PSet.Equiv ((a i).toPSet) ((b j).toPSet)) ∧
        (∀ j, ∃ i, PSet.Equiv ((a i).toPSet) ((b j).toPSet))) ↔
        (∀ i, ∃ j, (a i).Equiv (b j)) ∧ (∀ j, ∃ i, (a i).Equiv (b j))
      simp only [ih]

def toZFSet : VSet.{u} → ZFSet.{u} :=
  Quotient.lift (fun x => ZFSet.mk x.toPSet)
    (fun x y h => ZFSet.sound ((Code.toPSet_equiv_iff x y).2 h))

theorem toZFSet_injective : Function.Injective toZFSet.{u} := by
  intro x y
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      intro h
      exact Quotient.sound ((Code.toPSet_equiv_iff x y).1 (ZFSet.exact h))

theorem toZFSet_surjective : Function.Surjective toZFSet.{u} := by
  intro z
  induction z using Quotient.ind with
  | _ z =>
    exact ⟨ofCode (ofPSet z), congrArg ZFSet.mk (Code.toPSet_ofPSet z)⟩

noncomputable def zfSetEquiv : VSet.{u} ≃ ZFSet.{u} :=
  Equiv.ofBijective toZFSet ⟨toZFSet_injective,toZFSet_surjective⟩

theorem mem_toZFSet_iff (x y : VSet.{u}) :
    toZFSet x ∈ toZFSet y ↔ mem x y := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      cases y with
      | sup B b =>
        rw [show toZFSet (Quotient.mk _ x) = ZFSet.mk x.toPSet from rfl]
        rw [show toZFSet (Quotient.mk _ (.sup B b)) =
          ZFSet.mk ⟨B, fun i => (b i).toPSet⟩ from rfl]
        rw [ZFSet.mk_mem_iff, PSet.mem_def]
        change (∃ i, PSet.Equiv x.toPSet (b i).toPSet) ↔ ∃ i, x.Equiv (b i)
        simp only [Code.toPSet_equiv_iff]

/-- Any transitive derived collapse yields a transitive image in the
identical set universe used by KYGroundModel. -/
theorem collapseRange_zf_transitive {X : Type*} (f : X → VSet.{u})
    (ht : ∀ {a : VSet.{u}} (x : X), mem a (f x) → a ∈ Set.range f) :
    ∀ {a b : ZFSet.{u}}, b ∈ Set.range (toZFSet ∘ f) → a ∈ b →
      a ∈ Set.range (toZFSet ∘ f) := by
  rintro a b ⟨x,rfl⟩ h
  obtain ⟨y,rfl⟩ := toZFSet_surjective a
  obtain ⟨z,rfl⟩ := ht x ((mem_toZFSet_iff _ _).1 h)
  exact ⟨z,rfl⟩

#print axioms zfSetEquiv
#print axioms mem_toZFSet_iff
#print axioms collapseRange_zf_transitive

end KaragilaYuan.InternalLos.Ambient

namespace KaragilaYuan.InternalLos
universe w v u

theorem realize_of_bijective_mem_map {A B : Type*} {R : A → A → Prop}
    {S : B → B → Prop} (f : A → B) (bij : Function.Bijective f)
    (mapMem : ∀ x y, S (f x) (f y) ↔ R x y)
    {n : Nat} (φ : Formula n) (ρ : Fin n → A) :
    realize S φ (fun i => f (ρ i)) ↔ realize R φ ρ := by
  induction φ with
  | eq i j => exact ⟨fun h => bij.1 h, congrArg f⟩
  | mem i j => exact mapMem (ρ i) (ρ j)
  | not φ ih => exact not_congr (ih ρ)
  | and φ ψ ihφ ihψ => exact (ihφ ρ).and (ihψ ρ)
  | ex φ ih =>
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨x,rfl⟩ := bij.2 a
      refine ⟨x,(ih (extend x ρ)).1 ?_⟩
      rwa [map_extend]
    · rintro ⟨x,hx⟩
      refine ⟨f x, ?_⟩
      have he := (ih (extend x ρ)).2 hx
      rwa [map_extend] at he

/-- The elementary diagonal of the internal ultrapower has a transitive
target in the actual Mathlib ZF universe, not just in a separate code type.
The derived-lift coding and the same W's lawful U-choice remain explicit. -/
theorem elementary_ultrapower_zf_target
    {I : Type w} {M : Type v} {W : InternalData I M} {base : M → M → Prop}
    {N : Ambient.Target.{u}} (C : BaseClosure W base) (U : InternalU W)
    (J : LiftCoding W base N) (derived : J.Derived U)
    (uc : UChoice U) (a₀ : M) (hExt : Ambient.Extensional base) :
    ∃ T : Set ZFSet.{u}, (∀ {x y}, y ∈ T → x ∈ y → x ∈ T) ∧
      ∃ e : M → T, ∀ {n} (φ : Formula n) (env : Fin n → M),
        realize (fun a b : T => a.val ∈ b.val) φ (fun i => e (env i)) ↔ realize base φ env := by
  obtain ⟨collapse, hc, hm, ht⟩ := ultrapower_transitive_collapse C U J derived uc a₀ hExt
  let f := Ambient.toZFSet ∘ collapse
  let T := Set.range f
  let lift (x : InternalUltrapower C U) : T := ⟨f x, x, rfl⟩
  have hbij : Function.Bijective lift := by
    constructor
    · intro a b h
      exact hc (Ambient.toZFSet_injective (congrArg Subtype.val h))
    · rintro ⟨y,x,rfl⟩
      exact ⟨x,rfl⟩
  have hmem (x y : InternalUltrapower C U) : (lift x).val ∈ (lift y).val ↔ ultraMem C U x y :=
    (Ambient.mem_toZFSet_iff _ _).trans (hm x y).symm
  refine ⟨T, Ambient.collapseRange_zf_transitive collapse (fun x h => ht x _ h),
    (fun x => lift (classOf C U (IFun.constant W x))), ?_⟩
  intro n φ env
  exact (realize_of_bijective_mem_map lift hbij hmem φ _).trans
    (diagonal_elementary C U uc a₀ φ env)

#print axioms elementary_ultrapower_zf_target
end KaragilaYuan.InternalLos
