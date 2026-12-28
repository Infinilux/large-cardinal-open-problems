import KYOriginal33FiniteSupportNumeric
import KYOriginalSupportIncidence
import KYCodedInternalFinitePigeonhole

/-! Internally finite Cartesian products, including nonstandard finite
ordinals. The two inductions range over owned families of subsets. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableEaston.Original
set_option Elab.async false
set_option maxHeartbeats 1800000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z" => InternalOmega.zero R M
local notation "ω" => InternalOmega.omega R M

private theorem product_zero (a : A) : product R M a z = z := by
  apply ext R M
  intro w
  constructor
  · intro hw
    obtain ⟨_,j,_,hj,_⟩ := (mem_product R M _ _ _).1 hw
    exact (InternalOmega.not_mem_zero R M j hj).elim
  · exact fun hz => (InternalOmega.not_mem_zero R M w hz).elim

private theorem zero_product (a : A) : product R M z a = z := by
  apply ext R M
  intro w
  constructor
  · intro hw
    obtain ⟨j,_,hj,_,_⟩ := (mem_product R M _ _ _).1 hw
    exact (InternalOmega.not_mem_zero R M j hj).elim
  · exact fun hz => (InternalOmega.not_mem_zero R M w hz).elim

private theorem singleton_product_insert (a e x : A) :
    product R M (single R M a) (insertOne R M x e) =
      insertOne R M (pair R M a x) (product R M (single R M a) e) := by
  apply ext R M
  intro w
  rw [mem_product R M,mem_insertOne R M,mem_product R M]
  constructor
  · rintro ⟨i,j,hi,hj,rfl⟩
    have eq : i=a := (mem_single R M a i).1 hi
    subst i
    rcases (mem_insertOne R M x e j).1 hj with rfl|hj
    · exact .inl rfl
    · exact .inr ⟨a,j,hi,hj,rfl⟩
  · rintro (rfl|⟨i,j,hi,hj,rfl⟩)
    · exact ⟨a,x,(mem_single R M a a).2 rfl,(mem_insertOne R M x e x).2 (.inl rfl),rfl⟩
    · exact ⟨i,j,hi,(mem_insertOne R M x e j).2 (.inr hj),rfl⟩

private theorem inserted_product (a e x : A) :
    product R M (insertOne R M x e) a =
      union R M (product R M (single R M x) a) (product R M e a) := by
  apply ext R M
  intro w
  rw [mem_product R M,mem_union R M,mem_product R M,mem_product R M]
  constructor
  · rintro ⟨i,j,hi,hj,rfl⟩
    rcases (mem_insertOne R M x e i).1 hi with rfl|hi
    · exact .inl ⟨i,j,(mem_single R M i i).2 rfl,hj,rfl⟩
    · exact .inr ⟨i,j,hi,hj,rfl⟩
  · rintro (⟨i,j,hi,hj,rfl⟩|⟨i,j,hi,hj,rfl⟩)
    · exact ⟨i,j,(mem_insertOne R M _ _ _).2 (.inl ((mem_single R M _ _).1 hi)),hj,rfl⟩
    · exact ⟨i,j,(mem_insertOne R M _ _ _).2 (.inr hi),hj,rfl⟩

private theorem finite_row {X Y x b : A} (hx : R x X)
    (hb : FiniteSupport R M Y b) :
    FiniteSupport R M (product R M X Y) (product R M (single R M x) b) := by
  let cap := product R M X Y
  let s := single R M x
  let φ : Formula 4 := .ex ((productAt 0 2 1).and (finiteSupportAt 3 0 4))
  have read (e : A) : realize R φ (extend e ![s,cap,z]) ↔
      FiniteSupport R M cap (product R M s e) := by
    have rv (w : A) : realize R (finiteSupportAt 3 0 4)
        (extend w (extend e ![s,cap,z])) ↔ FiniteSupport R M cap w :=
      realize_finiteSupportAt R M 3 0 4 _ rfl
    simp only [φ,realize,realize_productAt R M]
    change (∃ w, w=product R M s e ∧
      realize R (finiteSupportAt 3 0 4) (extend w (extend e ![s,cap,z]))) ↔ _
    simp only [rv]
    constructor
    · rintro ⟨_,rfl,h⟩
      exact h
    · exact fun h => ⟨_,rfl,h⟩
  refine finite_induct R M (P:=fun e => FiniteSupport R M cap (product R M s e))
    ⟨3,φ,![s,cap,z],read⟩ ?_ ?_ hb
  · rw [product_zero R M]
    exact finite_zero R M cap
  · intro e y _ he hy
    rw [singleton_product_insert R M]
    exact finite_insert R M he ((pair_mem_product R M X Y x y).2 ⟨hx,hy⟩)

theorem finite_product {X Y a b : A}
    (ha : FiniteSupport R M X a) (hb : FiniteSupport R M Y b) :
    FiniteSupport R M (product R M X Y) (product R M a b) := by
  let cap := product R M X Y
  let φ : Formula 4 := .ex ((productAt 0 1 2).and (finiteSupportAt 3 0 4))
  have read (e : A) : realize R φ (extend e ![b,cap,z]) ↔
      FiniteSupport R M cap (product R M e b) := by
    have rv (w : A) : realize R (finiteSupportAt 3 0 4)
        (extend w (extend e ![b,cap,z])) ↔ FiniteSupport R M cap w :=
      realize_finiteSupportAt R M 3 0 4 _ rfl
    simp only [φ,realize,realize_productAt R M]
    change (∃ w, w=product R M e b ∧
      realize R (finiteSupportAt 3 0 4) (extend w (extend e ![b,cap,z]))) ↔ _
    simp only [rv]
    constructor
    · rintro ⟨_,rfl,h⟩
      exact h
    · exact fun h => ⟨_,rfl,h⟩
  refine finite_induct R M (P:=fun e => FiniteSupport R M cap (product R M e b))
    ⟨3,φ,![b,cap,z],read⟩ ?_ ?_ ha
  · rw [zero_product R M]
    exact finite_zero R M cap
  · intro e x _ he hx
    rw [inserted_product R M]
    exact finite_support_union R M (finite_row R M hx hb) he

theorem internal_nat_finite {b : A} (hb : R b ω) : FiniteSupport R M ω b := by
  let φ : Formula 3 := finiteSupportAt 1 0 2
  have D : Def R (FiniteSupport R M ω) :=
    ⟨2,φ,![ω,z],fun _ => realize_finiteSupportAt R M 1 0 2 _ rfl⟩
  refine InternalOmega.induction_def R M D (finite_zero R M ω) ?_ b hb
  intro n hn hfin
  have eq : InternalOmega.succ R M n = insertOne R M n n := by
    apply ext R M
    intro w
    rw [InternalOmega.mem_succ R M,mem_insertOne R M]
  rw [eq]
  exact finite_insert R M hfin hn

theorem finite_product_nat_bound {a b : A} (ha : R a ω) (hb : R b ω) :
    ∃ n, R n ω ∧ ∃ F, CodedInjection R M (product R M a b) n F :=
  finite_support_numericallyFinite R M
    (finite_product R M (internal_nat_finite R M ha) (internal_nat_finite R M hb))

#print axioms finite_product_nat_bound
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
