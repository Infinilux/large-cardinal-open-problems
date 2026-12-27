
import KYGroundAtomicOrbit

/-! Internal ZF images of partial functional ground code formulas.
This is the uniform constructor used by the literal Cohen hierarchy. -/
namespace KYGroundModel.GroundOrbit
open GroundDischarge GroundHS KaragilaYuan.InternalLos
open scoped Classical
universe u
variable {P : Type u}

private def skipSecond' (n : ℕ) : Fin (n+2) → Fin (n+3) :=
  Fin.cases 0 (fun j => j.succ.succ)

private theorem extend_skipSecond' {X : Type u} (n : ℕ) (a b c : X) (ρ : Fin n → X) :
    extend a (extend b (extend c ρ)) ∘ skipSecond' n = extend a (extend c ρ) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

private def imageRename (n : ℕ) : Fin (n+2) → Fin (n+4) :=
  Fin.cases 1 (Fin.cases 0 (fun j => j.succ.succ.succ.succ))

private theorem extend_imageRename {X : Type u} (n : ℕ) (a b c d : X) (ρ : Fin n → X) :
    extend a (extend b (extend c (extend d ρ))) ∘ imageRename n =
      extend b (extend a ρ) := by
  funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j

/-- Output code and input bound, then the same parameters as the
partial code-formula. -/
def imageOutput {n : ℕ} (φ : Formula (n+2)) : Formula (n+2) :=
  Axioms.all (Axioms.equiv (.mem 0 1)
    (.ex (.and (.mem 0 3) (relabel (imageRename n) φ))))

theorem realize_imageOutput (C : CodedGround P) {n : ℕ} (φ : Formula (n+2))
    (ρ : Fin n → GroundType C) (B T : GroundType C) :
    realize GroundMem (imageOutput φ) (extend T (extend B ρ)) ↔
      ∀ y : GroundType C, y.val∈T.val ↔
        ∃ x : GroundType C, x.val∈B.val ∧ realize GroundMem φ (extend y (extend x ρ)) := by
  simp only [imageOutput,Axioms.realize_all,Axioms.realize_equiv,realize,realize_relabel,extend_imageRename]
  rfl

theorem imageOutput_unique (C : CodedGround P) {n : ℕ} (φ : Formula (n+2))
    (ρ : Fin n → GroundType C) (B T S : GroundType C)
    (hT : realize GroundMem (imageOutput φ) (extend T (extend B ρ)))
    (hS : realize GroundMem (imageOutput φ) (extend S (extend B ρ))) :
    T=S := by
  apply Subtype.ext
  apply ZFSet.ext
  intro y
  have lookup (a : GroundType C) := ((realize_imageOutput C φ ρ B T).mp hT a).trans
    (((realize_imageOutput C φ ρ B S).mp hS a).symm)
  exact ⟨fun hy => (lookup ⟨y,C.transitive hy T.property⟩).mp hy,
    fun hy => (lookup ⟨y,C.transitive hy S.property⟩).mpr hy⟩

/-- Restrict the ground input to those x at which there is a value,
then use ground Replacement on that actual Separation subset. -/
theorem imageOutput_exists (C : CodedGround P) (M : GroundModelZF C)
    {n : ℕ} (φ : Formula (n+2)) (ρ : Fin n → GroundType C) (B : GroundType C)
    (unique : ∀ x : GroundType C, x.val∈B.val → ∀ y z : GroundType C,
      realize GroundMem φ (extend y (extend x ρ)) →
      realize GroundMem φ (extend z (extend x ρ)) → y=z) :
    ∃ T : GroundType C, realize GroundMem (imageOutput φ) (extend T (extend B ρ)) := by
  let hasValue (x : ZFSet.{u}) : Prop :=
    ∃ hx : x∈C.ground, ∃ y : GroundType C, realize GroundMem φ (extend y (extend ⟨x,hx⟩ ρ))
  have groundPred : DefinableOn C B.val hasValue := by
    refine ⟨n,.ex φ,ρ,?_⟩
    intro x _
    exact ⟨fun ⟨_,y,hy⟩ => ⟨y,hy⟩,fun ⟨y,hy⟩ => ⟨x.property,y,hy⟩⟩
  let B' : GroundType C := ⟨B.val.sep hasValue,sep_ground_of_definable C M B.property groundPred⟩
  obtain ⟨T,hT,hm⟩ := replace_ground_range C M B' φ ρ (by
    intro x hx
    obtain ⟨hxB,_,y,hy⟩ := ZFSet.mem_sep.mp hx
    exact ⟨y,hy,fun z hz => unique x hxB z y hz hy⟩)
  refine ⟨⟨T,hT⟩,(realize_imageOutput C φ ρ B _).mpr ?_⟩
  intro y
  rw [hm]
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,(ZFSet.mem_sep.mp hx).1,hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,ZFSet.mem_sep.mpr ⟨hx,x.property,y,hy⟩,hy⟩

def topEntryOutput {n : ℕ} (q : Fin n) (φ : Formula (n+2)) : Formula (n+2) :=
  .ex (.and (relabel (skipSecond' n) φ) (pairAt 1 q.succ.succ.succ 0))

theorem realize_topEntryOutput (C : CodedGround P) (M : GroundModelZF C)
    {n : ℕ} (q : Fin n) (φ : Formula (n+2))
    (ρ : Fin n → GroundType C) (i t : GroundType C) :
    realize GroundMem (topEntryOutput q φ) (extend t (extend i ρ)) ↔
      ∃ a : GroundType C, realize GroundMem φ (extend a (extend i ρ)) ∧
        t.val=ZFSet.pair (ρ q).val a.val := by
  simp only [topEntryOutput,realize,realize_relabel,ground_realize_pairAt C M,extend_skipSecond']
  rfl

#print axioms KYGroundModel.GroundOrbit.imageOutput_exists
end KYGroundModel.GroundOrbit

