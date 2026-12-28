import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-! Direct packings and maximal subfactors in the additive (Abelian) setting. -/
namespace Subfactors
open Set
variable {G : Type*} [AddCommGroup G]

def difference (A : Set G) : Set G := {z | ∃ a ∈ A, ∃ b ∈ A, a - b = z}

def Direct (A B : Set G) : Prop :=
  Set.InjOn (fun p : G × G => p.1 + p.2) (A ×ˢ B)

def Subfactor (A B : Set G) : Prop :=
  Direct A B ∧ ∀ C : Set G, B ⊆ C → Direct A C → C = B

def differences (A : Set G) : ℕ → Set G
  | 0 => A
  | n+1 => difference (differences A n)

def DifferenceLength (A : Set G) (n : ℕ) : Prop :=
  differences A n = differences A (n+1) ∧
  ∀ m < n, differences A m ≠ differences A (m+1)

theorem difference_symm {A : Set G} {z : G} : -z ∈ difference A ↔ z ∈ difference A := by
  constructor <;> rintro ⟨a,ha,b,hb,h⟩
  · exact ⟨b,hb,a,ha,by rw [← neg_sub, h, neg_neg]⟩
  · exact ⟨b,hb,a,ha,by rw [← neg_sub, h]⟩

theorem direct_iff {A B : Set G} :
    Direct A B ↔ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x-y ∉ difference A := by
  constructor
  · intro h x hx y hy hn ⟨a,ha,b,hb,he⟩
    have he' : b+x = a+y := calc
      b+x = b+((x-y)+y) := by abel
      _ = b+((a-b)+y) := by rw [he]
      _ = a+y := by abel
    have hh := h (show (b,x) ∈ A ×ˢ B from ⟨hb,hx⟩)
      (show (a,y) ∈ A ×ˢ B from ⟨ha,hy⟩) he'
    exact hn (congrArg Prod.snd hh)
  · intro h p hp q hq he
    change p.1+p.2=q.1+q.2 at he
    have hy : p.2 = q.2 := by
      by_contra hn
      apply h p.2 hp.2 q.2 hq.2 hn
      exact ⟨q.1,hq.1,p.1,hp.1,by
        calc q.1-p.1 = (q.1+q.2)-(p.1+q.2) := by abel
          _ = (p.1+p.2)-(p.1+q.2) := by rw [he]
          _ = p.2-q.2 := by abel⟩
    change p.1+p.2=q.1+q.2 at he
    rw [hy] at he
    exact Prod.ext (add_right_cancel he) hy

theorem maximal_iff {A B : Set G} :
    Subfactor A B ↔ Direct A B ∧ ∀ z, (∀ b ∈ B, z ≠ b → z-b ∉ difference A) → z ∈ B := by
  constructor
  · rintro ⟨h,hmax⟩
    refine ⟨h, ?_⟩
    intro z hz
    have hi : Direct A (insert z B) := by
      rw [direct_iff]
      intro x hx y hy hne
      rcases Set.mem_insert_iff.mp hx with hxz|hxB
      · subst x
        rcases Set.mem_insert_iff.mp hy with hyz|hyB
        · exact False.elim (hne hyz.symm)
        · exact hz _ hyB hne
      · rcases Set.mem_insert_iff.mp hy with hyz|hyB
        · subst y
          intro hh
          exact hz x hxB hne.symm ((difference_symm (z:=z-x)).mp (by rwa [neg_sub]))
        · exact direct_iff.mp h _ hxB _ hyB hne
    have he := hmax _ (subset_insert z B) hi
    rw [←he]
    exact mem_insert _ _
  · rintro ⟨h,hmax⟩
    refine ⟨h, ?_⟩
    intro C hBC hC
    apply Subset.antisymm ?_ hBC
    intro z hz
    exact hmax z (fun b hb hn => direct_iff.mp hC z hz b (hBC hb) hn)

theorem subfactor_nonempty {A B : Set G} (h : Subfactor A B) : B.Nonempty := by
  by_contra hb
  apply hb
  refine ⟨0, (maximal_iff.mp h).2 0 ?_⟩
  intro b hb' _
  exact (hb ⟨b,hb'⟩).elim

theorem difference_univ : difference (Set.univ : Set G) = Set.univ := by
  ext z
  simp [difference]
  exact ⟨z,0,sub_zero z⟩

end Subfactors
