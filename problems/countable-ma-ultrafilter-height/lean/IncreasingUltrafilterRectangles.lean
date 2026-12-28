import Mathlib.Order.Filter.CardinalInter
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Fin.Tuple.Basic

/-! The finite rectangle ultrafilter lemma, including the exact cardinal
bounds needed for the increasing family of measurable carriers. -/
namespace FiniteOpenFilterLattices
open Set Filter Cardinal
open scoped Cardinal
universe u

def rectangle {n : ℕ} {A : Fin n → Type u} (C : ∀ i, Set (A i)) : Set (∀ i, A i) :=
  {x | ∀ i, x i∈C i}

theorem previousProduct_lt (n : ℕ) (A : Fin (n+1) → Type u)
    (hinf : ∀ i, ℵ₀ ≤ #(A i)) (hinc : StrictMono (fun i => #(A i))) :
    #(∀ i : Fin n, A i.castSucc) < #(A (Fin.last n)) := by
  cases n with
  | zero =>
    rw [Cardinal.mk_pi,Cardinal.prod_eq_of_fintype]
    simp only [Finset.univ_eq_empty,Finset.prod_empty]
    simpa only [Cardinal.lift_one] using (show (1:Cardinal)<ℵ₀ from Cardinal.natCast_lt_aleph0).trans_le (hinf (Fin.last 0))
  | succ n =>
    let j : Fin (n+2) := (Fin.last n).castSucc
    let κ : Cardinal := #(A j)
    have hκ : ℵ₀≤κ := hinf j
    have hlt : κ < #(A (Fin.last (n+1))) := hinc (by
      change n < n+1
      omega)
    rw [Cardinal.mk_pi]
    calc
      _ ≤ Cardinal.prod (fun _ : Fin (n+1) => κ) := Cardinal.prod_le_prod _ _ (by
        intro i
        apply hinc.monotone
        change i.val ≤ n
        omega)
      _ = κ^(n+1) := by
        rw [Cardinal.prod_eq_of_fintype,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        simp
      _ ≤ κ := Cardinal.power_nat_le hκ
      _ < _ := hlt

/-- If the successive coordinate cardinals strictly increase and all
positive-index ultrafilters have their carrier's completeness, every
subset of the finite product is decided by a large rectangle. -/
theorem rectangle_decision (n : ℕ) (A : Fin n → Type u) (U : ∀ i, Ultrafilter (A i))
    (hinf : ∀ i, ℵ₀ ≤ #(A i)) (hinc : StrictMono (fun i => #(A i)))
    (hcomp : ∀ i, 0 < i.val → CardinalInterFilter (U i : Filter (A i)) (#(A i)))
    (B : Set (∀ i,A i)) :
    ∃ C : ∀ i, Set (A i), (∀ i, C i∈U i) ∧ (rectangle C⊆B ∨ rectangle C⊆Bᶜ) := by
  classical
  induction n with
  | zero =>
    let x : ∀ i : Fin 0,A i := fun i => Fin.elim0 i
    refine ⟨fun i => univ,fun i => Fin.elim0 i,?_⟩
    have eu : ∀ y : ∀ i : Fin 0,A i, y=x := fun y => funext fun i => Fin.elim0 i
    by_cases hx : x∈B
    · exact Or.inl fun y _ => (eu y).symm ▸ hx
    · exact Or.inr fun y _ => (eu y).symm ▸ hx
  | succ n ih =>
    cases n with
    | zero =>
      let C0 : Set (A (Fin.last 0)) :=
        {a | Fin.snoc (fun i : Fin 0 => Fin.elim0 i) a ∈ B}
      rcases (U (Fin.last 0)).mem_or_compl_mem C0 with h0|h0
      · refine ⟨Fin.snoc (fun i : Fin 0 => Fin.elim0 i) C0,?_ ,Or.inl ?_⟩
        · intro i
          have he : i=Fin.last 0 := Fin.ext (by omega)
          subst i
          simpa only [Fin.snoc_last] using h0
        · intro x hx
          have hh := hx (Fin.last 0)
          rw [Fin.snoc_last] at hh
          change Fin.snoc (fun i : Fin 0 => Fin.elim0 i) (x (Fin.last 0))∈B at hh
          have he : (fun i : Fin 0 => Fin.elim0 i : ∀ i : Fin 0, A i.castSucc)=Fin.init x :=
            funext fun i => Fin.elim0 i
          rw [he,Fin.snoc_init_self] at hh
          exact hh
      · refine ⟨Fin.snoc (fun i : Fin 0 => Fin.elim0 i) C0ᶜ,?_ ,Or.inr ?_⟩
        · intro i
          have he : i=Fin.last 0 := Fin.ext (by omega)
          subst i
          simpa only [Fin.snoc_last] using h0
        · intro x hx
          have hh := hx (Fin.last 0)
          rw [Fin.snoc_last] at hh
          change Fin.snoc (fun i : Fin 0 => Fin.elim0 i) (x (Fin.last 0))∉B at hh
          have he : (fun i : Fin 0 => Fin.elim0 i : ∀ i : Fin 0, A i.castSucc)=Fin.init x :=
            funext fun i => Fin.elim0 i
          rw [he,Fin.snoc_init_self] at hh
          exact hh
    | succ n =>
      let j : Fin (n+2) := Fin.last (n+1)
      let Prev := ∀ i : Fin (n+1), A i.castSucc
      let sectionSet (p : Prev) : Set (A j) := {a | Fin.snoc p a∈B}
      let Good : Set Prev := {p | sectionSet p∈U j}
      let chosen (p : Prev) : Set (A j) := if p∈Good then sectionSet p else (sectionSet p)ᶜ
      have hchosen : ∀ p, chosen p∈U j := by
        intro p
        by_cases hp : p∈Good
        · simp only [chosen,ite_eq_left hp]
          exact hp
        · simp only [chosen,ite_eq_right hp]
          exact Ultrafilter.compl_mem_iff_notMem.mpr hp
      let _ : CardinalInterFilter (U j : Filter (A j)) (#(A j)) := hcomp j (by
        change 0 < n+1
        omega)
      let K : Set (A j) := ⋂ p : Prev, chosen p
      have hK : K∈U j :=
        (Filter.cardinal_iInter_mem (previousProduct_lt (n+1) A hinf hinc)).mpr hchosen
      obtain ⟨D,hD,hcase⟩ := ih (fun i => A i.castSucc) (fun i => U i.castSucc)
        (fun i => hinf i.castSucc) (fun i l hil => hinc (by exact hil))
        (fun i hi => hcomp i.castSucc hi) Good
      let C : ∀ i : Fin (n+2), Set (A i) := Fin.snoc (α:=fun i => Set (A i)) D K
      have hC : ∀ i, C i∈U i := by
        intro i
        induction i using Fin.lastCases with
        | last => simpa only [C,Fin.snoc_last] using hK
        | cast i => simpa only [C,Fin.snoc_castSucc] using hD i
      refine ⟨C,hC,?_⟩
      have hinit : ∀ x∈rectangle C, Fin.init x∈rectangle D := by
        intro x hx i
        have hh := hx i.castSucc
        change x i.castSucc∈Fin.snoc (α:=fun i => Set (A i)) D K i.castSucc at hh
        rw [Fin.snoc_castSucc] at hh
        exact hh
      have hlast : ∀ x∈rectangle C, x j∈chosen (Fin.init x) := by
        intro x hx
        have hh := hx j
        change x (Fin.last (n+1))∈Fin.snoc (α:=fun i => Set (A i)) D K (Fin.last (n+1)) at hh
        rw [Fin.snoc_last] at hh
        exact Set.mem_iInter.mp hh _
      rcases hcase with hG|hG
      · left
        intro x hx
        have hp := hG (hinit x hx)
        have hh := hlast x hx
        simp only [chosen,ite_eq_left hp] at hh
        change Fin.snoc (Fin.init x) (x (Fin.last (n+1)))∈B at hh
        rwa [Fin.snoc_init_self] at hh
      · right
        intro x hx
        have hp := hG (hinit x hx)
        have hh := hlast x hx
        simp only [chosen,ite_eq_right hp] at hh
        change Fin.snoc (Fin.init x) (x (Fin.last (n+1)))∉B at hh
        rwa [Fin.snoc_init_self] at hh

end FiniteOpenFilterLattices
