import OpenFilterBasics

/-! Source Theorem 3.8's necessary distributivity: whenever the entire
free-open-filter poset is a lattice, its embedding into the native dual
filter lattice preserves both operations. -/
namespace FiniteOpenFilterLattices
open Set Filter AscendingOpenFilters

variable {X : Type*} [TopologicalSpace X]

theorem freeOpen_sup {F G : Filter X} (hF : FreeOpen F) (hG : FreeOpen G) :
    FreeOpen (F⊔G) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hh
    exact hF.1.1 ((Filter.mem_sup.mp hh).1)
  · intro A hA
    obtain ⟨B,hB,hBF,hBA⟩ := hF.1.2 A (Filter.mem_sup.mp hA).1
    obtain ⟨C,hC,hCG,hCA⟩ := hG.1.2 A (Filter.mem_sup.mp hA).2
    exact ⟨B∪C,hB.union hC,Filter.mem_sup.mpr
        ⟨mem_of_superset hBF subset_union_left,mem_of_superset hCG subset_union_right⟩,
      union_subset hBA hCA⟩
  · intro x
    obtain ⟨B,hB,hxB,hBF⟩ := hF.2 x
    obtain ⟨C,hC,hxC,hCG⟩ := hG.2 x
    exact ⟨B∩C,hB.inter hC,⟨hxB,hxC⟩,Filter.mem_sup.mpr
      ⟨mem_of_superset hBF (compl_subset_compl.mpr inter_subset_left),
        mem_of_superset hCG (compl_subset_compl.mpr inter_subset_right)⟩⟩

theorem openBased_inf {F G : Filter X} (hF : OpenBased F) (hG : OpenBased G) :
    OpenBased (F⊓G) := by
  intro A hA
  obtain ⟨B,hBF,C,hCG,rfl⟩ := Filter.mem_inf_iff.mp hA
  obtain ⟨P,hP,hPF,hPB⟩ := hF B hBF
  obtain ⟨Q,hQ,hQG,hQC⟩ := hG C hCG
  exact ⟨P∩Q,hP.inter hQ,Filter.mem_inf_iff.mpr ⟨P,hPF,Q,hQG,rfl⟩,
    inter_subset_inter hPB hQC⟩

theorem freeOpen_inf_of_bound {F G H : Filter X} (hF : FreeOpen F) (hG : FreeOpen G)
    (hH : Proper H) (hHF : H≤F) (hHG : H≤G) : FreeOpen (F⊓G) :=
  ⟨⟨refine_proper hH (le_inf hHF hHG),openBased_inf hF.1.2 hG.1.2⟩,
    refine_free hF.2 inf_le_left⟩

section Representable
variable {L : Type*} [Lattice L] (e : L ≃o FreeOpenPoset X)

def underlying (a : L) : Filter X := (e a).val

theorem underlying_injective : Function.Injective (underlying e) :=
  fun _ _ h => e.injective (Subtype.ext h)

theorem underlying_antitone : Antitone (underlying e) :=
  fun _ _ h => e.monotone h

theorem underlying_order {a b : L} :
    underlying e b≤underlying e a ↔ a≤b := e.le_iff_le

theorem underlying_sup (a b : L) :
    underlying e (a⊔b)=underlying e a⊓underlying e b := by
  have h1 := underlying_antitone e (show a≤a⊔b from le_sup_left)
  have h2 := underlying_antitone e (show b≤a⊔b from le_sup_right)
  have hFG : FreeOpen (underlying e a⊓underlying e b) :=
    freeOpen_inf_of_bound (e a).property (e b).property (e (a⊔b)).property.1.1 h1 h2
  let z : FreeOpenPoset X := ⟨underlying e a⊓underlying e b,hFG⟩
  let c := e.symm z
  have hc : underlying e c=underlying e a⊓underlying e b := by
    change (e (e.symm z)).val=z.val
    rw [e.apply_symm_apply]
  have hac : a≤c := (underlying_order e).mp (by rw [hc]; exact inf_le_left)
  have hbc : b≤c := (underlying_order e).mp (by rw [hc]; exact inf_le_right)
  apply le_antisymm (le_inf h1 h2)
  rw [←hc]
  exact underlying_antitone e (sup_le hac hbc)

theorem underlying_inf (a b : L) :
    underlying e (a⊓b)=underlying e a⊔underlying e b := by
  have h1 := underlying_antitone e (show a⊓b≤a from inf_le_left)
  have h2 := underlying_antitone e (show a⊓b≤b from inf_le_right)
  have hFG : FreeOpen (underlying e a⊔underlying e b) :=
    freeOpen_sup (e a).property (e b).property
  let z : FreeOpenPoset X := ⟨underlying e a⊔underlying e b,hFG⟩
  let c := e.symm z
  have hc : underlying e c=underlying e a⊔underlying e b := by
    change (e (e.symm z)).val=z.val
    rw [e.apply_symm_apply]
  have hca : c≤a := (underlying_order e).mp (by rw [hc]; exact le_sup_left)
  have hcb : c≤b := (underlying_order e).mp (by rw [hc]; exact le_sup_right)
  apply le_antisymm ?_ (sup_le h1 h2)
  rw [←hc]
  exact underlying_antitone e (le_inf hca hcb)

include e in
theorem represented_distributive (a b c : L) :
    a⊓(b⊔c)=(a⊓b)⊔(a⊓c) := by
  apply underlying_injective e
  simp only [underlying_sup,underlying_inf,sup_inf_left]

end Representable
end FiniteOpenFilterLattices
