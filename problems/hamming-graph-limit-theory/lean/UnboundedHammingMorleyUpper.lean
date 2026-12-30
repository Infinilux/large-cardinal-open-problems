import UnboundedHammingRankCells

namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical BigOperators
noncomputable section
universe u v w
variable {F : VariableFrame.{u,v,w}}
local instance : Language.graph.Structure (VarVertex F) := (varHamming F).structure

/-- Upper Morley rank: any full-rank cut has a generic point, since
all nongeneric points lie in finitely many lower-weight cells. -/
theorem varCell_upper [Nonempty F.dirs.C]
    (hD : ∀ c, (F.dirs.allowed c).Infinite)
    (hA : ∀ d, Infinite (F.alphabet d)) (m : ℕ) (c : F.dirs.C)
    (S L : Finset F.dirs.D) (b : ∀ d, Option (F.alphabet d)) (k : ℕ)
    (hS : ∀ d∈S,d∈F.dirs.allowed c) (hLS : L⊆S)
    (hm : 2*k+L.card=m) : ¬ModelMRge (m+1) (varCell c S L b k) := by
  induction m using Nat.strong_induction_on generalizing S L b k with
  | ind m ih =>
    rintro ⟨D,hDdef,hdis,hr⟩
    choose B hB using fun i => varCell_definable_generic hD hA hLS (hDdef i)
    have hgen (i : ℕ) : ∃ x∈varCell c S L b k∩D i, varGeneric S L (B i) x := by
      by_contra! hn
      let H := ((B i).biUnion (fun a => a.support)).filter
        (fun d => d∉S ∧ d∈F.dirs.allowed c ∧ 0<k)
      let C₁ (d : F.dirs.D) := varCell c (insert d S) (insert d L) b (k-1)
      let C₂ (p : F.dirs.D × VarVertex F) :=
        varCell c S (L.erase p.1) (Function.update b p.1 (p.2.coord p.1)) k
      have hs : varCell c S L b k∩D i ⊆
          (⋃ d∈H,C₁ d) ∪ (⋃ p∈L.product (B i),C₂ p) := by
        intro x hx
        have he := hn x hx
        unfold varGeneric at he
        rcases not_and_or.mp he with he|he
        · push Not at he
          obtain ⟨a,ha,d,hd,hns,hneq⟩ := he
          obtain ⟨hk,hnew⟩ := varCell_mark hLS hns hneq hx.1
          have hallow : d∈F.dirs.allowed c :=
            hx.1.1 ▸ x.valid d ((x.mem_support _).mpr hneq)
          have hdH : d∈H := Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨a,ha,hd⟩,hns,hallow,hk⟩
          exact Or.inl (Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion.mpr ⟨hdH,hnew⟩⟩)
        · push Not at he
          obtain ⟨d,hd,a,ha,heq⟩ := he
          have hnew := varCell_fix hd hx.1
          rw [heq] at hnew
          exact Or.inr (Set.mem_iUnion.mpr ⟨(d,a),Set.mem_iUnion.mpr
            ⟨Finset.mem_product.mpr ⟨hd,ha⟩,hnew⟩⟩)
      have hbad := (ModelMRge.union.mp ((hr i).mono hs))
      rcases hbad with hbad|hbad
      · obtain ⟨d,hd,hRank⟩ := (ModelMRge.finite_union H C₁).mp hbad
        have hd' := (Finset.mem_filter.mp hd).2
        have hdn : d∉L := fun h => hd'.1 (hLS h)
        have hwt : 2*(k-1)+(insert d L).card+1=m := by
          rw [Finset.card_insert_of_notMem hdn]
          omega
        have hlt : 2*(k-1)+(insert d L).card<m := by omega
        have hS' : ∀ e∈insert d S,e∈F.dirs.allowed c := by
          intro e he
          exact (Finset.mem_insert.mp he).elim (fun he => he.symm ▸ hd'.2.1) (hS e)
        have hLS' : insert d L⊆insert d S := by
          intro e he
          exact (Finset.mem_insert.mp he).elim
            (fun h => Finset.mem_insert.mpr (Or.inl h))
            (fun h => Finset.mem_insert_of_mem (hLS h))
        apply ih _ hlt (insert d S) (insert d L) b (k-1) hS' hLS' rfl
        rwa [hwt]
      · obtain ⟨⟨d,a⟩,hp,hRank⟩ := (ModelMRge.finite_union (L.product (B i)) C₂).mp hbad
        have hd := (Finset.mem_product.mp hp).1
        have hwt : 2*k+(L.erase d).card+1=m := by
          rw [Finset.card_erase_of_mem hd]
          have hpos := Finset.card_pos.mpr ⟨d,hd⟩
          omega
        have hlt : 2*k+(L.erase d).card<m := by omega
        apply ih _ hlt S (L.erase d) (Function.update b d (a.coord d)) k hS
          (fun _ he => hLS (Finset.mem_of_mem_erase he)) rfl
        rwa [hwt]
    obtain ⟨x,hx,hgx⟩ := hgen 0
    obtain ⟨y,hy,hgy⟩ := hgen 1
    obtain ⟨z,hz,hgz⟩ := varCell_generic_exists hD hA c S L b k hS hLS (B 0∪B 1)
    have hz₀ : z∈D 0 := (hB 0 x hx.1 z hz hgx
      (varGeneric_mono hgz Finset.subset_union_left)).mp hx.2
    have hz₁ : z∈D 1 := (hB 1 y hy.1 z hz hgy
      (varGeneric_mono hgz Finset.subset_union_right)).mp hy.2
    exact Set.disjoint_left.mp (hdis (by decide : (0:ℕ)≠1)) ⟨hz,hz₀⟩ ⟨hz,hz₁⟩

#print axioms varCell_upper
end
end HammingLimit
