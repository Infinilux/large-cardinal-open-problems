import UnboundedHammingGeometry

/-!
Finite-rank cells for arbitrary infinite alphabets. Each unmarked
nonzero direction has weight two (direction and symbol), while each
free marked nonzero coordinate has weight one.
-/
namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical BigOperators
noncomputable section
universe u v w
variable {F : VariableFrame.{u,v,w}}
local instance : Language.graph.Structure (VarVertex F) := (varHamming F).structure

theorem mem_varAnonSupp {S : Set F.dirs.D} {x : VarVertex F} {d : F.dirs.D} :
    d∈varAnonSupp S x ↔ d∈x.support ∧ d∉S := Finset.mem_filter

def varCell (c : F.dirs.C) (S L : Finset F.dirs.D)
    (b : ∀ d, Option (F.alphabet d)) (k : ℕ) : Set (VarVertex F) :=
  {x | x.comp=c ∧ (∀ d∈S, d∉L → x.coord d=b d) ∧
    (∀ d∈L, x.coord d≠none) ∧ (varAnonSupp (↑S : Set F.dirs.D) x).card=k}

def varCellRadius (S L : Finset F.dirs.D)
    (b : ∀ d, Option (F.alphabet d)) (k : ℕ) : ℕ :=
  ((S \ L).filter fun d => b d≠none).card + L.card + k

theorem varCell_has_radius {c : F.dirs.C} {S L : Finset F.dirs.D}
    {b : ∀ d, Option (F.alphabet d)} {k : ℕ} {x : VarVertex F}
    (hLS : L⊆S) (hx : x∈varCell c S L b k) :
    x.support.card=varCellRadius S L b k := by
  let T := (S \ L).filter fun d => b d≠none
  have hS : x.support=(T∪L)∪varAnonSupp (↑S : Set F.dirs.D) x := by
    ext d
    rw [Finset.mem_union,Finset.mem_union]
    by_cases hl : d∈L
    · have hs : d∈x.support := (x.mem_support _).mpr (hx.2.2.1 d hl)
      simp [hl,hs]
    · by_cases hd : d∈S
      · rw [x.mem_support,hx.2.1 d hd hl]
        simp [T,hl,hd,varAnonSupp]
      · simp [T,hl,hd,varAnonSupp]
  have hd₁ : Disjoint T L := by
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd₁).1).2 hd₂
  have hd₂ : Disjoint (T∪L) (varAnonSupp (↑S : Set F.dirs.D) x) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    exact (mem_varAnonSupp.mp hd').2 ((Finset.mem_union.mp hd).elim
      (fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1)
      (fun h => hLS h))
  rw [hS,Finset.card_union_of_disjoint hd₂,Finset.card_union_of_disjoint hd₁,hx.2.2.2]
  rfl

theorem varCell_fix {c : F.dirs.C} {S L : Finset F.dirs.D}
    {b : ∀ d, Option (F.alphabet d)} {k : ℕ} {x : VarVertex F}
    {i : F.dirs.D} (_hi : i∈L) (hx : x∈varCell c S L b k) :
    x∈varCell c S (L.erase i) (Function.update b i (x.coord i)) k := by
  refine ⟨hx.1,?_,fun d hd => hx.2.2.1 d (Finset.mem_of_mem_erase hd),hx.2.2.2⟩
  intro d hd hn
  by_cases he : d=i
  · subst d; simp
  · rw [Function.update_of_ne he]
    exact hx.2.1 d hd (fun hh => hn (Finset.mem_erase.mpr ⟨he,hh⟩))

theorem varCell_unfix {c : F.dirs.C} {S L : Finset F.dirs.D}
    {b : ∀ d, Option (F.alphabet d)} {k : ℕ} {x : VarVertex F}
    {i : F.dirs.D} (hi : i∈L) (hIS : i∈S) {v : Option (F.alphabet i)} (hv : v≠none)
    (hx : x∈varCell c S (L.erase i) (Function.update b i v) k) :
    x∈varCell c S L b k ∧ x.coord i=v := by
  have he : x.coord i=v := by
    have h := hx.2.1 i hIS (Finset.notMem_erase _ _)
    simpa using h
  refine ⟨⟨hx.1,?_,?_,hx.2.2.2⟩,he⟩
  · intro d hd hn
    have hdi : d≠i := fun h => hn (h.symm ▸ hi)
    have ht := hx.2.1 d hd (fun h => hn (Finset.mem_of_mem_erase h))
    simpa [Function.update_of_ne hdi] using ht
  · intro d hd
    by_cases h : d=i
    · subst d; rw [he]; exact hv
    · exact hx.2.2.1 d (Finset.mem_erase.mpr ⟨h,hd⟩)

theorem varAnon_insert (S : Finset F.dirs.D) (x : VarVertex F) (i : F.dirs.D) :
    varAnonSupp (↑(insert i S) : Set F.dirs.D) x =
      (varAnonSupp (↑S : Set F.dirs.D) x).erase i := by
  ext d
  simp [varAnonSupp,and_left_comm]

theorem varCell_mark {c : F.dirs.C} {S L : Finset F.dirs.D}
    {b : ∀ d, Option (F.alphabet d)} {k : ℕ} {x : VarVertex F}
    {i : F.dirs.D} (_hLS : L⊆S) (hi : i∉S)
    (hix : x.coord i≠none) (hx : x∈varCell c S L b k) :
    0<k ∧ x∈varCell c (insert i S) (insert i L) b (k-1) := by
  have hm : i∈varAnonSupp (↑S : Set F.dirs.D) x :=
    mem_varAnonSupp.mpr ⟨(x.mem_support _).mpr hix,hi⟩
  refine ⟨by rw [← hx.2.2.2]; exact Finset.card_pos.mpr ⟨i,hm⟩,hx.1,?_,?_,?_⟩
  · intro d hd hn
    have hdi : d≠i := fun h => hn (Finset.mem_insert.mpr (Or.inl h))
    exact hx.2.1 d ((Finset.mem_insert.mp hd).resolve_left hdi)
      (fun h => hn (Finset.mem_insert_of_mem h))
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl|hd
    · exact hix
    · exact hx.2.2.1 _ hd
  · rw [varAnon_insert,Finset.card_erase_of_mem hm,hx.2.2.2]

def varGeneric (S L : Finset F.dirs.D) (A : Finset (VarVertex F)) (x : VarVertex F) : Prop :=
  (∀ p∈A, ∀ d∈p.support, d∉S → x.coord d=none) ∧
  (∀ d∈L, ∀ p∈A, x.coord d≠p.coord d)

theorem varGeneric_mono {S L : Finset F.dirs.D} {A B : Finset (VarVertex F)}
    {x : VarVertex F} (h : varGeneric S L B x) (hAB : A⊆B) :
    varGeneric S L A x :=
  ⟨fun p hp => h.1 p (hAB hp),fun d hd p hp => h.2 d hd p (hAB hp)⟩

theorem varCell_generic_exists (hD : ∀ c, (F.dirs.allowed c).Infinite)
    (hA : ∀ d, Infinite (F.alphabet d)) (c : F.dirs.C)
    (S L : Finset F.dirs.D) (b : ∀ d, Option (F.alphabet d)) (k : ℕ)
    (hS : ∀ d∈S,d∈F.dirs.allowed c) (hLS : L⊆S)
    (B : Finset (VarVertex F)) :
    ∃ x∈varCell c S L b k, varGeneric S L B x := by
  let U := S∪B.biUnion (fun x => x.support)
  obtain ⟨T,hT,hTk⟩ := ((hD c).sdiff U.finite_toSet).exists_subset_card_eq k
  have hTS (d : F.dirs.D) (hd : d∈T) : d∉S :=
    fun hn => (hT hd).2 (Finset.mem_union_left _ hn)
  have hTA (d : F.dirs.D) (hd : d∈T) : d∈F.dirs.allowed c := (hT hd).1
  have hv (d : F.dirs.D) : ∃ v : Option (F.alphabet d),
      v≠none ∧ ∀ p∈B, v≠p.coord d := by
    obtain ⟨z,hz⟩ := enoughValues_of_infinite hA
      ((insert none (B.image (fun x => x.coord d))).card+1) d
      (insert none (B.image (fun x => x.coord d))) (by omega)
    exact ⟨z,fun h => hz (Finset.mem_insert.mpr (Or.inl h)),
      fun p hp h => hz (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,hp,h.symm⟩))⟩
  choose v hv using hv
  let f (d : F.dirs.D) := if d∈L ∨ d∈T then v d else if d∈S then b d else none
  let x : VarVertex F := varOnFinset c (S∪T) f
    (fun d hd => by
      by_contra hn
      rw [Finset.mem_union,not_or] at hn
      exact hd (by simp [f,hn.2,hn.1,show d∉L from fun h => hn.1 (hLS h)]))
    (fun d hd => (Finset.mem_union.mp hd).elim (hS d) (hTA d))
  refine ⟨x,⟨rfl,?_,?_,?_⟩,?_,?_⟩
  · intro d hd hn
    change f d=b d
    simp [f,hd,hn,show d∉T from fun h => hTS _ h hd]
  · intro d hd
    change f d≠none
    simpa [f,hd] using (hv d).1
  · have he : varAnonSupp (↑S : Set F.dirs.D) x=T := by
      ext d
      rw [mem_varAnonSupp,x.mem_support]
      change f d≠none ∧ d∉S ↔ d∈T
      by_cases hd : d∈T
      · simp [f,hd,hTS _ hd,(hv d).1]
      · by_cases hs : d∈S
        · simp [hd,hs]
        · simp [f,hd,hs,show d∉L from fun h => hs (hLS h)]
    rw [he,hTk]
  · intro p hp d hd hn
    have ht : d∉T := fun h => (hT h).2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,hd⟩))
    change f d=none
    simp [f,ht,hn,show d∉L from fun h => hn (hLS h)]
  · intro d hd p hp
    change f d≠p.coord d
    simpa [f,hd] using (hv d).2 p hp

/-- Generic points in one cell have identical formula truth over the
finite old vertices, even if anonymous alphabets have different sizes. -/
theorem varCell_generic_same [Nonempty F.dirs.C]
    (hD : ∀ c, (F.dirs.allowed c).Infinite)
    (hA : ∀ d, Infinite (F.alphabet d))
    {c : F.dirs.C} {S L : Finset F.dirs.D}
    {b : ∀ d, Option (F.alphabet d)} {k : ℕ} {x y : VarVertex F}
    (_hLS : L⊆S) (hx : x∈varCell c S L b k) (hy : y∈varCell c S L b k)
    {n : ℕ} (a : Fin n→VarVertex F)
    (gx : varGeneric S L (Finset.univ.image a) x)
    (gy : varGeneric S L (Finset.univ.image a) y) (φ : GFormula (n+1)) :
    VarRealizes F φ (Fin.snoc a x) ↔ VarRealizes F φ (Fin.snoc a y) := by
  let _ : Nonempty F.dirs.D := Nonempty.map Subtype.val (hD c).nonempty.to_subtype
  let U : Set F.dirs.D := ↑S ∪ varNamedDirs a
  have hg (z : VarVertex F) (hz : varGeneric S L (Finset.univ.image a) z) :
      varAnonSupp U z=varAnonSupp (↑S : Set F.dirs.D) z := by
    ext d
    simp only [varAnonSupp,Finset.mem_filter,Set.mem_union,not_or,U]
    constructor
    · exact fun h => ⟨h.1,h.2.1⟩
    · rintro ⟨hd,hs⟩
      refine ⟨hd,hs,?_⟩
      intro hn
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hn
      exact ((z.mem_support _).mp hd) (hz.1 _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) _ hj hs)
  have hEq : (varAnonSupp U x).card=(varAnonSupp U y).card := by
    rw [hg x gx,hg y gy,hx.2.2.2,hy.2.2.2]
  have hc := hx.1.trans hy.1.symm
  obtain ⟨σ,hσ,hfix,hAnon⟩ := varSameAnon hc hEq
  have hOut (d : F.dirs.D) (hd : d∉U) : σ d∉U := by
    intro h
    exact hd ((σ.injective (hfix _ h).symm) ▸ h)
  have hNamed (i : Fin n) (d : F.dirs.D) (hd : d∉U) : (a i).coord d=none := by
    by_contra h
    exact hd (Or.inr (Set.mem_iUnion.mpr ⟨i,((a i).mem_support _).mpr h⟩))
  have hMark (z : VarVertex F) (gz : varGeneric S L (Finset.univ.image a) z)
      (d : F.dirs.D) (hd : d∈U) (hn : d∉S) : z.coord d=none := by
    change d∈(↑S : Set F.dirs.D) ∨ d∈varNamedDirs a at hd
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hd.resolve_left hn)
    exact gz.1 _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) _ hj hn
  have hzero (d : F.dirs.D) : x.coord d=none ↔ y.coord (σ d)=none := by
    by_cases hd : d∈U
    · rw [hfix d hd]
      by_cases hs : d∈S
      · by_cases hl : d∈L
        · exact iff_of_false (hx.2.2.1 d hl) (hy.2.2.1 d hl)
        · rw [hx.2.1 d hs hl,hy.2.1 d hs hl]
      · rw [hMark x gx d hd hs,hMark y gy d hd hs]
    · have he := hAnon d
      simp only [varAnonSupp,Finset.mem_filter,hd,hOut d hd,not_false_eq_true,and_true] at he
      rw [x.mem_support,y.mem_support] at he
      exact not_iff_not.mp he
  have holdZero (i : Fin n) (d : F.dirs.D) :
      (a i).coord d=none ↔ (a i).coord (σ d)=none := by
    by_cases hd : d∈U
    · rw [hfix d hd]
    · rw [hNamed i d hd,hNamed i _ (hOut d hd)]
      exact iff_of_true rfl rfl
  have holdEq (i j : Fin n) (d : F.dirs.D) :
      (a i).coord d=(a j).coord d ↔ (a i).coord (σ d)=(a j).coord (σ d) := by
    by_cases hd : d∈U
    · rw [hfix d hd]
    · rw [hNamed i d hd,hNamed j d hd,hNamed i _ (hOut d hd),hNamed j _ (hOut d hd)]
      exact iff_of_true rfl rfl
  have hEqPar (i : Fin n) (d : F.dirs.D) :
      x.coord d=(a i).coord d ↔ y.coord (σ d)=(a i).coord (σ d) := by
    by_cases hd : d∈U
    · rw [hfix d hd]
      by_cases hs : d∈S
      · by_cases hl : d∈L
        · have hm : a i∈Finset.univ.image a := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
          exact iff_of_false (gx.2 d hl _ hm) (gy.2 d hl _ hm)
        · rw [hx.2.1 d hs hl,hy.2.1 d hs hl]
      · rw [hMark x gx d hd hs,hMark y gy d hd hs]
    · rw [hNamed i d hd,hNamed i _ (hOut d hd)]
      exact hzero d
  obtain ⟨B,hB⟩ := varSnocPattern a hc σ hσ holdZero holdEq hzero hEqPar (3^qRank φ)
  exact (hB.bf (enough_of_infinite _ hD _) (enough_of_infinite _ hD _)
      (enoughValues_of_infinite hA _) (enoughValues_of_infinite hA _)).realize_iff φ le_rfl

theorem varCell_definable_generic [Nonempty F.dirs.C]
    (hD : ∀ c, (F.dirs.allowed c).Infinite)
    (hA : ∀ d, Infinite (F.alphabet d)) {c : F.dirs.C} {S L : Finset F.dirs.D}
    {b : ∀ d, Option (F.alphabet d)} {k : ℕ} (hLS : L⊆S)
    {X : Set (VarVertex F)} (hX : ModelUnaryDef X) :
    ∃ B : Finset (VarVertex F), ∀ x∈varCell c S L b k,
      ∀ y∈varCell c S L b k, varGeneric S L B x → varGeneric S L B y →
        (x∈X ↔ y∈X) := by
  obtain ⟨φ,hφ⟩ := hX
  obtain ⟨n,a,ψ,_,hψ⟩ := var_finite_unary_formula φ (id : VarVertex F→VarVertex F)
  refine ⟨Finset.univ.image a,fun x hx y hy gx gy => ?_⟩
  rw [hφ x,hφ y,hψ x,hψ y]
  exact varCell_generic_same hD hA hLS hx hy a gx gy ψ

#print axioms varCell_generic_exists
#print axioms varCell_definable_generic
end
end HammingLimit
