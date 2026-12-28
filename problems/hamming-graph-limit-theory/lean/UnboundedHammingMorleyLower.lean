import UnboundedHammingRankCells

namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical BigOperators
noncomputable section
universe u v w
variable {F : VariableFrame.{u,v,w}}
local instance : Language.graph.Structure (VarVertex F) := (varHamming F).structure

/-- Inside a fixed sphere, the distance to a one-coordinate
neighbor of zero detects precisely whether that coordinate is zero. -/
theorem varSphere_nonzero_iff {c : F.dirs.C} {x : VarVertex F} {R : ℕ}
    (hc : x.comp=c) (hR : x.support.card=R) {d : F.dirs.D}
    (hd : d∈F.dirs.allowed c) (v : F.alphabet d) :
    x.coord d≠none ↔ ¬graphDistEq (varHamming F) (R+1) x (varNeighbor c d v hd) := by
  rw [graphDistEq_var_iff]
  change x.coord d≠none ↔ ¬(x.comp=c ∧ varDist x (varNeighbor c d v hd)=R+1)
  rw [hc,varNeighbor_distance]
  simp only [eq_self,true_and]
  by_cases hx : x.coord d=none
  · have hi : d∉x.support := fun h => ((x.mem_support _).mp h) hx
    rw [Finset.erase_eq_of_notMem hi,hR,hx]
    simp
  · have hi : d∈x.support := (x.mem_support _).mpr hx
    rw [Finset.card_erase_of_mem hi,hR]
    have hp : 0<R := hR ▸ Finset.card_pos.mpr ⟨d,hi⟩
    by_cases he : x.coord d=some v
    · simp [he]
    · rw [ite_eq_right he]
      exact iff_of_true hx (by omega)

/-- A distance one less than the radius detects one particular
nonzero symbol at the given direction. -/
theorem varSphere_symbol_iff {c : F.dirs.C} {x : VarVertex F} {R : ℕ}
    (hc : x.comp=c) (hR : x.support.card=R) (hRp : 0<R) {d : F.dirs.D}
    (hd : d∈F.dirs.allowed c) (v : F.alphabet d) :
    x.coord d=some v ↔ graphDistEq (varHamming F) (R-1) x (varNeighbor c d v hd) := by
  rw [graphDistEq_var_iff]
  change x.coord d=some v ↔ x.comp=c ∧ varDist x (varNeighbor c d v hd)=R-1
  rw [hc,varNeighbor_distance]
  simp only [eq_self,true_and]
  by_cases hx : x.coord d=none
  · have hi : d∉x.support := fun h => ((x.mem_support _).mp h) hx
    rw [Finset.erase_eq_of_notMem hi,hR,hx]
    simp; omega
  · have hi : d∈x.support := (x.mem_support _).mpr hx
    rw [Finset.card_erase_of_mem hi,hR]
    by_cases he : x.coord d=some v
    · simp [he]
    · rw [ite_eq_right he]
      exact iff_of_false he (by omega)

/-- If a cell fixes a finite sequence of directions to zero except
for one new nonzero free coordinate, it lies in the original unmarked
cell and has exactly one fewer anonymous direction. -/
theorem varCell_unmark_sequence {c : F.dirs.C} {S : Finset F.dirs.D}
    {b : ∀ d, Option (F.alphabet d)} {k : ℕ}
    (d : ℕ→F.dirs.D) (hdinj : Injective d) (hdS : ∀ i,d i∉S) (i : ℕ)
    (x : VarVertex F)
    (hx : x∈varCell c (S∪(Finset.range (i+1)).image d) {d i}
      (fun e => if e∈S then b e else none) k) :
    x∈varCell c S ∅ b (k+1) ∧ x.coord (d i)≠none ∧ ∀ j < i,x.coord (d j)=none := by
  let T := S∪(Finset.range (i+1)).image d
  have hiT : d i∈T := Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
  have hdi : x.coord (d i)≠none := hx.2.2.1 _ (Finset.mem_singleton_self _)
  have hfix (e : F.dirs.D) (he : e∈S) : x.coord e=b e := by
    have hen : e∉({d i}:Finset F.dirs.D) := by
      intro h; exact hdS i ((Finset.mem_singleton.mp h) ▸ he)
    have h := hx.2.1 e (Finset.mem_union_left _ he) hen
    simpa [he] using h
  have hzero (j : ℕ) (hj : j < i) : x.coord (d j)=none := by
    have hjT : d j∈T := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
    have hjN : d j∉({d i}:Finset F.dirs.D) := fun he =>
      (Nat.ne_of_lt hj) (hdinj (Finset.mem_singleton.mp he))
    simpa [hdS j] using hx.2.1 _ hjT hjN
  have hEq : varAnonSupp (↑S : Set F.dirs.D) x=
      insert (d i) (varAnonSupp (↑T : Set F.dirs.D) x) := by
    ext e
    rw [mem_varAnonSupp,Finset.mem_insert,mem_varAnonSupp]
    constructor
    · rintro ⟨hs,hns⟩
      by_cases he : e=d i
      · exact Or.inl he
      · right
        refine ⟨hs,?_⟩
        intro ht
        rcases Finset.mem_union.mp ht with ht|ht
        · exact hns ht
        · obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp ht
          have hj' := Finset.mem_range.mp hj
          have hjne : j≠i := fun h => he (h ▸ hej).symm
          exact (x.mem_support _).mp hs (hej ▸ hzero j (by omega))
    · rintro (rfl|⟨hs,hnT⟩)
      · exact ⟨(x.mem_support _).mpr hdi,hdS i⟩
      · exact ⟨hs,fun h => hnT (Finset.mem_union_left _ h)⟩
  refine ⟨⟨hx.1,fun e he _ => hfix e he,by simp,?_⟩,hdi,hzero⟩
  rw [hEq,Finset.card_insert_of_notMem (fun h => (mem_varAnonSupp.mp h).2 hiT),hx.2.2.2]

theorem varRankDef_finite_union {ι : Type*} (s : Finset ι)
    (D : ι→Set (VarVertex F)) (hD : ∀ i, ModelUnaryDef (D i)) :
    ModelUnaryDef (⋃ i∈s,D i) := by
  induction s using Finset.induction_on with
  | empty => simpa using modelRankDef_compl (modelRankDef_univ (M:=VarVertex F))
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    have h := modelRankDef_compl (modelRankDef_inter (modelRankDef_compl (hD i)) (modelRankDef_compl ih))
    simpa [compl_inter] using h

/-- Lower Morley rank: marking a fresh direction costs one unit;
fixing a previously marked free symbol costs another unit. -/
theorem varCell_lower
    (hD : ∀ c, (F.dirs.allowed c).Infinite)
    (hA : ∀ d, Infinite (F.alphabet d)) (m : ℕ) (c : F.dirs.C)
    (S L : Finset F.dirs.D) (b : ∀ d, Option (F.alphabet d)) (k : ℕ)
    (hS : ∀ d∈S,d∈F.dirs.allowed c) (hLS : L⊆S)
    (hm : 2*k+L.card=m) : ModelMRge m (varCell c S L b k) := by
  induction m generalizing S L b k with
  | zero =>
    obtain ⟨x,hx,_⟩ := varCell_generic_exists hD hA c S L b k hS hLS ∅
    exact ⟨x,hx⟩
  | succ m ih =>
    by_cases hL : L.Nonempty
    · obtain ⟨d,hd⟩ := hL
      let _ : Infinite (F.alphabet d) := hA d
      let e := Infinite.natEmbedding (F.alphabet d)
      let R := varCellRadius S L b k
      have hRp : 0<R := by
        have hpos := Finset.card_pos.mpr ⟨d,hd⟩
        unfold R varCellRadius
        omega
      let C (i : ℕ) : Set (VarVertex F) :=
        {x | graphDistEq (varHamming F) (R-1) x (varNeighbor c d (e i) (hS d (hLS hd)))}
      have hwt : 2*k+(L.erase d).card=m := by
        rw [Finset.card_erase_of_mem hd]
        have hpos := Finset.card_pos.mpr ⟨d,hd⟩
        omega
      refine ⟨C,fun i => varDist_definable _ _,?_,?_⟩
      · intro i j hij
        rw [Set.disjoint_left]
        intro x hx hy
        have hxv := (varSphere_symbol_iff hx.1.1 (varCell_has_radius hLS hx.1) hRp
          (hS d (hLS hd)) (e i)).mpr hx.2
        have hyv := (varSphere_symbol_iff hy.1.1 (varCell_has_radius hLS hy.1) hRp
          (hS d (hLS hd)) (e j)).mpr hy.2
        exact hij (e.injective (Option.some.inj (hxv.symm.trans hyv)))
      · intro i
        have hr := ih S (L.erase d) (Function.update b d (some (e i))) k hS
          (fun _ h => hLS (Finset.mem_of_mem_erase h)) hwt
        apply hr.mono
        intro x hx
        obtain ⟨hy,he⟩ := varCell_unfix hd (hLS hd) (Option.some_ne_none _) hx
        exact ⟨hy,(varSphere_symbol_iff hy.1 (varCell_has_radius hLS hy) hRp
          (hS d (hLS hd)) (e i)).mp he⟩
    · have hLE : L=∅ := Finset.not_nonempty_iff_eq_empty.mp hL
      subst L
      have hk : 0<k := by simp at hm; omega
      let W := F.dirs.allowed c \ (↑S : Set F.dirs.D)
      have hW : W.Infinite := (hD c).sdiff S.finite_toSet
      let e := hW.natEmbedding W
      let d (i : ℕ) := (e i).val
      have hdA (i : ℕ) : d i∈F.dirs.allowed c := (e i).2.1
      have hdS (i : ℕ) : d i∉S := (e i).2.2
      have hdinj : Injective d := Subtype.val_injective.comp e.injective
      let v (i : ℕ) : F.alphabet (d i) := @Classical.choice _ (hA _).nonempty
      let R := varCellRadius S ∅ b k
      let C (i : ℕ) : Set (VarVertex F) :=
        {x | ¬graphDistEq (varHamming F) (R+1) x (varNeighbor c (d i) (v i) (hdA i))}
      have hC (i : ℕ) : ModelUnaryDef (C i) :=
        modelRankDef_compl (varDist_definable _ _)
      let E (i : ℕ) := C i \ ⋃ j∈Finset.range i,C j
      have hwt (i : ℕ) : 2*(k-1)+({d i}:Finset F.dirs.D).card=m := by
        simp at hm ⊢
        omega
      refine ⟨E,fun i => modelRankDef_inter (hC i)
        (modelRankDef_compl (varRankDef_finite_union _ _ hC)),?_,?_⟩
      · intro i j hij
        rw [Set.disjoint_left]
        intro x hx hy
        rcases lt_or_gt_of_ne hij with hlt|hlt
        · exact hy.2.2 (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
            ⟨Finset.mem_range.mpr hlt,hx.2.1⟩⟩)
        · exact hx.2.2 (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr
            ⟨Finset.mem_range.mpr hlt,hy.2.1⟩⟩)
      · intro i
        let T := S∪(Finset.range (i+1)).image d
        have hT : ∀ j∈T,j∈F.dirs.allowed c := by
          intro j hj
          rcases Finset.mem_union.mp hj with hj|hj
          · exact hS j hj
          · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
            exact hdA l
        have hiT : d i∈T := Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
        have hL' : ({d i}:Finset F.dirs.D)⊆T := by
          intro j hj; rw [Finset.mem_singleton.mp hj]; exact hiT
        let b' (j : F.dirs.D) := if j∈S then b j else none
        have hr := ih T {d i} b' (k-1) hT hL' (hwt i)
        apply hr.mono
        intro x hx
        obtain ⟨hy,hne,hzero⟩ := varCell_unmark_sequence d hdinj hdS i x hx
        have he : k-1+1=k := by omega
        rw [he] at hy
        refine ⟨hy,(varSphere_nonzero_iff hy.1 (varCell_has_radius hLS hy) (hdA i) (v i)).mp hne,?_⟩
        intro h
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
        obtain ⟨hj',hh⟩ := Set.mem_iUnion.mp hj
        exact ((varSphere_nonzero_iff hy.1 (varCell_has_radius hLS hy) (hdA j) (v j)).mpr hh)
          (hzero j (Finset.mem_range.mp hj'))

#print axioms varCell_lower
end
end HammingLimit
