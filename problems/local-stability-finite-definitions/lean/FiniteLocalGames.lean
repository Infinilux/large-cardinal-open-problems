import RankedClopens

/-!
Finite games for the ranked clopen incidence structure. The rank threshold
is decreased at each move. No elementarity assumption is made.
-/

namespace LocalStability

open Set Function
noncomputable section

def Cell {I : Type*} (cs : I → Column) (b : I → Bool) : Set K :=
  {x | ∀ i, x∈(cs i).val ↔ b i = true}

def pattern {I : Type*} (cs : I → Column) (x : K) : I → Bool := by
  classical
  exact fun i => decide (x ∈ (cs i).val)

lemma mem_cell_pattern {I : Type*} (cs : I → Column) (x : K) : x∈Cell cs (pattern cs x) := by
  intro i
  simp [pattern]

lemma pattern_eq_of_mem {I : Type*} {cs : I → Column} {b : I → Bool} {x : K}
    (h : x∈Cell cs b) : pattern cs x=b := by
  funext i
  specialize h i
  cases hb : b i <;> simp [pattern,hb] at h ⊢ <;> exact h

lemma cell_col {I : Type*} [Fintype I] (cs : I → Column) (b : I → Bool) : IsColumn (Cell cs b) := by
  classical
  let C : I → Set K := fun i => if b i then (cs i).val else (cs i).valᶜ
  have h : Cell cs b = ⋂ i, C i := by
    ext x
    change (∀ i, x∈(cs i).val ↔ b i=true) ↔ _
    rw [mem_iInter]
    simp only [C]
    constructor <;> intro h i <;> specialize h i <;> cases hb : b i <;> simpa [hb] using h
  rw [h]
  simpa only [Finset.mem_univ,iInter_true] using
    col_iInter_finset (Finset.univ : Finset I) C
      (fun i _ => by unfold C; split; exact (cs i).property; exact col_compl (cs i).property)

def extend {I : Type*} {α : Type*} (f : I→α) (x : α) : Option I→α
  | none => x
  | some i => f i

lemma extend_injective {I α : Type*} {f : I→α} {x : α} (hf : Injective f)
    (hx : x∉range f) : Injective (extend f x) := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact False.elim (hx ⟨_,h.symm⟩)
  · exact False.elim (hx ⟨_,h⟩)
  · congr
    exact hf h

lemma extend_cell {I : Type*} (cs : I→Column) (c : Column) (p : Option I→Bool) :
    Cell (extend cs c) p =
      if p none then Cell cs (fun i => p (some i)) ∩ c.val
      else Cell cs (fun i => p (some i)) \ c.val := by
  ext x
  change (∀ i, x∈(extend cs c i).val ↔ p i=true) ↔ _
  cases h : p none
  · simp only [Bool.false_eq_true,ite_false,mem_sdiff]
    exact ⟨fun hx => ⟨fun i => hx (some i),fun hm => Bool.false_ne_true (h.symm.trans ((hx none).1 hm))⟩,
      fun hx i => by cases i with | none => simpa [extend,h] using hx.2
                                  | some i => exact hx.1 i⟩
  · simp only [ite_true,mem_inter_iff]
    exact ⟨fun hx => ⟨fun i => hx (some i),(hx none).2 h⟩,
      fun hx i => by cases i with | none => simpa [extend,h] using hx.2
                                  | some i => exact hx.1 i⟩

/-- Each selected coordinate is paired bijectively; the number of
selected coordinates is finite. The selected ordinary vertices have
rank agreement truncated at the remaining round number. -/
structure Position (I J : Type) where
  c : I → Column
  d : I → Column
  a : J → K
  b : J → K

def Good {I J : Type} (r : ℕ) (p : Position I J) : Prop :=
  Injective p.c ∧ Injective p.d ∧ Injective p.a ∧ Injective p.b ∧
  (∀ j i, p.a j∈(p.c i).val ↔ p.b j∈(p.d i).val) ∧
  (∀ j, RankMatch r (p.a j) (p.b j)) ∧
  ∀ s, CellMatch r (Cell p.c s) (Cell p.d s)

lemma Good.symm {I J} {r} {p : Position I J} (h : Good r p) :
    Good r ⟨p.d,p.c,p.b,p.a⟩ :=
  ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,fun j i => (h.2.2.2.2.1 j i).symm,
    fun j => rankMatch_symm (h.2.2.2.2.2.1 j),fun s => cellMatch_symm (h.2.2.2.2.2.2 s)⟩

lemma Good.mono {I J} {r s : ℕ} {p : Position I J} (hs : s≤r) (h : Good r p) :
    Good s p :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
    fun j => rankMatch_mono hs (h.2.2.2.2.2.1 j),fun t => cellMatch_mono hs (h.2.2.2.2.2.2 t)⟩

lemma Good.point_cell {I J} {r} {p : Position I J} (h : Good r p) (j : J) (s : I→Bool) :
    p.a j ∈ Cell p.c s ↔ p.b j ∈ Cell p.d s := by
  change (∀ i, p.a j∈(p.c i).val ↔ s i=true) ↔ ∀ i, p.b j∈(p.d i).val ↔ s i=true
  exact ⟨fun h' i => (h.2.2.2.2.1 j i).symm.trans (h' i),
    fun h' i => (h.2.2.2.2.1 j i).trans (h' i)⟩

lemma rank_eq_of_left_small {r : ℕ} {x y : K} (h : RankMatch r x y) (hx : rk x<r) :
    rk x=rk y := h.resolve_right (fun hh => (not_le_of_gt hx) hh.1)

lemma rank_eq_of_right_small {r : ℕ} {x y : K} (h : RankMatch r x y) (hy : rk y<r) :
    rk x=rk y := (rank_eq_of_left_small (rankMatch_symm h) hy).symm

/-- Finite prescribed target points arising from a set of source points
satisfy the exact cardinal constraints needed in the local cut lemma. -/
def selected {I J : Type} [Fintype J] (p : Position I J) (L : Set K) : Finset K := by
  classical
  exact (Finset.univ.filter fun j => p.a j∈L).image p.b

lemma mem_selected {I J : Type} [Fintype J] (p : Position I J) (L : Set K) (y : K) :
    y∈selected p L ↔ ∃ j, p.a j∈L ∧ p.b j=y := by
  classical
  simp [selected]

private lemma assigned_image {I J : Type} [Fintype J] {r} {p : Position I J}
    (hg : Good r p) (L : Set K) (hLcol : IsColumn L) :
    Assigned r L (selected p L) := by
  classical
  let S := Finset.univ.filter fun j => p.a j∈L
  change Assigned r L (S.image p.b)
  refine ⟨?_,?_,?_⟩
  · intro he; simp [S,he]
  · intro h hh hL y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hy
    have hja : p.a j∈L := (Finset.mem_filter.1 hj).2
    have hja' := hL _ hja
    have he := rank_eq_of_left_small (hg.2.2.2.2.2.1 j)
      (hja'.trans_lt (WithTop.coe_lt_coe.2 hh))
    exact he ▸ hja'
  · intro h hh hm
    let T := S.filter fun j => rk (p.a j)=h
    have hEq : ((S.image p.b).filter fun y => rk y=h) = T.image p.b := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨⟨j,hj,rfl⟩,hr⟩
        have he := rank_eq_of_right_small (hg.2.2.2.2.2.1 j)
          (hr.symm ▸ WithTop.coe_lt_coe.2 hh)
        exact ⟨j,Finset.mem_filter.2 ⟨hj,he.trans hr⟩,rfl⟩
      · rintro ⟨j,hj,rfl⟩
        obtain ⟨hj,hr⟩ := Finset.mem_filter.1 hj
        have he := rank_eq_of_left_small (hg.2.2.2.2.2.1 j)
          (hr.symm ▸ WithTop.coe_lt_coe.2 hh)
        exact ⟨⟨j,hj,rfl⟩,he.symm.trans hr⟩
    change ((S.image p.b).filter fun y => rk y=h).card≤_
    rw [hEq,Finset.card_image_of_injective _ hg.2.2.2.1,
      ← Finset.card_image_of_injective T hg.2.2.1,← Set.ncard_coe_finset]
    -- The maximum-rank subset is finite when L is a column. In our
    -- uses below L always is, so this lemma receives that hypothesis.
    apply Set.ncard_le_ncard _ (finite_maxRank hLcol hm)
    rintro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hx
    exact ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2,(Finset.mem_filter.1 hj).2⟩

lemma Good.column_new {I J : Type} [Fintype I] [Fintype J] {r : ℕ}
    {p : Position I J} (hg : Good (r+1) p) (c : Column) (hc : c∉range p.c) :
    ∃ d : Column, Good r ⟨extend p.c c,extend p.d d,p.a,p.b⟩ := by
  classical
  let L := fun s : I→Bool => Cell p.c s ∩ c.val
  let R := fun s : I→Bool => Cell p.c s \ c.val
  have hLR : ∀ s, L s ∪ R s = Cell p.c s := by
    intro s; exact inter_union_sdiff _ _
  have hsplit : ∀ s, SplitResult r (L s) (R s) (Cell p.d s)
      (selected p (L s)) (selected p (R s)) := by
    intro s
    have hLc := col_inter (cell_col p.c s) c.property
    have hRc := col_diff (cell_col p.c s) c.property
    refine split_cell (cell_col p.d s) hLc hRc (hg.2.2.2.2.2.2 s) (hLR s) ?_ _ _ ?_ ?_ ?_
      (assigned_image hg _ hLc) (assigned_image hg _ hRc)
    · exact disjoint_left.2 fun x hx hy => hy.2 hx.2
    · rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨j,hj,hjy⟩ := (mem_selected _ _ _).1 hy
      obtain ⟨k,hk,hky⟩ := (mem_selected _ _ _).1 hy'
      have he := hg.2.2.2.1 (hjy.trans hky.symm)
      subst k
      exact hk.2 hj.2
    · intro y hy
      obtain ⟨j,hj,rfl⟩ := (mem_selected _ _ _).1 hy
      exact (hg.point_cell j s).1 hj.1
    · intro y hy
      obtain ⟨j,hj,rfl⟩ := (mem_selected _ _ _).1 hy
      exact (hg.point_cell j s).1 hj.1
  choose C hC using hsplit
  let D := ⋃ s, C s
  have hDc : IsColumn D := by
    simpa only [D,Finset.mem_univ,iUnion_true] using
      col_iUnion_finset (Finset.univ : Finset (I→Bool)) C (fun s _ => (hC s).1)
  have hloc : ∀ s x, x∈Cell p.d s → (x∈D ↔ x∈C s) := by
    intro s x hx
    constructor
    · intro hxD
      obtain ⟨s',hs'⟩ := mem_iUnion.1 hxD
      have hs := pattern_eq_of_mem hx
      have hs'' := pattern_eq_of_mem ((hC s').2.1 hs')
      exact (hs''.symm.trans hs) ▸ hs'
    · exact fun h => mem_iUnion.2 ⟨s,h⟩
  have hDI : ∀ s, Cell p.d s ∩ D = C s := by
    intro s
    ext x
    exact ⟨fun h => (hloc s x h.1).1 h.2,fun h => ⟨(hC s).2.1 h,mem_iUnion.2 ⟨s,h⟩⟩⟩
  have hDD : ∀ s, Cell p.d s \ D = Cell p.d s \ C s := by
    intro s
    ext x
    exact ⟨fun h => ⟨h.1,fun hm => h.2 ((hloc s x h.1).2 hm)⟩,
      fun h => ⟨h.1,fun hm => h.2 ((hloc s x h.1).1 hm)⟩⟩
  let d : Column := ⟨D,hDc⟩
  have hd : d∉range p.d := by
    rintro ⟨i,hi⟩
    apply hc
    refine ⟨i,Subtype.ext ?_⟩
    ext x
    let s := pattern p.c x
    have hx := mem_cell_pattern p.c x
    have hmem : x∈(p.c i).val ↔ s i=true := hx i
    have hde : (p.d i).val = D := congrArg Subtype.val hi
    constructor
    · intro hxi
      by_contra hxC
      have hxR : x∈R s := ⟨hx,hxC⟩
      have hn : R s ≠ ∅ := nonempty_iff_ne_empty.1 ⟨x,hxR⟩
      have hm := (hC s).2.2.2.2.2
      have hn' := fun he => hn ((cellMatch_empty hm).2 he)
      obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.2 hn'
      have hyi := hy.1 i
      have hyD : y∈D := hde ▸ hyi.2 (hmem.1 hxi)
      exact hy.2 ((hloc s y hy.1).1 hyD)
    · intro hxC
      by_contra hxi
      have hxL : x∈L s := ⟨hx,hxC⟩
      have hn : L s ≠ ∅ := nonempty_iff_ne_empty.1 ⟨x,hxL⟩
      have hm := (hC s).2.2.2.2.1
      have hn' := fun he => hn ((cellMatch_empty hm).2 he)
      obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.2 hn'
      have hyB := (hC s).2.1 hy
      have hyD : y∈D := mem_iUnion.2 ⟨s,hy⟩
      exact hxi (hmem.2 ((hyB i).1 (hde.symm ▸ hyD)))
  refine ⟨d,extend_injective hg.1 hc,extend_injective hg.2.1 hd,hg.2.2.1,hg.2.2.2.1,?_,
    fun j => rankMatch_mono (Nat.le_succ r) (hg.2.2.2.2.2.1 j),?_⟩
  · intro j i
    cases i with
    | some i => exact hg.2.2.2.2.1 j i
    | none =>
      let s := pattern p.c (p.a j)
      have hj := mem_cell_pattern p.c (p.a j)
      have hj' := (hg.point_cell j s).1 hj
      change p.a j∈c.val ↔ p.b j∈D
      rw [hloc s _ hj']
      constructor
      · intro h
        exact (hC s).2.2.1 _ ((mem_selected _ _ _).2 ⟨j,⟨hj,h⟩,rfl⟩)
      · intro h
        by_contra hn
        exact (hC s).2.2.2.1 _ ((mem_selected _ _ _).2 ⟨j,⟨hj,hn⟩,rfl⟩) h
  · intro s
    rw [extend_cell,extend_cell]
    let t := fun i => s (some i)
    cases h : s none
    · simp only [Bool.false_eq_true,ite_false]
      change CellMatch r (R t) (Cell p.d t \ D)
      rw [hDD]
      exact (hC t).2.2.2.2.2
    · simp only [ite_true]
      change CellMatch r (L t) (Cell p.d t ∩ D)
      rw [hDI]
      exact (hC t).2.2.2.2.1

private lemma top_point_fresh {I J : Type} [Fintype J] {r h : ℕ}
    {p : Position I J} (hg : Good (r+1) p) (hh : h<r+1)
    (s : I→Bool) (ha : MaxRank (Cell p.c s) h) (_hb : MaxRank (Cell p.d s) h)
    (hAc : IsColumn (Cell p.c s)) (_hBc : IsColumn (Cell p.d s))
    (hcnt : (rankSet (Cell p.c s) h).ncard=(rankSet (Cell p.d s) h).ncard)
    {x : K} (hx : x∈Cell p.c s) (hrx : rk x=h) (hxf : x∉range p.a) :
    ∃ y ∈ Cell p.d s, rk y=h ∧ y∉range p.b := by
  classical
  let A := Cell p.c s
  let B := Cell p.d s
  let T := Finset.univ.filter (fun j => p.a j∈A ∧ rk (p.a j)=h)
  let E := T.image p.a
  let F := T.image p.b
  have hEsub : (↑E : Set K) ⊆ rankSet A h := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 hj).2
  have hFsub : (↑F : Set K) ⊆ rankSet B h := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨h1,h2⟩ := (Finset.mem_filter.1 hj).2
    have he := rank_eq_of_left_small (hg.2.2.2.2.2.1 j) (h2.symm ▸ WithTop.coe_lt_coe.2 hh)
    exact ⟨(hg.point_cell j s).1 h1,he.symm.trans h2⟩
  have hEss : (↑E : Set K) ⊂ rankSet A h := by
    apply ssubset_iff_subset_ne.2
    refine ⟨hEsub,?_⟩
    intro he
    have hxE : x∈E := by
      change x∈(↑E : Set K)
      rw [he]
      exact ⟨hx,hrx⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.1 hxE
    exact hxf ⟨j,hj⟩
  have hcardE : E.card < (rankSet A h).ncard := by
    rw [← ncard_coe_finset]
    exact Set.ncard_lt_ncard hEss (finite_maxRank hAc ha)
  have hcardF : F.card < (rankSet B h).ncard := by
    rw [← hcnt,show F.card=E.card by simp [F,E,Finset.card_image_of_injective _ hg.2.2.1,
      Finset.card_image_of_injective _ hg.2.2.2.1]]
    exact hcardE
  have hyF : ∃ y∈rankSet B h, y∉F := by
    by_contra hn
    push Not at hn
    have hsub : rankSet B h⊆ (↑F : Set K) := hn
    have hh := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [ncard_coe_finset] at hh
    omega
  obtain ⟨y,hy,hyF⟩ := hyF
  refine ⟨y,hy.1,hy.2,?_⟩
  rintro ⟨j,rfl⟩
  have he := rank_eq_of_right_small (hg.2.2.2.2.2.1 j) (hy.2.symm ▸ WithTop.coe_lt_coe.2 hh)
  exact hyF (Finset.mem_image.2 ⟨j,Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (hg.point_cell j s).2 hy.1,he.trans hy.2⟩,rfl⟩)

lemma Good.point_new {I J : Type} [Fintype I] [Fintype J] {r : ℕ}
    {p : Position I J} (hg : Good (r+1) p) (x : K) (hxf : x∉range p.a) :
    ∃ y : K, y≠topPoint ∧ Good r ⟨p.c,p.d,extend p.a x,extend p.b y⟩ := by
  classical
  let s := pattern p.c x
  let A := Cell p.c s
  let B := Cell p.d s
  have hx : x∈A := mem_cell_pattern _ _
  have hAc : IsColumn A := cell_col _ _
  have hBc : IsColumn B := cell_col _ _
  have hM := hg.2.2.2.2.2.2 s
  have hY : ∃ y∈B, y∉range p.b ∧ y≠topPoint ∧ RankMatch r x y := by
    rcases hM with ⟨ha,_⟩ | ⟨h,hh,ha,hb,hcnt⟩ | ⟨ha,hb⟩
    · exact False.elim (by change x∈Cell p.c s at hx; rw [ha] at hx; exact hx)
    · have hxr : rk x≤h := ha.1 x hx
      by_cases he : rk x=h
      · obtain ⟨y,hy,hyr,hyf⟩ := top_point_fresh hg hh s ha hb hAc hBc hcnt hx he hxf
        exact ⟨y,hy,hyf,fun hm => by simp [hm] at hyr,Or.inl (he.trans hyr.symm)⟩
      · have hlt : rk x<h := lt_of_le_of_ne hxr he
        obtain ⟨z,hz,hrz⟩ := hb.2
        cases hxx : rk x with
        | top => simp [hxx] at hlt
        | coe k =>
          obtain ⟨y,hy,hyr,hyf⟩ := col_fresh_rank hBc hz
            (by rw [hrz]; exact hxx ▸ hlt) (Finset.univ.image p.b)
          refine ⟨y,hy,?_,fun hm => by simp [hm] at hyr,Or.inl (hxx.trans hyr.symm)⟩
          rintro ⟨j,rfl⟩
          exact hyf (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · obtain ⟨z,hz,hrz⟩ := hb
      cases hxx : rk x with
      | top =>
        obtain ⟨y,hy,hyr,hyf⟩ := col_fresh_rank hBc hz
          ((WithTop.coe_lt_coe.2 (Nat.lt_succ_self r)).trans_le hrz) (Finset.univ.image p.b)
        refine ⟨y,hy,?_,fun hm => by simp [hm] at hyr,Or.inr ⟨by simp [hxx],hyr.symm ▸ le_rfl⟩⟩
        rintro ⟨j,rfl⟩
        exact hyf (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      | coe k =>
        let t := min k r
        have ht : (t : WithTop ℕ)<rk z :=
          (WithTop.coe_lt_coe.2 ((min_le_right k r).trans_lt (Nat.lt_succ_self r))).trans_le hrz
        obtain ⟨y,hy,hyr,hyf⟩ := col_fresh_rank hBc hz ht (Finset.univ.image p.b)
        refine ⟨y,hy,?_,fun hm => by simp [hm] at hyr,?_⟩
        · rintro ⟨j,rfl⟩
          exact hyf (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        · by_cases hkr : k≤r
          · exact Or.inl (by rw [hxx,hyr]; simp [t,min_eq_left hkr])
          · exact Or.inr ⟨hxx.symm ▸ WithTop.coe_le_coe.2 (le_of_not_ge hkr),
              by rw [hyr]; simp [t,min_eq_right (le_of_not_ge hkr)]⟩
  obtain ⟨y,hy,hyf,hyne,hyr⟩ := hY
  refine ⟨y,hyne,hg.1,hg.2.1,extend_injective hg.2.2.1 hxf,
    extend_injective hg.2.2.2.1 hyf,?_,?_,
    fun s' => cellMatch_mono (Nat.le_succ r) (hg.2.2.2.2.2.2 s')⟩
  · intro j i
    cases j with
    | some j => exact hg.2.2.2.2.1 j i
    | none => exact (hx i).trans (hy i).symm
  · intro j
    cases j with
    | some j => exact rankMatch_mono (Nat.le_succ r) (hg.2.2.2.2.2.1 j)
    | none => exact hyr

end
end LocalStability
