import FixedDimensionLimit

/-!
Reconstruction of an arbitrary model of the fixed-dimension limit:
its root-neighbour classes give the possibly different infinite
alphabets, and the finite profiles recover the full Cartesian product.
-/
namespace HammingLimit
open Set Function Finsupp FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} (H : SimpleGraph V)

structure DimensionLayout (d : ℕ) : Prop where
  dir_trans : ∀ o a b c, H.Adj o a → H.Adj o b → H.Adj o c →
    DirEq H a b → DirEq H b c → DirEq H a c
  many_symbols : ∀ o a, H.Adj o a → ∀ n, ∃ p : Fin n→V, Injective p ∧
    ∀ i, H.Adj o (p i) ∧ DirEq H (p i) a
  dirs_lower : ∀ o, ∃ p : Fin d→V, Transversal H o p
  dirs_upper : ∀ o, ¬∃ p : Fin (d+1)→V, Transversal H o p
  diameter : ∀ x y, graphClose H d x y
  profile_enum : ∀ o x r, graphDistEq H r o x →
    ∃ p : Fin r→V, Transversal H o p ∧ EnumProfile H o x p
  transversal_realized : ∀ o r (p : Fin r→V), Transversal H o p →
    ∃ x, graphDistEq H r o x ∧ EnumProfile H o x p
  profile_identifies : ∀ o x y r, graphDistEq H r o x → graphDistEq H r o y →
    (∀ a, Profile H r o x a ↔ Profile H r o y a) → x=y
  profile_adj : ∀ o x y r s, graphDistEq H r o x → graphDistEq H s o y →
    (H.Adj x y ↔ ProfileAdj H r s o x y)

def distinctClassForm {n m : ℕ} (o a : Fin n) (p : Fin m→Fin n) : GFormula n :=
  allFin (fun i => allFin (fun j => if i=j then ⊤ else (eqForm (p i) (p j)).not)) ⊓
    allFin (fun i => adjForm o (p i) ⊓ dirForm (p i) a)

theorem sat_distinctClassForm {n m : ℕ} (o a : Fin n) (p : Fin m→Fin n) (v : Fin n→V) :
    sat H (distinctClassForm o a p) v ↔
      Injective (v ∘ p) ∧ ∀ i, H.Adj (v o) ((v ∘ p) i) ∧ DirEq H ((v ∘ p) i) (v a) := by
  simp only [distinctClassForm,sat_and,sat_allFin,sat_adjForm,sat_dirForm,Function.comp_apply]
  apply and_congr_left'
  constructor
  · intro h i j hij
    by_contra! hne
    exact (sat_not H _ v).mp (by simpa only [hne,ite_false] using h i j) (by simpa using hij)
  · intro h i j
    by_cases he : i=j
    · have hc : sat H (⊤:GFormula n) v :=
        (@BoundedFormula.realize_top Language.graph V H.structure Empty n Empty.elim v).mpr trivial
      simpa only [he,ite_true] using hc
    · simp only [he,ite_false,sat_not,sat_eqForm]
      exact fun heq => he (h heq)

def manySymbolsAxiom (n : ℕ) : GFormula 2 := (adjForm 0 1).imp
  (exLast 2 n (distinctClassForm (Fin.castAdd n 0) (Fin.castAdd n 1) (Fin.natAdd 2)))

theorem sat_manySymbolsAxiom (n : ℕ) (v : Fin 2→V) :
    sat H (manySymbolsAxiom n) v ↔ H.Adj (v 0) (v 1) →
      ∃ p : Fin n→V, Injective p ∧ ∀ i, H.Adj (v 0) (p i) ∧ DirEq H (p i) (v 1) := by
  simp [manySymbolsAxiom,sat_exLast,sat_distinctClassForm,Function.comp_def]

theorem dimensionLayout_transfer {W : Type v} (J : SimpleGraph W) {d : ℕ}
    (h : SameTheory H J) (hj : DimensionLayout J d) : DimensionLayout H d := by
  constructor
  · let φ : GFormula 4 := (adjForm 0 1).imp ((adjForm 0 2).imp
      ((adjForm 0 3).imp ((dirForm 1 2).imp ((dirForm 2 3).imp (dirForm 1 3)))))
    have hJ (v : Fin 4→W) : sat J φ v := by
      simpa [φ] using hj.dir_trans (v 0) (v 1) (v 2) (v 3)
    have hH := (sameTheory_transfer_forall H h φ).mpr hJ
    intro o a b c
    simpa [φ] using hH ![o,a,b,c]
  · intro o a ha n
    have hJ (v : Fin 2→W) : sat J (manySymbolsAxiom n) v :=
      (sat_manySymbolsAxiom J n v).mpr (fun hh => hj.many_symbols (v 0) (v 1) hh n)
    have hH := (sameTheory_transfer_forall H h (manySymbolsAxiom n)).mpr hJ
    exact (sat_manySymbolsAxiom H n ![o,a]).mp (hH ![o,a]) ha
  · intro o
    have hH := (sameTheory_transfer_forall H h (manyDirsAxiom d)).mpr
      (fun v => (sat_manyDirsAxiom J d v).mpr (hj.dirs_lower (v 0)))
    simpa using (sat_manyDirsAxiom H d ![o]).mp (hH ![o])
  · intro o
    have hH := (sameTheory_transfer_forall H h (manyDirsAxiom (d+1)).not).mpr
      (fun v => (sat_not J _ v).mpr (fun h => hj.dirs_upper (v 0) ((sat_manyDirsAxiom J (d+1) v).mp h)))
    simpa using fun h => ((sat_not H _ ![o]).mp (hH ![o])) ((sat_manyDirsAxiom H (d+1) ![o]).mpr h)
  · intro x y
    have hH := (sameTheory_transfer_forall H h (closeForm d (0:Fin 2) 1)).mpr
      (fun v => (sat_closeForm J d (0:Fin 2) 1 v).mpr (hj.diameter (v 0) (v 1)))
    simpa using (sat_closeForm H d (0:Fin 2) 1 ![x,y]).mp (hH ![x,y])
  · intro o x r
    have hH := (sameTheory_transfer_forall H h (profileEnumAxiom r)).mpr
      (fun v => (sat_profileEnumAxiom J r v).mpr (hj.profile_enum (v 0) (v 1) r))
    simpa using (sat_profileEnumAxiom H r ![o,x]).mp (hH ![o,x])
  · intro o r p
    have hH := (sameTheory_transfer_forall H h (transversalRealizedAxiom r)).mpr
      (fun v => (sat_transversalRealizedAxiom J r v).mpr
        (hj.transversal_realized (v (Fin.castAdd r 0)) r (v ∘ Fin.natAdd 1)))
    have hvec : (Fin.append ![o] p ∘ Fin.natAdd 1)=p := by funext i; simp
    simpa [hvec] using (sat_transversalRealizedAxiom H r (Fin.append ![o] p)).mp
      (hH (Fin.append ![o] p))
  · intro o x y r
    let φ : GFormula 3 := (distanceForm r 0 1).imp ((distanceForm r 0 2).imp
      ((profileEqualForm r 0 1 2).imp (eqForm 1 2)))
    have hH := (sameTheory_transfer_forall H h φ).mpr (fun v => by
      simpa [φ] using hj.profile_identifies (v 0) (v 1) (v 2) r)
    simpa [φ] using hH ![o,x,y]
  · intro o x y r s
    let φ : GFormula 3 := (distanceForm r 0 1).imp ((distanceForm s 0 2).imp
      (iffForm (adjForm 1 2) (profileAdjForm r s 0 1 2)))
    have hH := (sameTheory_transfer_forall H h φ).mpr (fun v => by
      simpa [φ] using hj.profile_adj (v 0) (v 1) (v 2) r s)
    simpa [φ] using hH ![o,x,y]

theorem canonical_dimension_layout (d : ℕ) :
    DimensionLayout (hammingGraph ℤ (finiteFrame d)) d := by
  constructor
  · exact canonical_dir_trans
  · intro o a ha n
    obtain ⟨i,k,hi,hk,rfl⟩ := adj_neighbor_rep ha
    let p (j : Fin n) := neighborAt o i ((j.val:ℤ)+1) hi
    have hn (j : Fin n) : (j.val:ℤ)+1≠0 := by omega
    refine ⟨p,?_,fun j => ⟨neighborAt_adj _ _ _ _ (hn j),
      (neighbor_direction_iff _ _ _ _ _ _ _ (hn j) hk).mpr rfl⟩⟩
    intro j l he
    have hv := congrArg (fun x : Vertex ℤ (finiteFrame d) => (x.coord-o.coord) i) he
    change ((neighborAt o i ((j.val:ℤ)+1) hi).coord-o.coord) i =
      ((neighborAt o i ((l.val:ℤ)+1) hi).coord-o.coord) i at hv
    rw [neighborAt_diff,neighborAt_diff,Finsupp.single_eq_same,Finsupp.single_eq_same] at hv
    apply Fin.ext
    omega
  · intro o
    let p (i : Fin d) := neighborAt o i (1:ℤ) (by simp [finiteFrame])
    refine ⟨p,fun _ => neighborAt_adj _ _ _ _ (by decide),fun i j hij h => ?_⟩
    exact hij ((neighbor_direction_iff _ _ _ _ _ _ _ (by decide) (by decide)).mp h)
  · intro o ⟨p,hp⟩
    choose i k hi hk he using fun j => adj_neighbor_rep (hp.1 j)
    have hinj : Injective i := by
      intro j l h
      by_contra hn
      apply hp.2 j l hn
      rw [he j,he l]
      exact (neighbor_direction_iff _ _ _ _ _ _ _ (hk j) (hk l)).mpr h
    have hh := Fintype.card_le_of_injective i hinj
    simp only [Fintype.card_fin] at hh
    omega
  · intro x y
    apply (graphClose_hamming_iff _ _ _).mpr
    refine ⟨Subsingleton.elim _ _,?_⟩
    change (x.coord-y.coord).support.card≤d
    simpa using Finset.card_le_univ ((x.coord-y.coord).support)
  · exact canonical_profile_enum
  · exact canonical_transversal_realized
  · exact canonical_profile_identifies
  · exact canonical_profile_adj

/-- A model of the limit has the indicated finite direction count
and infinite class sizes by first-order transfer. -/
theorem dimension_layout_of_model (d : ℕ) (M : Type u)
    [Language.graph.Structure M] [M ⊨ dimensionLimitTheory d] [Nonempty M]
    (H : SimpleGraph M) (hH : H.structure=(inferInstance : Language.graph.Structure M)) :
    DimensionLayout H d := by
  let J := hammingGraph ℤ (finiteFrame d)
  have hSame : SameTheory H J := by
    intro φ
    rw [hH]
    let _ : Language.graph.Structure (Fin d→ℤ) := (ProductGraph (fun _ : Fin d => ℤ)).structure
    have hm : (Fin d→ℤ) ⊨ dimensionLimitTheory d := ⟨fun _ h => h⟩
    let _ : (Fin d→ℤ) ⊨ dimensionLimitTheory d := hm
    have hφ : M ⊨ φ ↔ (Fin d→ℤ) ⊨ φ :=
      ((dimensionLimit_complete d).realize_sentence_iff φ M).trans
        ((dimensionLimit_complete d).realize_sentence_iff φ (Fin d→ℤ)).symm
    have hJ : @Sentence.Realize Language.graph _ J.structure φ ↔
        @Sentence.Realize Language.graph _ (finiteHamming ℤ d).structure φ := by
      let _ : Language.graph.Structure (Vertex ℤ (finiteFrame d)) := J.structure
      let _ : Language.graph.Structure (Fin d→ℤ) := (finiteHamming ℤ d).structure
      exact StrongHomClass.realize_sentence (finiteHammingFOEquiv ℤ d) φ
    rw [← product_graph_finiteHamming] at hJ
    exact hφ.trans hJ.symm
  exact dimensionLayout_transfer H J hSame (canonical_dimension_layout d)

section Reconstruction
variable {d : ℕ} (h : DimensionLayout H d) (o : V)

def dimNeighbourSetoid : Setoid (Neighbour H o) where
  r a b := DirEq H a.val b.val
  iseqv := ⟨fun _ => Or.inl rfl,
    fun hr => hr.elim (fun he => Or.inl he.symm) (fun ha => Or.inr ha.symm),
    fun {a b c} hab hbc => h.dir_trans o a.1 b.1 c.1 a.2 b.2 c.2 hab hbc⟩

abbrev DimDirections := Quotient (dimNeighbourSetoid H h o)

def dimDirection (a : Neighbour H o) : DimDirections H h o :=
  Quotient.mk (dimNeighbourSetoid H h o) a

theorem dimDirection_eq_iff {a b : Neighbour H o} :
    dimDirection H h o a = dimDirection H h o b ↔ DirEq H a.1 b.1 :=
  Quotient.eq

abbrev DimClass (q : DimDirections H h o) :=
  {a : Neighbour H o // dimDirection H h o a=q}

theorem dimClass_infinite (q : DimDirections H h o) : Infinite (DimClass H h o q) := by
  by_contra! hf
  let _ : Fintype (DimClass H h o q) := Fintype.ofFinite _
  obtain ⟨a,ha⟩ := Quotient.exists_rep q
  obtain ⟨p,hp,hpa⟩ := h.many_symbols o a.val a.2 (Fintype.card (DimClass H h o q)+1)
  let f (i : Fin (Fintype.card (DimClass H h o q)+1)) : DimClass H h o q :=
    ⟨⟨p i,(hpa i).1⟩,((dimDirection_eq_iff H h o).mpr (hpa i).2).trans ha⟩
  have hinj : Injective f := fun i j he => hp (congrArg (fun b : DimClass H h o q => b.1.1) he)
  have hh := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hh
  omega

theorem dim_transversal_of_inj {n : ℕ} (f : Fin n→DimDirections H h o) (hf : Injective f) :
    ∃ p : Fin n→V, Transversal H o p := by
  choose a ha using fun i => Quotient.exists_rep (f i)
  let p (i : Fin n) : V := (a i : Neighbour H o).val
  refine ⟨p,fun i => (a i).2,fun i j hij hdir => ?_⟩
  exact hij (hf ((ha i).symm.trans (((dimDirection_eq_iff H h o).mpr hdir).trans (ha j))))

theorem dimDirections_finite : Finite (DimDirections H h o) := by
  by_contra hn
  let _ : Infinite (DimDirections H h o) := not_finite_iff_infinite.mp hn
  let e := Infinite.natEmbedding (DimDirections H h o)
  exact h.dirs_upper o (dim_transversal_of_inj H h o (e ∘ Fin.val)
    (e.injective.comp Fin.val_injective))

noncomputable instance dimDirectionsFintype : Fintype (DimDirections H h o) :=
  let _ : Finite (DimDirections H h o) := dimDirections_finite H h o
  Fintype.ofFinite _

theorem dimDirections_card : Fintype.card (DimDirections H h o)=d := by
  obtain ⟨p,hp⟩ := h.dirs_lower o
  let f (i : Fin d) := dimDirection H h o ⟨p i,hp.1 i⟩
  have hinj : Injective f := fun i j he => by
    by_contra hn
    exact hp.2 i j hn ((dimDirection_eq_iff H h o).mp he)
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hle
  have hu : Fintype.card (DimDirections H h o)≤d := by
    by_contra! hn
    let e := Fintype.equivFin (DimDirections H h o)
    let f' : Fin (d+1)→DimDirections H h o :=
      fun i => e.symm (Fin.castLE hn i)
    exact h.dirs_upper o (dim_transversal_of_inj H h o f'
      (e.symm.injective.comp (Fin.castLE_injective hn)))
  omega

def dimDirectionEquiv : Fin d ≃ DimDirections H h o :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,dimDirections_card H h o])

def dimProfileEnum (x : Rooted H o) : Fin (radius H x)→V :=
  (h.profile_enum o x.val (radius H x) (radius_spec H x)).choose

theorem dimProfileEnum_trans (x : Rooted H o) : Transversal H o (dimProfileEnum H h o x) :=
  (h.profile_enum o x.val (radius H x) (radius_spec H x)).choose_spec.1

theorem dimProfileEnum_exact (x : Rooted H o) : EnumProfile H o x.val (dimProfileEnum H h o x) :=
  (h.profile_enum o x.val (radius H x) (radius_spec H x)).choose_spec.2

def dimEnumNeighbour (x : Rooted H o) (i : Fin (radius H x)) : Neighbour H o :=
  ⟨dimProfileEnum H h o x i,(dimProfileEnum_trans H h o x).1 i⟩

def dimEnumDir (x : Rooted H o) (i : Fin (radius H x)) : DimDirections H h o :=
  dimDirection H h o (dimEnumNeighbour H h o x i)

theorem dimEnumDir_injective (x : Rooted H o) : Injective (dimEnumDir H h o x) := by
  intro i j he
  by_contra hn
  exact (dimProfileEnum_trans H h o x).2 i j hn ((dimDirection_eq_iff H h o).mp he)

theorem dimUnique_profile {x : Rooted H o} {a b : Neighbour H o}
    (hd : dimDirection H h o a=dimDirection H h o b)
    (ha : Profile H (radius H x) o x.val a.val)
    (hb : Profile H (radius H x) o x.val b.val) : a=b := by
  obtain ⟨i,hi⟩ := (dimProfileEnum_exact H h o x _).mp ha
  obtain ⟨j,hj⟩ := (dimProfileEnum_exact H h o x _).mp hb
  have hi' : dimEnumNeighbour H h o x i=a := Subtype.ext hi
  have hj' : dimEnumNeighbour H h o x j=b := Subtype.ext hj
  have he : dimEnumDir H h o x i=dimEnumDir H h o x j := by
    unfold dimEnumDir
    rwa [hi',hj']
  have hij := dimEnumDir_injective H h o x he
  exact hi'.symm.trans (hij.symm ▸ hj')

def dimHasProfile (x : Rooted H o) (q : DimDirections H h o) : Prop :=
  ∃ a : DimClass H h o q, Profile H (radius H x) o x.val a.1.1

/-- No uniform labelling of the infinite alphabets is imposed:
each class is augmented with an independent zero symbol. -/
def dimCoord (x : Rooted H o) (q : DimDirections H h o) : Option (DimClass H h o q) :=
  if hq : dimHasProfile H h o x q then some hq.choose else none

theorem dimCoord_some_iff (x : Rooted H o) (q : DimDirections H h o) (a : DimClass H h o q) :
    dimCoord H h o x q=some a ↔ Profile H (radius H x) o x.val a.1.1 := by
  by_cases hq : dimHasProfile H h o x q
  · rw [dimCoord,dite_eq_left hq]
    constructor
    · intro he
      exact Option.some.inj he ▸ hq.choose_spec
    · intro ha
      have he : hq.choose.1=a.1 := dimUnique_profile H h o
        (hq.choose.2.trans a.2.symm) hq.choose_spec ha
      exact congrArg some (Subtype.ext he)
  · rw [dimCoord,dite_eq_right hq]
    constructor
    · intro h; cases h
    · intro h; exact False.elim (hq ⟨a,h⟩)

theorem dimCoord_notNone_iff (x : Rooted H o) (q : DimDirections H h o) :
    dimCoord H h o x q≠none ↔ dimHasProfile H h o x q := by
  by_cases hq : dimHasProfile H h o x q <;> simp [dimCoord,hq]

theorem dimHasProfile_iff_enum (x : Rooted H o) (q : DimDirections H h o) :
    dimHasProfile H h o x q ↔ ∃ i, dimEnumDir H h o x i=q := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨i,hi⟩ := (dimProfileEnum_exact H h o x a.1.1).mp ha
    have hi' : dimEnumNeighbour H h o x i=a.1 := Subtype.ext hi
    exact ⟨i,(congrArg (dimDirection H h o) hi').trans a.2⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨dimEnumNeighbour H h o x i,hi⟩,(dimProfileEnum_exact H h o x _).mpr ⟨i,rfl⟩⟩

theorem dimCoord_radius (x : Rooted H o) :
    (Finset.univ.filter (fun q => dimCoord H h o x q≠none)).card=radius H x := by
  have he : (Finset.univ.filter (fun q => dimCoord H h o x q≠none)) =
      Finset.univ.image (dimEnumDir H h o x) := by
    ext q
    simp [dimCoord_notNone_iff,dimHasProfile_iff_enum]
  rw [he,Finset.card_image_of_injective _ (dimEnumDir_injective H h o x),Finset.card_univ,Fintype.card_fin]

theorem dimCoord_dir_iff (x y : Rooted H o) (q : DimDirections H h o) :
    dimCoord H h o x q=dimCoord H h o y q ↔
      ∀ a : DimClass H h o q,
        Profile H (radius H x) o x.val a.1.1 ↔ Profile H (radius H y) o y.val a.1.1 := by
  constructor
  · intro he a
    rw [← dimCoord_some_iff,← dimCoord_some_iff,he]
  · intro he
    cases hx : dimCoord H h o x q with
    | none =>
      cases hy : dimCoord H h o y q with
      | none => rfl
      | some a =>
        have hya := (dimCoord_some_iff H h o y q a).mp hy
        have hxa := (dimCoord_some_iff H h o x q a).mpr ((he a).mpr hya)
        rw [hx] at hxa
        cases hxa
    | some a =>
      exact ((dimCoord_some_iff H h o y q a).mpr ((he a).mp ((dimCoord_some_iff H h o x q a).mp hx))).symm

theorem dimCoord_injective : Injective (fun x : Rooted H o => dimCoord H h o x) := by
  intro x y he
  change dimCoord H h o x=dimCoord H h o y at he
  have hr : radius H x=radius H y := by
    rw [← dimCoord_radius H h o x,← dimCoord_radius H h o y,he]
  apply Subtype.ext
  apply h.profile_identifies o x.val y.val (radius H x) (radius_spec H x) (hr.symm ▸ radius_spec H y)
  intro a
  by_cases ha : H.Adj o a
  · let q := dimDirection H h o ⟨a,ha⟩
    have hq := (dimCoord_dir_iff H h o x y q).mp (congrFun he q) ⟨⟨a,ha⟩,rfl⟩
    simpa [hr] using hq
  · exact iff_of_false (fun h => ha h.adj) (fun h => ha h.adj)

/-- Every choice of one value in each of the finitely many classes is
realized by a vertex, by the transferred transversal axiom. -/
theorem dimCoord_surjective : Surjective (fun x : Rooted H o => dimCoord H h o x) := by
  intro f
  let S := Finset.univ.filter (fun q => f q≠none)
  let r := S.card
  let e : Fin r ≃ ↑S := Fintype.equivOfCardEq (by simp [r])
  have hn (i : Fin r) : f (e i).val≠none := (Finset.mem_filter.mp (e i).2).2
  let b (i : Fin r) : DimClass H h o (e i).val := (f (e i).val).get (Option.isSome_iff_ne_none.mpr (hn i))
  have hb (i : Fin r) : some (b i)=f (e i).val := Option.some_get _
  let p (i : Fin r) : V := (b i).1.1
  have ht : Transversal H o p :=
    ⟨fun i => (b i).1.2,fun i j hij hdir => hij (e.injective (Subtype.ext
      ((b i).2.symm.trans (((dimDirection_eq_iff H h o).mpr hdir).trans (b j).2))))⟩
  obtain ⟨v,hv,hprof⟩ := h.transversal_realized o r p ht
  let x : Rooted H o := ⟨v,graphClose_reachable H r hv.1⟩
  have hr : radius H x=r := graphDistEq_unique H (radius_spec H x) hv
  refine ⟨x,?_⟩
  funext q
  by_cases hq : q∈S
  · obtain ⟨i,hi⟩ := e.surjective ⟨q,hq⟩
    have hpa : Profile H (radius H x) o x.val (b i).1.1 := by
      rw [hr]
      exact (hprof _).mpr ⟨i,rfl⟩
    have heq : dimCoord H h o x (e i).val=f (e i).val :=
      ((dimCoord_some_iff H h o x (e i).val (b i)).mpr hpa).trans (hb i)
    have hqi : (e i).val=q := congrArg Subtype.val hi
    exact hqi ▸ heq
  · have hzero : f q=none := by
      by_contra hn
      exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    rw [hzero]
    by_contra hc
    obtain ⟨a,ha⟩ := (dimCoord_notNone_iff H h o x q).mp hc
    have hap : Profile H r o v a.1.1 := hr ▸ ha
    obtain ⟨i,hi⟩ := (hprof _).mp hap
    have heq : (b i).1=a.1 := Subtype.ext hi
    have hed : (e i).val=q := (b i).2.symm.trans ((congrArg (dimDirection H h o) heq).trans a.2)
    exact hq (hed ▸ (e i).2)

/-- Profile adjacency is exactly changing one Option-valued direction. -/
theorem dimCoord_adj (x y : Rooted H o) :
    H.Adj x.val y.val ↔ ∃ q : DimDirections H h o,
      dimCoord H h o x q≠dimCoord H h o y q ∧
        ∀ q'≠q, dimCoord H h o x q'=dimCoord H h o y q' := by
  rw [h.profile_adj o x.val y.val (radius H x) (radius H y) (radius_spec H x) (radius_spec H y)]
  constructor
  · rintro ⟨a,ha,hout,b,hb,hdir,hdiff⟩
    let q := dimDirection H h o ⟨a,ha⟩
    refine ⟨q,?_,fun q' hn => ?_⟩
    · intro he
      let c : DimClass H h o q := ⟨⟨b,hb⟩,(dimDirection_eq_iff H h o).mpr hdir⟩
      exact hdiff ((dimCoord_dir_iff H h o x y q).mp he c)
    · apply (dimCoord_dir_iff H h o x y q').mpr
      intro c
      exact hout c.1.1 c.1.2
        (fun hdir => hn (c.2.symm.trans ((dimDirection_eq_iff H h o).mpr hdir)))
  · rintro ⟨q,hne,hrest⟩
    obtain ⟨a,ha⟩ := Quotient.exists_rep q
    have ha' : dimDirection H h o a=q := ha
    refine ⟨a.1,a.2,?_,?_⟩
    · intro b hb hn
      let q' := dimDirection H h o ⟨b,hb⟩
      have hne' : q'≠q := fun he => hn ((dimDirection_eq_iff H h o).mp (he.trans ha'.symm))
      exact (dimCoord_dir_iff H h o x y q').mp (hrest _ hne') ⟨⟨b,hb⟩,rfl⟩
    · by_contra! hno
      apply hne
      apply (dimCoord_dir_iff H h o x y q).mpr
      intro b
      exact hno b.1.1 b.1.2 ((dimDirection_eq_iff H h o).mp (b.2.trans ha'.symm))

def dimAlphabets (i : Fin d) : Type u := Option (DimClass H h o (dimDirectionEquiv H h o i))

theorem dimAlphabets_infinite (i : Fin d) : Infinite (dimAlphabets H h o i) := by
  have : Infinite (DimClass H h o (dimDirectionEquiv H h o i)) := dimClass_infinite H h o _
  unfold dimAlphabets
  infer_instance

def dimRootedEquiv : Rooted H o ≃ Product (dimAlphabets H h o) :=
  (Equiv.ofBijective (fun x : Rooted H o => dimCoord H h o x)
    ⟨dimCoord_injective H h o,dimCoord_surjective H h o⟩).trans
      (Equiv.piCongrLeft' (fun q => Option (DimClass H h o q)) (dimDirectionEquiv H h o).symm)

def dimGlobalEquiv : V ≃ Product (dimAlphabets H h o) :=
  (Equiv.ofBijective (fun x : V => (⟨x,graphClose_reachable H d (h.diameter o x)⟩ : Rooted H o))
    ⟨fun _ _ hh => congrArg Subtype.val hh,fun x => ⟨x.val,Subtype.ext rfl⟩⟩).trans
      (dimRootedEquiv H h o)

theorem dimGlobalEquiv_adj (x y : V) :
    H.Adj x y ↔ (ProductGraph (dimAlphabets H h o)).Adj
      (dimGlobalEquiv H h o x) (dimGlobalEquiv H h o y) := by
  rw [product_adj_iff]
  let x' : Rooted H o := ⟨x,graphClose_reachable H d (h.diameter o x)⟩
  let y' : Rooted H o := ⟨y,graphClose_reachable H d (h.diameter o y)⟩
  change H.Adj x'.val y'.val ↔ ∃ i : Fin d,
    dimCoord H h o x' (dimDirectionEquiv H h o i)≠dimCoord H h o y' (dimDirectionEquiv H h o i) ∧
    ∀ j≠i, dimCoord H h o x' (dimDirectionEquiv H h o j)=dimCoord H h o y' (dimDirectionEquiv H h o j)
  rw [dimCoord_adj]
  constructor
  · rintro ⟨q,hq,hrest⟩
    let i := (dimDirectionEquiv H h o).symm q
    have hi : dimDirectionEquiv H h o i=q := (dimDirectionEquiv H h o).apply_symm_apply q
    refine ⟨i,hi.symm ▸ hq,fun j hj => hrest _ (fun he => hj ((dimDirectionEquiv H h o).injective (he.trans hi.symm)))⟩
  · rintro ⟨i,hi,hrest⟩
    refine ⟨dimDirectionEquiv H h o i,hi,fun q hq => ?_⟩
    let j := (dimDirectionEquiv H h o).symm q
    have hj : dimDirectionEquiv H h o j=q := (dimDirectionEquiv H h o).apply_symm_apply q
    have hne : j≠i := fun he => hq (hj.symm.trans (congrArg (dimDirectionEquiv H h o) he))
    exact hj ▸ hrest j hne

end Reconstruction

/-- A complete characterization with arbitrary infinite alphabets:
all models are precisely single full products of d such alphabets. -/
theorem fixed_d_model_classification (d : ℕ) (M : Type u)
    [S : Language.graph.Structure M] :
    M ⊨ dimensionLimitTheory d ↔
      ∃ A : Fin d→Type u, (∀ i, Infinite (A i)) ∧
        Nonempty (@Language.Equiv Language.graph M (Product A) S (ProductGraph A).structure) := by
  constructor
  · intro hM
    let _ : M ⊨ dimensionLimitTheory d := hM
    let J := ProductGraph (fun _ : Fin d => ℤ)
    let _ : Language.graph.Structure (Fin d→ℤ) := J.structure
    have hnon : Nonempty M := (model_nonemptyTheory_iff Language.graph).mp
      ⟨fun φ hφ => hM.realize_of_mem φ ((model_nonempty Language.graph (M:=Fin d→ℤ)).realize_of_mem φ hφ)⟩
    let _ : Nonempty M := hnon
    have hgraph : M ⊨ Theory.simpleGraph :=
      ⟨fun φ hφ => hM.realize_of_mem φ ((@simpleGraph_model _ J).realize_of_mem φ hφ)⟩
    let _ : M ⊨ Theory.simpleGraph := hgraph
    let H := simpleGraphOfStructure M
    have hHS : H.structure=S := structure_simpleGraphOfStructure
    let h := dimension_layout_of_model d M H hHS
    obtain ⟨o⟩ := hnon
    refine ⟨dimAlphabets H h o,dimAlphabets_infinite H h o,?_⟩
    rw [← hHS]
    exact ⟨graphFOEquiv H _ (dimGlobalEquiv H h o) (dimGlobalEquiv_adj H h o)⟩
  · rintro ⟨A,hA,⟨e⟩⟩
    let _ : Language.graph.Structure (Product A) := (ProductGraph A).structure
    have hT := dimension_product_theory hA
    refine ⟨fun φ hφ => ?_⟩
    have hp : φ ∈ @completeTheory Language.graph _ (ProductGraph A).structure := hT.symm ▸ hφ
    exact (StrongHomClass.realize_sentence e φ).mpr hp

#print axioms fixed_d_model_classification
#print axioms dimensionLayout_transfer
#print axioms dimension_layout_of_model
end
end HammingLimit
