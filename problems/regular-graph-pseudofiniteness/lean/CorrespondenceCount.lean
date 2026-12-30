import FiniteFibers
import Mathlib.Data.Fintype.EquivFin

/-! A uniform finite-to-finite correspondence is counted exactly by the
finite number of its intrinsic top-dimensional types above each source
type. This proves the full two-direction ratio theorem. -/
namespace GarciaRegular
open scoped Classical
universe u v w
variable {G : Type u} [Group G] {P : Type v} [Fintype P] {F : Type w} [Fintype F]
variable {n m : ℕ}
set_option linter.unusedSectionVars false

def pairSet (C : Set (Tup G F n × Tup G F m)) : Set (Tup G F (n+m)) :=
  {z | (z ∘ Fin.castAdd m,z ∘ Fin.natAdd n)∈C}

@[simp] lemma join_mem_pairSet (C : Set (Tup G F n × Tup G F m)) (x : Tup G F n) (y : Tup G F m) :
    join x y ∈ pairSet C ↔ (x,y)∈C := by
  have e₁ : join x y ∘ Fin.castAdd m=x := by funext i; simp
  have e₂ : join x y ∘ Fin.natAdd n=y := by funext i; simp
  change (join x y ∘ Fin.castAdd m,join x y ∘ Fin.natAdd n)∈C ↔ _
  rw [e₁,e₂]

def LeftUniform (X : Set (Tup G F n)) (C : Set (Tup G F n × Tup G F m)) (k : ℕ) : Prop :=
  (∀ x y, (x,y)∈C → x∈X) ∧
    ∀ x∈X, {y : Tup G F m | (x,y)∈C}.Finite ∧ Nat.card {y : Tup G F m // (x,y)∈C}=k

lemma LeftUniform.witness {X : Set (Tup G F n)} {C : Set (Tup G F n × Tup G F m)}
    {k : ℕ} (h : LeftUniform X C k) (hk : 0<k) {x : Tup G F n} (hx : x∈X) : ∃ y,(x,y)∈C := by
  have e := (h.2 x hx).2
  have hn : Nonempty {y : Tup G F m // (x,y)∈C} := (Nat.card_pos_iff.mp (e.symm ▸ hk)).1
  exact ⟨hn.some.val,hn.some.property⟩

lemma top_pair_iff (ρ : P → Point G) {X : Set (Tup G F n)} {C : Set (Tup G F n × Tup G F m)}
    {k : ℕ} (inv : KeyInvariant ρ C) (h : LeftUniform X C k) (hk : 0<k)
    {x : Tup G F n} {y : Tup G F m} (hy : (x,y)∈C) :
    IsTop ρ (pairSet C) (join x y) ↔ IsTop ρ X x := by
  have hx := h.1 x y hy
  have hd := tdim_join_of_represented ρ x y (represented_of_finite ρ inv x y hy (h.2 x hx).1)
  constructor
  · intro ht
    refine ⟨hx,?_⟩
    intro x' hx'
    obtain ⟨y',hy'⟩ := h.witness hk hx'
    have hd' := tdim_join_of_represented ρ x' y' (represented_of_finite ρ inv x' y' hy' (h.2 x' hx').1)
    simpa [hd,hd'] using ht.2 (join x' y') ((join_mem_pairSet C x' y').mpr hy')
  · intro ht
    refine ⟨(join_mem_pairSet C x y).mpr hy,?_⟩
    intro z hz
    let x' := z ∘ Fin.castAdd m
    let y' := z ∘ Fin.natAdd n
    have hy' : (x',y')∈C := hz
    have hx' := h.1 x' y' hy'
    have hd' := tdim_join_of_represented ρ x' y' (represented_of_finite ρ inv x' y' hy' (h.2 x' hx').1)
    rw [←split_join z,hd',hd]
    exact ht.2 _ hx'

noncomputable def topProjection (ρ : P → Point G) {X : Set (Tup G F n)} {C : Set (Tup G F n × Tup G F m)}
    {k : ℕ} (inv : KeyInvariant ρ C) (h : LeftUniform X C k) (hk : 0<k) :
    ↥(TopKeys ρ (pairSet C)) → ↥(TopKeys ρ X) :=
  fun L => ⟨restrictKey (Fin.castAdd m) L.val,by
    obtain ⟨z,hz,e⟩ := L.property
    let x := z ∘ Fin.castAdd m
    let y := z ∘ Fin.natAdd n
    have hy : (x,y)∈C := hz.1
    have htop : IsTop ρ (pairSet C) (join x y) := by simpa [x,y,split_join] using hz
    refine ⟨x,(top_pair_iff ρ inv h hk hy).mp htop,?_⟩
    rw [←e,restrict_key]⟩

noncomputable def projectionFiberEquiv (ρ : P → Point G) {X : Set (Tup G F n)}
    {C : Set (Tup G F n × Tup G F m)} {k : ℕ}
    (inv : KeyInvariant ρ C) (h : LeftUniform X C k) (hk : 0<k)
    (K : ↥(TopKeys ρ X)) (x : Tup G F n) (ht : IsTop ρ X x) (he : key ρ x=K.val) :
    {y : Tup G F m // (x,y)∈C} ≃ {L : ↥(TopKeys ρ (pairSet C)) // topProjection ρ inv h hk L=K} := by
  let f (y : {y : Tup G F m // (x,y)∈C}) :
      {L : ↥(TopKeys ρ (pairSet C)) // topProjection ρ inv h hk L=K} :=
    ⟨⟨key ρ (join x y.val),join x y.val,(top_pair_iff ρ inv h hk y.property).mpr ht,rfl⟩,
      Subtype.ext ((left_key ρ x y.val).trans he)⟩
  apply Equiv.ofBijective f
  constructor
  · intro y y' e
    apply Subtype.ext
    exact target_type_injective ρ x (represented_of_finite ρ inv x y.val y.property (h.2 x ht.1).1)
      (congrArg (fun L => L.val.val) e)
  · intro L
    obtain ⟨z,hz,ez⟩ := L.val.property
    let x' := z ∘ Fin.castAdd m
    let y' := z ∘ Fin.natAdd n
    have hy' : (x',y')∈C := hz.1
    have hx' := h.1 x' y' hy'
    have e' : key ρ x'=key ρ x := by
      have e := congrArg Subtype.val L.property
      change restrictKey (Fin.castAdd m) L.val.val=K.val at e
      rw [←ez,restrict_key,←he] at e
      exact e
    obtain ⟨y,ey⟩ := transport_target ρ y' e' (represented_of_finite ρ inv x' y' hy' (h.2 x' hx').1)
    have hy : (x,y)∈C := (inv x' y' x y ey).mp hy'
    refine ⟨⟨y,hy⟩,Subtype.ext (Subtype.ext ?_)⟩
    change key ρ (join x y)=L.val.val
    rw [←ey]
    simpa [x',y',split_join] using ez

theorem count_left (ρ : P → Point G) {X : Set (Tup G F n)}
    {C : Set (Tup G F n × Tup G F m)} {k : ℕ}
    (inv : KeyInvariant ρ C) (h : LeftUniform X C k) (hk : 0<k)
    (hf : (TopKeys ρ X).Finite) :
    Nat.card ↥(TopKeys ρ (pairSet C)) = Nat.card ↥(TopKeys ρ X)*k := by
  classical
  let : Finite ↥(TopKeys ρ X) := hf.to_subtype
  let f := topProjection ρ inv h hk
  have equivs (K : ↥(TopKeys ρ X)) : Nonempty ({L : ↥(TopKeys ρ (pairSet C)) // f L=K} ≃ Fin k) := by
    obtain ⟨x,hx,he⟩ := K.property
    let e := projectionFiberEquiv ρ inv h hk K x hx he
    let : Finite {y : Tup G F m // (x,y)∈C} := (h.2 x hx.1).1.to_subtype
    let := Fintype.ofFinite {y : Tup G F m // (x,y)∈C}
    let e' := Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card).symm.trans (h.2 x hx.1).2)
    exact ⟨e.symm.trans e'⟩
  let eqv := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv (fun K => (equivs K).some))
  rw [Nat.card_congr eqv,Nat.card_prod,Nat.card_fin]

-- Switching the coordinate blocks does not change intrinsic dimension or
-- equality of complete types.
def swapIdx (n m : ℕ) : Fin (n+m) → Fin (m+n) :=
  Fin.addCases (Fin.natAdd m) (Fin.castAdd n)

lemma join_swap (x : Tup G F n) (y : Tup G F m) : join y x ∘ swapIdx n m=join x y := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [swapIdx]

lemma tdim_swap (ρ : P → Point G) (x : Tup G F n) (y : Tup G F m) :
    tdim ρ (join y x)=tdim ρ (join x y) := by
  unfold tdim dim freeLabels
  rw [labels_join,labels_join,Finset.union_comm]

lemma key_swap_iff (ρ : P → Point G) (x x' : Tup G F n) (y y' : Tup G F m) :
    key ρ (join y x)=key ρ (join y' x') ↔ key ρ (join x y)=key ρ (join x' y') := by
  constructor <;> intro h
  · have e := congrArg (restrictKey (swapIdx n m)) h
    simpa only [restrict_key,join_swap] using e
  · have e := congrArg (restrictKey (swapIdx m n)) h
    simpa only [restrict_key,join_swap] using e

def swapCorr (C : Set (Tup G F n × Tup G F m)) : Set (Tup G F m × Tup G F n) :=
  {p | (p.2,p.1)∈C}

lemma swap_invariant (ρ : P → Point G) {C : Set (Tup G F n × Tup G F m)} (h : KeyInvariant ρ C) :
    KeyInvariant ρ (swapCorr C) := by
  intro y x y' x' e
  exact h x y x' y' ((key_swap_iff ρ x x' y y').mp e)

lemma top_swap_iff (ρ : P → Point G) {C : Set (Tup G F n × Tup G F m)} (x : Tup G F n) (y : Tup G F m) :
    IsTop ρ (pairSet (swapCorr C)) (join y x) ↔ IsTop ρ (pairSet C) (join x y) := by
  constructor
  · intro h
    refine ⟨(join_mem_pairSet C x y).mpr ((join_mem_pairSet (swapCorr C) y x).mp h.1),?_⟩
    intro z hz
    let a := z ∘ Fin.castAdd m
    let b := z ∘ Fin.natAdd n
    have h' : join b a∈pairSet (swapCorr C) := (join_mem_pairSet _ _ _).mpr hz
    have e := h.2 _ h'
    rw [tdim_swap ρ a b,tdim_swap ρ x y] at e
    simpa [a,b,split_join] using e
  · intro h
    refine ⟨(join_mem_pairSet (swapCorr C) y x).mpr ((join_mem_pairSet C x y).mp h.1),?_⟩
    intro z hz
    let b := z ∘ Fin.castAdd n
    let a := z ∘ Fin.natAdd m
    have h' : join a b∈pairSet C := (join_mem_pairSet _ _ _).mpr hz
    have e := h.2 _ h'
    rw [←tdim_swap ρ a b,←tdim_swap ρ x y] at e
    simpa [a,b,split_join] using e

noncomputable def swapTopEquiv (ρ : P → Point G) (C : Set (Tup G F n × Tup G F m)) :
    ↥(TopKeys ρ (pairSet (swapCorr C))) ≃ ↥(TopKeys ρ (pairSet C)) := by
  let f (K : ↥(TopKeys ρ (pairSet (swapCorr C)))) : ↥(TopKeys ρ (pairSet C)) :=
    ⟨restrictKey (swapIdx n m) K.val,by
      obtain ⟨z,hz,he⟩ := K.property
      let y := z ∘ Fin.castAdd n
      let x := z ∘ Fin.natAdd m
      have ht : IsTop ρ (pairSet (swapCorr C)) (join y x) := by simpa [x,y,split_join] using hz
      refine ⟨join x y,(top_swap_iff ρ x y).mp ht,?_⟩
      rw [←he,restrict_key,←split_join z,join_swap]⟩
  apply Equiv.ofBijective f
  constructor
  · intro K L e
    obtain ⟨z,hz,he⟩ := K.property
    obtain ⟨w,hw,hf⟩ := L.property
    have ee := congrArg Subtype.val e
    change restrictKey (swapIdx n m) K.val=restrictKey (swapIdx n m) L.val at ee
    rw [←he,←hf,restrict_key,restrict_key,←split_join z,←split_join w,join_swap,join_swap] at ee
    apply Subtype.ext
    rw [←he,←hf,←split_join z,←split_join w]
    exact (key_swap_iff ρ _ _ _ _).mpr ee
  · intro K
    obtain ⟨z,hz,he⟩ := K.property
    let x := z ∘ Fin.castAdd m
    let y := z ∘ Fin.natAdd n
    have ht : IsTop ρ (pairSet C) (join x y) := by simpa [x,y,split_join] using hz
    refine ⟨⟨key ρ (join y x),join y x,(top_swap_iff ρ x y).mpr ht,rfl⟩,Subtype.ext ?_⟩
    change restrictKey (swapIdx n m) (key ρ (join y x))=K.val
    rw [restrict_key,join_swap]
    simpa [x,y,split_join] using he

theorem exact_correspondence_ratio (ρ : P → Point G)
    {X : Set (Tup G F n)} {Y : Set (Tup G F m)}
    {C D : Set (Tup G F n × Tup G F m)} {k l k' l' : ℕ}
    (hx : X.Nonempty) (fx : (TopKeys ρ X).Finite) (fy : (TopKeys ρ Y).Finite)
    (hc : KeyInvariant ρ C) (hd : KeyInvariant ρ D)
    (hcl : LeftUniform X C k) (hcr : LeftUniform Y (swapCorr C) l)
    (hdl : LeftUniform X D k') (hdr : LeftUniform Y (swapCorr D) l')
    (hk : 0<k) (hl : 0<l) (hk' : 0<k') (hl' : 0<l') : k*l'=k'*l := by
  have ec := (count_left ρ hc hcl hk fx).symm.trans
    ((Nat.card_congr (swapTopEquiv ρ C)).symm.trans (count_left ρ (swap_invariant ρ hc) hcr hl fy))
  have ed := (count_left ρ hd hdl hk' fx).symm.trans
    ((Nat.card_congr (swapTopEquiv ρ D)).symm.trans (count_left ρ (swap_invariant ρ hd) hdr hl' fy))
  let : Finite ↥(TopKeys ρ X) := fx.to_subtype
  let : Nonempty ↥(TopKeys ρ X) := ⟨⟨(top_keys_nonempty ρ hx).choose,(top_keys_nonempty ρ hx).choose_spec⟩⟩
  have hp : 0<Nat.card ↥(TopKeys ρ X) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    Nat.card ↥(TopKeys ρ X)*(k*l') = (Nat.card ↥(TopKeys ρ X)*k)*l' := by rw [Nat.mul_assoc]
    _ = (Nat.card ↥(TopKeys ρ Y)*l)*l' := by rw [ec]
    _ = (Nat.card ↥(TopKeys ρ Y)*l')*l := by ac_rfl
    _ = (Nat.card ↥(TopKeys ρ X)*k')*l := by rw [ed]
    _ = Nat.card ↥(TopKeys ρ X)*(k'*l) := by rw [Nat.mul_assoc]

#print axioms count_left
#print axioms exact_correspondence_ratio
end GarciaRegular
