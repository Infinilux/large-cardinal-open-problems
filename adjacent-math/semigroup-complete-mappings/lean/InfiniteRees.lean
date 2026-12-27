import Mathlib.Algebra.Group.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic

namespace InfiniteRees

universe u
variable {I G L J : Type u}

/-- A genuine Rees matrix semigroup without zero. -/
@[ext] structure Rees (P : L → I → G) where
  row : I
  val : G
  col : L

instance (P : L → I → G) [Semigroup G] : Semigroup (Rees P) where
  mul x y := ⟨x.row, x.val * P x.col y.row * y.val, y.col⟩
  mul_assoc x y z := by
    ext
    · rfl
    · change ((x.val * P x.col y.row * y.val) * P y.col z.row) * z.val =
        (x.val * P x.col y.row) * (y.val * P y.col z.row * z.val)
      simp only [mul_assoc]
    · rfl

@[simp] theorem mul_row {P : L → I → G} [Semigroup G] (x y : Rees P) :
    (x * y).row = x.row := rfl
@[simp] theorem mul_col {P : L → I → G} [Semigroup G] (x y : Rees P) :
    (x * y).col = y.col := rfl
@[simp] theorem mul_val {P : L → I → G} [Semigroup G] (x y : Rees P) :
    (x * y).val = x.val * P x.col y.row * y.val := rfl

structure CompleteMapping (S : Type u) [Mul S] where
  perm : S ≃ S
  bijective_mul : Function.Bijective fun x => x * perm x

variable [Group G]

noncomputable def liftGroup (P : L → I → G) (f : CompleteMapping G) :
    CompleteMapping (Rees P) where
  perm := {
    toFun x := ⟨x.row, (P x.col x.row)⁻¹ * f.perm x.val, x.col⟩
    invFun x := ⟨x.row, f.perm.symm (P x.col x.row * x.val), x.col⟩
    left_inv x := by cases x; simp
    right_inv x := by cases x; simp }
  bijective_mul := by
    classical
    let t := Equiv.ofBijective (fun g => g * f.perm g) f.bijective_mul
    have ht (x : Rees P) :
        x * (⟨x.row, (P x.col x.row)⁻¹ * f.perm x.val, x.col⟩ : Rees P) =
          ⟨x.row,t x.val,x.col⟩ := by
      ext
      · rfl
      · change x.val * P x.col x.row * ((P x.col x.row)⁻¹ * f.perm x.val) =
          x.val * f.perm x.val
        simp [mul_assoc]
      · rfl
    let e : Rees P ≃ Rees P := {
      toFun x := ⟨x.row,t x.val,x.col⟩
      invFun x := ⟨x.row,t.symm x.val,x.col⟩
      left_inv x := by cases x; simp
      right_inv x := by cases x; simp }
    convert e.bijective using 1
    funext x
    exact ht x

abbrev Coord (H G J : Type u) := H × G × G × J

private def leftCoord (P : L → I → G) (e : I ≃ G × J) : Rees P ≃ Coord L G J where
  toFun x := (x.col, (e x.row).1, P x.col x.row * x.val, (e x.row).2)
  invFun x :=
    let i := e.symm (x.2.1, x.2.2.2)
    ⟨i,(P x.1 i)⁻¹ * x.2.2.1,x.1⟩
  left_inv x := by cases x; simp
  right_inv x := by rcases x with ⟨l,g,h,j⟩; simp

private def rightCoord (P : L → I → G) (e : L ≃ G × J) : Rees P ≃ Coord I G J where
  toFun x := (x.row, (e x.col).1, x.val * P x.col x.row, (e x.col).2)
  invFun x :=
    let l := e.symm (x.2.1, x.2.2.2)
    ⟨x.1,x.2.2.1 * (P l x.1)⁻¹,l⟩
  left_inv x := by cases x; simp
  right_inv x := by rcases x with ⟨i,g,h,j⟩; simp

private def swapCoords {H : Type u} : Coord H G J ≃ Coord H G J where
  toFun x := (x.1,x.2.2.1,x.2.1,x.2.2.2)
  invFun x := (x.1,x.2.2.1,x.2.1,x.2.2.2)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by rintro ⟨a,b,c,d⟩; rfl

private def leftProducts {H : Type u} : Coord H G J ≃ Coord H G J where
  toFun x := (x.1,x.2.1,x.2.2.1 * x.2.1,x.2.2.2)
  invFun x := (x.1,x.2.1,x.2.2.1 * x.2.1⁻¹,x.2.2.2)
  left_inv := by rintro ⟨a,b,c,d⟩; simp
  right_inv := by rintro ⟨a,b,c,d⟩; simp

private def rightProducts {H : Type u} : Coord H G J ≃ Coord H G J where
  toFun x := (x.1,x.2.2.1,x.2.2.1 * x.2.1,x.2.2.2)
  invFun x := (x.1,x.2.1⁻¹ * x.2.2.1,x.2.1,x.2.2.2)
  left_inv := by rintro ⟨a,b,c,d⟩; simp
  right_inv := by rintro ⟨a,b,c,d⟩; simp

/-- Explicit coordinate swap on each fixed column. -/
def fromRowIndex (P : L → I → G) (e : I ≃ G × J) : CompleteMapping (Rees P) where
  perm := (leftCoord P e).trans (swapCoords.trans (leftCoord P e).symm)
  bijective_mul := by
    let h := leftCoord P e
    let t := h.trans (leftProducts.trans h.symm)
    convert t.bijective using 1
    funext x
    apply h.injective
    rw [show h (t x) = leftProducts (h x) by simp [t]]
    rcases x with ⟨i,g,l⟩
    simp only [h, leftCoord, swapCoords, leftProducts, Equiv.trans_apply,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    change (_, _, _, _) = (_, _, _, _)
    simp [mul_assoc]

/-- Explicit coordinate swap on each fixed row. -/
def fromColumnIndex (P : L → I → G) (e : L ≃ G × J) : CompleteMapping (Rees P) where
  perm := (rightCoord P e).trans (swapCoords.trans (rightCoord P e).symm)
  bijective_mul := by
    let h := rightCoord P e
    let t := h.trans (rightProducts.trans h.symm)
    convert t.bijective using 1
    funext x
    apply h.injective
    rw [show h (t x) = rightProducts (h x) by simp [t]]
    rcases x with ⟨i,g,l⟩
    simp only [h, rightCoord, swapCoords, rightProducts, Equiv.trans_apply,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    change (_, _, _, _) = (_, _, _, _)
    simp [mul_assoc]

open Cardinal

theorem dominantRow (P : L → I → G) [Infinite I] (h : #G ≤ #I) :
    Nonempty (CompleteMapping (Rees P)) := by
  have he : #(G × I) = #I := by
    simpa only [mk_prod, lift_id] using mul_eq_right (aleph0_le_mk I) h (mk_ne_zero G)
  obtain ⟨e⟩ := Cardinal.eq.mp he.symm
  exact ⟨fromRowIndex P e⟩

theorem dominantColumn (P : L → I → G) [Infinite L] (h : #G ≤ #L) :
    Nonempty (CompleteMapping (Rees P)) := by
  have he : #(G × L) = #L := by
    simpa only [mk_prod, lift_id] using mul_eq_right (aleph0_le_mk L) h (mk_ne_zero G)
  obtain ⟨e⟩ := Cardinal.eq.mp he.symm
  exact ⟨fromColumnIndex P e⟩

#print axioms dominantRow
#print axioms dominantColumn

section InfiniteGroup

open Set

variable [Infinite G]

private abbrev Pair (G : Type u) := G × G
private abbrev Demand (G : Type u) := G ⊕ G ⊕ G

private def satisfied (d : Demand G) (p : Pair G) : Prop :=
  match d with
  | .inl x => p.1 = x
  | .inr (.inl y) => p.2 = y
  | .inr (.inr z) => p.1 * p.2 = z

private def Fresh (S : Set (Pair G)) (p : Pair G) : Prop :=
  ∀ q ∈ S, q.1 ≠ p.1 ∧ q.2 ≠ p.2 ∧ q.1 * q.2 ≠ p.1 * p.2

omit [Group G] in
private theorem freshParameter {U V : Set G} (hU : #U < #G) (hV : #V < #G)
    (f h : G → G) (hf : Function.Injective f) (hh : Function.Injective h) :
    ∃ g, f g ∉ U ∧ h g ∉ V := by
  have he := (mk_union_le (f ⁻¹' U) (h ⁻¹' V)).trans_lt
    (add_lt_of_lt (aleph0_le_mk G)
      ((mk_preimage_of_injective f U hf).trans_lt hU)
      ((mk_preimage_of_injective h V hh).trans_lt hV))
  have hn : (f ⁻¹' U) ∪ (h ⁻¹' V) ≠ (Set.univ : Set G) := by
    intro eq
    rw [eq, mk_univ] at he
    exact (lt_irrefl _) he
  classical
  by_contra! z
  apply hn
  refine Set.eq_univ_of_forall fun g => ?_
  by_cases hgu : f g ∈ U
  · exact Or.inl hgu
  · exact Or.inr (z g hgu)

private theorem fillDemand (S : Set (Pair G)) (hs : #S < #G) (d : Demand G)
    (unused : ¬∃ p ∈ S, satisfied d p) : ∃ p, Fresh S p ∧ satisfied d p := by
  let U : Set G := Prod.fst '' S
  let V : Set G := Prod.snd '' S
  let W : Set G := (fun p : Pair G => p.1 * p.2) '' S
  have hu : #U < #G := mk_image_le.trans_lt hs
  have hv : #V < #G := mk_image_le.trans_lt hs
  have hw : #W < #G := mk_image_le.trans_lt hs
  rcases d with x | (y | z)
  · obtain ⟨g,hv',hw'⟩ := freshParameter hv hw id (x * ·)
      Function.injective_id (fun _ _ e => mul_left_cancel e)
    refine ⟨(x,g), fun q hq => ⟨?_,?_,?_⟩, rfl⟩
    · intro h
      exact unused ⟨q,hq,h⟩
    · intro h
      exact hv' ⟨q,hq,h⟩
    · intro h
      exact hw' ⟨q,hq,h⟩
  · obtain ⟨g,hu',hw'⟩ := freshParameter hu hw id (· * y)
      Function.injective_id (fun _ _ e => mul_right_cancel e)
    refine ⟨(g,y), fun q hq => ⟨?_,?_,?_⟩, rfl⟩
    · intro h
      exact hu' ⟨q,hq,h⟩
    · intro h
      exact unused ⟨q,hq,h⟩
    · intro h
      exact hw' ⟨q,hq,h⟩
  · obtain ⟨g,hu',hv'⟩ := freshParameter hu hv id (fun g => g⁻¹ * z)
      Function.injective_id (fun _ _ e => inv_injective (mul_right_cancel e))
    have eq : g * (g⁻¹ * z) = z := by simp
    refine ⟨(g,g⁻¹ * z), fun q hq => ⟨?_,?_,?_⟩, eq⟩
    · intro h
      exact hu' ⟨q,hq,h⟩
    · intro h
      exact hv' ⟨q,hq,h⟩
    · intro h
      exact unused ⟨q,hq,h.trans eq⟩

private noncomputable def chooseEntry (S : Set (Pair G)) (hs : #S < #G) (d : Demand G) :
    Option (Pair G) := by
  classical
  exact if h : ∃ p ∈ S, satisfied d p then none
    else some (Classical.choose (fillDemand S hs d h))

private theorem chooseEntryFresh (S : Set (Pair G)) (hs : #S < #G) (d : Demand G)
    {p : Pair G} (hp : chooseEntry S hs d = some p) : Fresh S p := by
  classical
  unfold chooseEntry at hp
  split at hp
  · contradiction
  · rename_i h
    have hp' := Option.some.inj hp
    exact hp' ▸ (Classical.choose_spec (fillDemand S hs d h)).1

private theorem chooseEntryCovers (S : Set (Pair G)) (hs : #S < #G) (d : Demand G) :
    ∃ p, (p ∈ S ∨ chooseEntry S hs d = some p) ∧ satisfied d p := by
  classical
  by_cases h : ∃ p ∈ S, satisfied d p
  · obtain ⟨p, hp, he⟩ := h
    exact ⟨p,Or.inl hp,he⟩
  · refine ⟨_, Or.inr ?_, (Classical.choose_spec (fillDemand S hs d h)).2⟩
    simp [chooseEntry,h]

private abbrev Stage (G : Type u) := (#G).ord.ToType

private def history (i : Stage G) (prior : ∀ j, j < i → Option (Pair G)) : Set (Pair G) :=
  {p | ∃ j hi, prior j hi = some p}

omit [Infinite G] in
private theorem historySmall (i : Stage G) (prior : ∀ j, j < i → Option (Pair G)) :
    #(history i prior) < #G := by
  let f : Set.Iio i → Pair G := fun j => (prior j.1 j.2).getD (1,1)
  have sub : history i prior ⊆ Set.range f := by
    rintro p ⟨j,hj,hp⟩
    exact ⟨⟨j,hj⟩, by simp [f,hp]⟩
  have hi : #(Set.Iio i) < #(Stage G) := mk_Iio_lt i (by
    rw [mk_ord_toType, Ordinal.type_toType])
  rw [mk_ord_toType] at hi
  exact ((mk_le_mk_of_subset sub).trans mk_range_le).trans_lt hi

omit [Group G] in
private theorem demandCard : #(Demand G) = #G := by
  have h := aleph0_le_mk G
  simp [Demand,mk_sum, add_eq_max h]

private noncomputable def demands : Stage G ≃ Demand G :=
  Classical.choice (Cardinal.eq.mp ((mk_ord_toType (#G)).trans demandCard.symm))

private noncomputable def schedule (i : Stage G) : Option (Pair G) :=
  (wellFounded_lt (α := Stage G)).fix
    (fun j prev => chooseEntry (history j prev) (historySmall j prev) (demands j)) i

private theorem scheduled (i : Stage G) :
    schedule i =
      chooseEntry (history i (fun j _ => schedule j))
        (historySmall i (fun j _ => schedule j)) (demands i) := by
  unfold schedule
  rw [WellFounded.fix_eq]

private def selected : Set (Pair G) := {p | ∃ i, schedule i = some p}

private theorem selectedDistinct {p q : Pair G} (hp : p ∈ (selected : Set (Pair G)))
    (hq : q ∈ (selected : Set (Pair G))) (hne : p ≠ q) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ p.1 * p.2 ≠ q.1 * q.2 := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  rcases lt_trichotomy i j with h|h|h
  · rw [scheduled j] at hj
    exact chooseEntryFresh _ _ _ hj p ⟨i,h,hi⟩
  · subst j
    exact (hne (Option.some.inj (hi.symm.trans hj))).elim
  · rw [scheduled i] at hi
    obtain ⟨h₁,h₂,h₃⟩ := chooseEntryFresh _ _ _ hi q ⟨j,h,hj⟩
    exact ⟨h₁.symm,h₂.symm,h₃.symm⟩

private theorem selectedCovers (d : Demand G) :
    ∃ p ∈ (selected : Set (Pair G)), satisfied d p := by
  let i := (demands : Stage G ≃ Demand G).symm d
  have eq : demands i = d := Equiv.apply_symm_apply _ _
  obtain ⟨p,hp,hs⟩ := chooseEntryCovers (history i (fun j _ => schedule j))
    (historySmall i (fun j _ => schedule j)) (demands i)
  refine ⟨p,?_,eq ▸ hs⟩
  rcases hp with h|h
  · obtain ⟨j,_,hj⟩ := h
    exact ⟨j,hj⟩
  · exact ⟨i,(scheduled i).trans h⟩

/-- A transfinite back-and-forth proof of the infinite group theorem. -/
noncomputable def infiniteGroup : CompleteMapping G := by
  let S : Set (Pair G) := selected
  have uniq (p q : S) := selectedDistinct p.2 q.2
  let r : S ≃ G := Equiv.ofBijective (fun p => p.1.1) ⟨by
    intro p q he
    apply Subtype.ext
    by_contra hn
    exact (uniq p q hn).1 he
  , fun x => by
    obtain ⟨p,h,he⟩ := selectedCovers (.inl x)
    exact ⟨⟨p,h⟩,he⟩ ⟩
  let c : S ≃ G := Equiv.ofBijective (fun p => p.1.2) ⟨by
    intro p q he
    apply Subtype.ext
    by_contra hn
    exact (uniq p q hn).2.1 he
  , fun y => by
    obtain ⟨p,h,he⟩ := selectedCovers (.inr (.inl y))
    exact ⟨⟨p,h⟩,he⟩ ⟩
  let t : S ≃ G := Equiv.ofBijective (fun p => p.1.1 * p.1.2) ⟨by
    intro p q he
    apply Subtype.ext
    by_contra hn
    exact (uniq p q hn).2.2 he
  , fun z => by
    obtain ⟨p,h,he⟩ := selectedCovers (.inr (.inr z))
    exact ⟨⟨p,h⟩,he⟩ ⟩
  refine ⟨r.symm.trans c, ?_⟩
  convert (r.symm.trans t).bijective using 1
  funext x
  change x * (r.symm x).1.2 = (r.symm x).1.1 * (r.symm x).1.2
  have eq : (r.symm x).1.1 = x := r.apply_symm_apply x
  rw [eq]

end InfiniteGroup


set_option linter.style.haveILetI false in
/-- Every infinite Rees matrix semigroup without zero has a complete mapping,
for arbitrary group sandwich entries and arbitrary row and column sets. -/
theorem everyInfinite (P : L → I → G) [Infinite (Rees P)] :
    Nonempty (CompleteMapping (Rees P)) := by
  classical
  by_cases hG : Infinite G
  · letI := hG
    exact ⟨liftGroup P infiniteGroup⟩
  · letI : Finite G := not_infinite_iff_finite.mp hG
    by_cases hI : Infinite I
    · letI := hI
      exact dominantRow P (mk_lt_aleph0.le.trans (aleph0_le_mk I))
    · letI : Finite I := not_infinite_iff_finite.mp hI
      by_cases hL : Infinite L
      · letI := hL
        exact dominantColumn P (mk_lt_aleph0.le.trans (aleph0_le_mk L))
      · letI : Finite L := not_infinite_iff_finite.mp hL
        letI : Finite (Rees P) :=
          Finite.of_injective (fun x : Rees P => (x.row,x.val,x.col)) (by
            rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
            cases h
            rfl)
        exact (not_finite (Rees P)).elim

#print axioms infiniteGroup
#print axioms everyInfinite

end InfiniteRees
