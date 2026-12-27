import Mathlib.Algebra.Group.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic

/-! Cardinal back-and-forth for regular Rees zero matrix semigroups. -/
namespace ReesZeroTransversal

universe u
open Cardinal Set
variable {A K : Type u}

abbrev Triple (A : Type u) := A × A × A
private abbrev Demand (A : Type u) := A ⊕ A ⊕ A

structure Matching (R : A → A → A → Prop) where
  perm : A ≃ A
  symbol : A ≃ A
  admissible : ∀ x, R x (perm x) (symbol x)

/-- Each demand has a family of candidate pairs, injective in both coordinates. -/
structure LargeTable (K : Type u) (R : A → A → A → Prop) : Prop where
  row : ∀ x, ∃ f h : K ↪ A, ∀ a, R x (f a) (h a)
  col : ∀ y, ∃ f h : K ↪ A, ∀ a, R (f a) y (h a)
  sym : ∀ z, ∃ f h : K ↪ A, ∀ a, R (f a) (h a) z

private def satisfied (d : Demand A) (p : Triple A) : Prop :=
  match d with
  | .inl x => p.1 = x
  | .inr (.inl y) => p.2.1 = y
  | .inr (.inr z) => p.2.2 = z

private def Fresh (S : Set (Triple A)) (p : Triple A) : Prop :=
  ∀ q ∈ S, q.1 ≠ p.1 ∧ q.2.1 ≠ p.2.1 ∧ q.2.2 ≠ p.2.2

private theorem freshParameter [Infinite K] {U V : Set A} (hU : #U < #K) (hV : #V < #K)
    (f h : K ↪ A) : ∃ g, f g ∉ U ∧ h g ∉ V := by
  have he := (mk_union_le (f ⁻¹' U) (h ⁻¹' V)).trans_lt
    (add_lt_of_lt (aleph0_le_mk K)
      ((mk_preimage_of_injective f U f.injective).trans_lt hU)
      ((mk_preimage_of_injective h V h.injective).trans_lt hV))
  have hn : (f ⁻¹' U) ∪ (h ⁻¹' V) ≠ (Set.univ : Set K) := by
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

variable {R : A → A → A → Prop} [Infinite A] [Infinite K]

omit [Infinite A] in
private theorem fillDemand (large : LargeTable K R) (S : Set (Triple A)) (hs : #S < #K)
    (d : Demand A) (unused : ¬∃ p ∈ S, satisfied d p) :
    ∃ p, Fresh S p ∧ satisfied d p ∧ R p.1 p.2.1 p.2.2 := by
  let U : Set A := Prod.fst '' S
  let V : Set A := (fun p : Triple A => p.2.1) '' S
  let W : Set A := (fun p : Triple A => p.2.2) '' S
  have hu : #U < #K := mk_image_le.trans_lt hs
  have hv : #V < #K := mk_image_le.trans_lt hs
  have hw : #W < #K := mk_image_le.trans_lt hs
  rcases d with x | (y | z)
  · obtain ⟨f,h,hh⟩ := large.row x
    obtain ⟨g,hv',hw'⟩ := freshParameter hv hw f h
    exact ⟨(x,f g,h g), fun q hq => ⟨fun e => unused ⟨q,hq,e⟩,
      fun e => hv' ⟨q,hq,e⟩,fun e => hw' ⟨q,hq,e⟩⟩,rfl,hh g⟩
  · obtain ⟨f,h,hh⟩ := large.col y
    obtain ⟨g,hu',hw'⟩ := freshParameter hu hw f h
    exact ⟨(f g,y,h g), fun q hq => ⟨fun e => hu' ⟨q,hq,e⟩,
      fun e => unused ⟨q,hq,e⟩,fun e => hw' ⟨q,hq,e⟩⟩,rfl,hh g⟩
  · obtain ⟨f,h,hh⟩ := large.sym z
    obtain ⟨g,hu',hv'⟩ := freshParameter hu hv f h
    exact ⟨(f g,h g,z), fun q hq => ⟨fun e => hu' ⟨q,hq,e⟩,
      fun e => hv' ⟨q,hq,e⟩,fun e => unused ⟨q,hq,e⟩⟩,rfl,hh g⟩

private noncomputable def chooseEntry (large : LargeTable K R) (S : Set (Triple A))
    (hs : #S < #K) (d : Demand A) : Option (Triple A) := by
  classical
  exact if h : ∃ p ∈ S, satisfied d p then none
    else some (Classical.choose (fillDemand large S hs d h))

omit [Infinite A] in
private theorem chooseEntryFresh (large : LargeTable K R) (S : Set (Triple A))
    (hs : #S < #K) (d : Demand A) {p : Triple A} (hp : chooseEntry large S hs d = some p) :
    Fresh S p ∧ R p.1 p.2.1 p.2.2 := by
  classical
  unfold chooseEntry at hp
  split at hp
  · contradiction
  · rename_i h
    have hp' := Option.some.inj hp
    have he := Classical.choose_spec (fillDemand large S hs d h)
    exact hp' ▸ ⟨he.1,he.2.2⟩

omit [Infinite A] in
private theorem chooseEntryCovers (large : LargeTable K R) (S : Set (Triple A))
    (hs : #S < #K) (d : Demand A) :
    ∃ p, (p ∈ S ∨ chooseEntry large S hs d = some p) ∧ satisfied d p := by
  classical
  by_cases h : ∃ p ∈ S, satisfied d p
  · obtain ⟨p, hp, he⟩ := h
    exact ⟨p,Or.inl hp,he⟩
  · refine ⟨_, Or.inr ?_, (Classical.choose_spec (fillDemand large S hs d h)).2.1⟩
    simp [chooseEntry,h]

abbrev Stage (A : Type u) := (#A).ord.ToType

private def history (i : Stage A) (prior : ∀ j, j < i → Option (Triple A)) : Set (Triple A) :=
  {p | ∃ j hi, prior j hi = some p}

omit [Infinite A] in
theorem stageSmall (i : Stage A) : #(Set.Iio i) < #A := by
  have hi : #(Set.Iio i) < #(Stage A) := mk_Iio_lt i (by
    rw [mk_ord_toType, Ordinal.type_toType])
  rwa [mk_ord_toType] at hi

omit [Infinite A] in
private theorem historySmall (i : Stage A) (prior : ∀ j, j < i → Option (Triple A))
    (a₀ : A) : #(history i prior) < #A := by
  let f : Set.Iio i → Triple A := fun j => (prior j.1 j.2).getD (a₀,a₀,a₀)
  have sub : history i prior ⊆ Set.range f := by
    rintro p ⟨j,hj,hp⟩
    exact ⟨⟨j,hj⟩, by simp [f,hp]⟩
  exact ((mk_le_mk_of_subset sub).trans mk_range_le).trans_lt (stageSmall i)

private theorem demandCard : #(Demand A) = #A := by
  have h := aleph0_le_mk A
  simp [Demand,mk_sum, add_eq_max h]

private noncomputable def demands : Stage A ≃ Demand A :=
  Classical.choice (Cardinal.eq.mp ((mk_ord_toType (#A)).trans demandCard.symm))

private noncomputable def schedule (large : LargeTable K R) (hk : #A ≤ #K) (a₀ : A)
    (i : Stage A) : Option (Triple A) :=
  (wellFounded_lt (α := Stage A)).fix
    (fun j prev => chooseEntry large (history j prev)
      ((historySmall j prev a₀).trans_le hk) (demands j)) i

private theorem scheduled (large : LargeTable K R) (hk : #A ≤ #K) (a₀ : A) (i : Stage A) :
    schedule large hk a₀ i = chooseEntry large (history i (fun j _ => schedule large hk a₀ j))
      ((historySmall i (fun j _ => schedule large hk a₀ j) a₀).trans_le hk) (demands i) := by
  unfold schedule
  rw [WellFounded.fix_eq]

private noncomputable def selected (large : LargeTable K R) (hk : #A ≤ #K) (a₀ : A) :
    Set (Triple A) := {p | ∃ i, schedule large hk a₀ i = some p}

private theorem selectedDistinct (large : LargeTable K R) (hk : #A ≤ #K) (a₀ : A)
    {p q : Triple A} (hp : p ∈ selected large hk a₀) (hq : q ∈ selected large hk a₀)
    (hne : p ≠ q) : p.1 ≠ q.1 ∧ p.2.1 ≠ q.2.1 ∧ p.2.2 ≠ q.2.2 := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  rcases lt_trichotomy i j with h|h|h
  · rw [scheduled] at hj
    exact (chooseEntryFresh _ _ _ _ hj).1 p ⟨i,h,hi⟩
  · subst j
    exact (hne (Option.some.inj (hi.symm.trans hj))).elim
  · rw [scheduled] at hi
    obtain ⟨h₁,h₂,h₃⟩ := (chooseEntryFresh _ _ _ _ hi).1 q ⟨j,h,hj⟩
    exact ⟨h₁.symm,h₂.symm,h₃.symm⟩

private theorem selectedCovers (large : LargeTable K R) (hk : #A ≤ #K) (a₀ : A) (d : Demand A) :
    ∃ p ∈ selected large hk a₀, satisfied d p := by
  let i := (demands : Stage A ≃ Demand A).symm d
  have eq : demands i = d := Equiv.apply_symm_apply _ _
  obtain ⟨p,hp,hs⟩ := chooseEntryCovers large (history i (fun j _ => schedule large hk a₀ j))
    ((historySmall i (fun j _ => schedule large hk a₀ j) a₀).trans_le hk) (demands i)
  refine ⟨p,?_,eq ▸ hs⟩
  rcases hp with h|h
  · obtain ⟨j,_,hj⟩ := h
    exact ⟨j,hj⟩
  · exact ⟨i,(scheduled large hk a₀ i).trans h⟩

/-- Back-and-forth matching, with no regularity restriction on the cardinal. -/
noncomputable def largeMatching (large : LargeTable K R) (hk : #A ≤ #K) (a₀ : A) :
    Matching R := by
  let S : Set (Triple A) := selected large hk a₀
  have uniq (p q : S) := selectedDistinct large hk a₀ p.2 q.2
  let r : S ≃ A := Equiv.ofBijective (fun p => p.1.1) ⟨by
    intro p q he; apply Subtype.ext; by_contra hn; exact (uniq p q hn).1 he
  , fun x => by
    obtain ⟨p,h,he⟩ := selectedCovers large hk a₀ (.inl x)
    exact ⟨⟨p,h⟩,he⟩ ⟩
  let c : S ≃ A := Equiv.ofBijective (fun p => p.1.2.1) ⟨by
    intro p q he; apply Subtype.ext; by_contra hn; exact (uniq p q hn).2.1 he
  , fun y => by
    obtain ⟨p,h,he⟩ := selectedCovers large hk a₀ (.inr (.inl y))
    exact ⟨⟨p,h⟩,he⟩ ⟩
  let t : S ≃ A := Equiv.ofBijective (fun p => p.1.2.2) ⟨by
    intro p q he; apply Subtype.ext; by_contra hn; exact (uniq p q hn).2.2 he
  , fun z => by
    obtain ⟨p,h,he⟩ := selectedCovers large hk a₀ (.inr (.inr z))
    exact ⟨⟨p,h⟩,he⟩ ⟩
  refine ⟨r.symm.trans c, r.symm.trans t, fun x => ?_⟩
  change R x (r.symm x).1.2.1 (r.symm x).1.2.2
  have eq : (r.symm x).1.1 = x := r.apply_symm_apply x
  obtain ⟨i,hi⟩ := (r.symm x).2
  rw [scheduled] at hi
  exact Eq.mp (congrArg (fun k => R k (r.symm x).1.2.1 (r.symm x).1.2.2) eq)
    (chooseEntryFresh _ _ _ _ hi).2


section Rees

variable {I G L : Type u} [Group G]

@[ext] structure Cell (I G L : Type u) where
  row : I
  val : G
  col : L

def cellEquiv : Cell I G L ≃ I × G × L where
  toFun x := (x.row,x.val,x.col)
  invFun x := ⟨x.1,x.2.1,x.2.2⟩
  left_inv := by rintro ⟨i,g,l⟩; rfl
  right_inv := by rintro ⟨i,g,l⟩; rfl

@[ext] structure ReesZero (P : L → I → Option G) where
  raw : Option (Cell I G L)

def wrap (P : L → I → Option G) : ReesZero P ≃ Option (Cell I G L) where
  toFun x := x.raw
  invFun x := ⟨x⟩
  left_inv := by rintro ⟨x⟩; rfl
  right_inv _ := rfl

instance (P : L → I → Option G) : Zero (ReesZero P) := ⟨⟨none⟩⟩

def entry {P : L → I → Option G} (x : Cell I G L) : ReesZero P := ⟨some x⟩

def prodCell (P : L → I → Option G) (x y : Cell I G L) : Option (Cell I G L) :=
  (P x.col y.row).map (fun p => ⟨x.row,x.val * p * y.val,y.col⟩)

private def rawMul (P : L → I → Option G) :
    Option (Cell I G L) → Option (Cell I G L) → Option (Cell I G L)
  | some x, some y => prodCell P x y
  | _, _ => none

instance (P : L → I → Option G) : Semigroup (ReesZero P) where
  mul x y := ⟨rawMul P x.raw y.raw⟩
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    apply ReesZero.ext
    change rawMul P (rawMul P a b) c = rawMul P a (rawMul P b c)
    rcases a with _|a
    · rfl
    rcases b with _|b
    · rfl
    rcases c with _|c
    · change rawMul P (prodCell P a b) none = none
      cases prodCell P a b <;> rfl
    · change rawMul P (prodCell P a b) (some c) = rawMul P (some a) (prodCell P b c)
      cases h₁ : P a.col b.row <;> cases h₂ : P b.col c.row <;>
        simp_all [rawMul,prodCell,mul_assoc]

@[simp] theorem zero_mul {P : L → I → Option G} (x : ReesZero P) : (0 : ReesZero P) * x = 0 :=
  rfl
@[simp] theorem mul_zero {P : L → I → Option G} (x : ReesZero P) : x * 0 = 0 := by
  rcases x with ⟨_ | x⟩ <;> rfl

theorem prod_entry_raw {P : L → I → Option G} (x y : Cell I G L) :
    ((entry x : ReesZero P) * entry y).raw = prodCell P x y := rfl

def Admissible (P : L → I → Option G) (x y z : Cell I G L) : Prop :=
  prodCell P x y = some z

structure CompleteMapping (P : L → I → Option G) where
  perm : ReesZero P ≃ ReesZero P
  bijective_mul : Function.Bijective fun x => x * perm x

def liftMatching {P : L → I → Option G} (m : Matching (Admissible P)) :
    CompleteMapping P where
  perm := (wrap P).trans (m.perm.optionCongr.trans (wrap P).symm)
  bijective_mul := by
    convert ((wrap P).trans (m.symbol.optionCongr.trans (wrap P).symm)).bijective using 1
    funext x
    apply ReesZero.ext
    rcases x with ⟨_|a⟩
    · rfl
    · exact m.admissible a

theorem fixesZero {P : L → I → Option G} (m : CompleteMapping P) : m.perm 0 = 0 := by
  have hx : m.perm.symm 0 = 0 := m.bijective_mul.1 (by simp)
  have he := congrArg m.perm hx
  rwa [Equiv.apply_symm_apply,eq_comm] at he

noncomputable def restrictMatching {P : L → I → Option G} (m : CompleteMapping P) :
    Matching (Admissible P) := by
  let e := wrap P
  let a := e.symm.trans (m.perm.trans e)
  let t := e.symm.trans ((Equiv.ofBijective _ m.bijective_mul).trans e)
  have a0 : a none = none := congrArg e (fixesZero m)
  have t0 : t none = none := rfl
  have fix (g : Option (Cell I G L) ≃ Option (Cell I G L))
      (hg : g none = none) (x : Cell I G L) : some (g.removeNone x) = g (some x) := by
    apply Equiv.removeNone_some
    cases he : g (some x) with
    | none => exact (Option.some_ne_none _ (g.injective (he.trans hg.symm))).elim
    | some y => exact ⟨y,rfl⟩
  refine ⟨a.removeNone,t.removeNone,fun x => ?_⟩
  have ha : (entry (a.removeNone x) : ReesZero P) = m.perm (entry x) :=
    e.injective (fix a a0 x)
  have ht : (entry (t.removeNone x) : ReesZero P) = (entry x : ReesZero P) * m.perm (entry x) :=
    e.injective (fix t t0 x)
  exact congrArg ReesZero.raw ((congrArg (fun y => entry x * y) ha).trans ht.symm)

def Supported (P : L → I → Option G) : Prop :=
  (∀ l, ∃ i p, P l i = some p) ∧ (∀ i, ∃ l p, P l i = some p)

theorem supportedNecessary {P : L → I → Option G} [Nonempty I] [Nonempty L]
    (m : CompleteMapping P) : Supported P := by
  classical
  let a := restrictMatching m
  let i₀ := Classical.choice ‹Nonempty I›
  let l₀ := Classical.choice ‹Nonempty L›
  refine ⟨fun l => ?_, fun i => ?_⟩
  · let x : Cell I G L := ⟨i₀,1,l⟩
    have h : prodCell P x (a.perm x) = some (a.symbol x) := a.admissible x
    change (P l (a.perm x).row).map _ = some _ at h
    cases he : P l (a.perm x).row with
    | none => simp [he] at h
    | some p => exact ⟨(a.perm x).row,p,he⟩
  · let y : Cell I G L := ⟨i,1,l₀⟩
    let x := a.perm.symm y
    have h : prodCell P x (a.perm x) = some (a.symbol x) := a.admissible x
    have he : a.perm x = y := a.perm.apply_symm_apply y
    rw [he] at h
    change (P x.col i).map _ = some _ at h
    cases hp : P x.col i with
    | none => simp [hp] at h
    | some p => exact ⟨x.col,p,hp⟩

private theorem cellLarge (P : L → I → Option G) [Nonempty I] [Nonempty L]
    (reg : Supported P) : LargeTable G (Admissible P) := by
  classical
  let i₀ := Classical.choice ‹Nonempty I›
  let l₀ := Classical.choice ‹Nonempty L›
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨j,p,hp⟩ := reg.1 x.col
    refine ⟨⟨fun g => ⟨j,g,l₀⟩,fun _ _ he => congrArg Cell.val he⟩,
      ⟨fun g => ⟨x.row,x.val * p * g,l₀⟩,fun _ _ he => mul_left_cancel (congrArg Cell.val he)⟩,
      fun g => ?_⟩
    change prodCell P x ⟨j,g,l₀⟩ = some ⟨x.row,x.val * p * g,l₀⟩
    simp [prodCell,hp]
  · intro y
    obtain ⟨l,p,hp⟩ := reg.2 y.row
    refine ⟨⟨fun g => ⟨i₀,g,l⟩,fun _ _ he => congrArg Cell.val he⟩,
      ⟨fun g => ⟨i₀,g * p * y.val,y.col⟩,fun _ _ he =>
        mul_right_cancel (mul_right_cancel (congrArg Cell.val he))⟩, fun g => ?_⟩
    change prodCell P ⟨i₀,g,l⟩ y = some ⟨i₀,g * p * y.val,y.col⟩
    simp [prodCell,hp]
  · intro z
    obtain ⟨j,p,hp⟩ := reg.1 l₀
    refine ⟨⟨fun g => ⟨z.row,g,l₀⟩,fun _ _ he => congrArg Cell.val he⟩,
      ⟨fun g => ⟨j,p⁻¹ * g⁻¹ * z.val,z.col⟩,fun _ _ he =>
        inv_injective (mul_left_cancel (mul_right_cancel (congrArg Cell.val he)))⟩, fun g => ?_⟩
    change prodCell P ⟨z.row,g,l₀⟩ ⟨j,p⁻¹ * g⁻¹ * z.val,z.col⟩ = some z
    simp [prodCell,hp,mul_assoc]

theorem cellCard {I G L : Type u} :
    #(Cell I G L) = #I * (#G * #L) := by
  simpa only [mk_prod,lift_id] using (cellEquiv (I:=I) (G:=G) (L:=L)).cardinal_eq

theorem maximalGroup (P : L → I → Option G) [Nonempty I] [Nonempty L] [Infinite G]
    (hi : #I ≤ #G) (hl : #L ≤ #G) : Nonempty (CompleteMapping P) ↔ Supported P := by
  classical
  refine ⟨fun ⟨m⟩ => supportedNecessary m, fun reg => ?_⟩
  let i₀ := Classical.choice ‹Nonempty I›
  let l₀ := Classical.choice ‹Nonempty L›
  let _ : Infinite (Cell I G L) :=
    Infinite.of_injective (fun g : G => (⟨i₀,g,l₀⟩ : Cell I G L))
      (fun _ _ he => congrArg Cell.val he)
  have hC : #(Cell I G L) ≤ #G := by
    rw [cellCard, mul_eq_left (aleph0_le_mk G) hl (mk_ne_zero L),
      mul_eq_right (aleph0_le_mk G) hi (mk_ne_zero I)]
  exact ⟨liftMatching (largeMatching (cellLarge P reg) hC ⟨i₀,1,l₀⟩)⟩

#print axioms maximalGroup

end Rees
end ReesZeroTransversal
