import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.Encoding
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Which filters preserve Ramsey algebras under reduced products?

Teoh, *Structural Considerations of Ramsey Algebras*, JSL 87 (2022),
§6, arXiv:1910.09724v3. The formulation here quantifies over all finitary
signatures of the given cardinal bound and all Ramsey factors. We use
actual Mathlib first-order terms and reduced products; an orderly term is
one whose leaves are strictly increasing in their input positions. In a
signature without nullary operations this is exactly the tree composition
of operations on successive nonempty blocks, including the identity.
-/

namespace RamseyReducedProducts
open FirstOrder Filter Set Cardinal
open scoped Classical
noncomputable section
universe u

/-- Concatenate the variable lists of all the children in argument order. -/
def concatFin {X : Type*} : (n : ℕ) → (Fin n → List X) → List X
  | 0,_ => []
  | n+1,l => l 0 ++ concatFin n (fun i => l i.succ)

theorem mem_concatFin {X : Type*} (n : ℕ) (l : Fin n → List X) (x : X) :
    x ∈ concatFin n l ↔ ∃ i, x ∈ l i := by
  induction n with
  | zero => simp [concatFin]
  | succ n ih =>
    simp only [concatFin,List.mem_append,ih]
    constructor
    · rintro (h|⟨i,h⟩)
      · exact ⟨0,h⟩
      · exact ⟨i.succ,h⟩
    · rintro ⟨i,h⟩
      refine Fin.cases ?_ (fun j => ?_) i h
      · exact Or.inl
      · exact fun hj => Or.inr ⟨j,hj⟩

def leaves {L : Language} {X : Type*} : L.Term X → List X
  | .var x => [x]
  | .func (l := n) _ ts => concatFin n (fun i => leaves (ts i))

theorem leaves_nonempty {L : Language} (hL : IsEmpty (L.Functions 0))
    {X : Type*} (t : L.Term X) : (leaves t) ≠ [] := by
  induction t with
  | var => simp [leaves]
  | @func n f ts ih =>
    cases n with
    | zero => exact isEmptyElim f
    | succ n =>
      have hne := ih 0
      change leaves (ts 0) ++ concatFin n (fun i => leaves (ts i.succ)) ≠ []
      simp [hne]

/-- The source's orderly term, with its actual increasing input rows. -/
def Orderly {L : Language} (t : L.Term ℕ) : Prop :=
  (leaves t).Pairwise (· < ·) ∧ leaves t ≠ []

theorem orderly_var {L : Language} (n : ℕ) : Orderly (L := L) (.var n) := by
  simp [Orderly,leaves]

/-- Successive lists are strictly separated, so reductions use disjoint
ordered blocks, rather than arbitrary substitutions. -/
def Reduction {L : Language} {A : Type*} [L.Structure A] (a b : ℕ → A) : Prop :=
  ∃ t : ℕ → L.Term ℕ, (∀ n, Orderly (t n)) ∧
    (∀ i j, i < j → ∀ x ∈ leaves (t i), ∀ y ∈ leaves (t j), x < y) ∧
    ∀ n, (t n).realize a = b n

def FiniteReduction {L : Language} {A : Type*} [L.Structure A] (a : ℕ → A) (x : A) : Prop :=
  ∃ t : L.Term ℕ, Orderly t ∧ t.realize a = x

def Ramsey {L : Language} (A : Type*) [L.Structure A] : Prop :=
  ∀ (a : ℕ → A) (C : Set A), ∃ b : ℕ → A, Reduction (L := L) a b ∧
    ((∀ x, FiniteReduction (L := L) b x → x ∈ C) ∨ (∀ x, FiniteReduction (L := L) b x → x ∉ C))

/-- The useful form of infinite pigeonhole, preserving the input order. -/
theorem infinite_subsequence_mem {A : Type*} (a : ℕ → A) (C : Set A) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ((∀ n, a (j n) ∈ C) ∨ (∀ n, a (j n) ∉ C)) := by
  let f : ℕ → Bool := fun n => decide (a n ∈ C)
  obtain ⟨c,hc⟩ := Finite.exists_infinite_fiber f
  let S : Set ℕ := f ⁻¹' {c}
  have hS : S.Infinite := Set.infinite_coe_iff.mp hc
  let next (n : ℕ) := (hS.exists_gt n).choose
  have hn (n : ℕ) : next n ∈ S ∧ n < next n := (hS.exists_gt n).choose_spec
  let j : ℕ → ℕ := Nat.rec (next 0) (fun _ q => next q)
  have hj (n : ℕ) : j n ∈ S := by
    cases n with
    | zero => exact (hn 0).1
    | succ n => exact (hn (j n)).1
  refine ⟨j,strictMono_nat_of_lt_succ (fun n => (hn (j n)).2),?_⟩
  cases c with
  | false =>
    right
    intro n
    have he : decide (a (j n) ∈ C) = false := hj n
    simpa using he
  | true =>
    left
    intro n
    have he : decide (a (j n) ∈ C) = true := hj n
    simpa using he

theorem variable_subsequence {L : Language} {A : Type*} [L.Structure A]
    (a : ℕ → A) (j : ℕ → ℕ) (hj : StrictMono j) :
    Reduction (L := L) a (a ∘ j) := by
  refine ⟨fun n => .var (j n),fun _ => orderly_var _,?_,fun _ => rfl⟩
  intro i k hik x hx y hy
  simp only [leaves,List.mem_singleton] at hx hy
  rw [hx,hy]
  exact hj hik

section Product
/- Reduced products over a proper filter, not only ultrafilters. -/
variable {I : Type u} (F : Filter I) (L : Language.{u,u})
    (M : I → Type u) [∀ i, L.Structure (M i)]

@[instance_reducible]
def productPrestructure : L.Prestructure (F.productSetoid M) where
  toStructure := {
    funMap f x i := Language.Structure.funMap f (fun k => x k i)
    RelMap r x := ∀ᶠ i in F, Language.Structure.RelMap r (fun k => x k i) }
  fun_equiv := fun {n} f x y hxy => by
    refine mem_of_superset (Filter.eventually_all.mpr hxy) (fun i hi => ?_)
    change Language.Structure.funMap f (fun k => x k i) =
      Language.Structure.funMap f (fun k => y k i)
    exact congrArg _ (funext hi)
  rel_equiv := fun {n} r x y hxy => by
    rw [← iff_eq_eq]
    constructor
    · intro h
      exact (h.and (Filter.eventually_all.mpr hxy)).mono (fun i hi => by
        rw [← funext hi.2]
        exact hi.1)
    · intro h
      exact (h.and (Filter.eventually_all.mpr hxy)).mono (fun i hi => by
        rw [funext hi.2]
        exact hi.1)

@[instance_reducible]
def productStructure : L.Structure (F.Product M) := by
  let _ : L.Prestructure (F.productSetoid M) := productPrestructure F L M
  exact Language.quotientStructure

/-- Native cast from a representing tuple. -/
def rep (a : ∀ i, M i) : F.Product M := Quotient.mk' (s := F.productSetoid M) a

theorem rep_eq_iff (a b : ∀ i, M i) : rep F M a = rep F M b ↔
    ∀ᶠ i in F, a i = b i := Quotient.eq'

theorem term_realize_rep {X : Type*} (t : L.Term X) (a : X → ∀ i, M i) :
    @Language.Term.realize L (F.Product M) (productStructure F L M) X (fun x => rep F M (a x)) t =
      rep F M (fun i => t.realize (fun x => a x i)) := by
  induction t with
  | var => rfl
  | @func n f ts ih =>
    let _ : L.Prestructure (F.productSetoid M) := productPrestructure F L M
    let _ : L.Structure (F.Product M) := productStructure F L M
    change Language.Structure.funMap f (fun k => (ts k).realize (fun x => rep F M (a x))) = _
    rw [funext ih]
    exact Language.funMap_quotient_mk' (F.productSetoid M) f _

theorem funMap_rep {n : ℕ} (f : L.Functions n) (a : Fin n → ∀ i, M i) :
    @Language.Structure.funMap L (F.Product M) (productStructure F L M) n f
      (fun k => rep F M (a k)) = rep F M (fun i => Language.Structure.funMap f (fun k => a k i)) := by
  let _ : L.Prestructure (F.productSetoid M) := productPrestructure F L M
  exact Language.funMap_quotient_mk' (F.productSetoid M) f a
end Product

/-- All intersections indexed by at most κ many sets belong to the
ultrafilter; this is the source's κ⁺-completeness. -/
def CompleteAt {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u}) : Prop :=
  ∀ (J : Type u), #J ≤ κ → ∀ B : J → Set I,
    (∀ j, B j ∈ U) → (⋂ j, B j) ∈ U

/-- The original universal quantification over signatures and factors.
No fixed underlying algebra, finite carrier, or finite signature shortcut. -/
def PreservesAt {I : Type u} (F : Filter I) (κ : Cardinal.{u}) : Prop :=
  ∀ (L : Language.{u,u}), #(Σ n, L.Functions n) ≤ κ → IsEmpty (L.Functions 0) →
    ∀ (M : I → Type u) [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)],
      (∀ i, Ramsey (L := L) (M i)) → @Ramsey L (F.Product M) (productStructure F L M)

/-- A κ-complete atomic-equality test uses at most κ many pairs of terms. -/
theorem term_pairs_bound {L : Language.{u,u}} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hL : #(Σ n, L.Functions n) ≤ κ) :
    #(L.Term ℕ × L.Term ℕ) ≤ κ := by
  have ht : #(L.Term ℕ) ≤ κ := by
    refine Language.Term.card_le.trans (max_le hκ ?_)
    simpa [Cardinal.mk_sum] using ((add_le_add hκ hL).trans_eq (Cardinal.add_eq_self hκ))
  simpa [Cardinal.mk_prod] using ((mul_le_mul' ht ht).trans_eq (Cardinal.mul_eq_self hκ))

/-- A simultaneous diagram match at a single coordinate, followed by
transport of an actual Ramsey reduction using native substitutions. -/
theorem complete_preserves {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hU : CompleteAt U κ) : PreservesAt (U : Filter I) κ := by
  intro L hL _ M _ _ hRam
  let F : Filter I := U
  let _ : L.Structure (F.Product M) := productStructure F L M
  intro a C
  let ar (n : ℕ) : ∀ i, M i := (Quotient.exists_rep (a n)).choose
  have har (n : ℕ) : rep F M (ar n) = a n := (Quotient.exists_rep (a n)).choose_spec
  let val (t : L.Term ℕ) := t.realize a
  let vAt (i : I) (t : L.Term ℕ) := t.realize (fun n => ar n i)
  have he (t : L.Term ℕ) : val t = rep F M (fun i => vAt i t) := by
    have h := term_realize_rep F L M t ar
    rw [funext har] at h
    exact h
  let B (p : L.Term ℕ × L.Term ℕ) : Set I :=
    {i | (vAt i p.1 = vAt i p.2) ↔ val p.1 = val p.2}
  have hB (p : L.Term ℕ × L.Term ℕ) : B p ∈ U := by
    have hp : (∀ᶠ i in U, vAt i p.1 = vAt i p.2) ↔ val p.1 = val p.2 := by
      rw [he,he,rep_eq_iff]
    by_cases h : val p.1 = val p.2
    · exact (hp.mpr h).mono (fun i hi => ⟨fun _ => h,fun _ => hi⟩)
    · have hn := Ultrafilter.compl_mem_iff_notMem.mpr (fun hu => h (hp.mp hu))
      exact Eventually.mono hn (fun i hi => ⟨fun hw => False.elim (hi hw),fun hw => False.elim (h hw)⟩)
  obtain ⟨i,hi⟩ := Ultrafilter.nonempty_of_mem (hU _ (term_pairs_bound hκ hL) B hB)
  let D : Set (M i) := {x | ∃ t : L.Term ℕ, vAt i t = x ∧ val t ∈ C}
  have hD (t : L.Term ℕ) : vAt i t ∈ D ↔ val t ∈ C := by
    constructor
    · rintro ⟨s,hs,hC⟩
      have hh := Set.mem_iInter.mp hi (s,t)
      have hv : val s = val t := hh.mp hs
      exact hv ▸ hC
    · intro h
      exact ⟨t,rfl,h⟩
  obtain ⟨b,⟨ts,hto,hsep,hval⟩,hmono⟩ := hRam i (fun n => ar n i) D
  let b' (n : ℕ) := val (ts n)
  refine ⟨b',⟨ts,hto,hsep,fun _ => rfl⟩,?_⟩
  have hsub (t : L.Term ℕ) : vAt i (t.subst ts) = t.realize b := by
    unfold vAt
    rw [Language.Term.realize_subst,funext hval]
  have hsub' (t : L.Term ℕ) : val (t.subst ts) = t.realize b' := by
    exact Language.Term.realize_subst
  rcases hmono with h|h
  · left
    rintro x ⟨t,ht,heq⟩
    rw [← heq,← hsub',← hD,hsub]
    exact h _ ⟨t,ht,rfl⟩
  · right
    rintro x ⟨t,ht,heq⟩
    rw [← heq,← hsub',← hD,hsub]
    exact h _ ⟨t,ht,rfl⟩

/-- The two projection symbols, both binary. -/
inductive ProjSym : ℕ → Type u
  | left : ProjSym 2
  | right : ProjSym 2

abbrev projLang : Language.{u,u} := ⟨ProjSym,fun _ => PEmpty⟩

instance : IsEmpty (projLang.Functions 0) := ⟨fun f => nomatch f⟩

theorem proj_signature_bound : #(Σ n, (projLang.{u}).Functions n) ≤ ℵ₀ := by
  let enc : (Σ n, (projLang.{u}).Functions n) → ULift.{u} Bool :=
    fun ⟨_,f⟩ => match f with
      | .left => ⟨false⟩
      | .right => ⟨true⟩
  have hinj : Function.Injective enc := by
    rintro ⟨_,f⟩ ⟨_,g⟩ h
    cases f <;> cases g <;> simp_all [enc]
  exact (Cardinal.mk_le_of_injective hinj).trans Cardinal.mk_le_aleph0

@[instance_reducible]
def projStructure (side : Bool) : projLang.{u}.Structure (ULift.{u} ℕ) where
  funMap f x := match f with
    | .left => x (if side then 0 else 1)
    | .right => x (if side then 1 else 0)
  RelMap r _ := isEmptyElim r

def projPick (side : Bool) : (projLang.{u}).Term ℕ → ℕ
  | .var x => x
  | .func .left ts => projPick side (ts (if side then 0 else 1))
  | .func .right ts => projPick side (ts (if side then 1 else 0))

theorem projPick_mem (side : Bool) (t : (projLang.{u}).Term ℕ) :
    projPick side t ∈ leaves t := by
  induction t with
  | var x => simp [projPick,leaves]
  | @func n f ts ih =>
    cases f with
    | left => exact (mem_concatFin 2 _ _).mpr ⟨_,ih _⟩
    | right => exact (mem_concatFin 2 _ _).mpr ⟨_,ih _⟩

theorem proj_realize (side : Bool) (a : ℕ → ULift.{u} ℕ) (t : (projLang.{u}).Term ℕ) :
    @Language.Term.realize _ _ (projStructure side) _ a t = a (projPick side t) := by
  induction t with
  | var => rfl
  | @func n f ts ih =>
    cases f with
    | left => exact ih _
    | right => exact ih _

/-- Each coordinate with these two projection operations is Ramsey. -/
theorem proj_ramsey (side : Bool) : @Ramsey projLang.{u} (ULift.{u} ℕ) (projStructure side) := by
  let _ : projLang.{u}.Structure (ULift.{u} ℕ) := projStructure side
  intro a C
  obtain ⟨j,hj,h⟩ := infinite_subsequence_mem a C
  refine ⟨a ∘ j,variable_subsequence (L := projLang) a j hj,?_⟩
  rcases h with h|h
  · left
    rintro x ⟨t,_,rfl⟩
    rw [proj_realize]
    exact h (projPick side t)
  · right
    rintro x ⟨t,_,rfl⟩
    rw [proj_realize]
    exact h (projPick side t)

section ProjectionProduct
variable {I : Type u} (F : Filter I) (J : Set I)

abbrev N := ULift.{u} ℕ
abbrev NM (I : Type u) := fun _ : I => N

def pairRep (x y : ℕ) : I → N := fun i => ⟨if i ∈ J then x else y⟩

def pairClass (x y : ℕ) : F.Product (NM I) := rep F (NM I) (pairRep J x y)

theorem pairClass_eq_coords (hJ : J ∉ F) (hc : Jᶜ ∉ F)
    {x y a b : ℕ} (he : pairClass F J x y = pairClass F J a b) : x=a ∧ y=b := by
  have hv := (rep_eq_iff F (NM I) _ _).mp he
  constructor
  · by_contra hn
    apply hc
    exact mem_of_superset hv (fun i hi => by
      change pairRep J x y i = pairRep J a b i at hi
      intro hj
      simp only [pairRep,ite_eq_left hj,ULift.up.injEq] at hi
      exact hn hi)
  · by_contra hn
    apply hJ
    exact mem_of_superset hv (fun i hi => by
      change pairRep J x y i = pairRep J a b i at hi
      by_contra hj
      simp only [pairRep,ite_eq_right hj,ULift.up.injEq] at hi
      exact hn hi)

@[instance_reducible]
def projectionFactors (i : I) : projLang.{u}.Structure (NM I i) :=
  projStructure (decide (i ∈ J))

@[instance_reducible]
def projectionProduct : projLang.{u}.Structure (F.Product (NM I)) :=
  @productStructure I F projLang (NM I) (projectionFactors J)

/-- Evaluating the starting diagonal sequence in any orderly term chooses
one input occurrence on each side of J. -/
theorem pair_term (t : (projLang.{u}).Term ℕ) :
    @Language.Term.realize _ _ (projectionProduct F J) _ (fun n => pairClass F J n n) t = pairClass F J (projPick true t) (projPick false t) := by
  let _ : ∀ i, projLang.Structure (NM I i) := projectionFactors J
  let _ : projLang.Structure (F.Product (NM I)) := projectionProduct F J
  change t.realize (fun n => rep F (NM I) (pairRep J n n)) = _
  rw [term_realize_rep]
  unfold pairClass
  congr 1
  funext i
  have he (n : ℕ) : pairRep J n n i = ⟨n⟩ := by simp [pairRep]
  rw [funext he]
  change @Language.Term.realize _ _ (projStructure (decide (i ∈ J))) _ (fun n => ⟨n⟩) t = _
  rw [proj_realize]
  by_cases hi : i ∈ J <;> simp [pairRep,hi]

/-- The interpretations of the two symbols on piecewise constant pairs. -/
theorem pair_left (a b c d : ℕ) :
    @Language.Structure.funMap projLang.{u} _ (projectionProduct F J) 2 ProjSym.left
      (Fin.cons (pairClass F J a b) (Fin.cons (pairClass F J c d) Fin.elim0)) =
      pairClass F J a d := by
  let _ : ∀ i, projLang.Structure (NM I i) := projectionFactors J
  let _ : projLang.Structure (F.Product (NM I)) := projectionProduct F J
  have he : (Fin.cons (pairClass F J a b) (Fin.cons (pairClass F J c d) Fin.elim0)) =
      (fun k => rep F (NM I) ((Fin.cons (α := fun _ => I → N) (pairRep J a b) (Fin.cons (pairRep J c d) Fin.elim0)) k)) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · rfl
    · exact Fin.cases rfl (fun j => Fin.elim0 j) j
  rw [he,funMap_rep]
  unfold pairClass
  congr 1
  funext i
  change (Fin.cons (α := fun _ => I → N) (pairRep J a b)
    (Fin.cons (pairRep J c d) Fin.elim0)) (if decide (i ∈ J) then 0 else 1) i = pairRep J a d i
  by_cases hi : i ∈ J <;> simp [pairRep,hi]

theorem pair_right (a b c d : ℕ) :
    @Language.Structure.funMap projLang.{u} _ (projectionProduct F J) 2 ProjSym.right
      (Fin.cons (pairClass F J a b) (Fin.cons (pairClass F J c d) Fin.elim0)) =
      pairClass F J c b := by
  let _ : ∀ i, projLang.Structure (NM I i) := projectionFactors J
  let _ : projLang.Structure (F.Product (NM I)) := projectionProduct F J
  have he : (Fin.cons (pairClass F J a b) (Fin.cons (pairClass F J c d) Fin.elim0)) =
      (fun k => rep F (NM I) ((Fin.cons (α := fun _ => I → N) (pairRep J a b) (Fin.cons (pairRep J c d) Fin.elim0)) k)) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · rfl
    · exact Fin.cases rfl (fun j => Fin.elim0 j) j
  rw [he,funMap_rep]
  unfold pairClass
  congr 1
  funext i
  change (Fin.cons (α := fun _ => I → N) (pairRep J a b)
    (Fin.cons (pairRep J c d) Fin.elim0)) (if decide (i ∈ J) then 1 else 0) i = pairRep J c b i
  by_cases hi : i ∈ J <;> simp [pairRep,hi]

/-- Actual obstruction for every proper filter not deciding some set:
two projection algebras have a non-Ramsey reduced product. -/
theorem projection_product_not_ramsey (hJ : J ∉ F) (hc : Jᶜ ∉ F) :
    ¬ @Ramsey projLang.{u} (F.Product (NM I)) (projectionProduct F J) := by
  let _ : projLang.Structure (F.Product (NM I)) := projectionProduct F J
  intro h
  let C : Set (F.Product (NM I)) := {z | ∃ x y : ℕ, x < y ∧ pairClass F J x y = z}
  obtain ⟨b,⟨ts,_,hsep,hval⟩,hm⟩ := h (fun n => pairClass F J n n) C
  let a₀ := projPick true (ts 0)
  let b₀ := projPick false (ts 0)
  let a₁ := projPick true (ts 1)
  let b₁ := projPick false (ts 1)
  have h₀ : b 0 = pairClass F J a₀ b₀ := (hval 0).symm.trans (pair_term F J _)
  have h₁ : b 1 = pairClass F J a₁ b₁ := (hval 1).symm.trans (pair_term F J _)
  have hlt : a₀ < b₁ := hsep 0 1 (by decide) _ (projPick_mem true _) _ (projPick_mem false _)
  have hgt : b₀ < a₁ := hsep 0 1 (by decide) _ (projPick_mem false _) _ (projPick_mem true _)
  let vars : Fin 2 → (projLang.{u}).Term ℕ := Fin.cons (.var 0) (Fin.cons (.var 1) Fin.elim0)
  let t₀ : (projLang.{u}).Term ℕ := .func .left vars
  let t₁ : (projLang.{u}).Term ℕ := .func .right vars
  have ho₀ : Orderly t₀ := by simp [t₀,vars,Orderly,leaves,concatFin]
  have ho₁ : Orderly t₁ := by simp [t₁,vars,Orderly,leaves,concatFin]
  have he (f : (projLang.{u}).Functions 2) :
      (Language.Term.func f vars).realize b = Language.Structure.funMap f
        (Fin.cons (b 0) (Fin.cons (b 1) Fin.elim0)) := by
    simp only [Language.Term.realize_func]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact Fin.cases rfl (fun j => Fin.elim0 j) j
  have hv₀ : t₀.realize b = pairClass F J a₀ b₁ := by
    rw [show t₀ = .func .left vars from rfl,he,h₀,h₁,pair_left]
  have hv₁ : t₁.realize b = pairClass F J a₁ b₀ := by
    rw [show t₁ = .func .right vars from rfl,he,h₀,h₁,pair_right]
  have hc₀ : t₀.realize b ∈ C := ⟨a₀,b₁,hlt,hv₀.symm⟩
  have hc₁ : t₁.realize b ∉ C := by
    rintro ⟨x,y,hxy,hh⟩
    rw [hv₁] at hh
    obtain ⟨hx,hy⟩ := pairClass_eq_coords F J hJ hc hh
    rw [hx,hy] at hxy
    exact (not_lt_of_ge hgt.le) hxy
  rcases hm with hm|hm
  · exact hc₁ (hm _ ⟨t₁,ho₁,rfl⟩)
  · exact hm _ ⟨t₀,ho₀,rfl⟩ hc₀
end ProjectionProduct

/-- Universal preservation forces the filter to decide every subset. -/
theorem preserving_decides {I : Type u} (F : Filter I) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (h : PreservesAt F κ) : ∀ J : Set I, J ∈ F ∨ Jᶜ ∈ F := by
  intro J
  by_contra! hn
  let _ (i : I) : projLang.{u}.Structure (NM I i) := projStructure (decide (i ∈ J))
  have hR := h projLang (proj_signature_bound.trans hκ) inferInstance (NM I)
    (fun i => proj_ramsey (decide (i ∈ J)))
  exact projection_product_not_ramsey F J hn.1 hn.2 hR

/-- Failure of κ⁺ completeness gives a partition (coded by a function)
into at most κ cells, none of them large. -/
theorem small_partition_of_not_complete {I : Type u} (U : Ultrafilter I)
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (h : ¬ CompleteAt U κ) :
    ∃ J : Type u, #J ≤ κ ∧ ∃ c : I → J, ∀ j, c ⁻¹' {j} ∉ U := by
  unfold CompleteAt at h
  push Not at h
  obtain ⟨J,hJ,B,hB,hint⟩ := h
  let c (i : I) : Option J := if hi : ∃ j, i ∉ B j then some hi.choose else none
  refine ⟨Option J,?_,c,?_⟩
  · rw [Cardinal.mk_option]
    exact (add_le_add hJ (le_refl (1 : Cardinal))).trans_eq (Cardinal.add_one_eq hκ)
  · intro j hmem
    cases j with
    | none =>
      apply hint
      refine mem_of_superset hmem (fun i hi => Set.mem_iInter.mpr ?_)
      intro k
      change c i = none at hi
      by_contra hk
      have he : ∃ j, i ∉ B j := ⟨k,hk⟩
      simp [c,he] at hi
    | some j =>
      have hu := inter_mem hmem (hB j)
      obtain ⟨i,hi,hij⟩ := Ultrafilter.nonempty_of_mem hu
      change c i = some j at hi
      by_cases he : ∃ k, i ∉ B k
      · have hj : he.choose = j := by simpa [c,he] using hi
        exact he.choose_spec (hj.symm ▸ hij)
      · simp [c,he] at hi

/-- One unary swap symbol and a reset symbol for each cell of a partition. -/
inductive ResetSym (J : Type u) : ℕ → Type u
  | swap : ResetSym J 1
  | reset (j : J) : ResetSym J 1

abbrev resetLang (J : Type u) : Language.{u,u} := ⟨ResetSym J,fun _ => PEmpty⟩

instance (J : Type u) : IsEmpty ((resetLang J).Functions 0) := ⟨fun f => nomatch f⟩

theorem reset_signature_bound (J : Type u) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hJ : #J ≤ κ) : #(Σ n, (resetLang J).Functions n) ≤ κ := by
  let enc : (Σ n, (resetLang J).Functions n) → Option J := fun ⟨_,f⟩ => match f with
    | .swap => none
    | .reset j => some j
  have hinj : Function.Injective enc := by
    rintro ⟨_,f⟩ ⟨_,g⟩ h
    cases f <;> cases g <;> simp_all [enc]
  exact (Cardinal.mk_le_of_injective hinj).trans (by
    rw [Cardinal.mk_option]
    exact (add_le_add hJ (le_refl (1 : Cardinal))).trans_eq (Cardinal.add_one_eq hκ))

abbrev Three := ULift.{u} (Fin 3)
def z0 : Three.{u} := ⟨0⟩
def z1 : Three.{u} := ⟨1⟩
def z2 : Three.{u} := ⟨2⟩

def swap3 (x : Three.{u}) : Three.{u} := if x = z1 then z2 else if x = z2 then z1 else x

@[simp] theorem swap3_zero : swap3 z0.{u} = z0 := by decide
@[simp] theorem swap3_one : swap3 z1.{u} = z2 := by simp [swap3]
@[simp] theorem swap3_two : swap3 z2.{u} = z1 := by
  have hn : z2.{u} ≠ z1 := by decide
  simp [swap3,hn]

@[instance_reducible]
def resetStructure {J : Type u} (cell : J) : (resetLang J).Structure Three.{u} where
  funMap f x := match f with
    | .swap => swap3 (x 0)
    | .reset j => if cell=j then z0 else x 0
  RelMap r _ := isEmptyElim r

theorem reset_realize_zero {J : Type u} (cell : J) (t : (resetLang J).Term ℕ) :
    @Language.Term.realize _ _ (resetStructure cell) _ (fun _ => z0) t = z0 := by
  induction t with
  | var => rfl
  | @func n f ts ih =>
    cases f with
    | swap =>
      change swap3 (@Language.Term.realize _ _ (resetStructure cell) _ (fun _ => z0) (ts 0)) = z0
      rw [ih 0,swap3_zero]
    | reset j =>
      change (if cell=j then z0 else @Language.Term.realize _ _ (resetStructure cell) _ (fun _ => z0) (ts 0)) = z0
      simp [ih 0]

/-- Every coordinate has its own reset operation taking every point to
the common fixed point zero, and is therefore Ramsey. -/
theorem reset_ramsey {J : Type u} (cell : J) : @Ramsey (resetLang J) Three.{u} (resetStructure cell) := by
  let _ : (resetLang J).Structure Three.{u} := resetStructure cell
  intro a C
  let ts (n : ℕ) : (resetLang J).Term ℕ := .func (.reset cell) (fun _ => .var n)
  refine ⟨fun _ => z0,⟨ts,?_,?_,?_⟩,?_⟩
  · intro n
    simp [ts,Orderly,leaves,concatFin]
  · intro i j hij x hx y hy
    simp only [ts,leaves,concatFin,List.append_nil,List.mem_singleton] at hx hy
    rw [hx,hy]
    exact hij
  · intro n
    change (if cell=cell then z0 else a n) = z0
    simp
  · by_cases h : z0 ∈ C
    · left
      rintro x ⟨t,_,rfl⟩
      rw [reset_realize_zero]
      exact h
    · right
      rintro x ⟨t,_,rfl⟩
      rw [reset_realize_zero]
      exact h

section ResetProduct
variable {I J : Type u} (U : Ultrafilter I) (c : I → J)
abbrev TM (I : Type u) := fun _ : I => Three.{u}

@[instance_reducible]
def resetFactors (i : I) : (resetLang J).Structure (TM I i) := resetStructure (c i)

@[instance_reducible]
def resetProduct : (resetLang J).Structure ((U : Filter I).Product (TM I)) :=
    @productStructure I U (resetLang J) (TM I) (resetFactors c)

def constClass (x : Three.{u}) : (U : Filter I).Product (TM I) :=
    rep (U : Filter I) (TM I) (fun _ => x)

theorem constClass_inj : Function.Injective (constClass U) := by
  intro x y h
  obtain ⟨_,he⟩ := ((rep_eq_iff (U : Filter I) (TM I) _ _).mp h).exists
  exact he

/-- Every reset symbol becomes identity on constant classes, since its
own exceptional partition cell is small. -/
theorem reset_const (hc : ∀ j, c ⁻¹' {j} ∉ U) (j : J) (x : Three.{u}) :
    @Language.Structure.funMap (resetLang J) _ (resetProduct U c) 1 (.reset j)
      (fun _ => constClass U x) = constClass U x := by
  let _ : ∀ i, (resetLang J).Structure (TM I i) := resetFactors c
  let _ : (resetLang J).Structure ((U : Filter I).Product (TM I)) := resetProduct U c
  unfold constClass
  rw [funMap_rep]
  apply (rep_eq_iff (U : Filter I) (TM I) _ _).mpr
  have hn := Ultrafilter.compl_mem_iff_notMem.mpr (hc j)
  exact Eventually.mono hn (fun i hi => by
    change c i ≠ j at hi
    change (if c i=j then z0 else x) = x
    simp [hi])

theorem swap_const (x : Three.{u}) :
    @Language.Structure.funMap (resetLang J) _ (resetProduct U c) 1 .swap
      (fun _ => constClass U x) = constClass U (swap3 x) := by
  let _ : ∀ i, (resetLang J).Structure (TM I i) := resetFactors c
  let _ : (resetLang J).Structure ((U : Filter I).Product (TM I)) := resetProduct U c
  unfold constClass
  rw [funMap_rep]
  rfl

/-- Despite every coordinate being Ramsey, the ultraproduct starting at
constant one stays in the nontrivial two-cycle of the swap. -/
theorem reset_product_term_two (hc : ∀ j, c ⁻¹' {j} ∉ U) (t : (resetLang J).Term ℕ) :
    let z := @Language.Term.realize _ _ (resetProduct U c) _ (fun _ => constClass U z1) t
    z = constClass U z1 ∨ z = constClass U z2 := by
  let _ : (resetLang J).Structure ((U : Filter I).Product (TM I)) := resetProduct U c
  induction t with
  | var => exact Or.inl rfl
  | @func n f ts ih =>
    cases f with
    | swap =>
      let a := (ts 0).realize (fun _ => constClass U z1)
      have he : (fun k => (ts k).realize (fun _ => constClass U z1)) = (fun _ => a) := by
        funext k
        rw [Fin.eq_zero k]
      simp only [Language.Term.realize_func,he]
      rcases ih 0 with h|h
      · right
        change Language.Structure.funMap (L := resetLang J) (ResetSym.swap (J := J)) (fun _ => a) = _
        rw [show a = constClass U z1 from h,swap_const,swap3_one]
      · left
        change Language.Structure.funMap (L := resetLang J) (ResetSym.swap (J := J)) (fun _ => a) = _
        rw [show a = constClass U z2 from h,swap_const,swap3_two]
    | reset j =>
      let a := (ts 0).realize (fun _ => constClass U z1)
      have he : (fun k => (ts k).realize (fun _ => constClass U z1)) = (fun _ => a) := by
        funext k
        rw [Fin.eq_zero k]
      simp only [Language.Term.realize_func,he]
      rcases ih 0 with h|h
      · left
        change Language.Structure.funMap (L := resetLang J) (ResetSym.reset j) (fun _ => a) = _
        rw [show a = constClass U z1 from h,reset_const U c hc]
      · right
        change Language.Structure.funMap (L := resetLang J) (ResetSym.reset j) (fun _ => a) = _
        rw [show a = constClass U z2 from h,reset_const U c hc]

theorem reset_product_not_ramsey (hc : ∀ j, c ⁻¹' {j} ∉ U) :
    ¬ @Ramsey (resetLang J) ((U : Filter I).Product (TM I)) (resetProduct U c) := by
  let _ : (resetLang J).Structure ((U : Filter I).Product (TM I)) := resetProduct U c
  intro hR
  let C : Set ((U : Filter I).Product (TM I)) := {constClass U z1}
  obtain ⟨b,⟨ts,_,_,hv⟩,hm⟩ := hR (fun _ => constClass U z1) C
  have hzero : b 0 = constClass U z1 ∨ b 0 = constClass U z2 := by
    rw [← hv 0]
    exact reset_product_term_two U c hc (ts 0)
  let t : (resetLang J).Term ℕ := .func .swap (fun _ => .var 0)
  have ht : Orderly t := by simp [t,Orderly,leaves,concatFin]
  have hne : constClass U z1 ≠ constClass U z2 := fun he => by
    have hh := constClass_inj U he
    exact (by decide : z1.{u} ≠ z2) hh
  have hFR₁ : FiniteReduction (L := resetLang J) b (constClass U z1) := by
    rcases hzero with h|h
    · exact ⟨.var 0,orderly_var 0,h⟩
    · refine ⟨t,ht,?_⟩
      change Language.Structure.funMap (L := resetLang J) (ResetSym.swap (J := J)) (fun _ => b 0) = _
      rw [h,swap_const,swap3_two]
  have hFR₂ : FiniteReduction (L := resetLang J) b (constClass U z2) := by
    rcases hzero with h|h
    · refine ⟨t,ht,?_⟩
      change Language.Structure.funMap (L := resetLang J) (ResetSym.swap (J := J)) (fun _ => b 0) = _
      rw [h,swap_const,swap3_one]
    · exact ⟨.var 0,orderly_var 0,h⟩
  rcases hm with h|h
  · exact hne ((Set.mem_singleton_iff.mp (h _ hFR₂)).symm)
  · exact h _ hFR₁ (Set.mem_singleton _)
end ResetProduct

/-- Preservation for all signatures of size at most κ forces actual
κ⁺ completeness; finite three-element Ramsey factors suffice to refute
preservation when completeness fails. -/
theorem preserving_complete {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (h : PreservesAt (U : Filter I) κ) : CompleteAt U κ := by
  by_contra hn
  obtain ⟨J,hJ,c,hc⟩ := small_partition_of_not_complete U κ hκ hn
  let _ : ∀ i, (resetLang J).Structure (TM I i) := resetFactors c
  have hR := h (resetLang J) (reset_signature_bound J κ hκ hJ) inferInstance (TM I)
    (fun i => reset_ramsey (c i))
  exact reset_product_not_ramsey U c hc hR

/-- Full universal filter classification for every infinite cardinal bound,
including arbitrary countable signatures by taking κ=ℵ₀. -/
theorem universal_filter_iff {I : Type u} (F : Filter I) [F.NeBot]
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) : PreservesAt F κ ↔
      ∃ U : Ultrafilter I, (U : Filter I) = F ∧ CompleteAt U κ := by
  constructor
  · intro h
    let U := Ultrafilter.of F
    have hUF : (U : Filter I) = F := by
      apply Filter.ext
      intro A
      constructor
      · intro ha
        rcases preserving_decides F κ hκ h A with hA|hA
        · exact hA
        · exact False.elim ((Ultrafilter.compl_mem_iff_notMem.mp
            (Ultrafilter.of_le F hA)) ha)
      · intro ha
        exact Ultrafilter.of_le F ha
    refine ⟨U,hUF,preserving_complete U κ hκ ?_⟩
    rwa [hUF]
  · rintro ⟨U,hUF,hC⟩
    rw [← hUF]
    exact complete_preserves U κ hκ hC

/-- In particular, without a signature cardinal bound the universal
preservers are exactly the principal ultrafilters. -/
def PreservesAll {I : Type u} (F : Filter I) : Prop :=
    ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → PreservesAt F κ

theorem universal_filter_all_iff {I : Type u} (F : Filter I) [F.NeBot] :
    PreservesAll F ↔ ∃ i : I, F = pure i := by
  constructor
  · intro h
    let κ := max ℵ₀ #I
    have hκ : ℵ₀ ≤ κ := le_max_left _ _
    obtain ⟨U,hUF,hU⟩ := (universal_filter_iff F κ hκ).mp (h κ hκ)
    have hsingle : ∃ i : I, ({i} : Set I) ∈ U := by
      by_contra! hn
      have hc := hU I (le_max_right _ _) (fun i => ({i} : Set I)ᶜ)
        (fun i => Ultrafilter.compl_mem_iff_notMem.mpr (hn i))
      have he : (⋂ i : I, ({i} : Set I)ᶜ) = ∅ := by
        ext i
        simp
      rw [he] at hc
      exact Ultrafilter.empty_notMem hc
    obtain ⟨i,hi⟩ := hsingle
    refine ⟨i,?_⟩
    have he : U = pure i := by
      apply Ultrafilter.ext
      intro A
      rw [Ultrafilter.mem_pure]
      constructor
      · intro hA
        obtain ⟨x,hx,ha⟩ := Ultrafilter.nonempty_of_mem (inter_mem hi hA)
        exact (Set.mem_singleton_iff.mp hx) ▸ ha
      · intro ha
        exact mem_of_superset hi (Set.singleton_subset_iff.mpr ha)
    rw [← hUF,he,Ultrafilter.coe_pure]
  · rintro ⟨i,rfl⟩ κ hκ
    apply (universal_filter_iff _ κ hκ).mpr
    refine ⟨pure i,Ultrafilter.coe_pure i,?_⟩
    intro J _ B hB
    apply Ultrafilter.mem_pure.mpr
    exact Set.mem_iInter.mpr (fun j => Ultrafilter.mem_pure.mp (hB j))

/-- A small elementary substitute for the three-colour functional-graph
lemma used in the classical characterization of unary Ramsey algebras.
For a fixed-point-free self-map, find a two-colouring met in both colours
by every forward orbit (the edges themselves need not be bichromatic). -/
def orbitMeet {A : Type*} (g : A → A) (x y : A) : Prop :=
  ∃ m n : ℕ, g^[m] x = g^[n] y

def orbitSetoid {A : Type*} (g : A → A) : Setoid A where
  r := orbitMeet g
  iseqv := ⟨fun x => ⟨0,0,rfl⟩,fun ⟨m,n,h⟩ => ⟨n,m,h.symm⟩,by
    rintro x y z ⟨m,n,hxy⟩ ⟨p,q,hyz⟩
    refine ⟨p+m,n+q,?_⟩
    calc
      g^[p+m] x = g^[p] (g^[m] x) := Function.iterate_add_apply _ _ _ _
      _ = g^[p] (g^[n] y) := by rw [hxy]
      _ = g^[n] (g^[p] y) := by
        rw [← Function.iterate_add_apply,Nat.add_comm p n,Function.iterate_add_apply]
      _ = g^[n] (g^[q] z) := by rw [hyz]
      _ = g^[n+q] z := (Function.iterate_add_apply _ _ _ _).symm⟩

theorem tail_both_colors {A : Type*} (g : A → A) (hg : ∀ x, g x ≠ x) (a : A) :
    ∃ C : Set A, ∀ n : ℕ, (∃ k ≥ n, g^[k] a ∈ C) ∧ (∃ k ≥ n, g^[k] a ∉ C) := by
  by_cases hinj : Function.Injective (fun n : ℕ => g^[n] a)
  · let C : Set A := {x | ∃ k : ℕ, x = g^[2*k] a}
    refine ⟨C,fun n => ⟨⟨2*n,by omega,⟨n,rfl⟩⟩,⟨2*n+1,by omega,?_⟩⟩⟩
    rintro ⟨k,hk⟩
    have he : 2*n+1 = 2*k := hinj hk
    omega
  · have hex : ∃ m n : ℕ, m<n ∧ g^[m] a = g^[n] a := by
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨m,n,he,hne⟩ := hinj
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · exact ⟨m,n,hlt,he⟩
      · exact ⟨n,m,hlt,he.symm⟩
    obtain ⟨m,n,hmn,he⟩ := hex
    let d := n-m
    let b := g^[m] a
    have hd : 0<d := by omega
    have hper : g^[d] b = b := by
      change g^[d] (g^[m] a) = g^[m] a
      rw [← Function.iterate_add_apply,show d+m=n by omega,← he]
    have hper' (k : ℕ) : g^[d*k] b = b := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ,Function.iterate_add_apply,hper,ih]
    refine ⟨{b},fun N => ?_⟩
    let k := d*(N+1)+m
    have hk : N ≤ k := by
      have hi : N+1 ≤ d*(N+1) := by simpa using Nat.mul_le_mul_right (N+1) hd
      omega
    have hv : g^[k] a = b := by
      change g^[d*(N+1)+m] a = b
      rw [Function.iterate_add_apply]
      exact hper' (N+1)
    exact ⟨⟨k,hk,Set.mem_singleton_iff.mpr hv⟩,
      ⟨k+1,by omega,fun h => hg b (by
        rw [Function.iterate_succ_apply',hv] at h
        exact Set.mem_singleton_iff.mp h)⟩⟩

theorem orbit_both_colors {A : Type*} (g : A → A) (hg : ∀ x, g x ≠ x) :
    ∃ C : Set A, ∀ x : A, (∃ n, g^[n] x ∈ C) ∧ (∃ n, g^[n] x ∉ C) := by
  let q (x : A) : Quotient (orbitSetoid g) := Quotient.mk' (s := orbitSetoid g) x
  let r (x : A) : A := (q x).out
  let D (a : A) : Set A := (tail_both_colors g hg a).choose
  let C : Set A := {x | x ∈ D (r x)}
  have hq (x : A) (k : ℕ) : q (g^[k] x) = q x := by
    apply Quotient.sound'
    exact ⟨0,k,rfl⟩
  have hr (x : A) (k : ℕ) : r (g^[k] x) = r x := congrArg Quotient.out (hq x k)
  refine ⟨C,fun x => ?_⟩
  have hx : orbitMeet g x (r x) := by
    change (orbitSetoid g).r x (r x)
    apply Quotient.exact'
    exact (Quotient.out_eq (q x)).symm
  obtain ⟨m,n,he⟩ := hx
  have ht := (tail_both_colors g hg (r x)).choose_spec n
  obtain ⟨⟨k,hk,hgood⟩,⟨l,hl,hbad⟩⟩ := ht
  have hshift (v : ℕ) (hv : n≤v) : g^[(v-n)+m] x = g^[v] (r x) := by
    rw [Function.iterate_add_apply,he,← Function.iterate_add_apply,Nat.sub_add_cancel hv]
  constructor
  · refine ⟨(k-n)+m,?_⟩
    change g^[(k-n)+m] x ∈ D (r (g^[(k-n)+m] x))
    rw [hr,hshift k hk]
    exact hgood
  · refine ⟨(l-n)+m,?_⟩
    change g^[(l-n)+m] x ∉ D (r (g^[(l-n)+m] x))
    rw [hr,hshift l hl]
    exact hbad

/-- Unary languages have no operation of arity other than one. -/
def UnaryLanguage (L : Language) : Prop := ∀ {n}, L.Functions n → n = 1

def wordValue {L : Language} {A : Type*} [L.Structure A] :
    List (L.Functions 1) → A → A
  | [],a => a
  | f :: w,a => Language.Structure.funMap f (fun _ => wordValue w a)

def wordTerm {L : Language} (w : List (L.Functions 1)) (n : ℕ) : L.Term ℕ :=
  match w with
  | [] => .var n
  | f :: w => .func f (fun _ => wordTerm w n)

theorem wordTerm_leaves {L : Language} (w : List (L.Functions 1)) (n : ℕ) :
    leaves (wordTerm w n) = [n] := by
  induction w with
  | nil => rfl
  | cons f w ih => simp [wordTerm,leaves,concatFin,ih]

theorem wordTerm_realize {L : Language} {A : Type*} [L.Structure A]
    (w : List (L.Functions 1)) (a : ℕ → A) (n : ℕ) :
    (wordTerm w n).realize a = wordValue w (a n) := by
  induction w with
  | nil => rfl
  | cons f w ih => simp only [wordTerm,Language.Term.realize_func,wordValue,ih]

theorem wordValue_append {L : Language} {A : Type*} [L.Structure A]
    (w v : List (L.Functions 1)) (a : A) : wordValue (w++v) a = wordValue w (wordValue v a) := by
  induction w with
  | nil => rfl
  | cons f w ih => simp only [List.cons_append,wordValue,ih]

theorem unary_term_word {L : Language} (hL : UnaryLanguage L) (t : L.Term ℕ) :
    ∃ w n, t = wordTerm w n := by
  induction t with
  | var n => exact ⟨[],n,rfl⟩
  | @func n f ts ih =>
    have he := hL f
    subst n
    obtain ⟨w,n,hw⟩ := ih 0
    refine ⟨f::w,n,?_⟩
    change L.func f ts = L.func f (fun _ => wordTerm w n)
    congr 1
    funext i
    rw [Fin.eq_zero i,hw]

def Fixed {L : Language} {A : Type*} [L.Structure A] (a : A) : Prop :=
    ∀ f : L.Functions 1, Language.Structure.funMap f (fun _ => a) = a

def ReachesFixed {L : Language} (A : Type*) [L.Structure A] : Prop :=
    ∀ a : A, ∃ w : List (L.Functions 1), Fixed (L := L) (wordValue w a)

theorem word_fixed {L : Language} {A : Type*} [L.Structure A]
    (w : List (L.Functions 1)) {a : A} (ha : Fixed (L := L) a) : wordValue w a = a := by
  induction w with
  | nil => rfl
  | cons f w ih => rw [wordValue,ih,ha f]

/-- The elementary forward construction from common fixed points. -/
theorem reaches_fixed_ramsey {L : Language} {A : Type*} [L.Structure A]
    (hL : UnaryLanguage L) (h : ReachesFixed (L := L) A) : Ramsey (L := L) A := by
  intro a C
  choose w hw using fun n => h (a n)
  let c (n : ℕ) := wordValue (w n) (a n)
  obtain ⟨j,hj,hm⟩ := infinite_subsequence_mem c C
  let b n := c (j n)
  refine ⟨b,⟨fun n => wordTerm (w (j n)) (j n),?_,?_,?_⟩,?_⟩
  · intro n
    simp [Orderly,wordTerm_leaves]
  · intro i k hik x hx y hy
    simp only [wordTerm_leaves,List.mem_singleton] at hx hy
    rw [hx,hy]
    exact hj hik
  · intro n
    exact wordTerm_realize _ _ _
  · have he (x : A) (h : FiniteReduction (L := L) b x) : ∃ n, x = b n := by
      obtain ⟨t,_,rfl⟩ := h
      obtain ⟨v,n,rfl⟩ := unary_term_word hL t
      refine ⟨n,?_⟩
      rw [wordTerm_realize,word_fixed v (hw (j n))]
    rcases hm with hm|hm
    · left
      intro x hx
      obtain ⟨n,rfl⟩ := he x hx
      exact hm n
    · right
      intro x hx
      obtain ⟨n,rfl⟩ := he x hx
      exact hm n

/-- Conversely, an element that can never reach a common fixed point
has a forward-orbit colouring refuting the Ramsey property. This proves
the source's unary characterization without depending on a postulated
Ramsey characterization or a graph-colouring axiom. -/
theorem ramsey_reaches_fixed {L : Language} {A : Type*} [L.Structure A]
    (hL : UnaryLanguage L) (h : Ramsey (L := L) A) : ReachesFixed (L := L) A := by
  intro a
  by_contra! hn
  let S := {x : A // ∃ w : List (L.Functions 1), wordValue w a=x}
  have hNF (x : S) : ¬ Fixed (L := L) x.1 := by
    obtain ⟨w,hw⟩ := x.2
    rw [← hw]
    exact hn w
  have hmove (x : S) : ∃ f : L.Functions 1, Language.Structure.funMap f (fun _ => x.1) ≠ x.1 := by
    have he := hNF x
    unfold Fixed at he
    push Not at he
    exact he
  choose f hf using hmove
  let g (x : S) : S := ⟨Language.Structure.funMap (f x) (fun _ => x.1),by
    obtain ⟨w,hw⟩ := x.2
    exact ⟨f x :: w,by rw [wordValue,hw]⟩⟩
  have hg (x : S) : g x ≠ x := fun he => hf x (congrArg Subtype.val he)
  obtain ⟨D,hD⟩ := orbit_both_colors g hg
  let C : Set A := Subtype.val '' D
  obtain ⟨b,⟨ts,_,_,hv⟩,hm⟩ := h (fun _ => a) C
  obtain ⟨w,n,he⟩ := unary_term_word hL (ts 0)
  have hb : wordValue w a = b 0 := by
    have hh := hv 0
    rw [he,wordTerm_realize] at hh
    exact hh
  let x : S := ⟨b 0,⟨w,hb⟩⟩
  have hFR (k : ℕ) : FiniteReduction (L := L) b ((g^[k] x).1) := by
    have hh (k : ℕ) : ∃ v : List (L.Functions 1), wordValue v (b 0) = (g^[k] x).1 := by
      induction k with
      | zero => exact ⟨[],rfl⟩
      | succ k ih =>
        obtain ⟨v,hv⟩ := ih
        refine ⟨f (g^[k] x)::v,?_⟩
        rw [wordValue,hv,Function.iterate_succ_apply']
    obtain ⟨v,hv'⟩ := hh k
    exact ⟨wordTerm v 0,by simp [Orderly,wordTerm_leaves],(wordTerm_realize _ _ _).trans hv'⟩
  obtain ⟨⟨m,hm'⟩,⟨n,hn'⟩⟩ := hD x
  rcases hm with hh|hh
  · obtain ⟨y,hy,hey⟩ := hh _ (hFR n)
    have heq : y = g^[n] x := Subtype.ext hey
    exact hn' (heq ▸ hy)
  · exact hh _ (hFR m) ⟨g^[m] x,hm',rfl⟩

theorem unary_ramsey_iff_fixed {L : Language} {A : Type*} [L.Structure A]
    (hL : UnaryLanguage L) : Ramsey (L := L) A ↔ ReachesFixed (L := L) A :=
  ⟨ramsey_reaches_fixed hL,reaches_fixed_ramsey hL⟩

/-- Word evaluation in a genuine reduced product is coordinatewise. -/
theorem wordValue_rep {I : Type u} (F : Filter I) {L : Language.{u,u}}
    {M : I → Type u} [∀ i, L.Structure (M i)] (w : List (L.Functions 1)) (a : ∀ i, M i) :
    @wordValue L (F.Product M) (productStructure F L M) w (rep F M a) =
      rep F M (fun i => wordValue w (a i)) := by
  let _ : L.Structure (F.Product M) := productStructure F L M
  induction w with
  | nil => rfl
  | cons f w ih =>
    simp only [wordValue,ih]
    exact funMap_rep F L M f (fun _ i => wordValue w (a i))

abbrev predLang : Language.{u,u} := resetLang (PEmpty.{u+1})

theorem reset_unary (J : Type u) : UnaryLanguage (resetLang J) := by
  intro n f
  cases f <;> rfl

theorem pred_unary : UnaryLanguage predLang.{u} := reset_unary _

@[instance_reducible]
def predStructure : predLang.{u}.Structure N.{u} where
  funMap f x := match f with
    | .swap => ⟨(x 0).down.pred⟩
    | .reset j => isEmptyElim j
  RelMap r _ := isEmptyElim r

theorem pred_word (w : List (predLang.{u}.Functions 1)) (a : N.{u}) :
    @wordValue predLang.{u} N.{u} predStructure w a = ⟨a.down-w.length⟩ := by
  induction w with
  | nil => simp [wordValue]
  | cons f w ih =>
    cases f with
    | swap =>
      change (⟨(@wordValue predLang.{u} N.{u} predStructure w a).down.pred⟩ : N) = _
      rw [ih]
      congr 1
    | reset j => exact isEmptyElim j

theorem pred_zero_fixed : @Fixed predLang.{u} N.{u} predStructure ⟨0⟩ := by
  intro f
  cases f with
  | swap => rfl
  | reset j => exact isEmptyElim j

theorem pred_ramsey : @Ramsey predLang.{u} N.{u} predStructure := by
  let _ : predLang.{u}.Structure N.{u} := predStructure
  apply reaches_fixed_ramsey pred_unary
  intro a
  refine ⟨List.replicate a.down .swap,?_⟩
  rw [pred_word,List.length_replicate,Nat.sub_self]
  exact pred_zero_fixed

/-- The bounded-values condition on a proper filter. -/
def BoundedValues {I : Type u} (F : Filter I) : Prop :=
  ∀ h : I → ℕ, ∃ n : ℕ, {i | h i ≤ n} ∈ F

/-- Exact predecessor-algebra reduced-power criterion from the paper. -/
theorem predecessor_iff_bounded {I : Type u} (F : Filter I) :
    @Ramsey predLang.{u} (F.Product (NM I))
      (@productStructure _ F predLang (NM I) (fun _ => predStructure)) ↔ BoundedValues F := by
  let _ : ∀ i, predLang.{u}.Structure (NM I i) := fun _ => predStructure
  let _ : predLang.{u}.Structure (F.Product (NM I)) := productStructure F predLang (NM I)
  rw [unary_ramsey_iff_fixed pred_unary]
  constructor
  · intro h a
    obtain ⟨w,hw⟩ := h (rep F (NM I) (fun i => ⟨a i⟩))
    have he := hw ResetSym.swap
    rw [wordValue_rep] at he
    have hh (i : I) : @wordValue predLang.{u} N.{u} predStructure w ⟨a i⟩ = ⟨a i-w.length⟩ :=
      pred_word w ⟨a i⟩
    rw [funext hh] at he
    rw [funMap_rep] at he
    refine ⟨w.length,mem_of_superset ((rep_eq_iff F (NM I) _ _).mp he) ?_⟩
    intro i hi
    change ((⟨(a i-w.length).pred⟩ : N) = ⟨a i-w.length⟩) at hi
    have hn := congrArg ULift.down hi
    change (a i-w.length).pred = a i-w.length at hn
    exact Nat.sub_eq_zero_iff_le.mp (Nat.pred_eq_self_iff.mp hn)
  · intro h a
    obtain ⟨r,rfl⟩ := Quotient.exists_rep a
    obtain ⟨n,hn⟩ := h (fun i => (r i).down)
    let w : List (predLang.{u}.Functions 1) := List.replicate n .swap
    refine ⟨w,?_⟩
    change Fixed (L := predLang) (wordValue w (rep F (NM I) r))
    rw [wordValue_rep]
    have he : rep F (NM I) (fun i => wordValue w (r i)) = rep F (NM I) (fun _ => ⟨0⟩) := by
      apply (rep_eq_iff F (NM I) _ _).mpr
      exact mem_of_superset hn (fun i hi => by
        change (r i).down ≤ n at hi
        change @wordValue predLang N predStructure w (r i) = ⟨0⟩
        rw [pred_word,show w.length = n by simp [w],Nat.sub_eq_zero_of_le hi])
    rw [he]
    intro f
    cases f with
    | swap => rw [funMap_rep]; rfl
    | reset j => exact isEmptyElim j

/-- All ultrafilters extending the given proper filter. -/
def Extensions {I : Type u} (F : Filter I) : Set (Ultrafilter I) := {U | (U : Filter I) ≤ F}

def ExtensionsOn {I : Type u} (F : Filter I) (A : Set I) : Set (Ultrafilter I) :=
  {U | U ∈ Extensions F ∧ A ∈ U}

/-- Split an infinite family of extensions into an infinite branch and a
nonempty disjoint branch. This elementary Stone-space argument avoids
assuming a theorem about infinite quotient Boolean algebras. -/
theorem split_infinite_extensions {I : Type u} (F : Filter I) (A : Set I)
    (hA : (ExtensionsOn F A).Infinite) :
    ∃ S T : Set I, S ⊆ A ∧ T ⊆ A ∧ Disjoint S T ∧
      (ExtensionsOn F S).Infinite ∧ (ExtensionsOn F T).Nonempty := by
  obtain ⟨U,hU⟩ := hA.nonempty
  obtain ⟨V,hV,hne⟩ := (hA.sdiff (Set.finite_singleton U)).nonempty
  have hUV : U ≠ V := fun h => hne (Set.mem_singleton_iff.mpr h.symm)
  have he : ∃ B : Set I, (B ∈ U ∧ Bᶜ ∈ V) ∨ (B ∈ V ∧ Bᶜ ∈ U) := by
    by_contra! h
    apply hUV
    apply Ultrafilter.ext
    intro B
    have hh := h B
    constructor
    · intro hu
      by_contra hv
      exact hh.1 hu (Ultrafilter.compl_mem_iff_notMem.mpr hv)
    · intro hv
      by_contra hu
      exact hh.2 hv (Ultrafilter.compl_mem_iff_notMem.mpr hu)
  obtain ⟨B,hB⟩ := he
  have h₁ : (ExtensionsOn F (A∩B)).Nonempty := by
    rcases hB with hB|hB
    · exact ⟨U,hU.1,inter_mem hU.2 hB.1⟩
    · exact ⟨V,hV.1,inter_mem hV.2 hB.1⟩
  have h₂ : (ExtensionsOn F (A∩Bᶜ)).Nonempty := by
    rcases hB with hB|hB
    · exact ⟨V,hV.1,inter_mem hV.2 hB.2⟩
    · exact ⟨U,hU.1,inter_mem hU.2 hB.2⟩
  have hsplit : ExtensionsOn F A = ExtensionsOn F (A∩B) ∪ ExtensionsOn F (A∩Bᶜ) := by
    ext W
    constructor
    · intro hw
      rcases W.mem_or_compl_mem B with hB|hB
      · exact Or.inl ⟨hw.1,inter_mem hw.2 hB⟩
      · exact Or.inr ⟨hw.1,inter_mem hw.2 hB⟩
    · rintro (hw|hw)
      · exact ⟨hw.1,mem_of_superset hw.2 Set.inter_subset_left⟩
      · exact ⟨hw.1,mem_of_superset hw.2 Set.inter_subset_left⟩
  have hd : Disjoint (A∩B) (A∩Bᶜ) := Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  rw [hsplit,Set.infinite_union] at hA
  rcases hA with hA|hA
  · exact ⟨A∩B,A∩Bᶜ,Set.inter_subset_left,Set.inter_subset_left,hd,hA,h₂⟩
  · exact ⟨A∩Bᶜ,A∩B,Set.inter_subset_left,Set.inter_subset_left,hd.symm,hA,h₁⟩

/-- Infinitely many extensions give infinitely many literally disjoint
sets, each belonging to some extension. -/
theorem disjoint_positive_sets {I : Type u} (F : Filter I) (h : (Extensions F).Infinite) :
    ∃ T : ℕ → Set I, Pairwise (fun m n => Disjoint (T m) (T n)) ∧
      ∀ n, ∃ U : Ultrafilter I, U ∈ Extensions F ∧ T n ∈ U := by
  let X := {A : Set I // (ExtensionsOn F A).Infinite}
  have h0 : (ExtensionsOn F univ).Infinite := h.mono (fun U hu => ⟨hu,Filter.univ_mem⟩)
  have hsplit (A : X) : ∃ S T : Set I, S ⊆ A.1 ∧ T ⊆ A.1 ∧ Disjoint S T ∧
      (ExtensionsOn F S).Infinite ∧ (ExtensionsOn F T).Nonempty := split_infinite_extensions F A.1 A.2
  choose S T hS hT hd hinf hnon using hsplit
  let next (A : X) : X := ⟨S A,hinf A⟩
  let seq : ℕ → X := Nat.rec ⟨univ,h0⟩ (fun _ A => next A)
  have ha : Antitone (fun n => (seq n).1) := antitone_nat_of_succ_le (fun n => hS (seq n))
  have hlt (m n : ℕ) (hmn : m<n) : Disjoint (T (seq m)) (T (seq n)) :=
    (hd (seq m)).symm.mono_right ((hT (seq n)).trans (show (seq n).1 ⊆ S (seq m) from ha (show m+1 ≤ n by omega)))
  refine ⟨fun n => T (seq n),?_,fun n => hnon (seq n)⟩
  intro m n hne
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact hlt m n hh
  · exact (hlt n m hh).symm

/-- The bounded-values property forces only finitely many extensions. -/
theorem bounded_finite_extensions {I : Type u} (F : Filter I) (h : BoundedValues F) :
    (Extensions F).Finite := by
  by_contra! hn
  obtain ⟨T,hd,hT⟩ := disjoint_positive_sets F hn
  let f (i : I) : ℕ := if hi : ∃ n, i ∈ T n then hi.choose+1 else 0
  have hf (n : ℕ) (i : I) (hi : i ∈ T n) : f i = n+1 := by
    have he : ∃ k, i ∈ T k := ⟨n,hi⟩
    have hEq : he.choose = n := by
      by_contra hne
      exact Set.disjoint_left.mp (hd hne) he.choose_spec hi
    simp [f,he,hEq]
  obtain ⟨n,hn⟩ := h f
  obtain ⟨U,hU,hTU⟩ := hT n
  have hu : {i | f i ≤ n} ∈ U := hU hn
  obtain ⟨i,hi,hbound⟩ := Ultrafilter.nonempty_of_mem (inter_mem hTU hu)
  change f i ≤ n at hbound
  rw [hf n i hi] at hbound
  omega

/-- On an extending ultrafilter, the bounded-values condition implies
countable completeness. -/
theorem bounded_complete_extension {I : Type u} (F : Filter I) (h : BoundedValues F)
    (U : Ultrafilter I) (hU : U ∈ Extensions F) : CompleteAt U ℵ₀ := by
  by_contra hn
  obtain ⟨J,hJ,c,hc⟩ := small_partition_of_not_complete U ℵ₀ le_rfl hn
  let _ : Countable J := Cardinal.mk_le_aleph0_iff.mp hJ
  obtain ⟨e,he⟩ := exists_injective_nat J
  obtain ⟨n,hn⟩ := h (e ∘ c)
  have hset : {i | (e ∘ c) i ≤ n} = ⋃ k ∈ Set.Iic n, (e ∘ c) ⁻¹' {k} := by
    ext i
    simp [Set.mem_Iic]
  have hu : {i | (e ∘ c) i ≤ n} ∈ U := hU hn
  rw [hset] at hu
  obtain ⟨k,_,hk⟩ := (Ultrafilter.finite_biUnion_mem_iff (Set.finite_Iic n)).mp hu
  obtain ⟨i,hi⟩ := Ultrafilter.nonempty_of_mem hk
  apply hc (c i)
  refine mem_of_superset hk (fun j hj => ?_)
  change e (c i) = k at hi
  change e (c j) = k at hj
  exact he (hj.trans hi.symm)

/-- The unary-signature version of the universal preservation question. -/
def PreservesUnaryAt {I : Type u} (F : Filter I) (κ : Cardinal.{u}) : Prop :=
  ∀ (L : Language.{u,u}), #(Σ n, L.Functions n) ≤ κ → UnaryLanguage L →
    ∀ (M : I → Type u) [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)],
      (∀ i, Ramsey (L := L) (M i)) → @Ramsey L (F.Product M) (productStructure F L M)

def FiniteCompleteExtensions {I : Type u} (F : Filter I) (κ : Cardinal.{u}) : Prop :=
  (Extensions F).Finite ∧ ∀ U ∈ Extensions F, CompleteAt U κ

theorem words_bound {L : Language.{u,u}} (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (hL : #(Σ n, L.Functions n) ≤ κ) : #(List (L.Functions 1)) ≤ κ := by
  refine (Cardinal.mk_list_le_max _).trans (max_le hκ ?_)
  exact (Cardinal.mk_le_of_injective (f := fun f : L.Functions 1 => (⟨1,f⟩ : Σ n, L.Functions n))
    (fun _ _ he => by cases he; rfl)).trans hL

/-- Every cover of the index set with at most κ members has a large member
in a κ⁺-complete ultrafilter. -/
theorem complete_cover {I J : Type u} (U : Ultrafilter I) (κ : Cardinal.{u})
    (hU : CompleteAt U κ) (hJ : #J ≤ κ) (B : J → Set I)
    (hc : ∀ i, ∃ j, i ∈ B j) : ∃ j, B j ∈ U := by
  by_contra! hn
  have he := hU J hJ (fun j => (B j)ᶜ) (fun j => Ultrafilter.compl_mem_iff_notMem.mpr (hn j))
  obtain ⟨i,hi⟩ := Ultrafilter.nonempty_of_mem he
  obtain ⟨j,hj⟩ := hc i
  exact (Set.mem_iInter.mp hi j) hj

/-- Concatenate words, preserving any earlier common fixed points. This
works for every finite family of complete ultrafilters simultaneously. -/
theorem fixed_word_finite {I : Type u} {L : Language.{u,u}} (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hL : #(Σ n, L.Functions n) ≤ κ)
    (M : I → Type u) [∀ i, L.Structure (M i)]
    (hFix : ∀ i, ReachesFixed (L := L) (M i)) (a : ∀ i, M i)
    (s : Finset (Ultrafilter I)) (hC : ∀ U ∈ s, CompleteAt U κ) :
    ∃ w : List (L.Functions 1), ∀ U ∈ s, {i | Fixed (L := L) (wordValue w (a i))} ∈ U := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert U s hUs ih =>
    obtain ⟨w,hw⟩ := ih (fun V hV => hC V (Finset.mem_insert_of_mem hV))
    let B (v : List (L.Functions 1)) := {i | Fixed (L := L) (wordValue v (wordValue w (a i)))}
    have hcover (i : I) : ∃ v, i ∈ B v := hFix i (wordValue w (a i))
    obtain ⟨v,hv⟩ := complete_cover U κ (hC U (Finset.mem_insert_self _ _))
      (words_bound κ hκ hL) B hcover
    refine ⟨v++w,?_⟩
    intro V hV
    rcases Finset.mem_insert.mp hV with rfl|hV
    · exact mem_of_superset hv (fun i hi => by
        change Fixed (L := L) (wordValue (v++w) (a i))
        rw [wordValue_append]
        exact hi)
    · refine mem_of_superset (hw V hV) (fun i hi => ?_)
      change Fixed (L := L) (wordValue w (a i)) at hi
      change Fixed (L := L) (wordValue (v++w) (a i))
      rw [wordValue_append,word_fixed v hi]
      exact hi

/-- A finite intersection of appropriately complete ultrafilters preserves
all unary Ramsey algebras of the indicated signature cardinality. -/
theorem finite_complete_preserves_unary {I : Type u} (F : Filter I) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hF : FiniteCompleteExtensions F κ) : PreservesUnaryAt F κ := by
  intro L hL hu M _ _ hRam
  let _ : L.Structure (F.Product M) := productStructure F L M
  apply reaches_fixed_ramsey hu
  intro a
  obtain ⟨r,rfl⟩ := Quotient.exists_rep a
  have hFix (i : I) := ramsey_reaches_fixed hu (hRam i)
  let s := hF.1.toFinset
  obtain ⟨w,hw⟩ := fixed_word_finite κ hκ hL M hFix r s
    (fun U hU => hF.2 U (hF.1.mem_toFinset.mp hU))
  refine ⟨w,?_⟩
  change Fixed (L := L) (wordValue w (rep F M r))
  rw [wordValue_rep]
  intro f
  rw [funMap_rep]
  apply (rep_eq_iff F M _ _).mpr
  apply Filter.mem_iff_ultrafilter.mpr
  intro U hU
  exact mem_of_superset (hw U (hF.1.mem_toFinset.mpr hU)) (fun i hi => hi f)

/-- Ramsey unary systems descend from a reduced product to the ultraproduct
along any extending ultrafilter: the quotient map preserves all words and
all common fixed-point equalities. -/
theorem unary_descends {I : Type u} (F : Filter I) (U : Ultrafilter I)
    (hU : (U : Filter I) ≤ F) {L : Language.{u,u}} (hL : UnaryLanguage L)
    (M : I → Type u) [∀ i, L.Structure (M i)]
    (h : @Ramsey L (F.Product M) (productStructure F L M)) :
      @Ramsey L ((U : Filter I).Product M) (productStructure U L M) := by
  let hF := @ramsey_reaches_fixed L (F.Product M) (productStructure F L M) hL h
  let _ : L.Structure ((U : Filter I).Product M) := productStructure U L M
  apply reaches_fixed_ramsey hL
  intro a
  obtain ⟨r,rfl⟩ := Quotient.exists_rep a
  obtain ⟨w,hw⟩ := hF (rep F M r)
  rw [wordValue_rep] at hw
  refine ⟨w,?_⟩
  change Fixed (L := L) (wordValue w (rep (U : Filter I) M r))
  rw [wordValue_rep]
  intro f
  rw [funMap_rep]
  apply (rep_eq_iff (U : Filter I) M _ _).mpr
  have he := hw f
  rw [funMap_rep] at he
  exact hU ((rep_eq_iff F M _ _).mp he)

/-- Full cardinal-sensitive characterization for unary signatures. -/
theorem universal_unary_filter_iff {I : Type u} (F : Filter I) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) : PreservesUnaryAt F κ ↔ FiniteCompleteExtensions F κ := by
  constructor
  · intro h
    let _ : ∀ i, predLang.{u}.Structure (NM I i) := fun _ => predStructure
    have hp := h predLang (reset_signature_bound _ κ hκ (by simp)) pred_unary (NM I)
      (fun _ => pred_ramsey)
    have hb := (predecessor_iff_bounded F).mp hp
    refine ⟨bounded_finite_extensions F hb,?_⟩
    intro U hU
    by_contra hn
    obtain ⟨J,hJ,c,hc⟩ := small_partition_of_not_complete U κ hκ hn
    let _ : ∀ i, (resetLang J).Structure (TM I i) := resetFactors c
    have hR := h (resetLang J) (reset_signature_bound J κ hκ hJ) (reset_unary J) (TM I)
      (fun i => reset_ramsey (c i))
    exact reset_product_not_ramsey U c hc (unary_descends F U hU (reset_unary J) (TM I) hR)
  · exact finite_complete_preserves_unary F κ hκ

/-- Literal finite-intersection presentation of the preceding criterion. -/
theorem finite_complete_ext_iff_intersection {I : Type u} (F : Filter I) [F.NeBot]
    (κ : Cardinal.{u}) : FiniteCompleteExtensions F κ ↔
      ∃ s : Finset (Ultrafilter I), s.Nonempty ∧ (∀ U ∈ s, CompleteAt U κ) ∧
        ∀ A : Set I, A ∈ F ↔ ∀ U ∈ s, A ∈ U := by
  constructor
  · intro h
    refine ⟨h.1.toFinset,⟨Ultrafilter.of F,h.1.mem_toFinset.mpr (Ultrafilter.of_le F)⟩,
      fun U hu => h.2 U (h.1.mem_toFinset.mp hu),?_⟩
    intro A
    exact (Filter.mem_iff_ultrafilter).trans (forall_congr' (fun U =>
      ⟨fun hA hu => hA (h.1.mem_toFinset.mp hu),fun hA hu => hA (h.1.mem_toFinset.mpr hu)⟩))
  · rintro ⟨s,_,hc,hs⟩
    have hsub : Extensions F ⊆ (s : Set (Ultrafilter I)) := by
      intro U hU
      by_contra hn
      have hex (V : s) : ∃ A : Set I, A ∈ V.1 ∧ A ∉ U := by
        by_contra! he
        have hv : V.1 = U := Ultrafilter.ext (fun A => ⟨he A,fun hA => by
          by_contra hV
          have hV' := he Aᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hV)
          exact (Ultrafilter.compl_mem_iff_notMem.mp hV') hA⟩)
        exact hn (hv ▸ V.2)
      choose A hAV hAU using hex
      let B : Set I := ⋃ V : s, A V
      have hB : B ∈ F := (hs B).mpr (fun V hV => mem_of_superset (hAV ⟨V,hV⟩) (Set.subset_iUnion _ _))
      have hBU : B ∈ U := hU hB
      have he : B = ⋃ V ∈ (Set.univ : Set s), A V := by simp [B]
      rw [he] at hBU
      obtain ⟨V,_,hv⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp hBU
      exact hAU V hv
    exact ⟨s.finite_toSet.subset hsub,fun U hu => hc U (hsub hu)⟩

/-- The countable predecessor classification in its original exact form. -/
theorem predecessor_iff_finite_countably_complete {I : Type u} (F : Filter I) [F.NeBot] :
    @Ramsey predLang.{u} (F.Product (NM I))
      (@productStructure _ F predLang (NM I) (fun _ => predStructure)) ↔
      ∃ s : Finset (Ultrafilter I), s.Nonempty ∧ (∀ U ∈ s, CompleteAt U ℵ₀) ∧
        ∀ A : Set I, A ∈ F ↔ ∀ U ∈ s, A ∈ U := by
  rw [predecessor_iff_bounded,← finite_complete_ext_iff_intersection F ℵ₀]
  constructor
  · intro h
    exact ⟨bounded_finite_extensions F h,fun U hU => bounded_complete_extension F h U hU⟩
  · intro h
    have hu := finite_complete_preserves_unary F ℵ₀ le_rfl h
    let _ : ∀ i, predLang.{u}.Structure (NM I i) := fun _ => predStructure
    exact (predecessor_iff_bounded F).mp (hu predLang (reset_signature_bound _ ℵ₀ le_rfl (by simp))
      pred_unary (NM I) (fun _ => pred_ramsey))

/-- Completeness at a cardinal at least the size of the base set forces
an ultrafilter to be principal, through the singleton partition. -/
theorem complete_principal {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u})
    (hI : #I ≤ κ) (hU : CompleteAt U κ) : ∃ i : I, U = pure i := by
  have hsingle : ∃ i : I, ({i} : Set I) ∈ U := by
    by_contra! hn
    have hc := hU I hI (fun i => ({i} : Set I)ᶜ)
      (fun i => Ultrafilter.compl_mem_iff_notMem.mpr (hn i))
    have he : (⋂ i : I, ({i} : Set I)ᶜ) = ∅ := by
      ext i
      simp
    rw [he] at hc
    exact Ultrafilter.empty_notMem hc
  obtain ⟨i,hi⟩ := hsingle
  refine ⟨i,Ultrafilter.ext (fun A => ?_)⟩
  rw [Ultrafilter.mem_pure]
  constructor
  · intro hA
    obtain ⟨x,hx,ha⟩ := Ultrafilter.nonempty_of_mem (inter_mem hi hA)
    exact (Set.mem_singleton_iff.mp hx) ▸ ha
  · intro ha
    exact mem_of_superset hi (Set.singleton_subset_iff.mpr ha)

def FinitePrincipal {I : Type u} (F : Filter I) : Prop :=
  ∃ s : Finset I, s.Nonempty ∧ ∀ A : Set I, A ∈ F ↔ ∀ i ∈ s, i ∈ A

theorem finite_complete_to_finite_principal {I : Type u} (F : Filter I) [F.NeBot]
    (κ : Cardinal.{u}) (hI : #I ≤ κ) (hF : FiniteCompleteExtensions F κ) : FinitePrincipal F := by
  obtain ⟨s,hs,hc,he⟩ := (finite_complete_ext_iff_intersection F κ).mp hF
  choose p hp using fun U : s => complete_principal U.1 κ hI (hc U.1 U.2)
  let _ : Fintype s := Finset.fintypeCoeSort s
  let t := Finset.univ.image p
  refine ⟨t,?_,?_⟩
  · obtain ⟨U,hU⟩ := hs
    exact ⟨p ⟨U,hU⟩,Finset.mem_image.mpr ⟨⟨U,hU⟩,Finset.mem_univ _,rfl⟩⟩
  · intro A
    rw [he]
    constructor
    · intro h x hx
      obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hx
      have hh := h U.1 U.2
      rw [hp U] at hh
      exact Ultrafilter.mem_pure.mp hh
    · intro h U hU
      have hEq : U = pure (p ⟨U,hU⟩) := hp ⟨U,hU⟩
      rw [hEq]
      exact Ultrafilter.mem_pure.mpr (h _ (Finset.mem_image.mpr ⟨⟨U,hU⟩,Finset.mem_univ _,rfl⟩))

theorem finite_principal_to_finite_complete {I : Type u} (F : Filter I) [F.NeBot]
    (κ : Cardinal.{u}) (hF : FinitePrincipal F) : FiniteCompleteExtensions F κ := by
  obtain ⟨s,hs,he⟩ := hF
  let t := s.image (pure : I → Ultrafilter I)
  apply (finite_complete_ext_iff_intersection F κ).mpr
  refine ⟨t,hs.image _,?_,?_⟩
  · intro U hU
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hU
    intro J _ B hB
    exact Ultrafilter.mem_pure.mpr (Set.mem_iInter.mpr (fun j => Ultrafilter.mem_pure.mp (hB j)))
  · intro A
    rw [he]
    constructor
    · intro h U hU
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hU
      exact Ultrafilter.mem_pure.mpr (h i hi)
    · intro h i hi
      exact Ultrafilter.mem_pure.mp (h _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩))

/-- With no signature bound, the unary universal preservers are precisely
filters generated by nonempty finite sets. -/
theorem unary_all_iff_finite_principal {I : Type u} (F : Filter I) [F.NeBot] :
    (∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → PreservesUnaryAt F κ) ↔ FinitePrincipal F := by
  constructor
  · intro h
    let κ := max ℵ₀ #I
    have hκ : ℵ₀ ≤ κ := le_max_left _ _
    exact finite_complete_to_finite_principal F κ (le_max_right _ _)
      ((universal_unary_filter_iff F κ hκ).mp (h κ hκ))
  · intro h κ hκ
    exact (universal_unary_filter_iff F κ hκ).mpr (finite_principal_to_finite_complete F κ h)

/-- On a countable index set, predecessor powers are Ramsey exactly for
filters generated by finite nonempty sets (not free filters). -/
theorem predecessor_countable_iff {I : Type u} [Countable I] (F : Filter I) [F.NeBot] :
    @Ramsey predLang.{u} (F.Product (NM I))
      (@productStructure _ F predLang (NM I) (fun _ => predStructure)) ↔ FinitePrincipal F := by
  rw [predecessor_iff_finite_countably_complete F,← finite_complete_ext_iff_intersection F ℵ₀]
  exact ⟨finite_complete_to_finite_principal F ℵ₀ Cardinal.mk_le_aleph0,
    finite_principal_to_finite_complete F ℵ₀⟩

theorem predecessor_no_free_filter {I : Type u} [Countable I] (F : Filter I) [F.NeBot]
    (hF : F ≤ cofinite) : ¬ @Ramsey predLang.{u} (F.Product (NM I))
      (@productStructure _ F predLang (NM I) (fun _ => predStructure)) := by
  intro h
  obtain ⟨s,hs,he⟩ := (predecessor_countable_iff F).mp h
  obtain ⟨i,hi⟩ := hs
  have hv : ({i}ᶜ : Set I) ∈ F := hF (by simp [Filter.mem_cofinite])
  exact ((he _).mp hv i hi) (Set.mem_singleton i)

/-- The finite-evaluation definition in the file agrees literally with
Definition 2.4's first entry of some infinite reduction: after any finite
orderly evaluation, append singleton identity evaluations on later rows. -/
theorem finiteReduction_iff_first_entry {L : Language} {A : Type*} [L.Structure A]
    (a : ℕ → A) (x : A) : FiniteReduction (L := L) a x ↔
      ∃ b : ℕ → A, Reduction (L := L) a b ∧ b 0 = x := by
  constructor
  · rintro ⟨t,ht,he⟩
    have hb (l : List ℕ) : ∃ N : ℕ, ∀ k ∈ l, k < N := by
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons j js ih =>
        obtain ⟨N,hN⟩ := ih
        refine ⟨max (j+1) N,?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with he|hk
        · subst k
          exact lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _)
        · exact lt_of_lt_of_le (hN k hk) (le_max_right _ _)
    obtain ⟨N,hN⟩ := hb (leaves t)
    let ts : ℕ → L.Term ℕ := fun n => Nat.casesOn n t (fun k => .var (N+k))
    let b k := (ts k).realize a
    refine ⟨b,⟨ts,?_,?_,fun _ => rfl⟩,he⟩
    · intro n
      cases n with
      | zero => exact ht
      | succ n => exact orderly_var _
    · intro i j hij y hy z hz
      cases j with
      | zero => omega
      | succ j =>
        change z ∈ [N+j] at hz
        have hz' := List.mem_singleton.mp hz
        subst z
        cases i with
        | zero => exact lt_of_lt_of_le (hN y hy) (Nat.le_add_right _ _)
        | succ i =>
          change y ∈ [N+i] at hy
          have hy' := List.mem_singleton.mp hy
          omega
  · rintro ⟨b,⟨ts,hto,_,hv⟩,he⟩
    exact ⟨ts 0,hto 0,(hv 0).trans he⟩

#print axioms finiteReduction_iff_first_entry
#print axioms unary_all_iff_finite_principal
#print axioms predecessor_countable_iff
#print axioms predecessor_no_free_filter
#print axioms universal_unary_filter_iff
#print axioms finite_complete_ext_iff_intersection
#print axioms predecessor_iff_finite_countably_complete
#print axioms bounded_finite_extensions
#print axioms bounded_complete_extension
#print axioms predecessor_iff_bounded
#print axioms unary_ramsey_iff_fixed
#print axioms orbit_both_colors
#print axioms universal_filter_iff
#print axioms universal_filter_all_iff
#print axioms preserving_complete
#print axioms reset_product_not_ramsey
#print axioms complete_preserves
#print axioms projection_product_not_ramsey
#print axioms preserving_decides
end
end RamseyReducedProducts
