import FMFunctionGraphs

/-! Exact finite-rank scope for applying the classical FM theorem and
Jech–Sochor first embedding theorem. Those general model-existence and
transfer theorems are literature inputs, not axioms introduced in Lean. -/
namespace FiniteDivision.FM
open Set

/-- The cumulative inclusion of each full ambient rank into the next. -/
def up : (n : ℕ) → Rank n → Rank (n+1)
  | 0,a => atom 1 a
  | n+1,Sum.inl a => atom (n+2) a
  | n+1,Sum.inr s => node (up n '' s)

theorem up_inj (n : ℕ) : Function.Injective (up n) := by
  induction n with
  | zero => exact atom_injective _
  | succ n ih =>
    intro x y eq
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have h : (Sum.inl a : Rank (n+2)) = Sum.inl b := eq
        exact congrArg Sum.inl (Sum.inl.inj h)
      | inr t =>
        have h : (Sum.inl a : Rank (n+2)) = Sum.inr (up n '' t) := eq
        exact (Sum.inl_ne_inr h).elim
    | inr s =>
      cases y with
      | inl a =>
        have h : (Sum.inr (up n '' s) : Rank (n+2)) = Sum.inl a := eq
        exact (Sum.inl_ne_inr h.symm).elim
      | inr t =>
        have e := node_injective (show node (up n '' s) = node (up n '' t) from eq)
        have est : s=t := by
          ext z
          constructor
          · intro hz
            obtain ⟨z',hz',he⟩ := e ▸ Set.mem_image_of_mem (up n) hz
            exact ih he ▸ hz'
          · intro hz
            obtain ⟨z',hz',he⟩ := e.symm ▸ Set.mem_image_of_mem (up n) hz
            exact ih he ▸ hz'
        exact congrArg Sum.inr est

theorem act_up (p : Equiv.Perm Atom) (n : ℕ) (x : Rank n) :
    rankPerm p (n+1) (up n x) = up n (rankPerm p n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases x with
    | inl a => rfl
    | inr s =>
      change node (rankPerm p (n+1) '' (up n '' s)) = node (up n '' (rankPerm p n '' s))
      apply congrArg node
      rw [Set.image_image,Set.image_image]
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,(ih x).symm⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,ih x⟩

theorem up_support_iff {n : ℕ} (x : Rank n) (S : Finset Atom) :
    HasSupport (up n x) S ↔ HasSupport x S := by
  constructor
  · intro h g hg
    exact up_inj n ((act_up g.atomPerm n x).symm.trans (h g hg))
  · intro h g hg
    rw [act_up,h g hg]

theorem up_HS_iff : ∀ n (x : Rank n), HS (n+1) (up n x) ↔ HS n x := by
  intro n
  induction n with
  | zero =>
    intro x
    change Symmetric (up 0 x) ↔ Symmetric x
    exact exists_congr (up_support_iff x)
  | succ n ih =>
    intro x
    cases x with
    | inl a =>
      change Symmetric (up (n+1) (atom (n+1) a)) ↔ Symmetric (atom (n+1) a)
      exact exists_congr (up_support_iff (atom (n+1) a))
    | inr s =>
      change (Symmetric (up (n+1) (node s)) ∧ ∀ y∈up n '' s, HS (n+1) y) ↔
        (Symmetric (node s) ∧ ∀ y∈s, HS n y)
      refine and_congr (exists_congr (up_support_iff (node s))) ?_
      constructor
      · intro h y hy
        exact (ih y).mp (h (up n y) (Set.mem_image_of_mem _ hy))
      · intro h y ⟨x,hx,e⟩
        exact e ▸ (ih x).mpr (h x hx)

/-- Membership agrees across the cumulative power-set embeddings. -/
theorem up_mem_iff {n : ℕ} (x : Rank n) (y : Rank (n+1)) :
    mem (up n x) (up (n+1) y) ↔ mem x y := by
  cases y with
  | inl a => rfl
  | inr s =>
    change up n x ∈ up n '' s ↔ x∈s
    exact ⟨fun ⟨y,hy,he⟩ => up_inj n he ▸ hy,fun h => Set.mem_image_of_mem _ h⟩

/-- Pointwise stabilizers of finite atom sets in the actual subgroup. -/
def stabilizer (S : Finset Atom) : Subgroup GadgetGroup where
  carrier := {g | ∀ a∈S, g.val a=a}
  one_mem' := fun _ _ => rfl
  mul_mem' := by intro g h hg hh a ha; change g.val (h.val a)=a; rw [hh a ha,hg a ha]
  inv_mem' := by
    intro g hg a ha
    change g.val.symm a=a
    exact g.val.injective ((g.val.apply_symm_apply a).trans (hg a ha).symm)

def SupportFilter (H : Subgroup GadgetGroup) : Prop := ∃ S, stabilizer S ≤ H

theorem filter_univ : SupportFilter ⊤ := ⟨∅,le_top⟩
theorem filter_upward {H K : Subgroup GadgetGroup} (h : SupportFilter H) (hk : H≤K) :
    SupportFilter K := let ⟨S,hS⟩ := h; ⟨S,hS.trans hk⟩
theorem filter_inter {H K : Subgroup GadgetGroup} (h : SupportFilter H) (k : SupportFilter K) :
    SupportFilter (H⊓K) := by
  classical
  obtain ⟨S,hS⟩ := h
  obtain ⟨T,hT⟩ := k
  exact ⟨S∪T,fun g hg => ⟨hS (fun a ha => hg a (Finset.mem_union_left _ ha)),
    hT (fun a ha => hg a (Finset.mem_union_right _ ha))⟩⟩
theorem filter_atom (a : Atom) : SupportFilter (stabilizer {a}) := by
  classical exact ⟨{a},le_rfl⟩

/-- Conjugating a pointwise stabilizer translates its finite support.
This is exactly normality of the generated filter. -/
theorem filter_conjugate (H : Subgroup GadgetGroup) (h : SupportFilter H) (p : GadgetGroup) :
    ∃ T, ∀ g ∈ stabilizer T, p⁻¹*g*p ∈ H := by
  classical
  obtain ⟨S,hS⟩ := h
  refine ⟨S.image p.val,fun g hg => hS ?_⟩
  intro a ha
  change p.val.symm (g.val (p.val a)) = a
  rw [hg (p.val a) (Finset.mem_image.mpr ⟨a,ha,rfl⟩),p.val.symm_apply_apply]

/-- The filter is proper: no finite support fixes every free gadget
transposition, so its stabilizer is not the trivial subgroup. -/
theorem filter_proper : ¬ SupportFilter (⊥ : Subgroup GadgetGroup) := by
  rintro ⟨S,hS⟩
  let i := (supportedIndices S).sup id + 1
  let j := (supportedIndices S).sup id + 2
  have hi : i ∉ supportedIndices S := by simpa [i] using huge_index S 0
  have hj : j ∉ supportedIndices S := by simpa [j,Nat.add_assoc] using huge_index S 1
  let g := shuffle (Equiv.swap i j)
  let p : GadgetGroup := ⟨g.atomPerm,⟨g,rfl⟩⟩
  have hp : p ∈ stabilizer S := fix_swap S hi hj
  have eq : p=1 := Subgroup.mem_bot.mp (hS hp)
  have eq' := congrArg (fun p : GadgetGroup => p.val (Sum.inr (i,0) : Atom)) eq
  change Sum.inr (Equiv.swap i j i,0) = Sum.inr (i,0) at eq'
  have e := congrArg Prod.fst (Sum.inr.inj eq')
  rw [Equiv.swap_apply_left] at e
  dsimp [i,j] at e
  omega

/-- No omitted permutation in the actual subgroup: the concrete Move
description is surjective by construction. -/
theorem support_exact {n : ℕ} (x : Rank n) (S : Finset Atom) :
    HasSupport x S ↔ ∀ g : GadgetGroup, g∈stabilizer S → rankPerm g.val n x=x := by
  constructor
  · intro h g hg
    obtain ⟨m,hm⟩ := g.property
    have fm : Fixes m S := fun a ha => by rw [hm]; exact hg a ha
    rw [←hm]; exact h m fm
  · intro h g hg
    exact h ⟨g.atomPerm,⟨g,rfl⟩⟩ hg

/-- The finite-rank HS predicate is exactly hereditary symmetry relative
to the normal filter: each node is supported by a finite pointwise
stabilizer and each member recursively has the same property. -/
def FilterSymmetric {n : ℕ} (x : Rank n) : Prop :=
  ∃ H : Subgroup GadgetGroup, SupportFilter H ∧ ∀ g∈H, rankPerm g.val n x=x

theorem symm_filter_iff {n : ℕ} (x : Rank n) : Symmetric x ↔ FilterSymmetric x := by
  constructor
  · rintro ⟨S,hS⟩
    exact ⟨stabilizer S,⟨S,le_rfl⟩,(support_exact x S).mp hS⟩
  · rintro ⟨H,⟨S,hS⟩,hH⟩
    exact ⟨S,(support_exact x S).mpr (fun g hg => hH g (hS hg))⟩

def FilterHS : (n : ℕ) → Rank n → Prop
  | 0,a => FilterSymmetric a
  | n+1,Sum.inl a => FilterSymmetric (atom (n+1) a)
  | n+1,Sum.inr s => FilterSymmetric (node s) ∧ ∀ x∈s, FilterHS n x

theorem filterHS_iff (n : ℕ) (x : Rank n) : FilterHS n x ↔ HS n x := by
  induction n with
  | zero => exact (symm_filter_iff x).symm
  | succ n ih =>
    cases x with
    | inl a => exact (symm_filter_iff (atom (n+1) a)).symm
    | inr s =>
      change (FilterSymmetric (node s) ∧ ∀ x∈s, FilterHS n x) ↔
        (Symmetric (node s) ∧ ∀ x∈s, HS n x)
      exact and_congr (symm_filter_iff (node s)).symm
        (forall_congr' fun x => forall_congr' fun _ => ih x)

theorem twice_atMost16 : AtMost 16 twice := by
  intro b
  obtain ⟨e⟩ := twice_exactly16 b
  exact ⟨e.toEmbedding⟩

/-- All hypotheses for the bounded-rank transfer, including actual model
membership described by the normal filter rather than an abstract
equivariance assumption. -/
theorem question5_2_transfer_data :
    FilterHS 3 Two ∧ FilterHS 3 Aset ∧ FilterHS 3 Bset ∧
    FilterHS 5 A2set ∧ FilterHS 5 B2set ∧
    (∀ p : Rank 4, mem p A2set ↔ ∃ x y, mem x Two ∧ mem y Aset ∧ p=pair x y) ∧
    (∀ p : Rank 4, mem p B2set ↔ ∃ x y, mem x Two ∧ mem y Bset ∧ p=pair x y) ∧
    (∃ H : Rank 7, FilterHS 7 H ∧ FunctionalGraph a2Code b2Code H ∧
      GraphExactly 16 a2Code b2Code H ∧ GraphAtMost 16 a2Code b2Code H) ∧
    (∀ F : Rank 5, FilterHS 5 F → FunctionalGraph aCode bCode F →
      ¬ GraphAtMost 16 aCode bCode F) ∧
    (∃ F : Rank 5, FilterHS 5 F ∧ FunctionalGraph aCode bCode F ∧ GraphAtMost 17 aCode bCode F) := by
  obtain ⟨ht,ha,hb,ha2,hb2,_,hno,hen⟩ := question5_2_fm
  refine ⟨(filterHS_iff 3 Two).mpr ht,(filterHS_iff 3 Aset).mpr ha,(filterHS_iff 3 Bset).mpr hb,
    (filterHS_iff 5 A2set).mpr ha2,(filterHS_iff 5 B2set).mpr hb2,A2_product,B2_product,?_,?_,?_⟩
  · have sup : HasSupport (graph a2Code b2Code twice) ∅ :=
      (graph_support_iff a2Code_inj b2Code_inj actA2 actB2 actA2_surj act_a2 act_b2 twice ∅).mpr
        (fun g _ a => twice_equivariant g a)
    exact ⟨graph a2Code b2Code twice,
      (filterHS_iff 7 _).mpr (graph_HS sup a2Code_HS b2Code_HS),
      graph_functional a2Code_inj b2Code_inj twice,graph_exact a2Code_inj b2Code_inj twice_exactly16,
      (graph_bounded_iff a2Code_inj b2Code_inj twice 16).mpr twice_atMost16⟩
  · exact fun F hs => hno F ((filterHS_iff 5 F).mp hs)
  · obtain ⟨F,hF,hfun,hbound⟩ := hen
    exact ⟨F,(filterHS_iff 5 F).mpr hF,hfun,hbound⟩

#print axioms question5_2_transfer_data
#print axioms filter_proper
#print axioms filter_conjugate
#print axioms filterHS_iff
#print axioms up_HS_iff
#print axioms up_mem_iff

end FiniteDivision.FM
