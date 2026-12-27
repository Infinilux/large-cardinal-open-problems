import KYLocalCohen

/-! Single-coordinate restriction and compatibility in the Easton product.
The set of cutoff stages is a parameter; in the application it is the set
of infinite regular cardinals at most the measurable cardinal. -/

namespace KYEastonCohen
open Cardinal KYLocalCohen
universe u v
variable {A : Type u} {O : Type v} [LinearOrder O] [DecidableEq A]
variable {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → O} {cutoffs : Set O}

def EastonBounded (stage : A → O) (cutoffs : Set O) (s : Set A) : Prop :=
  ∀ δ ∈ cutoffs, ∃ β < δ, ∀ ⦃a⦄, a ∈ s → stage a < δ → stage a ≤ β

omit [DecidableEq A] in
theorem EastonBounded.mono {s t : Set A} (ht : EastonBounded stage cutoffs t)
    (h : s ⊆ t) : EastonBounded stage cutoffs s := by
  intro δ hδ
  obtain ⟨β,hβ,hbound⟩ := ht δ hδ
  refine ⟨β,hβ,?_⟩
  intro a ha hstage
  exact hbound (h ha) hstage

omit [DecidableEq A] in
theorem EastonBounded.insert {s : Set A} (hs : EastonBounded stage cutoffs s)
    (a : A) : EastonBounded stage cutoffs (insert a s) := by
  intro δ hδ
  obtain ⟨β,hβ,hbound⟩ := hs δ hδ
  by_cases ha : stage a < δ
  · refine ⟨max β (stage a), max_lt hβ ha, ?_⟩
    intro b hb hbd
    rcases Set.mem_insert_iff.mp hb with heq | ht
    · rw [heq]
      exact le_max_right _ _
    · exact (hbound ht hbd).trans (le_max_left _ _)
  · refine ⟨β,hβ,?_⟩
    intro b hb hbd
    rcases Set.mem_insert_iff.mp hb with heq | ht
    · exact (ha (heq ▸ hbd)).elim
    · exact hbound ht hbd

abbrev LocalFamily (I D : A → Type u) (ν : A → Cardinal.{u}) :=
  ∀ a, KYLocalCohen.Condition (ν a) (I a) (D a)

def activeSupport (q : LocalFamily I D ν) : Set A :=
  {a | ∃ x b, (q a).1 x = some b}

@[ext] structure EastonCondition (I D : A → Type u) (ν : A → Cardinal.{u})
    (stage : A → O) (cutoffs : Set O) where
  localCondition : LocalFamily I D ν
  bounded : EastonBounded stage cutoffs (activeSupport localCondition)

local notation "ℙ" => EastonCondition I D ν stage cutoffs

def Extends (r p : ℙ) : Prop :=
  ∀ a, KYLocalCohen.Extends (r.localCondition a).1 (p.localCondition a).1

theorem active_update_subset (p : LocalFamily I D ν)
    (a : A) (q : KYLocalCohen.Condition (ν a) (I a) (D a)) :
    activeSupport (Function.update p a q) ⊆ insert a (activeSupport p) := by
  intro b hb
  by_cases h : b = a
  · exact Set.mem_insert_iff.mpr (Or.inl h)
  · have he : b ∈ activeSupport p := by
      simpa [activeSupport, Function.update_of_ne h] using hb
    exact Set.mem_insert_of_mem _ he

def setLocal (p : ℙ) (a : A) (q : KYLocalCohen.Condition (ν a) (I a) (D a)) : ℙ :=
  ⟨Function.update p.localCondition a q, (p.bounded.insert a).mono (active_update_subset _ _ _)⟩

@[simp] theorem setLocal_same (p : ℙ) (a : A) (q : KYLocalCohen.Condition (ν a) (I a) (D a)) :
    (setLocal p a q).localCondition a = q := Function.update_self _ _ _

@[simp] theorem setLocal_other (p : ℙ) {a b : A} (hne : b ≠ a)
    (q : KYLocalCohen.Condition (ν a) (I a) (D a)) :
    (setLocal p a q).localCondition b = p.localCondition b := Function.update_of_ne hne _ _

def swapAt (p : ℙ) (a : A) [DecidableEq (I a)] (n : ℕ) (i j : I a) : ℙ :=
  setLocal p a (swapCondition n i j (p.localCondition a))

omit [LinearOrder O] [DecidableEq A] in
/-- The permitted swap moves at most two row indices in its block. -/
theorem localSwap_support_small {T : Type u} [DecidableEq T]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (i j : T) :
    #({x : T | Equiv.swap i j x ≠ x} : Set T) < κ := by
  have hsub : {x : T | Equiv.swap i j x ≠ x} ⊆ ({i,j} : Set T) := by
    intro x hx
    change Equiv.swap i j x ≠ x at hx
    rw [Equiv.swap_apply_ne_self_iff] at hx
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx.2
  exact (((Set.finite_singleton j).insert i).subset hsub).lt_aleph0.trans_le hκ

/-- The local-row automorphism data for a transposition at coordinate `a`,
in block `n`, with all other coordinates and blocks unchanged. -/
def rowSwapAt (a : A) [DecidableEq (I a)] (n : ℕ) (i j : I a) :
    ∀ b : A, ℕ → Equiv.Perm (I b) :=
  Function.update (fun b _ => Equiv.refl (I b)) a
    (fun k => if k = n then Equiv.swap i j else Equiv.refl (I a))

@[simp] theorem rowSwapAt_other {a b : A} [DecidableEq (I a)]
    (h : b ≠ a) (n k : ℕ) (i j : I a) :
    rowSwapAt a n i j b k = Equiv.refl (I b) := by
  simp [rowSwapAt, Function.update_of_ne h]

@[simp] theorem rowSwapAt_same (a : A) [DecidableEq (I a)] (n : ℕ) (i j : I a) :
    rowSwapAt a n i j a n = Equiv.swap i j := by simp [rowSwapAt]

theorem rowSwapAt_small (a b : A) [DecidableEq (I a)] (n k : ℕ) (i j : I a)
    (hν : ∀ b, ℵ₀ ≤ ν b) :
    #({x : I b | rowSwapAt a n i j b k x ≠ x} : Set (I b)) < ν b := by
  classical
  by_cases hb : b = a
  · subst b
    by_cases hk : k = n
    · subst k
      simpa using localSwap_support_small (hν a) i j
    · simp [rowSwapAt,hk]
      exact Cardinal.aleph0_pos.trans_le (hν a)
  · simp [hb]
    exact Cardinal.aleph0_pos.trans_le (hν b)

theorem rowSwapAt_fixes_prefix (a b : A) [DecidableEq (I a)]
    {m n k : ℕ} (hmn : m ≤ n) (hkm : k < m) (i j : I a) :
    rowSwapAt a n i j b k = Equiv.refl (I b) := by
  by_cases hb : b = a
  · subst b
    simp [rowSwapAt,ne_of_lt (hkm.trans_le hmn)]
  · simp [hb]

theorem rowSwapAt_easton (a : A) [DecidableEq (I a)] (n : ℕ) (i j : I a)
    (hnonzero : ∀ δ ∈ cutoffs, ∃ β, β < δ) :
    EastonBounded stage cutoffs {b | ∃ k, rowSwapAt a n i j b k ≠ Equiv.refl (I b)} := by
  have hempty : EastonBounded stage cutoffs (∅ : Set A) := by
    intro δ hd
    obtain ⟨β,hβ⟩ := hnonzero δ hd
    exact ⟨β,hβ,fun {_} ha => (Set.notMem_empty _ ha).elim⟩
  apply (hempty.insert a).mono
  intro b hb
  by_cases h : b = a
  · simp [h]
  · obtain ⟨k,hk⟩ := hb
    exact (hk (rowSwapAt_other h n k i j)).elim

theorem swapAt_eval (p : ℙ) (a b : A) [DecidableEq (I a)] (n k : ℕ)
    (i j : I a) (x : I b) (d : D b) :
    ((swapAt p a n i j).localCondition b).1 (k,x,d) =
      (p.localCondition b).1 (k,rowSwapAt a n i j b k x,d) := by
  by_cases hb : b = a
  · subst b
    by_cases hk : k = n
    · subst k
      simp [swapAt,swapCondition,swapBits]
    · simp [swapAt,swapCondition,swapBits,rowSwapAt,hk]
  · simp [swapAt,hb]

theorem swapAt_involutive (a : A) [DecidableEq (I a)] (n : ℕ) (i j : I a) :
    Function.Involutive (fun (q : ℙ) => swapAt q a n i j) := by
  intro q
  apply EastonCondition.ext
  funext b
  by_cases hb : b = a
  · subst b
    simp only [swapAt, setLocal_same]
    apply Subtype.ext
    funext x
    exact congrArg (q.localCondition a).1 (swapKey_involutive n i j x)
  · simp [swapAt,hb]

theorem swapAt_extends (a : A) [DecidableEq (I a)] (n : ℕ) (i j : I a)
    {p q : ℙ} (h : Extends q p) : Extends (swapAt q a n i j) (swapAt p a n i j) := by
  intro b
  by_cases hb : b = a
  · subst b
    simpa [swapAt,swapCondition] using swapBits_extends (h a) n i j
  · simpa [swapAt,hb] using h b

theorem swapAt_extends_iff (a : A) [DecidableEq (I a)] (n : ℕ) (i j : I a)
    (p q : ℙ) : Extends (swapAt q a n i j) (swapAt p a n i j) ↔ Extends q p := by
  refine ⟨?_,swapAt_extends a n i j⟩
  intro h
  have h' := swapAt_extends a n i j h
  have hq : swapAt (swapAt q a n i j) a n i j = q := swapAt_involutive a n i j q
  have hp : swapAt (swapAt p a n i j) a n i j = p := swapAt_involutive a n i j p
  rw [hq,hp] at h'
  exact h'

def swapPermAt (a : A) [DecidableEq (I a)] (n : ℕ) (i j : I a) :
    Equiv.Perm ℙ :=
  (swapAt_involutive a n i j).toPerm (fun p => swapAt p a n i j)

theorem fresh_transposition (p : ℙ) (a : A) [DecidableEq (I a)]
    (hν : ℵ₀ ≤ ν a) (hI : ν a ≤ #(I a)) (hD : ν a ≤ #(D a))
    (n : ℕ) (i : I a) :
    ∃ (j : I a) (d : D a) (r : ℙ),
      j ≠ i ∧ j ∉ usedRows (p.localCondition a).1 ∧
      Extends r p ∧ Extends r (swapAt p a n i j) ∧
      (r.localCondition a).1 (n,i,d) = some false ∧
      (r.localCondition a).1 (n,j,d) = some true ∧
      (∀ b ≠ a, r.localCondition b = p.localCondition b) := by
  obtain ⟨j, d, v, hji, hj, hvs, hvp, hvq, hi, hj'⟩ :=
    KYLocalCohen.fresh_transposition hν hI hD (p.localCondition a).2 n i
  let r := setLocal p a ⟨v,hvs⟩
  refine ⟨j,d,r,hji,hj,?_,?_,?_,?_,?_⟩
  · intro b
    by_cases h : b = a
    · subst b
      simpa [r] using hvp
    · simpa [r,h] using KYLocalCohen.Extends.refl (p.localCondition b).1
  · intro b
    by_cases h : b = a
    · subst b
      simpa [r,swapAt,swapCondition] using hvq
    · simpa [r,swapAt,h] using KYLocalCohen.Extends.refl (p.localCondition b).1
  · simpa [r] using hi
  · simpa [r] using hj'
  · intro b hb
    exact setLocal_other p hb _

/-- The only external forcing facts used in the Easton-product proof:
monotonicity, symmetry under the supported swap, and logical consistency
after a condition decides unequal bits on the two nominated rows. -/
structure ChoiceValueForcing (I D : A → Type u) (ν : A → Cardinal.{u})
    (stage : A → O) (cutoffs : Set O) (a : A) [DecidableEq (I a)] (m : ℕ) where
  forcesValue : EastonCondition I D ν stage cutoffs → ℕ → I a → Prop
  strengthen : ∀ ⦃q r n i⦄, Extends r q → forcesValue q n i → forcesValue r n i
  swaps : ∀ ⦃q n i⦄ j, m ≤ n → forcesValue q n i →
    forcesValue (swapAt q a n i j) n j
  incompatible : ∀ ⦃q n i j d⦄, (q.localCondition a).1 (n,i,d) = some false →
    (q.localCondition a).1 (n,j,d) = some true → forcesValue q n i → forcesValue q n j → False

theorem no_supported_total_choice (a : A) [DecidableEq (I a)]
    (hν : ℵ₀ ≤ ν a) (hI : ν a ≤ #(I a)) (hD : ν a ≤ #(D a))
    {m : ℕ} (F : ChoiceValueForcing I D ν stage cutoffs a m) (p : ℙ)
    (decides : ∀ n, ∃ q : ℙ, Extends q p ∧ ∃ i, F.forcesValue q n i) :
    False := by
  obtain ⟨q, _, i, hq⟩ := decides m
  obtain ⟨j,d,r,_,_,hrq,hrswap,hi,hj,_⟩ := fresh_transposition q a hν hI hD m i
  exact F.incompatible hi hj (F.strengthen hrq hq) (F.strengthen hrswap (F.swaps j le_rfl hq))

end KYEastonCohen

#print axioms KYEastonCohen.rowSwapAt_small
#print axioms KYEastonCohen.rowSwapAt_easton
#print axioms KYEastonCohen.rowSwapAt_fixes_prefix
#print axioms KYEastonCohen.swapAt_eval
#print axioms KYEastonCohen.swapAt_extends_iff
#print axioms KYEastonCohen.fresh_transposition
#print axioms KYEastonCohen.no_supported_total_choice
