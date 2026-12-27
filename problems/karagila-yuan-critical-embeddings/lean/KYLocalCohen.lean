import Mathlib.SetTheory.Cardinal.Arithmetic

/-! The cardinal-bounded, single-coordinate Cohen forcing
`Add(α⁺, ω × α⁺)` used in the uniform-support construction.
Blocks are indexed by naturals; the two large coordinates may have
different types, so the argument does not rely on ordinal arithmetic. -/

namespace KYLocalCohen
open Cardinal
universe u
variable {I D : Type u} {κ : Cardinal.{u}}

abbrev Key (I D : Type u) := ℕ × I × D
abbrev Bits (I D : Type u) := Key I D → Option Bool

def support (p : Bits I D) : Set (Key I D) := {x | p x ≠ none}

def Small (κ : Cardinal.{u}) (p : Bits I D) : Prop := #(support p) < κ

def Extends (r p : Bits I D) : Prop :=
  ∀ ⦃x b⦄, p x = some b → r x = some b

theorem Extends.refl (p : Bits I D) : Extends p p := by
  intro x b h
  exact h

theorem Extends.trans {p q r : Bits I D} (hrq : Extends r q) (hqp : Extends q p) :
    Extends r p := by
  intro x b h
  exact hrq (hqp h)

variable [DecidableEq I]

def swapKey (n : ℕ) (a b : I) (x : Key I D) : Key I D :=
  if x.1 = n then (x.1, Equiv.swap a b x.2.1, x.2.2) else x

@[simp] theorem swapKey_same (n : ℕ) (a b i : I) (d : D) :
    swapKey n a b (n,i,d) = (n,Equiv.swap a b i,d) := by simp [swapKey]

@[simp] theorem swapKey_other {n k : ℕ} (h : k ≠ n) (a b i : I) (d : D) :
    swapKey n a b (k,i,d) = (k,i,d) := by simp [swapKey, h]

theorem swapKey_involutive (n : ℕ) (a b : I) :
    Function.Involutive (swapKey (D := D) n a b) := by
  rintro ⟨k,i,d⟩
  by_cases h : k = n
  · subst k
    simp
  · simp [h]

def blockSwap (n : ℕ) (a b : I) : Equiv.Perm (Key I D) :=
  (swapKey_involutive (D := D) n a b).toPerm (swapKey n a b)

def swapBits (n : ℕ) (a b : I) (p : Bits I D) : Bits I D :=
  fun x => p (swapKey n a b x)

theorem blockSwap_fixes_prefix {m n : ℕ} (hmn : m ≤ n) (a b i : I) (d : D)
    {k : ℕ} (hk : k < m) : blockSwap n a b (k,i,d) = (k,i,d) :=
  swapKey_other (ne_of_lt (lt_of_lt_of_le hk hmn)) a b i d

theorem swapBits_small {p : Bits I D} (hp : Small κ p) (n : ℕ) (a b : I) :
    Small κ (swapBits n a b p) := by
  let e : support (swapBits n a b p) ≃ support p :=
    { toFun := fun x => ⟨swapKey n a b x.1, x.2⟩
      invFun := fun x => ⟨swapKey n a b x.1, by
        change p (swapKey n a b (swapKey n a b x.1)) ≠ none
        rw [swapKey_involutive]
        exact x.2⟩
      left_inv := fun x => Subtype.ext (swapKey_involutive n a b x.1)
      right_inv := fun x => Subtype.ext (swapKey_involutive n a b x.1) }
  unfold Small
  rw [Cardinal.mk_congr e]
  exact hp

theorem swapBits_extends {p q : Bits I D} (hq : Extends q p) (n : ℕ) (a b : I) :
    Extends (swapBits n a b q) (swapBits n a b p) := by
  intro x b h
  exact hq h

def usedRows (p : Bits I D) : Set I := (fun (x : Key I D) => x.2.1) '' support p
def usedColumns (p : Bits I D) : Set D := (fun (x : Key I D) => x.2.2) '' support p

theorem exists_fresh_image {T U : Type u} {s : Set T} (f : T → U)
    (hs : #s < κ) (hU : κ ≤ #U) : ∃ y, y ∉ f '' s := by
  classical
  by_contra! h
  have ht : f '' s = Set.univ := Set.eq_univ_of_forall h
  have hle : #U ≤ #s := by
    have h' := Cardinal.mk_image_le (f := f) (s := s)
    rwa [ht, Cardinal.mk_univ] at h'
  exact (not_lt_of_ge (hU.trans hle)) hs

omit [DecidableEq I] in
theorem exists_fresh_row (hκ : ℵ₀ ≤ κ) {p : Bits I D} (hp : Small κ p) (hI : κ ≤ #I) (a : I) :
    ∃ b, b ≠ a ∧ b ∉ usedRows p := by
  have hs : #(insert a (usedRows p) : Set I) < κ := by
    have hrows : #(usedRows p) < κ := Cardinal.mk_image_le.trans_lt hp
    exact Cardinal.mk_insert_le.trans_lt
      (Cardinal.add_lt_of_lt hκ hrows (Cardinal.one_lt_aleph0.trans_le hκ))
  obtain ⟨b, hb⟩ := exists_fresh_image id hs hI
  have he : b ∉ insert a (usedRows p) := fun hx => hb ⟨b, hx, rfl⟩
  exact ⟨b, fun h => he (h ▸ Set.mem_insert _ _), fun h => he (Set.mem_insert_of_mem _ h)⟩

omit [DecidableEq I] in
theorem row_none {p : Bits I D} {b : I} (hb : b ∉ usedRows p)
    (k : ℕ) (d : D) : p (k,b,d) = none := by
  by_contra h
  exact hb ⟨(k,b,d), h, rfl⟩

omit [DecidableEq I] in
theorem column_none {p : Bits I D} {d : D} (hd : d ∉ usedColumns p)
    (k : ℕ) (i : I) : p (k,i,d) = none := by
  by_contra h
  exact hd ⟨(k,i,d), h, rfl⟩

def Agree (p q : Bits I D) : Prop :=
  ∀ ⦃x v w⦄, p x = some v → q x = some w → v = w

theorem swapBits_agree {p : Bits I D} (n : ℕ) (a b : I)
    (hb : b ∉ usedRows p) : Agree p (swapBits n a b p) := by
  classical
  intro x v w hv hw
  rcases x with ⟨k,i,d⟩
  change p (swapKey n a b (k,i,d)) = some w at hw
  by_cases hk : k = n
  · subst k
    rw [swapKey_same] at hw
    by_cases ha' : i = a
    · subst i
      rw [Equiv.swap_apply_left, row_none hb] at hw
      contradiction
    by_cases hb' : i = b
    · subst i
      rw [row_none hb] at hv
      contradiction
    rw [Equiv.swap_apply_of_ne_of_ne ha' hb', hv] at hw
    exact Option.some.inj hw
  · rw [swapKey_other hk, hv] at hw
    exact Option.some.inj hw

def merge (p q : Bits I D) : Bits I D :=
  fun x => match p x with
    | none => q x
    | some b => some b

omit [DecidableEq I] in
theorem merge_extends_left (p q : Bits I D) : Extends (merge p q) p := by
  intro x b h
  simp [merge, h]

omit [DecidableEq I] in
theorem merge_extends_right {p q : Bits I D} (h : Agree p q) : Extends (merge p q) q := by
  intro x w hw
  cases hp : p x with
  | none => simp [merge, hp, hw]
  | some v => simp [merge, hp, h hp hw]

omit [DecidableEq I] in
theorem merge_small (hκ : ℵ₀ ≤ κ) {p q : Bits I D}
    (hp : Small κ p) (hq : Small κ q) : Small κ (merge p q) := by
  have hsub : support (merge p q) ⊆ support p ∪ support q := by
    intro x hx
    by_cases hp' : p x = none
    · right
      simpa [support, merge, hp'] using hx
    · exact Or.inl hp'
  exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
    ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ hp hq))

def write [DecidableEq D] (p : Bits I D) (x : Key I D) (b : Bool) : Bits I D :=
  Function.update p x (some b)

theorem write_extends [DecidableEq D] {p : Bits I D} {x : Key I D}
    (hx : p x = none) (w : Bool) : Extends (write p x w) p := by
  intro y v hv
  by_cases h : y = x
  · subst y
    rw [hx] at hv
    contradiction
  · simpa [write, Function.update_of_ne h] using hv

theorem write_small [DecidableEq D] (hκ : ℵ₀ ≤ κ) {p : Bits I D}
    (hp : Small κ p) (x : Key I D) (b : Bool) : Small κ (write p x b) := by
  have hsub : support (write p x b) ⊆ insert x (support p) := by
    intro y hy
    by_cases h : y = x
    · subst y
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (by simpa [support, write, Function.update_of_ne h] using hy)
  exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
    ((Cardinal.mk_insert_le).trans_lt (Cardinal.add_lt_of_lt hκ hp (Cardinal.one_lt_aleph0.trans_le hκ)))

/-- At any prescribed block (n), every small condition has a fresh row
(b) disjoint from the nominated row (a). The condition and its translate
by that swap have an explicit common extension, which forces the Cohen rows
(a,b) to differ at a fresh column. -/
theorem fresh_transposition (hκ : ℵ₀ ≤ κ) (hI : κ ≤ #I) (hD : κ ≤ #D)
    {p : Bits I D} (hp : Small κ p) (n : ℕ) (a : I) :
    ∃ (b : I) (d : D) (r : Bits I D),
      b ≠ a ∧ b ∉ usedRows p ∧ Small κ r ∧ Extends r p ∧
      Extends r (swapBits n a b p) ∧ r (n,a,d) = some false ∧ r (n,b,d) = some true := by
  classical
  obtain ⟨b, hba, hb⟩ := exists_fresh_row hκ hp hI a
  let q := merge p (swapBits n a b p)
  have hq : Small κ q := merge_small hκ hp (swapBits_small hp n a b)
  obtain ⟨d, hd⟩ := exists_fresh_image (fun (x : Key I D) => x.2.2) hq hD
  have ha' := column_none (p := q) hd n a
  have hb' := column_none (p := q) hd n b
  have hkey : (n,b,d) ≠ (n,a,d) := fun h => hba (congrArg (fun (x : Key I D) => x.2.1) h)
  let r₀ := write q (n,a,d) false
  have hb₀ : r₀ (n,b,d) = none := by
    simpa [r₀, write, Function.update_of_ne hkey] using hb'
  let r := write r₀ (n,b,d) true
  have hre : Extends r q := (write_extends hb₀ true).trans (write_extends ha' false)
  have hrs : Small κ r := write_small hκ (write_small hκ hq _ _) _ _
  refine ⟨b, d, r, hba, hb, hrs, hre.trans (merge_extends_left _ _),
    hre.trans (merge_extends_right (swapBits_agree n a b hb)), ?_, ?_⟩
  · simp [r, r₀, write, Function.update_of_ne (Ne.symm hkey)]
  · simp [r, write]

/-- A total binary assignment actually extends the displayed condition. -/
def Realizes (g : Key I D → Bool) (p : Bits I D) : Prop :=
  ∀ ⦃x b⦄, p x = some b → g x = b

omit [DecidableEq I] in
/-- A forced distinguishing bit really distinguishes the full Cohen rows. -/
theorem rows_ne_of_realizes {g : Key I D → Bool} {p : Bits I D}
    (hg : Realizes g p) {n : ℕ} {a b : I} {d : D}
    (ha : p (n,a,d) = some false) (hb : p (n,b,d) = some true) :
    (fun z => g (n,a,z)) ≠ (fun z => g (n,b,z)) := by
  intro heq
  have h := congrFun heq d
  rw [hg ha, hg hb] at h
  contradiction

abbrev Condition (κ : Cardinal.{u}) (I D : Type u) :=
  {p : Bits I D // Small κ p}

def swapCondition (n : ℕ) (a b : I) (p : Condition κ I D) : Condition κ I D :=
  ⟨swapBits n a b p.1, swapBits_small p.2 n a b⟩

/-- Only the forcing-interface facts needed after the combinatorial
construction. In the symmetric extension these come from strengthening,
the symmetry lemma for a name invariant under swaps of blocks ≥ m, and the forcing
theorem for inequality of two Cohen subsets. `decides` below is the
separate density statement supplied by an assumed choice name. -/
structure ChoiceValueForcing (κ : Cardinal.{u}) (I D : Type u) [DecidableEq I]
    (m : ℕ) where
  forcesValue : Condition κ I D → ℕ → I → Prop
  strengthen : ∀ ⦃q r n a⦄, Extends r.1 q.1 → forcesValue q n a → forcesValue r n a
  swaps : ∀ ⦃q n a⦄ b, m ≤ n → forcesValue q n a →
    forcesValue (swapCondition n a b q) n b
  incompatible : ∀ ⦃q n a b d⦄, q.1 (n,a,d) = some false →
    q.1 (n,b,d) = some true → forcesValue q n a → forcesValue q n b → False

/-- The local no-choice contradiction: no forceable decision exists at
an unsupported block under the stated forcing-interface laws. -/
theorem no_supported_choice_value (hκ : ℵ₀ ≤ κ) (hI : κ ≤ #I) (hD : κ ≤ #D)
    {m n : ℕ} (F : ChoiceValueForcing κ I D m) (hmn : m ≤ n)
    {q : Condition κ I D} {a : I} : ¬ F.forcesValue q n a := by
  intro hq
  obtain ⟨b, d, r, _, _, hr, hrq, hrswap, ha, hb⟩ := fresh_transposition hκ hI hD q.2 n a
  let r' : Condition κ I D := ⟨r, hr⟩
  have hleft : F.forcesValue r' n a := F.strengthen hrq hq
  have hright : F.forcesValue r' n b := F.strengthen hrswap (F.swaps b hmn hq)
  exact F.incompatible ha hb hleft hright

/-- A name supported on the first `m` blocks cannot supply decisions
for a total choice function at every natural index. This theorem uses
explicit forcing-interface hypotheses and does not assert a construction
of the symmetric extension. -/
theorem no_supported_total_choice (hκ : ℵ₀ ≤ κ) (hI : κ ≤ #I) (hD : κ ≤ #D)
    {m : ℕ} (F : ChoiceValueForcing κ I D m) (p : Condition κ I D)
    (decides : ∀ n, ∃ q : Condition κ I D, Extends q.1 p.1 ∧ ∃ a, F.forcesValue q n a) :
    False := by
  obtain ⟨q, _, a, hq⟩ := decides m
  exact no_supported_choice_value hκ hI hD F le_rfl hq

end KYLocalCohen

#print axioms KYLocalCohen.blockSwap_fixes_prefix
#print axioms KYLocalCohen.fresh_transposition
#print axioms KYLocalCohen.rows_ne_of_realizes
#print axioms KYLocalCohen.no_supported_total_choice

