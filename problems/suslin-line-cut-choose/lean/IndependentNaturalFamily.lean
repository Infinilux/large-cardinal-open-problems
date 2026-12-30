import CubeParityTarget
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Max

namespace CubeGames
open Set Function Filter
open scoped Cardinal
noncomputable section
attribute [local instance] Classical.decEq

/-- Countably many finite bit tables on finite initial segments. -/
abbrev Table := Σ n : ℕ, Finset (Fin n → Bool)

instance : Countable Table := inferInstanceAs (Countable (Σ n : ℕ, Finset (Fin n → Bool)))

instance : Infinite Table := Infinite.of_injective
  (fun n : ℕ => (⟨n,∅⟩ : Table)) (fun _ _ h => congrArg Sigma.fst h)

def tableEquiv : Table ≃ ℕ :=
  Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_eq_aleph0,Cardinal.mk_nat]))

def bitPrefix (n : ℕ) (r : ℕ→Bool) : Fin n→Bool := fun i => r i

/-- Every bit table induces a bit for each infinite binary sequence. -/
def label (k : ℕ) (r : ℕ→Bool) : Bool :=
  decide (bitPrefix (tableEquiv.symm k).1 r ∈ (tableEquiv.symm k).2)

lemma label_table (n : ℕ) (H : Finset (Fin n→Bool)) (r : ℕ→Bool) :
    label (tableEquiv ⟨n,H⟩) r = decide (bitPrefix n r∈H) := by
  unfold label
  rw [Equiv.symm_apply_apply]

def firstDiff (a b : ℕ→Bool) : ℕ :=
  if h : a≠b then Classical.choose (Function.ne_iff.1 h) else 0

lemma firstDiff_ne {a b : ℕ→Bool} (h : a≠b) :
    a (firstDiff a b) ≠ b (firstDiff a b) := by
  unfold firstDiff
  rw [dite_eq_left h]
  exact (Classical.choose_spec (Function.ne_iff.1 h))

def threshold (F : Finset (ℕ→Bool)) : ℕ :=
  F.sup fun a => F.sup fun b => firstDiff a b+1

lemma prefix_inj_of_threshold (F : Finset (ℕ→Bool)) {a b : ℕ→Bool}
    (ha : a∈F) (hb : b∈F) {n : ℕ} (hn : threshold F≤n) :
    bitPrefix n a = bitPrefix n b → a=b := by
  intro he
  by_contra hne
  have h : firstDiff a b+1 ≤ threshold F :=
    (Finset.le_sup (f:=fun b=>firstDiff a b+1) hb).trans
      (Finset.le_sup (f:=fun a=>F.sup fun b=>firstDiff a b+1) ha)
  exact firstDiff_ne hne (congrFun he ⟨firstDiff a b,by omega⟩)

def chosenTable (F : Finset (ℕ→Bool)) (y : (ℕ→Bool)→Bool) (n : ℕ) : Table :=
  ⟨n,(F.filter fun r=>y r=true).image (bitPrefix n)⟩

lemma chosenTable_pattern (F : Finset (ℕ→Bool)) (y : (ℕ→Bool)→Bool)
    {n : ℕ} (hn : threshold F≤n) {r : ℕ→Bool} (hr : r∈F) :
    label (tableEquiv (chosenTable F y n)) r = y r := by
  unfold chosenTable
  rw [label_table]
  have he : bitPrefix n r ∈ (F.filter fun r=>y r=true).image (bitPrefix n) ↔ y r=true := by
    constructor
    · intro h
      obtain ⟨s,hs,hse⟩ := Finset.mem_image.1 h
      obtain ⟨hsF,hsY⟩ := Finset.mem_filter.1 hs
      exact (prefix_inj_of_threshold F hsF hr hn hse) ▸ hsY
    · intro h
      exact Finset.mem_image.2 ⟨r,Finset.mem_filter.2 ⟨hr,h⟩,rfl⟩
  cases h : y r <;> simp [he,h]

/-- Every finite prescribed pattern is realized outside every prescribed
finite subset of the natural numbers. -/
lemma finite_pattern (F : Finset (ℕ→Bool)) (E : Finset ℕ) (y : (ℕ→Bool)→Bool) :
    ∃ k : ℕ, k∉E ∧ ∀ r∈F,label k r=y r := by
  let N := max (threshold F) (E.sup fun k => ((tableEquiv.symm k).1)+1)
  refine ⟨tableEquiv (chosenTable F y N),?_,fun r hr =>
    chosenTable_pattern F y (le_max_left _ _) hr⟩
  intro h
  have h' := (Finset.le_sup (f:=fun k=>((tableEquiv.symm k).1)+1) h).trans
    (le_max_right (threshold F) _)
  simp only [Equiv.symm_apply_apply] at h'
  change N+1≤N at h'
  omega

def goodSet (y : (ℕ→Bool)→Bool) (F : Finset (ℕ→Bool)) (E : Finset ℕ) : Set ℕ :=
  {k | k∉E ∧ ∀ r∈F,label k r=y r}

lemma goodSet_nonempty (y : (ℕ→Bool)→Bool) (F : Finset (ℕ→Bool)) (E : Finset ℕ) :
    (goodSet y F E).Nonempty := finite_pattern F E y

def requirements (y : (ℕ→Bool)→Bool) : Set (Set ℕ) :=
  {s | ∃ F E, goodSet y F E ⊆ s}

lemma requirement_finite (y : (ℕ→Bool)→Bool) (T : Finset (Set ℕ))
    (hT : (T : Set (Set ℕ))⊆requirements y) :
    ∃ F E, goodSet y F E ⊆ ⋂₀ (T : Set (Set ℕ)) := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨∅,∅,fun k _ => mem_sInter.2 fun s hs => (Finset.notMem_empty s hs).elim⟩
  | @insert s T hs IH =>
    obtain ⟨F₁,E₁,h₁⟩ := hT (Finset.mem_insert_self s T)
    obtain ⟨F₂,E₂,h₂⟩ := IH (fun a ha => hT (Finset.mem_insert_of_mem ha))
    refine ⟨F₁∪F₂,E₁∪E₂,?_⟩
    intro k hk
    have hk₁ : k∈goodSet y F₁ E₁ :=
      ⟨fun he => hk.1 (Finset.mem_union_left _ he),
        fun r hr => hk.2 r (Finset.mem_union_left _ hr)⟩
    have hk₂ : k∈goodSet y F₂ E₂ :=
      ⟨fun he => hk.1 (Finset.mem_union_right _ he),
        fun r hr => hk.2 r (Finset.mem_union_right _ hr)⟩
    apply mem_sInter.2
    intro t ht
    rcases Finset.mem_insert.1 ht with he | hmem
    · exact he ▸ h₁ hk₁
    · exact mem_sInter.1 (h₂ hk₂) _ hmem

/-- A free ultrafilter can realize any entire assignment to the continuum
many independent sets; no continuum hypothesis. -/
theorem ultrafilter_pattern (y : (ℕ→Bool)→Bool) :
    ∃ p : Ultrafilter ℕ, (∀ n,p ≠ pure n) ∧
      ∀ r, {k | label k r=true}∈p ↔ y r=true := by
  obtain ⟨p,hp⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty
    (requirements y) (fun T hT => by
      obtain ⟨F,E,h⟩ := requirement_finite y T hT
      exact (goodSet_nonempty y F E).mono h)
  refine ⟨p,?_,?_⟩
  · intro n he
    have hn : ({n}ᶜ : Set ℕ)∈p := hp (show ({n}ᶜ : Set ℕ)∈requirements y from
      ⟨∅,{n},fun k hk => by simpa using hk.1⟩)
    rw [he,Ultrafilter.mem_pure] at hn
    exact hn rfl
  · intro r
    have hpat : {k | label k r=y r}∈p := hp
      (show {k | label k r=y r}∈requirements y from
        ⟨{r},∅,fun k hk => hk.2 r (Finset.mem_singleton_self r)⟩)
    cases he : y r with
    | true => simpa [he] using hpat
    | false =>
      have hc : ({k | label k r=true}ᶜ : Set ℕ)∈p := by
        convert hpat using 1
        ext k
        simp [he,Bool.not_eq_true]
      simp [Ultrafilter.compl_mem_iff_notMem.1 hc]

end
end CubeGames
