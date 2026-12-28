import KiharaNgCompose

/-! Base-change to the literal underlying set ω of the paper and
the partial-function semantics of Convention 2.5(a),(b'). -/
namespace KiharaNg
open Set
open Classical
universe u v w z

def Eval {α : Type u} {β : Type v} (C : PrefixCode β α)
    (x : ℕ→β) (a : α) : Prop :=
  ∃ n, pref x n∈C.stop ∧ C.out (pref x n)=a

theorem eval_unique {α : Type u} {β : Type v} (C : PrefixCode β α)
    {x : ℕ→β} {a b : α} (ha : Eval C x a) (hb : Eval C x b) : a=b := by
  obtain ⟨n,hn,ha⟩ := ha
  obtain ⟨m,hm,hb⟩ := hb
  have eq : pref x n = pref x m := by
    rcases le_total n m with h|h
    · exact C.antichain _ hn _ hm (prefix_mono x h)
    · exact (C.antichain _ hm _ hn (prefix_mono x h)).symm
  exact ha.symm.trans ((congrArg C.out eq).trans hb)

theorem gameReduce_eval {α : Type u} {β : Type v} (I : IdealOn α) (J : IdealOn β) :
    GameReduce I J ↔
    ∃ C : PrefixCode β α, ∀ A : Set α, Big I A →
      ∃ T : BranchTree J, ∀ x : ℕ→β, Branch T x → ∃ a, Eval C x a ∧ a∈A := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,?_⟩
    intro A hA
    obtain ⟨T,hT⟩ := hC A hA
    refine ⟨T,?_⟩
    intro x hx
    obtain ⟨n,hn,ha⟩ := hT x hx
    exact ⟨C.out (pref x n),⟨n,hn,rfl⟩,ha⟩
  · rintro ⟨C,hC⟩
    refine ⟨C,?_⟩
    intro A hA
    obtain ⟨T,hT⟩ := hC A hA
    refine ⟨T,?_⟩
    intro x hx
    obtain ⟨a,⟨n,hn,eq⟩,ha⟩ := hT x hx
    exact ⟨n,hn,eq.symm ▸ ha⟩

def pullIdeal {α : Type u} {β : Type v} (I : IdealOn α) (e : β ≃ α) : IdealOn β where
  small := fun A => I.small (e.symm ⁻¹' A)
  finite := fun h => I.finite (h.preimage e.symm.injective.injOn)
  mono := fun h hB => I.mono (Set.preimage_mono h) hB
  union := fun hA hB => I.union hA hB
  proper := fun h => I.proper (by simpa using h)

@[simp] theorem pullIdeal_refl {α : Type u} (I : IdealOn α) :
    pullIdeal I (Equiv.refl α) = I := by
  cases I
  congr

theorem ideal_eq_of_small_eq {α : Type u} {I J : IdealOn α} (h : I.small=J.small) : I=J := by
  cases I
  cases J
  cases h
  rfl

@[simp] theorem pullIdeal_cancel {α : Type u} {β : Type v} (I : IdealOn α) (e : β ≃ α) :
    pullIdeal (pullIdeal I e) e.symm = I := by
  apply ideal_eq_of_small_eq
  funext A
  change I.small (e.symm ⁻¹' (e ⁻¹' A)) = I.small A
  congr 1
  ext x
  simp

theorem map_pref {α : Type u} {β : Type v} (e : α→β) (x : ℕ→α) (n : ℕ) :
    (pref x n).map e = pref (e ∘ x) n := by
  simp [pref,List.map_ofFn,Function.comp_def]

def pullTree {α : Type u} {β : Type v} {J : IdealOn α}
    (T : BranchTree J) (e : β ≃ α) : BranchTree (pullIdeal J e) where
  nodes := {s | s.map e∈T.nodes}
  root := T.root
  parent := by
    intro s b hs
    apply T.parent (b:=e b)
    simpa using hs
  branching := by
    intro s hs
    have h := T.branching (s.map e) hs
    have eq : e.symm ⁻¹' {b | s++[b]∈{t | t.map e∈T.nodes}}ᶜ
        = {a | s.map e++[a]∈T.nodes}ᶜ := by
      ext a
      simp
    change J.small (e.symm ⁻¹' {b | s++[b]∈{t | t.map e∈T.nodes}}ᶜ)
    rw [eq]
    exact h

/-- Invariance under actual bijections of both countable base sets. -/
theorem pullGame {α : Type u} {β : Type v} {α' : Type w} {β' : Type z}
    {I : IdealOn α} {J : IdealOn β} (ea : α' ≃ α) (eb : β' ≃ β)
    (h : GameReduce I J) : GameReduce (pullIdeal I ea) (pullIdeal J eb) := by
  obtain ⟨C,hC⟩ := h
  let D : PrefixCode β' α' := {
    stop := {s | s.map eb∈C.stop}
    out := fun s => ea.symm (C.out (s.map eb))
    antichain := by
      intro s hs t ht hst
      have hp : s.map eb <+: t.map eb := by
        obtain ⟨r,rfl⟩ := hst
        simp
      have eq := C.antichain _ hs _ ht hp
      have eq' := congrArg (List.map eb.symm) eq
      simp [List.map_map,Function.comp_def] at eq'
      exact eq' }
  refine ⟨D,?_⟩
  intro A hA
  have hbig : Big I (ea.symm ⁻¹' A) := hA
  obtain ⟨T,hT⟩ := hC _ hbig
  refine ⟨pullTree T eb,?_⟩
  intro x hx
  have hb : Branch T (eb ∘ x) := by
    intro n
    have hx' := hx n
    change (pref x n).map eb ∈ T.nodes at hx'
    rwa [← map_pref] 
  obtain ⟨n,hn,hout⟩ := hT _ hb
  refine ⟨n,?_,?_⟩
  · change (pref x n).map eb ∈ C.stop
    rwa [map_pref]
  · change ea.symm (C.out ((pref x n).map eb))∈A
    rwa [map_pref]

noncomputable def soleckiNat : IdealOn ℕ := pullIdeal soleckiIdeal omegaCode.symm

/-- Literal same-base statement of Problem 5, including the strictly
stronger converse failure established in the paper proof. -/
theorem problem5 (G : SimpleGraph ℕ) (hG : Rado G) :
    GameReduce (randomIdeal G hG) soleckiNat ∧
    ¬ GameReduce soleckiNat (randomIdeal G hG) := by
  refine ⟨?_,?_⟩
  · simpa [soleckiNat] using pullGame (Equiv.refl ℕ) omegaCode.symm (problem5_strict G hG).1
  · intro h
    have hb := pullGame omegaCode (Equiv.refl ℕ) h
    have hb' : GameReduce (pullIdeal (pullIdeal soleckiIdeal omegaCode.symm) omegaCode.symm.symm) (randomIdeal G hG) := by simpa [soleckiNat] using hb
    rw [pullIdeal_cancel] at hb'
    exact (problem5_strict G hG).2 hb'

end KiharaNg

#print axioms KiharaNg.problem5
