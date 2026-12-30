import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-! Actual ultrafilter limits and uniqueness modulo a selective
ultrafilter (Fernández-Bretón–Navarro-Castillo–Soria-Rojas, Thm 3.6).
A single two-lane laminar refinement gives the required separation. -/
open Filter Set
namespace SelectiveRank

abbrev UF := Ultrafilter ℕ

/-- Nonprincipal ultrafilter with the paper's equivalent Ramsey
definition of selectivity; ordered pairs i<j code unordered pairs. -/
def Selective (p : UF) : Prop :=
  (∀ n, p ≠ pure n) ∧
  ∀ c : ℕ → ℕ → Prop, ∃ X ∈ p, ∃ b : Prop,
    ∀ i ∈ X, ∀ j ∈ X, i < j → (c i j ↔ b)

def LargeInj (p : UF) (f : ℕ → UF) : Prop :=
  ∃ X ∈ p, Set.InjOn f X

theorem tail_mem {p : UF} (hp : Selective p) (n : ℕ) : Set.Ioi n ∈ p := by
  apply Ultrafilter.compl_notMem_iff.mp
  intro h
  have hh : (Set.Ioi n)ᶜ.Finite := by
    rw [Set.compl_Ioi]
    exact Set.finite_Iic _
  obtain ⟨k,_,e⟩ := Ultrafilter.eq_pure_of_finite_mem hh h
  exact hp.1 k e

theorem exists_later {p : UF} (hp : Selective p) {X : Set ℕ} (hX : X ∈ p) (n : ℕ) :
    ∃ m ∈ X, n < m := by
  obtain ⟨m,hm⟩ := Filter.nonempty_of_mem (Filter.inter_mem hX (tail_mem hp n))
  exact ⟨m,hm.1,hm.2⟩

/-- Finite simultaneous applications of the binary Ramsey property. -/
theorem ramsey_many {ι : Type} {p : UF} (hp : Selective p)
    (F : Finset ι) (c : ι → ℕ → ℕ → Prop) :
    ∃ X ∈ p, ∀ a ∈ F, ∀ i ∈ X, ∀ j ∈ X, i < j →
      ∀ k ∈ X, ∀ l ∈ X, k < l → (c a i j ↔ c a k l) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨Set.univ,Filter.univ_mem,by simp⟩
  | insert a F ha ih =>
    obtain ⟨X,hX,h⟩ := ih
    obtain ⟨Y,hY,b,hb⟩ := hp.2 (c a)
    refine ⟨X ∩ Y,Filter.inter_mem hX hY,?_⟩
    intro z hz i hi j hj hij k hk l hl hkl
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact (hb i hi.2 j hj.2 hij).trans (hb k hk.2 l hl.2 hkl).symm
    · exact h z hz i hi.1 j hj.1 hij k hk.1 l hl.1 hkl

theorem dichotomy {p : UF} (hp : Selective p) (f : ℕ → UF) :
    LargeInj p f ∨ ∃ u, {n | f n=u} ∈ p := by
  classical
  obtain ⟨X,hX,b,hb⟩ := hp.2 (fun i j => f i = f j)
  by_cases hb' : b
  · obtain ⟨n,hn⟩ := Filter.nonempty_of_mem hX
    refine Or.inr ⟨f n,Filter.mem_of_superset hX ?_⟩
    intro k hk
    rcases lt_trichotomy k n with h|rfl|h
    · exact (hb k hk n hn h).mpr hb'
    · rfl
    · exact ((hb n hn k hk h).mpr hb').symm
  · exact Or.inl ⟨X,hX,fun i hi j hj e => by
      rcases lt_trichotomy i j with h|h|h
      · exact (hb' ((hb i hi j hj h).mp e)).elim
      · exact h
      · exact (hb' ((hb j hj i hi h).mp e.symm)).elim⟩

theorem separate {u v : UF} (hne : u ≠ v) : ∃ A : Set ℕ, A ∈ u ∧ A ∉ v := by
  classical
  by_contra h
  apply hne
  apply Ultrafilter.ext
  intro A
  constructor
  · intro hu
    by_contra hv
    exact h ⟨A,hu,hv⟩
  · intro hv
    by_contra hu
    exact h ⟨Aᶜ,Ultrafilter.compl_mem_iff_notMem.mpr hu,Ultrafilter.compl_notMem_iff.mpr hv⟩

theorem decision_refinement {u v : UF} (hne : u ≠ v) (A : Set ℕ) :
    ∃ B : Set ℕ, B ∈ u ∧ B ∉ v ∧ (B ⊆ A ∨ Disjoint B A) := by
  classical
  obtain ⟨B,hB,hBn⟩ := separate hne
  rcases u.mem_or_compl_mem A with h|h
  · exact ⟨B∩A,Filter.inter_mem hB h,fun h => hBn (Filter.mem_of_superset h Set.inter_subset_left),
      Or.inl Set.inter_subset_right⟩
  · exact ⟨B∩Aᶜ,Filter.inter_mem hB h,fun h => hBn (Filter.mem_of_superset h Set.inter_subset_left),
      Or.inr (Set.disjoint_left.mpr fun x hx ha => hx.2 ha)⟩

/-- Finite previous decisions and exclusions, starting with any
specified member of the current ultrafilter. -/
theorem finite_refinement {ι : Type} [Finite ι] {u : UF} (A : Set ℕ) (hA : A ∈ u)
    (T : ι → Set ℕ) (v : ι → UF) (hne : ∀ i, u ≠ v i) :
    ∃ B : Set ℕ, B ∈ u ∧ B ⊆ A ∧ ∀ i, B ∉ v i ∧ (B ⊆ T i ∨ Disjoint B (T i)) := by
  classical
  choose C hc hcv hct using fun i => decision_refinement (hne i) (T i)
  refine ⟨A ∩ ⋂ i,C i,Filter.inter_mem hA (Filter.iInter_mem.mpr hc),Set.inter_subset_left,?_⟩
  intro i
  have sub : A ∩ (⋂ i,C i) ⊆ C i := Set.inter_subset_right.trans (Set.iInter_subset C i)
  exact ⟨fun h => hcv i (Filter.mem_of_superset h sub),
    (hct i).elim (fun h => Or.inl (sub.trans h)) (fun h => Or.inr (h.mono_left sub))⟩

/-- A large set on which the two indexed lists are jointly injective. -/
theorem jointly_distinct {p : UF} (hp : Selective p) {u v : ℕ → UF}
    (hu : LargeInj p u) (hv : LargeInj p v) (hne : {i | u i ≠ v i} ∈ p) :
    ∃ X ∈ p, ∀ i ∈ X, ∀ j ∈ X, ∀ a b : Fin 2,
      (i≠j ∨ a≠b) → (if a=0 then u i else v i) ≠ (if b=0 then u j else v j) := by
  classical
  obtain ⟨U,hU,hiU⟩ := hu
  obtain ⟨V,hV,hiV⟩ := hv
  obtain ⟨Y,hY,c,hc⟩ := hp.2 (fun i j => u i = v j)
  obtain ⟨Z,hZ,d,hd⟩ := hp.2 (fun i j => v i = u j)
  let X := (U ∩ V ∩ {i | u i ≠ v i}) ∩ Y ∩ Z
  have hX : X ∈ p := Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hU hV) hne) hY) hZ
  obtain ⟨i,hi⟩ := Filter.nonempty_of_mem hX
  obtain ⟨j,hj,hij⟩ := exists_later hp hX i
  obtain ⟨k,hk,hjk⟩ := exists_later hp hX j
  have nc : ¬c := by
    intro hc'
    have e := ((hc i hi.1.2 j hj.1.2 hij).mpr hc').symm.trans ((hc i hi.1.2 k hk.1.2 (hij.trans hjk)).mpr hc')
    exact (ne_of_lt hjk) (hiV hj.1.1.1.2 hk.1.1.1.2 e)
  have nd : ¬d := by
    intro hd'
    have e := ((hd i hi.2 j hj.2 hij).mpr hd').symm.trans ((hd i hi.2 k hk.2 (hij.trans hjk)).mpr hd')
    exact (ne_of_lt hjk) (hiU hj.1.1.1.1 hk.1.1.1.1 e)
  refine ⟨X,hX,?_⟩
  intro i hi j hj a b h
  fin_cases a <;> fin_cases b <;> simp at h ⊢
  · exact fun e => h (hiU hi.1.1.1.1 hj.1.1.1.1 e)
  · intro e
    rcases lt_trichotomy i j with h|rfl|h
    · exact nc ((hc i hi.1.2 j hj.1.2 h).mp e)
    · exact hi.1.1.2 e
    · exact nd ((hd j hj.2 i hi.2 h).mp e.symm)
  · intro e
    rcases lt_trichotomy i j with h|rfl|h
    · exact nd ((hd i hi.2 j hj.2 h).mp e)
    · exact hi.1.1.2 e.symm
    · exact nc ((hc j hj.1.2 i hi.1.2 h).mp e.symm)
  · exact fun e => h (hiV hi.1.1.1.2 hj.1.1.1.2 e)


/-- The row invariant distinguishes both lanes and decides membership
with respect to each earlier row. -/
def JointDistinct (X : Set ℕ) (g : ℕ → Fin 2 → UF) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, ∀ a b : Fin 2, (i≠j ∨ a≠b) → g i a ≠ g j b

theorem row_exists {X : Set ℕ} {g : ℕ → Fin 2 → UF}
    (hjoint : JointDistinct X g) {n : ℕ} (hn : n ∈ X)
    (T : Fin n → Fin 2 → Set ℕ) :
    ∃ F : Fin 2 → Set ℕ,
      (∀ a, F a ∈ g n a) ∧ Disjoint (F 0) (F 1) ∧
      ∀ (i : Fin n), i.val ∈ X → ∀ a b,
        F a ∉ g i.val b ∧ (F a ⊆ T i b ∨ Disjoint (F a) (T i b)) := by
  classical
  obtain ⟨A,hA,hAn⟩ := separate (hjoint n hn n hn 0 1 (Or.inr (by decide)))
  let C : Fin 2 → Set ℕ := fun a => if a=0 then A else Aᶜ
  have hC : ∀ a, C a ∈ g n a := by
    intro a
    fin_cases a
    · exact hA
    · exact Ultrafilter.compl_mem_iff_notMem.mpr hAn
  let I := {i : Fin n // i.val ∈ X} × Fin 2
  have hn' (a : Fin 2) (ib : I) : g n a ≠ g ib.1.val.val ib.2 :=
    hjoint n hn ib.1.val.val ib.1.property a ib.2 (Or.inl (ne_of_gt ib.1.val.isLt))
  choose F hF hFC hdec using fun a =>
    finite_refinement (C a) (hC a) (fun ib : I => T ib.1.val ib.2)
      (fun ib : I => g ib.1.val.val ib.2) (hn' a)
  refine ⟨F,hF,Set.disjoint_left.mpr ?_,?_⟩
  · intro x hx hxy
    exact (hFC 1 hxy : x ∈ Aᶜ) (hFC 0 hx : x ∈ A)
  · intro i hi a b
    exact hdec a (⟨i,hi⟩,b)

noncomputable def rows (X : Set ℕ) (g : ℕ → Fin 2 → UF)
    (hjoint : JointDistinct X g) (n : ℕ) : Fin 2 → Set ℕ := by
  classical
  exact if hn : n ∈ X then
    Classical.choose (row_exists hjoint hn (fun i => rows X g hjoint i.val))
  else fun _ => ∅
termination_by n

theorem rows_spec {X : Set ℕ} {g : ℕ → Fin 2 → UF}
    (hjoint : JointDistinct X g) {n : ℕ} (hn : n∈X) :
    (∀ a, rows X g hjoint n a ∈ g n a) ∧
    Disjoint (rows X g hjoint n 0) (rows X g hjoint n 1) ∧
    ∀ i∈X, i<n → ∀ a b, rows X g hjoint n a ∉ g i b ∧
      (rows X g hjoint n a ⊆ rows X g hjoint i b ∨
        Disjoint (rows X g hjoint n a) (rows X g hjoint i b)) := by
  classical
  rw [rows, dite_eq_left hn]
  have h := Classical.choose_spec
    (row_exists hjoint hn (fun i => rows X g hjoint i.val))
  exact ⟨h.1,h.2.1,fun i hi hlt a b => h.2.2 ⟨i,hlt⟩ hi a b⟩

theorem separated_rows {p : UF} (hp : Selective p) {X : Set ℕ}
    (hX : X ∈ p) {g : ℕ → Fin 2 → UF} (hjoint : JointDistinct X g) :
    ∃ Y ∈ p, ∃ A : ℕ → Fin 2 → Set ℕ,
      (∀ n∈Y, ∀ a, A n a ∈ g n a) ∧
      ∀ n∈Y, ∀ m∈Y, ∀ a b, (n≠m ∨ a≠b) → Disjoint (A n a) (A m b) := by
  classical
  let B := rows X g hjoint
  have spec n (hn : n∈X) := rows_spec hjoint hn
  obtain ⟨H,hH,hh⟩ := ramsey_many hp (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun ab n m => B m ab.2 ⊆ B n ab.1)
  let Y := X ∩ H
  have hY : Y ∈ p := Filter.inter_mem hX hH
  let next (n : ℕ) := Nat.find (exists_later hp hY n)
  have ns n : next n ∈ Y ∧ n < next n := Nat.find_spec (exists_later hp hY n)
  have nm n m (hm : m∈Y) (hlt : n<m) : next n ≤ m :=
    Nat.find_min' (exists_later hp hY n) ⟨hm,hlt⟩
  let A n a := B n a \ (B (next n) 0 ∪ B (next n) 1)
  have sub n a : A n a ⊆ B n a := Set.sdiff_subset
  have large n (hn : n∈Y) a : A n a ∈ g n a := by
    have x0 := (spec (next n) (ns n).1.1).2.2 n hn.1 (ns n).2 0 a
    have x1 := (spec (next n) (ns n).1.1).2.2 n hn.1 (ns n).2 1 a
    exact (Ultrafilter.sdiff_mem_iff _).mpr ⟨(spec n hn.1).1 a,
      fun h => (Ultrafilter.union_mem_iff.mp h).elim x0.1 x1.1⟩
  have sep n (hn : n ∈ Y) m (hm : m∈Y) (hlt : n<m) a b : Disjoint (A n a) (A m b) := by
    rcases ((spec m hm.1).2.2 n hn.1 hlt b a).2 with hsub | hdis
    · apply Set.disjoint_left.mpr
      intro x hx hy
      have hb : x ∈ B (next n) 0 ∪ B (next n) 1 := by
        rcases lt_or_eq_of_le (nm n m hm hlt) with hlt'|he
        · have hs := (hh (a,b) (Finset.mem_univ _) n hn.2 m hm.2 hlt
              (next n) (ns n).1.2 m hm.2 hlt').mp hsub
          have e := hs hy.1
          fin_cases a
          · exact Or.inl e
          · exact Or.inr e
        · have e : x ∈ B (next n) b := he.symm ▸ hy.1
          fin_cases b
          · exact Or.inl e
          · exact Or.inr e
      exact hx.2 hb
    · exact hdis.symm.mono (sub n a) (sub m b)
  refine ⟨Y,hY,A,large,?_⟩
  intro n hn m hm a b h
  rcases lt_trichotomy n m with hlt|rfl|hlt
  · exact sep n hn m hm hlt a b
  · have hne := h.resolve_left (not_not_intro rfl)
    fin_cases a <;> fin_cases b
    · exact (hne rfl).elim
    · exact ((spec n hn.1).2.1).mono (sub n 0) (sub n 1)
    · exact ((spec n hn.1).2.1).symm.mono (sub n 1) (sub n 0)
    · exact (hne rfl).elim
  · exact (sep m hm n hn hlt b a).symm

theorem mem_limit (p : UF) (u : ℕ → UF) (A : Set ℕ) :
    A ∈ p.bind u ↔ {n | A ∈ u n} ∈ p := Filter.mem_bind'

theorem limit_congr {p : UF} {u v : ℕ → UF} (h : {n | u n = v n} ∈ p) :
    p.bind u = p.bind v := by
  apply Ultrafilter.ext
  intro A
  rw [mem_limit,mem_limit]
  constructor
  · intro hu
    refine Filter.mem_of_superset (Filter.inter_mem h hu) ?_
    intro n hn
    change A ∈ v n
    have e : u n=v n := hn.1
    exact e ▸ hn.2
  · intro hv
    refine Filter.mem_of_superset (Filter.inter_mem h hv) ?_
    intro n hn
    change A ∈ u n
    have e : u n=v n := hn.1
    exact e.symm ▸ hn.2

/-- Source Theorem 3.6, proved for actual Mathlib ultrafilter limits. -/
theorem selective_limit_unique {p : UF} (hp : Selective p) {u v : ℕ → UF}
    (hu : LargeInj p u) (hv : LargeInj p v) :
    p.bind u = p.bind v ↔ {n | u n=v n} ∈ p := by
  classical
  refine ⟨?_,limit_congr⟩
  intro eq
  by_contra hn
  have hn' : {i | u i ≠ v i} ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hn
  let g n (a : Fin 2) := if a=0 then u n else v n
  obtain ⟨X,hX,hjoint⟩ := jointly_distinct hp hu hv hn'
  obtain ⟨Y,hY,A,hA,hdis⟩ := separated_rows hp hX (g:=g) hjoint
  let S := ⋃ i : Y, A i.val 0
  let T := ⋃ i : Y, A i.val 1
  have hS : S ∈ p.bind u := (mem_limit p u S).mpr
    (Filter.mem_of_superset hY fun i hi => Filter.mem_of_superset (hA i hi 0) (Set.subset_iUnion (fun i : Y => A i.val 0) ⟨i,hi⟩))
  have hT : T ∈ p.bind v := (mem_limit p v T).mpr
    (Filter.mem_of_superset hY fun i hi => Filter.mem_of_superset (hA i hi 1) (Set.subset_iUnion (fun i : Y => A i.val 1) ⟨i,hi⟩))
  have hST : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro x hx ht
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ht
    exact Set.disjoint_left.mp (hdis i.val i.prop j.val j.prop 0 1 (Or.inr (by decide))) hi hj
  have hst := Filter.inter_mem hS (eq.symm ▸ hT)
  exact (p.bind u).empty_notMem ((Set.disjoint_iff_inter_eq_empty.mp hST) ▸ hst)

#print axioms selective_limit_unique
end SelectiveRank
