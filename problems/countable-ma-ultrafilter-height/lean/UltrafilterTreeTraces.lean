import UltrafilterTreeTopology

/-! Finite Fubini traces and simultaneous classification of every open germ. -/
namespace AscendingOpenFilters
open Set Filter
namespace TreeSpace
variable {α : Type*} (U : Ultrafilter α)

theorem anc_trans {s t v : TreeSpace U} (h : Anc U s t) (h' : Anc U t v) :
    Anc U s v := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨k,hk⟩ := h'
  exact ⟨k++l,by simp [hk,hl,List.append_assoc]⟩

theorem anc_immediate (s : TreeSpace U) (i : α) : Anc U s (child U s i) :=
  anc_child U (anc_refl U s) i

def large : ℕ → TreeSpace U → Set (TreeSpace U) → Prop
  | 0,s,A => s ∈ A
  | n+1,s,A => {i | large n (child U s i) A} ∈ U

@[simp] theorem large_zero (s : TreeSpace U) (A : Set (TreeSpace U)) :
    large U 0 s A ↔ s∈A := Iff.rfl

@[simp] theorem large_succ (n : ℕ) (s : TreeSpace U) (A : Set (TreeSpace U)) :
    large U (n+1) s A ↔ {i | large U n (child U s i) A}∈U := Iff.rfl

theorem large_mono {A B : Set (TreeSpace U)} (hAB : A⊆B) (n : ℕ)
    (s : TreeSpace U) (hA : large U n s A) : large U n s B := by
  induction n generalizing s with
  | zero => exact hAB hA
  | succ n ih =>
    apply mem_of_superset hA
    exact fun i hi => ih _ hi

theorem large_compl (n : ℕ) (s : TreeSpace U) (A : Set (TreeSpace U)) :
    large U n s Aᶜ ↔ ¬large U n s A := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [large_succ,large_succ]
    have he : {i | large U n (child U s i) Aᶜ} = ({i | large U n (child U s i) A}:Set α)ᶜ := by
      ext i
      exact ih _
    rw [he]
    exact Ultrafilter.compl_mem_iff_notMem

theorem large_inter (n : ℕ) (s : TreeSpace U) (A B : Set (TreeSpace U)) :
    large U n s (A∩B) ↔ large U n s A ∧ large U n s B := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [large_succ]
    have he : {i | large U n (child U s i) (A∩B)} =
        {i | large U n (child U s i) A} ∩ {i | large U n (child U s i) B} := by
      ext i
      exact ih _
    rw [he]
    exact ⟨fun h => ⟨mem_of_superset h inter_subset_left,mem_of_superset h inter_subset_right⟩,
      fun h => inter_mem h.1 h.2⟩

theorem large_point (n : ℕ) (s : TreeSpace U) (A : Set (TreeSpace U)) (h : large U n s A) :
    ∃ t∈A, len U t=len U s+n := by
  induction n generalizing s with
  | zero => exact ⟨s,h,by simp⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := Filter.nonempty_of_mem (show {i : α | large U n (child U s i) A}∈(U:Filter α) from h)
    obtain ⟨t,ht,hlen⟩ := ih (child U s i) hi
    exact ⟨t,ht,by rw [hlen,len_child];omega⟩

theorem large_step {O : Set (TreeSpace U)} (hO : IsOpen O) (n : ℕ)
    (s : TreeSpace U) (h : large U n s O) : large U (n+1) s O := by
  induction n generalizing s with
  | zero => exact (isOpen_iff U O).mp hO s h
  | succ n ih =>
    exact mem_of_superset h (fun i hi => ih _ hi)

theorem root_large_open {G : Set (TreeSpace U)} (hG : IsOpen G) (hr : root U∈G)
    (n : ℕ) : large U n (root U) G := by
  induction n with
  | zero => exact hr
  | succ n ih => exact large_step U hG n _ ih

theorem large_upward {O : Set (TreeSpace U)} (hO : IsOpen O) {m n : ℕ}
    (hmn : m≤n) (h : large U m (root U) O) : large U n (root U) O := by
  induction hmn with
  | refl => exact h
  | step hmn ih => exact large_step U hO _ _ ih

/-- Realize any Fubini-large trace by an actual open rooted subtree. -/
theorem large_realized (n : ℕ) (s : TreeSpace U) (A : Set (TreeSpace U))
    (h : large U n s A) :
    ∃ G : Set (TreeSpace U), IsOpen G ∧ s∈G ∧ G⊆cone U s ∧
      ∀ t∈G, len U t=len U s+n → t∈A := by
  classical
  induction n generalizing s with
  | zero =>
    refine ⟨cone U s,cone_open U s,anc_refl U s,subset_rfl,?_⟩
    intro t ht hlen
    have he : s=t := anc_same_length U ht (by simpa using hlen.symm)
    rwa [←he]
  | succ n ih =>
    let I : Set α := {i | large U n (child U s i) A}
    have hI : I∈U := h
    choose G hG using fun i : I => ih (child U s i.val) i.property
    let H : Set (TreeSpace U) := {s} ∪ ⋃ i : I, G i
    refine ⟨H,?_,Or.inl (mem_singleton s),?_,?_⟩
    · intro t ht
      change t∈({s}:Set (TreeSpace U)) ∨ t∈⋃ i : I,G i at ht
      rcases ht with ht|ht
      · have he : t=s := mem_singleton_iff.mp ht
        subst t
        apply mem_of_superset hI
        intro i hi
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i,hi⟩,(hG ⟨i,hi⟩).2.1⟩)
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
        exact mem_of_superset ((isOpen_iff U _).mp (hG i).1 t hi)
          (fun j hj => Or.inr (Set.mem_iUnion.mpr ⟨i,hj⟩))
    · intro t ht
      rcases ht with ht|ht
      · have he : t=s := mem_singleton_iff.mp ht
        subst t
        exact anc_refl U _
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
        exact anc_trans U (anc_immediate U s i.val) ((hG i).2.2.1 hi)
    · intro t ht hlen
      rcases ht with ht|ht
      · have he : t=s := mem_singleton_iff.mp ht
        subst t
        omega
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
        exact (hG i).2.2.2 t hi (by rw [len_child];omega)

theorem root_neighborhood_level {G : Set (TreeSpace U)} (hG : IsOpen G)
    (hr : root U∈G) (n : ℕ) : ∃ t∈G, len U t=n := by
  obtain ⟨t,ht,hlen⟩ := large_point U n _ G (root_large_open U hG hr n)
  exact ⟨t,ht,by simpa using hlen⟩

theorem open_pattern_tail {O : Set (TreeSpace U)} (hO : IsOpen O) :
    (∀ n : ℕ, ¬large U (n+1) (root U) O) ∨
    ∃ m : ℕ, ∀ n : ℕ, large U (n+1) (root U) O ↔ m≤n := by
  classical
  by_cases h : ∃ n : ℕ, large U (n+1) (root U) O
  · right
    refine ⟨Nat.find h,?_⟩
    intro n
    exact ⟨fun hn => Nat.find_min' h hn,
      fun hn => large_upward U hO (by omega) (Nat.find_spec h)⟩
  · exact Or.inl (fun n hn => h ⟨n,hn⟩)

/-- Countable completeness makes all levelwise choices simultaneous on one
open root neighborhood. This is the critical germ classification. -/
theorem open_germ [CountableInterFilter (U : Filter α)] {O : Set (TreeSpace U)} (hO : IsOpen O) :
    ∃ G : Set (TreeSpace U), IsOpen G ∧ root U∈G ∧
      (G∩tail U 0∩O=∅ ∨ ∃ m : ℕ, G∩tail U 0∩O=G∩tail U m) := by
  classical
  have hchoose : ∀ n : ℕ, ∃ G : Set (TreeSpace U), IsOpen G ∧ root U∈G ∧
      ∀ t∈G, len U t=n+1 → (t∈O ↔ large U (n+1) (root U) O) := by
    intro n
    by_cases h : large U (n+1) (root U) O
    · obtain ⟨G,hGo,hGr,_,hGt⟩ := large_realized U (n+1) (root U) O h
      exact ⟨G,hGo,hGr,fun t ht hn => ⟨fun _ => h,fun _ => hGt t ht (by simpa using hn)⟩⟩
    · have hc := (large_compl U (n+1) (root U) O).mpr h
      obtain ⟨G,hGo,hGr,_,hGt⟩ := large_realized U (n+1) (root U) Oᶜ hc
      exact ⟨G,hGo,hGr,fun t ht hn => ⟨fun hO => False.elim (hGt t ht (by simpa using hn) hO),
        fun hh => False.elim (h hh)⟩⟩
  choose G hG using hchoose
  let H := ⋂ n : ℕ,G n
  have hH : IsOpen H := countable_inter_open U G (fun n => (hG n).1)
  have hHr : root U∈H := Set.mem_iInter.mpr fun n => (hG n).2.1
  refine ⟨H,hH,hHr,?_⟩
  rcases open_pattern_tail U hO with hnone|⟨m,hm⟩
  · left
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hlen : 0<len U t := ht.1.2
    let n := len U t-1
    have htG := Set.mem_iInter.mp ht.1.1 n
    exact hnone n (((hG n).2.2 t htG (by dsimp [n];omega)).mp ht.2)
  · right
    refine ⟨m,?_⟩
    ext t
    constructor
    · intro ht
      have hlen : 0<len U t := ht.1.2
      let n := len U t-1
      have htG := Set.mem_iInter.mp ht.1.1 n
      have hh := ((hG n).2.2 t htG (by dsimp [n];omega)).mp ht.2
      have hn := (hm n).mp hh
      exact ⟨ht.1.1,by change m+1≤len U t;dsimp [n] at hn;omega⟩
    · intro ht
      have hlen : m+1≤len U t := ht.2
      let n := len U t-1
      have htG := Set.mem_iInter.mp ht.1 n
      have hn : m≤n := by dsimp [n];omega
      have hmem := ((hG n).2.2 t htG (by dsimp [n];omega)).mpr ((hm n).mpr hn)
      exact ⟨⟨ht.1,by change 0+1≤len U t;omega⟩,hmem⟩

end TreeSpace
end AscendingOpenFilters
