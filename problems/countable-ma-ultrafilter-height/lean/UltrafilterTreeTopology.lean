import OpenFilterBasics

/-! The ultrafilter-branching tree topology (lists written in reverse order,
so the immediate successor operation is cons). -/
namespace AscendingOpenFilters
open Set Filter

structure TreeSpace {α : Type*} (U : Ultrafilter α) where
  nodes : List α
deriving DecidableEq

variable {α : Type*} (U : Ultrafilter α)
namespace TreeSpace

def root : TreeSpace U := ⟨[]⟩
def child (s : TreeSpace U) (i : α) : TreeSpace U := ⟨i::s.nodes⟩
def len (s : TreeSpace U) : ℕ := s.nodes.length

@[simp] theorem len_root : len U (root U)=0 := rfl
@[simp] theorem len_child (s : TreeSpace U) (i : α) :
    len U (child U s i)=len U s+1 := rfl

theorem len_eq_zero {s : TreeSpace U} : len U s=0 ↔ s=root U := by
  cases s
  simp [len,root]

def Anc (s t : TreeSpace U) : Prop := ∃ l : List α, t.nodes=l++s.nodes

theorem anc_refl (s : TreeSpace U) : Anc U s s := ⟨[],rfl⟩

theorem anc_child {s t : TreeSpace U} (h : Anc U s t) (i : α) :
    Anc U s (child U t i) := by
  obtain ⟨l,hl⟩ := h
  exact ⟨i::l,by simp [child,hl]⟩

theorem anc_child_cases {s t : TreeSpace U} {i : α}
    (h : Anc U s (child U t i)) : s=child U t i ∨ Anc U s t := by
  obtain ⟨l,hl⟩ := h
  cases l with
  | nil =>
    left
    cases s
    cases t
    simp [child] at *
    exact hl.symm
  | cons j l =>
    right
    refine ⟨l,?_⟩
    change i::t.nodes=j::(l++s.nodes) at hl
    exact (List.cons.inj hl).2

theorem anc_len {s t : TreeSpace U} (h : Anc U s t) :
    len U s≤len U t := by
  obtain ⟨l,hl⟩ := h
  simp [len,hl]

theorem anc_same_length {s t : TreeSpace U} (h : Anc U s t) (hl : len U s=len U t) :
    s=t := by
  obtain ⟨l,he⟩ := h
  have h0 : l.length=0 := by
    change s.nodes.length=t.nodes.length at hl
    rw [he,List.length_append] at hl
    omega
  have hn : l=[] := List.length_eq_zero_iff.mp h0
  cases s
  cases t
  simp [hn] at he
  simpa using he.symm

theorem anc_antisymm {s t : TreeSpace U} (h : Anc U s t) (h' : Anc U t s) :
    s=t :=
  anc_same_length U h (le_antisymm (anc_len U h) (anc_len U h'))

theorem child_injective (s : TreeSpace U) : Function.Injective (child U s) := by
  intro i j h
  have he := congrArg TreeSpace.nodes h
  exact (List.cons.inj he).1

def cone (s : TreeSpace U) : Set (TreeSpace U) := {t | Anc U s t}

def rootSubtree (G : Set (TreeSpace U)) : Set (TreeSpace U) :=
  {t | ∀ s, Anc U s t → s∈G}

instance : TopologicalSpace (TreeSpace U) where
  IsOpen G := ∀ s∈G, {i | child U s i ∈ G} ∈ U
  isOpen_univ := by
    intro s _
    exact univ_mem
  isOpen_inter := by
    intro G H hG hH s hs
    exact inter_mem (hG s hs.1) (hH s hs.2)
  isOpen_sUnion := by
    intro S hS s hs
    obtain ⟨G,hG,hsG⟩ := Set.mem_sUnion.mp hs
    exact mem_of_superset (hS G hG s hsG)
      (fun i hi => Set.mem_sUnion.mpr ⟨G,hG,hi⟩)

theorem isOpen_iff (G : Set (TreeSpace U)) :
    IsOpen G ↔ ∀ s∈G, {i | child U s i ∈ G} ∈ U := Iff.rfl

theorem cone_open (s : TreeSpace U) : IsOpen (cone U s) := by
  intro t ht
  exact mem_of_superset (show (univ:Set α)∈U from univ_mem)
    (fun i _ => anc_child U ht i)

theorem cone_compl_open (hfree : ∀ a : α, ({a} : Set α)ᶜ∈U)
    (s : TreeSpace U) : IsOpen (cone U s)ᶜ := by
  intro t ht
  by_cases he : ∃ i, s=child U t i
  · obtain ⟨a,ha⟩ := he
    apply mem_of_superset (hfree a)
    intro i hi hbad
    rcases anc_child_cases U hbad with h|h
    · exact hi (child_injective U t (h.symm.trans ha))
    · exact ht h
  · apply mem_of_superset (show (univ:Set α)∈U from univ_mem)
    intro i _ hbad
    rcases anc_child_cases U hbad with h|h
    · exact he ⟨i,h⟩
    · exact ht h

theorem hausdorff (hfree : ∀ a : α, ({a} : Set α)ᶜ∈U) :
    T2Space (TreeSpace U) := by
  constructor
  intro s t hst
  by_cases h : Anc U s t
  · have h' : ¬ Anc U t s := fun hh => hst (anc_antisymm U h hh)
    exact ⟨(cone U t)ᶜ,cone U t,cone_compl_open U hfree _,cone_open U _,
      h',anc_refl U _,disjoint_compl_left⟩
  · exact ⟨cone U s,(cone U s)ᶜ,cone_open U _,cone_compl_open U hfree _,
      anc_refl U _,h,disjoint_compl_right⟩

theorem rootSubtree_open {G : Set (TreeSpace U)} (hG : IsOpen G) :
    IsOpen (rootSubtree U G) := by
  intro t ht
  have htG := ht t (anc_refl U t)
  apply mem_of_superset ((isOpen_iff U G).mp hG t htG)
  intro i hi s hs
  rcases anc_child_cases U hs with rfl|h
  · exact hi
  · exact ht s h

theorem rootSubtree_compl_open (G : Set (TreeSpace U)) :
    IsOpen (rootSubtree U G)ᶜ := by
  intro t ht
  apply mem_of_superset (show (univ:Set α)∈U from univ_mem)
  intro i _ hchild
  apply ht
  intro s hs
  exact hchild s (anc_child U hs i)

theorem rootSubtree_root {G : Set (TreeSpace U)} (hr : root U∈G) :
    root U∈rootSubtree U G := by
  intro s hs
  have hlen := anc_len U hs
  have he : s=root U := (len_eq_zero U).mp (by simpa using hlen)
  rwa [he]

theorem rootSubtree_subset (G : Set (TreeSpace U)) : rootSubtree U G⊆G :=
  fun s hs => hs s (anc_refl U s)

theorem countable_inter_open [CountableInterFilter (U : Filter α)]
    (G : ℕ → Set (TreeSpace U)) (hG : ∀ n, IsOpen (G n)) : IsOpen (⋂ n, G n) := by
  intro t ht
  apply mem_of_superset (countable_iInter_mem.mpr (show ∀ n : ℕ,
    {i | child U t i∈G n} ∈ (U : Filter α) from fun n =>
      (isOpen_iff U (G n)).mp (hG n) t (Set.mem_iInter.mp ht n)))
  intro i hi
  exact Set.mem_iInter.mpr (fun n => Set.mem_iInter.mp hi n)

def level (n : ℕ) : Set (TreeSpace U) := {s | len U s=n}

def tail (m : ℕ) : Set (TreeSpace U) := {s | m+1≤len U s}

theorem tail_open (m : ℕ) : IsOpen (tail U m) := by
  intro s hs
  apply mem_of_superset (show (univ:Set α)∈U from univ_mem)
  intro i _
  change m+1≤len U s at hs
  change m+1≤len U (child U s i)
  simp; omega

theorem tail_zero : tail U 0 = ({root U} : Set (TreeSpace U))ᶜ := by
  ext s
  change 0+1≤len U s ↔ s≠root U
  constructor
  · intro h he
    subst s
    simp at h
  · intro h
    have hn : len U s≠0 := fun he => h ((len_eq_zero U).mp he)
    omega

theorem tail_antitone : Antitone (tail U) := by
  intro m n hmn s hs
  change _ ≤ len U s at hs ⊢
  omega

end TreeSpace
end AscendingOpenFilters
