import SeparatorToScramble
import Mathlib.Algebra.Order.Field.Rat

namespace PlanarScramble.Upper

variable {V E : Type*} {G : Graph V E}

def WithinRegion (A S : List V) (a : V) : Prop := a ∈ A ∧ a ∉ S

/-- Every component of the induced, pruned graph fits in a counting list of size r. -/
def RegionSmall (G : Graph V E) (A S : List V) (r : Nat) : Prop :=
  ∀ a, WithinRegion A S a → ∃ C : List V, C.length ≤ r ∧
    ∀ b, Walk G (WithinRegion A S) (fun _ => True) a b → b ∈ C

/-- One recursive split of an induced vertex region. Both children are
strictly smaller and no edge runs directly between them. The rational
budget inequality captures the numerical part of a charging argument. -/
structure BudgetedSplit (G : Graph V E) (budget : Nat → Rat) (A : List V) where
  sep : List V
  left : List V
  right : List V
  partition : (sep ++ left ++ right).Perm A
  left_smaller : left.length < A.length
  right_smaller : right.length < A.length
  no_cross : ∀ e : E, ¬ Between G left right e
  charge : (sep.length : Rat) + budget left.length + budget right.length ≤ budget A.length

private theorem restrict_walk {Q : V → Prop} (h : Walk G P K a b) (ha : Q a)
    (hf : ∀ e, K e → Q (G.src e) → P (G.dst e) → Q (G.dst e))
    (hb : ∀ e, K e → Q (G.dst e) → P (G.src e) → Q (G.src e)) :
    Walk G (fun x => P x ∧ Q x) K a b := by
  induction h with
  | refl h => exact .refl ⟨h,ha⟩
  | forward e _ he hp ih => exact .forward e ih he ⟨hp, hf e he ih.finish.2 hp⟩
  | backward e _ he hp ih => exact .backward e ih he ⟨hp, hb e he ih.finish.2 hp⟩

private theorem remains_left {D L R : List V} {P : V → Prop}
    (hcover : ∀ a, P a → a ∈ L ∨ a ∈ R)
    (hno : ∀ e : E, ¬ Between G L R e)
    (ha : a ∈ L) (h : Walk G P K a b) (hD : ∀ x, P x → x ∉ D) :
    Walk G (WithinRegion L D) K a b := by
  apply Walk.mono (restrict_walk h ha ?_ ?_) (fun _ h => ⟨h.2, hD _ h.1⟩) (fun _ h => h)
  · intro e _ hl hp
    rcases hcover _ hp with hl' | hr
    · exact hl'
    · exact (hno e (.inl ⟨hl,hr⟩)).elim
  · intro e _ hl hp
    rcases hcover _ hp with hl' | hr
    · exact hl'
    · exact (hno e (.inr ⟨hl,hr⟩)).elim

private theorem between_comm (G : Graph V E) : Between G L R e ↔ Between G R L e := by
  constructor
  · rintro (⟨hl,hr⟩ | ⟨hl,hr⟩)
    · exact .inr ⟨hr,hl⟩
    · exact .inl ⟨hr,hl⟩
  · rintro (⟨hr,hl⟩ | ⟨hr,hl⟩)
    · exact .inr ⟨hl,hr⟩
    · exact .inl ⟨hl,hr⟩

private theorem joined_region_small {budget : Nat → Rat} {A Dl Dr : List V}
    (S : BudgetedSplit G budget A)
    (hl : RegionSmall G S.left Dl r) (hr : RegionSmall G S.right Dr r) :
    RegionSmall G A (S.sep ++ Dl ++ Dr) r := by
  have hcover a (ha : WithinRegion A (S.sep ++ Dl ++ Dr) a) :
      a ∈ S.left ∨ a ∈ S.right := by
    have hm := S.partition.mem_iff.mpr ha.1
    rcases List.mem_append.mp hm with hs | hr'
    · rcases List.mem_append.mp hs with hsep | hl'
      · exact (ha.2 (List.mem_append_left _ (List.mem_append_left _ hsep))).elim
      · exact .inl hl'
    · exact .inr hr'
  have hDl a (ha : WithinRegion A (S.sep ++ Dl ++ Dr) a) : a ∉ Dl :=
    fun h => ha.2 (List.mem_append_left _ (List.mem_append_right _ h))
  have hDr a (ha : WithinRegion A (S.sep ++ Dl ++ Dr) a) : a ∉ Dr :=
    fun h => ha.2 (List.mem_append_right _ h)
  intro a ha
  rcases hcover a ha with hL | hR
  · obtain ⟨C,hC,hpaths⟩ := hl a ⟨hL,hDl a ha⟩
    exact ⟨C,hC,fun _ h => hpaths _ (remains_left hcover S.no_cross hL h hDl)⟩
  · obtain ⟨C,hC,hpaths⟩ := hr a ⟨hR,hDr a ha⟩
    exact ⟨C,hC,fun _ h => hpaths _ (remains_left (fun a h => (hcover a h).symm)
      (fun e he => S.no_cross e ((between_comm G).mpr he)) hR h hDr)⟩

private theorem joined_pruning_nodup {budget : Nat → Rat} {A Dl Dr : List V}
    (S : BudgetedSplit G budget A) (hA : A.Nodup)
    (hl : Dl.Nodup) (hr : Dr.Nodup) (hls : Dl ⊆ S.left) (hrs : Dr ⊆ S.right) :
    (S.sep ++ Dl ++ Dr).Nodup ∧ (S.sep ++ Dl ++ Dr) ⊆ A := by
  have hfull := S.partition.symm.nodup hA
  have hsepL := (List.nodup_append.mp hfull).1
  have hsep := (List.nodup_append.mp hsepL).1
  have hsep_nl := (List.nodup_append.mp hsepL).2.2
  have hsepl_nr := (List.nodup_append.mp hfull).2.2
  refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hsep, hl, ?_⟩, hr, ?_⟩, ?_⟩
  · intro a ha b hb
    exact hsep_nl a ha b (hls hb)
  · intro a ha b hb
    apply hsepl_nr a _ b (hrs hb)
    rcases List.mem_append.mp ha with hs | hl'
    · exact List.mem_append_left _ hs
    · exact List.mem_append_right _ (hls hl')
  · intro a ha
    apply S.partition.mem_iff.mp
    rcases List.mem_append.mp ha with hs | hr'
    · apply List.mem_append_left
      rcases List.mem_append.mp hs with hsep' | hl'
      · exact List.mem_append_left _ hsep'
      · exact List.mem_append_right _ (hls hl')
    · exact List.mem_append_right _ (hrs hr')

/-- Recursing on the exact sizes of induced regions, local cost budgets
give a single vertex separator and bound its total cost. -/
theorem prune_region (G : Graph V E) (r : Nat) (budget : Nat → Rat)
    (hsmall : ∀ m, m ≤ r → 0 ≤ budget m)
    (hsplit : ∀ A : List V, A.Nodup → r < A.length → Nonempty (BudgetedSplit G budget A))
    (A : List V) (hA : A.Nodup) :
    ∃ S : List V, S.Nodup ∧ S ⊆ A ∧ (S.length : Rat) ≤ budget A.length ∧ RegionSmall G A S r := by
  induction hn : A.length using Nat.strongRecOn generalizing A with
  | ind n ih =>
    by_cases h : n ≤ r
    · have hcost : (0 : Rat) ≤ budget A.length := hsmall _ (hn ▸ h)
      refine ⟨[], List.nodup_nil, List.nil_subset _, by simpa [hn] using hcost, ?_⟩
      intro a _
      exact ⟨A, hn ▸ h, fun _ hw => hw.finish.1⟩
    · obtain ⟨S⟩ := hsplit A hA (by omega)
      have hpart := S.partition.symm.nodup hA
      have hl : S.left.Nodup := (List.nodup_append.mp (List.nodup_append.mp hpart).1).2.1
      have hr : S.right.Nodup := (List.nodup_append.mp hpart).2.1
      obtain ⟨Dl,hln,hls,hlb,hlr⟩ := ih S.left.length (by have := S.left_smaller; omega) S.left hl rfl
      obtain ⟨Dr,hrn,hrs,hrb,hrr⟩ := ih S.right.length (by have := S.right_smaller; omega) S.right hr rfl
      obtain ⟨hDn,hDs⟩ := joined_pruning_nodup S hA hln hrn hls hrs
      refine ⟨S.sep ++ Dl ++ Dr,hDn,hDs,?_,joined_region_small S hlr hrr⟩
      simp only [List.length_append, Nat.cast_add]
      exact le_trans (add_le_add (add_le_add le_rfl hlb) hrb) (hn ▸ S.charge)

theorem recursive_small_components (G : Graph V E) (r : Nat) (budget : Nat → Rat)
    (hsmall : ∀ m, m ≤ r → 0 ≤ budget m)
    (hsplit : ∀ A : List V, A.Nodup → r < A.length → Nonempty (BudgetedSplit G budget A)) :
    ∃ S : List V, S.Nodup ∧ (S.length : Rat) ≤ budget G.vertices.length ∧ SmallComponents G S r := by
  obtain ⟨S,hSn,_,hcost,hs⟩ := prune_region G r budget hsmall hsplit G.vertices G.vertex_nodup
  refine ⟨S,hSn,hcost,?_⟩
  intro a ha
  obtain ⟨C,hC,hcontain⟩ := hs a ⟨G.vertex_complete a,ha⟩
  apply Nat.le_trans _ hC
  apply (component_nodup G S a).length_le_of_subset
  intro b hb
  exact hcontain b ((mem_component.mp hb).mono (fun x hx => ⟨G.vertex_complete x,hx⟩) (fun _ h => h))

#print axioms recursive_small_components

end PlanarScramble.Upper
