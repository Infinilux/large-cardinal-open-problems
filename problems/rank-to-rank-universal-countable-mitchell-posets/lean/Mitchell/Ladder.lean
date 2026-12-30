import Mitchell.Hierarchy
import Mitchell.Segment

/-! # A concrete carrier for V_λ and its critical levels -/
namespace Mitchell
open V
universe u

/-- An increasing ω-sequence of limit ordinals with union λ. -/
structure Ladder where
  height : V.{u}
  κ : Nat → V.{u}
  limit (n) : Limit (κ n)
  next (n) : κ n ∈ᵥ κ (n+1)
  union (x) : x ∈ᵥ height ↔ ∃ n, x ∈ᵥ κ n

namespace Ladder
variable (A : Ladder.{u})

noncomputable abbrev D := stage A.height
noncomputable abbrev level (n : Nat) := stage (A.κ n)

theorem level_mem (n) : A.level n ∈ᵥ A.D :=
  stage_lt ((A.union _).mpr ⟨_, A.next n⟩)

theorem level_trans (n) : Trans (A.level n) := stage_trans (A.limit n).trans

theorem level_sub (n) : Sub (A.level n) A.D :=
  stage_mono (fun _ h => (A.union _).mpr ⟨n, h⟩)

theorem bounded {x} (h : x ∈ᵥ A.D) : ∃ n, x ∈ᵥ A.level n := by
  obtain ⟨b, hb, he⟩ := mem_stage.mp h
  obtain ⟨n, hn⟩ := (A.union _).mp hb
  exact ⟨n, mem_stage.mpr ⟨b, hn, he⟩⟩

theorem trans : Trans A.D := by
  intro x hx y hy
  obtain ⟨n, hn⟩ := A.bounded hx
  exact A.level_sub n _ (A.level_trans n _ hn _ hy)

theorem mono {i j : Nat} (h : i ≤ j) : Sub (A.level i) (A.level j) := by
  induction h with
  | refl => exact fun _ e => e
  | @step j _ ih => exact fun x hx => A.level_trans _ _ (stage_lt (A.next j)) x (ih _ hx)

theorem pair_mem {x y} (hx : x ∈ᵥ A.D) (hy : y ∈ᵥ A.D) : op x y ∈ᵥ A.D := by
  obtain ⟨n, hn⟩ := A.bounded hx
  obtain ⟨m, hm⟩ := A.bounded hy
  exact A.level_sub (max n m) _ ((A.limit _).op_closed
    (A.mono (Nat.le_max_left ..) _ hn) (A.mono (Nat.le_max_right ..) _ hm))

/-- Use one small index per set, independently of duplicates in the tree. -/
def Carrier : Type u :=
  {i : idx A.D // Exists.choose (item_mem A.D i) = i}

noncomputable def inc (x : A.Carrier) : V.{u} := item A.D x.val

theorem inside (x) : A.inc x ∈ᵥ A.D := item_mem _ _

noncomputable def down (z : V.{u}) (h : z ∈ᵥ A.D) : A.Carrier :=
  ⟨Exists.choose h, by
    have e : item A.D (Exists.choose h) = z := Exists.choose_spec h
    have he : (⟨_, item_mem A.D (Exists.choose h)⟩ : {x // x ∈ᵥ A.D}) = ⟨z, h⟩ :=
      Subtype.ext e
    exact congrArg (fun p : {x // x ∈ᵥ A.D} => Exists.choose p.property) he⟩

@[simp] theorem inc_down (z) (h : z ∈ᵥ A.D) : A.inc (A.down z h) = z := Exists.choose_spec h

theorem down_inc (x) : A.down (A.inc x) (A.inside x) = x := Subtype.ext x.property

theorem inc_inj : Function.Injective A.inc := by
  intro x y h
  calc
    x = A.down (A.inc x) (A.inside x) := (A.down_inc x).symm
    _ = A.down (A.inc y) (A.inside y) := by simp only [h]
    _ = y := A.down_inc y

theorem exists_inc {z} (h : z ∈ᵥ A.D) : ∃ x, A.inc x = z := ⟨_, A.inc_down _ h⟩

noncomputable def pair (x y : A.Carrier) :=
  A.down (op (A.inc x) (A.inc y)) (A.pair_mem (A.inside x) (A.inside y))

theorem pair_inc (x y) : A.inc (A.pair x y) = op (A.inc x) (A.inc y) := A.inc_down _ _

theorem pair_injective {x y z w} (h : A.pair x y = A.pair z w) : x = z ∧ y = w := by
  have e := congrArg A.inc h
  rw [pair_inc, pair_inc] at e
  exact ⟨A.inc_inj (op_inj e).1, A.inc_inj (op_inj e).2⟩

/-- Projections default to the argument on non-pairs. -/
noncomputable def split (z : A.Carrier) : A.Carrier × A.Carrier :=
  open Classical in
  if h : ∃ p : A.Carrier × A.Carrier, A.pair p.1 p.2 = z then h.choose else (z,z)

@[simp] theorem split_pair (x y) : A.split (A.pair x y) = (x,y) := by
  have h : ∃ p : A.Carrier × A.Carrier, A.pair p.1 p.2 = A.pair x y := ⟨(x,y), rfl⟩
  unfold split
  rw [dite_eq_left h]
  exact Prod.ext (A.pair_injective h.choose_spec).1 (A.pair_injective h.choose_spec).2

def unique (g x y : A.Carrier) := ∀ z, A.inc (A.pair x z) ∈ᵥ A.inc g ↔ z = y

noncomputable def eval (g x : A.Carrier) : A.Carrier :=
  open Classical in
  if h : ∃ y, A.unique g x y then h.choose else x

theorem eval_unique {g x y} (he : A.unique g x y) : A.eval g x = y := by
  have h : ∃ u, A.unique g x u := ⟨y, he⟩
  unfold eval
  rw [dite_eq_left h]
  exact (he _).mp ((h.choose_spec _).mpr rfl)

noncomputable instance rank : Rank A.Carrier where
  mem x y := A.inc x ∈ᵥ A.inc y
  pair := A.pair
  left x := (A.split x).1
  right x := (A.split x).2
  ev := A.eval
  level n := A.down (A.level n) (A.level_mem n)
  left_pair x y := by simp
  right_pair x y := by simp
  eval_of_graph := A.eval_unique
  ext := by
    intro a b he
    apply A.inc_inj
    apply V.ext
    intro z
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := A.exists_inc (A.trans _ (A.inside a) _ hz)
      exact (he x).mp hz
    · intro hz
      obtain ⟨x, rfl⟩ := A.exists_inc (A.trans _ (A.inside b) _ hz)
      exact (he x).mpr hz
  irr x := V.irr _
  covers x := by
    obtain ⟨n, hn⟩ := A.bounded (A.inside x)
    exact ⟨n, by rw [inc_down]; exact hn⟩
  trans := by
    intro n x y hx hy
    rw [inc_down] at hx ⊢
    exact A.level_trans n _ hx _ hy
  closed := by
    intro n x y hx hy
    rw [inc_down] at hx hy ⊢
    rw [pair_inc]
    exact (A.limit n).op_closed hx hy
  parts := by
    intro n x y h
    rw [pair_inc, inc_down] at h
    simp only [inc_down]
    exact (A.level_trans n).parts h
  subsets n p hp := by
    let Z := collect (fun x : {x // p x} => A.inc x.val)
    have hz : Z ∈ᵥ A.level (n+1) := by
      refine mem_stage.mpr ⟨A.κ n, A.next n, ?_⟩
      intro z he
      obtain ⟨i, rfl⟩ := mem_collect.mp he
      have h := hp i.val i.property
      rwa [inc_down] at h
    obtain ⟨t, ht⟩ := A.exists_inc (A.level_sub _ _ hz)
    refine ⟨t, by rwa [ht, inc_down], fun x => ?_⟩
    rw [ht, mem_collect]
    constructor
    · rintro ⟨i, e⟩
      exact A.inc_inj e ▸ i.property
    · exact fun h => ⟨⟨x,h⟩, rfl⟩

theorem inc_level (n) : A.inc L[n] = A.level n := A.inc_down _ _

theorem founded : Founded A.Carrier :=
  wf_of_no_chain (fun a h => no_chain V.wf (A.inc ∘ a) h)

theorem base_eq : base A.founded = A.inc := by
  funext x
  induction x using A.founded.induction with
  | h x ih =>
    apply V.ext
    intro z
    rw [mem_base]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [ih _ hy]
      exact hy
    · intro hz
      obtain ⟨y, rfl⟩ := A.exists_inc (A.trans _ (A.inside x) _ hz)
      exact ⟨y, hz, ih _ hz⟩

theorem segment_eq : segment A.founded = A.D := by
  apply V.ext
  intro z
  rw [mem_segment, base_eq]
  exact ⟨fun ⟨x,e⟩ => e ▸ A.inside x, A.exists_inc⟩

end Ladder
end Mitchell
