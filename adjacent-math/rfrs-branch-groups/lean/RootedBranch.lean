import BranchBiorder

namespace BranchTorsion

/-- A concrete rooted tree as a prefix-closed collection of finite
vertex words. It includes every spherically homogeneous rooted tree
in its usual word representation, including variable branching. -/
structure RootedTree (A : Type) where
  valid : List A → Prop
  root : valid []
  prefix_closed : ∀ {u v},valid v → u.IsPrefix v → valid u

namespace RootedTree
variable {A : Type} (T : RootedTree A)

abbrev Node := {w : List A // T.valid w}
abbrev Level (n : Nat) := {w : T.Node // w.val.length=n}

def ancestor (n : Nat) (x : T.Node) (h : n≤x.val.length) : T.Level n :=
  ⟨⟨x.val.take n,T.prefix_closed x.property (List.take_prefix _ _)⟩,
    by rw [List.length_take,Nat.min_eq_left h]⟩

/-- The region of a vertex is its ancestor on level n, if it has one.
A vertex above that level has no region. Thus rigidity is exactly
identity outside a genuine rooted subtree. -/
def region (n : Nat) (x : T.Node) : Option (T.Level n) :=
  if h : n≤x.val.length then some (T.ancestor n x h) else none

theorem region_level (n : Nat) (v : T.Level n) : T.region n v.val=some v := by
  unfold region
  have h : n≤v.val.val.length := by rw [v.property]; omega
  rw [dite_eq_left h]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  change v.val.val.take n=v.val.val
  exact List.take_of_length_le (by rw [v.property]; omega)

theorem region_surjective (n : Nat) (v : T.Level n) : ∃ x,T.region n x=some v :=
  ⟨v.val,T.region_level n v⟩

/-- Actual vertex permutations preserving depth and prefix. Inverse
permutations belong to the same subgroup, so the action is by rooted
tree automorphisms. -/
structure AutomorphismAction (G : Subgroup T.Node) : Prop where
  depth : ∀ g,G.mem g → ∀ x,(g.f x).val.length=x.val.length
  prefix_preserved : ∀ g,G.mem g → ∀ x y,x.val.IsPrefix y.val → (g.f x).val.IsPrefix (g.f y).val

variable {T} {G : Subgroup T.Node} (h : T.AutomorphismAction G)

def levelPerm (n : Nat) (g : Perm T.Node) (hg : G.mem g) : Perm (T.Level n) where
  f v := ⟨g.f v.val,(h.depth g hg v.val).trans v.property⟩
  inv v := ⟨g.inv v.val,(h.depth g.inverse (G.inv_mem hg) v.val).trans v.property⟩
  left v := by apply Subtype.ext; exact g.left v.val
  right v := by apply Subtype.ext; exact g.right v.val

theorem level_equivariant (n : Nat) (g : Perm T.Node) (hg : G.mem g) :
    Equivariant (T.region n) g (levelPerm h n g hg) := by
  intro x
  have hd := h.depth g hg x
  by_cases hn : n≤x.val.length
  · have hn' : n≤(g.f x).val.length := hd ▸ hn
    unfold region
    rw [dite_eq_left hn,dite_eq_left hn']
    change some (T.ancestor n (g.f x) hn')=some ((levelPerm h n g hg).f (T.ancestor n x hn))
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    change (g.f x).val.take n=(g.f (T.ancestor n x hn).val).val
    have hp := h.prefix_preserved g hg (T.ancestor n x hn).val x (List.take_prefix _ _)
    have he := List.prefix_iff_eq_take.mp hp
    rw [(h.depth g hg (T.ancestor n x hn).val).trans (T.ancestor n x hn).property] at he
    exact he.symm
  · have hn' : ¬n≤(g.f x).val.length := fun he => hn (hd ▸ he)
    unfold region
    rw [dite_eq_right hn,dite_eq_right hn']
    rfl

/-- The rigid product is normal in the actual tree group, since
conjugation permutes the subtree coordinates. -/

theorem rigid_product_normal (h : T.AutomorphismAction G) (n : Nat) (g a : Perm T.Node) (hg : G.mem g)
    (ha : Rist (T.region n) G a) :
    Rist (T.region n) G (g.mul (a.mul g.inverse)) := by
  obtain ⟨l,hl,rfl⟩ := ha
  let f := fun b : Perm T.Node => g.mul (b.mul g.inverse)
  refine ⟨l.map f,?_,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨haG,v,hv⟩ := hl a ha
    exact ⟨G.mul_mem hg (G.mul_mem haG (G.inv_mem hg)),
      (levelPerm h n g hg).f v,conjugate_rigid (T.region n)
        (level_equivariant h n g hg) hv⟩
  · clear hl
    induction l with
    | nil =>
      change Perm.one=g.mul (Perm.one.mul g.inverse)
      simp
    | cons a l ih =>
      simp only [List.map_cons,Perm.product,ih]
      apply Perm.ext
      intro x
      simp only [f,Perm.mul_apply,Perm.inv_apply,g.left]

/-- The branch conditions on the actual rooted tree, without assuming
weak branching separately. At each level the finite-index rigid
product is the finite product of the actual subtree stabilizers. -/
structure BranchAction (G : Subgroup T.Node) : Prop where
  aut : T.AutomorphismAction G
  level_transitive : ∀ n (v w : T.Level n),∃ g : Perm T.Node,G.mem g ∧ g.f v.val=w.val
  finite_index : ∀ n,FiniteIndex (T.region n) G
  nontrivial_level : ∃ n,∃ v w : T.Level n,v≠w

theorem level_data (h : T.BranchAction G) (n : Nat) (hne : ∃ v w : T.Level n,v≠w) :
    LevelData (T.region n) G := by
  refine ⟨hne,T.region_surjective n,?_,h.finite_index n⟩
  intro v w
  obtain ⟨g,hg,hvw⟩ := h.level_transitive n v w
  refine ⟨g,levelPerm h.aut n g hg,hg,level_equivariant h.aut n g hg,?_⟩
  apply Subtype.ext
  exact hvw

/-- The original generalized torsion theorem for all branch groups
on nontrivial rooted trees in the concrete prefix-closed model. -/
theorem every_branch_generalized_torsion (hb : T.BranchAction G) : GeneralizedTorsion G := by
  obtain ⟨n,hne⟩ := hb.nontrivial_level
  exact branch_generalized_torsion (T.region n) G (level_data hb n hne)

theorem no_branch_biorder (hb : T.BranchAction G) : ¬ Nonempty (Biorder G) := by
  rintro ⟨o⟩
  exact o.no_generalized_torsion (every_branch_generalized_torsion hb)

#print axioms rigid_product_normal
#print axioms every_branch_generalized_torsion
#print axioms no_branch_biorder
end RootedTree
end BranchTorsion
