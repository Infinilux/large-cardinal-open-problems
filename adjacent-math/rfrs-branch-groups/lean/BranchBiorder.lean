import GeneralBranchTorsion

namespace BranchTorsion
variable {X : Type} (G : Subgroup X)

/-- Strict total bi-invariant order on the actual subgroup. -/
structure Biorder where
  lt : Perm X → Perm X → Prop
  irrefl : ∀ a,G.mem a → ¬lt a a
  trans : ∀ {a b c},G.mem a → G.mem b → G.mem c → lt a b → lt b c → lt a c
  trichotomy : ∀ a b,G.mem a → G.mem b → lt a b ∨ a=b ∨ lt b a
  left : ∀ {a b c},G.mem a → G.mem b → G.mem c → lt a b → lt (c.mul a) (c.mul b)
  right : ∀ {a b c},G.mem a → G.mem b → G.mem c → lt a b → lt (a.mul c) (b.mul c)

namespace Biorder
variable {G : Subgroup X} (o : Biorder G)

theorem conjugate_pos {c g : Perm X} (hc : G.mem c) (hg : G.mem g)
    (h : o.lt Perm.one c) : o.lt Perm.one (Perm.conjugate g c) := by
  have hh := o.right G.one_mem hc hg h
  have he := o.left (G.mul_mem G.one_mem hg) (G.mul_mem hc hg) (G.inv_mem hg) hh
  simpa [Perm.conjugate] using he

theorem conjugate_neg {c g : Perm X} (hc : G.mem c) (hg : G.mem g)
    (h : o.lt c Perm.one) : o.lt (Perm.conjugate g c) Perm.one := by
  have hh := o.right hc G.one_mem hg h
  have he := o.left (G.mul_mem hc hg) (G.mul_mem G.one_mem hg) (G.inv_mem hg) hh
  simpa [Perm.conjugate] using he

theorem mul_pos {a b : Perm X} (ha : G.mem a) (hb : G.mem b)
    (h : o.lt Perm.one a) (h' : o.lt Perm.one b) : o.lt Perm.one (a.mul b) := by
  have hh := o.left G.one_mem hb ha h'
  rw [Perm.mul_one] at hh
  exact o.trans G.one_mem ha (G.mul_mem ha hb) h hh

theorem mul_neg {a b : Perm X} (ha : G.mem a) (hb : G.mem b)
    (h : o.lt a Perm.one) (h' : o.lt b Perm.one) : o.lt (a.mul b) Perm.one := by
  have hh := o.left hb G.one_mem ha h'
  rw [Perm.mul_one] at hh
  exact o.trans (G.mul_mem ha hb) ha G.one_mem hh h

theorem conjProduct_pos {g c : Perm X} (hg : G.mem g) (hc : G.mem c)
    (h : o.lt Perm.one c) (m : Nat) (hm : 0<m) :
    o.lt Perm.one (Perm.conjProduct g c m) := by
  induction m with
  | zero => omega
  | succ n ih =>
    rw [Perm.conjProduct]
    by_cases hn : n=0
    · subst n
      simpa [Perm.conjProduct,Perm.pow,Perm.conjugate_one] using h
    · exact o.mul_pos (G.conjProduct_mem hg hc n)
        (G.conjugate_mem (G.pow_mem hg n) hc) (ih (by omega))
        (o.conjugate_pos hc (G.pow_mem hg n) h)

theorem conjProduct_neg {g c : Perm X} (hg : G.mem g) (hc : G.mem c)
    (h : o.lt c Perm.one) (m : Nat) (hm : 0<m) :
    o.lt (Perm.conjProduct g c m) Perm.one := by
  induction m with
  | zero => omega
  | succ n ih =>
    rw [Perm.conjProduct]
    by_cases hn : n=0
    · subst n
      simpa [Perm.conjProduct,Perm.pow,Perm.conjugate_one] using h
    · exact o.mul_neg (G.conjProduct_mem hg hc n)
        (G.conjugate_mem (G.pow_mem hg n) hc) (ih (by omega))
        (o.conjugate_neg hc (G.pow_mem hg n) h)

include o in
theorem no_generalized_torsion (h : GeneralizedTorsion G) : False := by
  obtain ⟨c,hc,hne,g,hg,m,hm,he⟩ := h
  rcases o.trichotomy c Perm.one hc G.one_mem with hlt|heq|hgt
  · have hh := o.conjProduct_neg hg hc hlt m hm
    rw [he] at hh
    exact o.irrefl Perm.one G.one_mem hh
  · exact hne heq
  · have hh := o.conjProduct_pos hg hc hgt m hm
    rw [he] at hh
    exact o.irrefl Perm.one G.one_mem hh

end Biorder

/-- Full negative biorderability consequence for the branch level. -/
theorem branch_not_biorderable {V : Type} (region : X → Option V)
    (h : LevelData region G) : ¬ Nonempty (Biorder G) := by
  rintro ⟨o⟩
  exact o.no_generalized_torsion (branch_generalized_torsion region G h)

#print axioms branch_not_biorderable
end BranchTorsion
