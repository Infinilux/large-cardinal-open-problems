import RigidIndex

namespace BranchTorsion
namespace Perm
variable {X : Type}

/-- Conjugation convention y^g = g^{-1} y g. -/
def conjugate (g y : Perm X) : Perm X := g.inverse.mul (y.mul g)

def conjProduct (g c : Perm X) : Nat → Perm X
  | 0 => one
  | n+1 => (conjProduct g c n).mul (conjugate (g.pow n) c)

def difference (g y : Perm X) : Perm X := y.inverse.mul (conjugate g y)

theorem pow_succ_left (g : Perm X) (n : Nat) : g.pow (n+1)=g.mul (g.pow n) := by
  rw [pow,pow_comm]

theorem conjugate_one (c : Perm X) : conjugate one c=c := by simp [conjugate]

theorem pow_one (n : Nat) : (one : Perm X).pow n=one := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow,ih]

theorem conjProduct_one (c : Perm X) (n : Nat) : conjProduct one c n=c.pow n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [conjProduct,pow,ih,pow_one,conjugate_one]

/-- Exact telescoping of the actual conjugates in the faithful
permutation group. No commutative multiplication is used. -/
theorem telescope (g y : Perm X) (n : Nat) :
    conjProduct g (difference g y) n=y.inverse.mul (conjugate (g.pow n) y) := by
  induction n with
  | zero => simp [conjProduct,pow,conjugate]
  | succ n ih =>
    rw [conjProduct,ih,pow_succ_left]
    apply ext; intro x
    simp only [conjugate,difference,mul_apply,inv_apply,mul_inv_order]
    change y.inv ((g.pow n).inv (y.f ((g.pow n).f ((g.pow n).inv
      (y.inv (g.inv (y.f (g.f ((g.pow n).f x))))))))) =
      y.inv ((g.pow n).inv (g.inv (y.f (g.f ((g.pow n).f x)))))
    rw [(g.pow n).right,y.right]

theorem difference_nonidentity {g y : Perm X} (h : conjugate g y≠y) :
    difference g y≠one := by
  intro he
  apply h
  have hh := congrArg (fun a => y.mul a) he
  simp [difference,← mul_assoc] at hh
  exact hh

theorem telescope_commute {g y : Perm X} {m : Nat}
    (h : y.mul (g.pow m)=(g.pow m).mul y) :
    conjProduct g (difference g y) m=one := by
  rw [telescope]
  unfold conjugate
  rw [h]
  apply ext; intro x; simp only [mul_apply,inv_apply,left,one_apply]

end Perm

namespace Subgroup
variable {X : Type} (G : Subgroup X)

theorem conjugate_mem {g y : Perm X} (hg : G.mem g) (hy : G.mem y) :
    G.mem (Perm.conjugate g y) :=
  G.mul_mem (G.inv_mem hg) (G.mul_mem hy hg)

theorem difference_mem {g y : Perm X} (hg : G.mem g) (hy : G.mem y) :
    G.mem (Perm.difference g y) := G.mul_mem (G.inv_mem hy) (G.conjugate_mem hg hy)

theorem conjProduct_mem {g c : Perm X} (hg : G.mem g) (hc : G.mem c) (n : Nat) :
    G.mem (Perm.conjProduct g c n) := by
  induction n with
  | zero => exact G.one_mem
  | succ n ih => exact G.mul_mem ih (G.conjugate_mem (G.pow_mem hg n) hc)

end Subgroup

variable {X V : Type} (region : X → Option V) (G : Subgroup X)

/-- A nontrivial tree level of a faithful action: all subtree regions
are occupied; the induced level action is transitive; the product of
the rigid stabilizers has finite index. Points above this level are
represented by none. These are exactly the branch properties used. -/
structure LevelData : Prop where
  nontrivial : ∃ v w : V,v≠w
  occupied : ∀ v : V,∃ x : X,region x=some v
  transitive : ∀ v w : V,∃ g : Perm X,∃ s : Perm V,
    G.mem g ∧ Equivariant region g s ∧ s.f v=w
  finiteIndex : FiniteIndex region G

def GeneralizedTorsion : Prop :=
  ∃ c : Perm X,G.mem c ∧ c≠Perm.one ∧
    ∃ g : Perm X,G.mem g ∧ ∃ m : Nat,0<m ∧ Perm.conjProduct g c m=Perm.one

theorem moving_element (h : LevelData region G) (v : V) :
    ∃ g : Perm X,∃ s : Perm V,G.mem g ∧ Equivariant region g s ∧ s.f v≠v ∧ g≠Perm.one := by
  obtain ⟨v₁,v₂,hne⟩ := h.nontrivial
  classical
  have hw : ∃ w : V,w≠v := by
    by_cases hv : v₁=v
    · exact ⟨v₂,fun he => hne (hv.trans he.symm)⟩
    · exact ⟨v₁,hv⟩
  obtain ⟨w,hw⟩ := hw
  obtain ⟨g,s,hg,he,hs⟩ := h.transitive v w
  refine ⟨g,s,hg,he,fun hh => hw (hs.symm.trans hh),?_⟩
  intro hgone
  obtain ⟨x,hx⟩ := h.occupied v
  have hh := he x
  rw [hgone,Perm.one_apply,hx] at hh
  exact hw (hs.symm.trans (Option.some.inj hh).symm)

theorem inverse_moves {s : Perm V} {v : V} (h : s.f v≠v) : s.inverse.f v≠v := by
  intro he
  change s.inv v=v at he
  have hh := s.right v
  rw [he] at hh
  exact h hh

theorem rigid_commuting_power {a y : Perm X} {v : V}
    (hy : G.mem y) (hy' : Rigid region v y) (hyne : y≠Perm.one)
    (ha : Rist region G a) :
    ∃ u,G.mem u ∧ Rigid region v u ∧ u≠Perm.one ∧ u.mul a=a.mul u := by
  classical
  obtain ⟨p,q,hp,hq,hpr,hqo,he⟩ := commute_split region G ha v
  by_cases hzero : p=Perm.one
  · refine ⟨y,hy,hy',hyne,?_⟩
    rw [he,hzero,Perm.one_mul]
    exact disjoint_commute region hy' hqo
  · refine ⟨p,hp,hpr,hzero,?_⟩
    rw [he]
    have hcomm := disjoint_commute region hpr hqo
    rw [Perm.mul_assoc,hcomm]

theorem rigid_conjugate_ne {g y : Perm X} {s : Perm V} {v : V}
    (hg : Equivariant region g s) (hy : Rigid region v y)
    (hne : y≠Perm.one) (hm : s.f v≠v) :
    Perm.conjugate g y≠y := by
  have hh := moved_rigid_ne region (equiv_inverse region hg) hy hne (inverse_moves hm)
  simpa [Perm.conjugate,Perm.inv_inv] using hh

/-- The full new branch-group obstruction in the actual level action.
If no nontrivial rigid factor exists, the finite-index argument gives
an ordinary nonidentity torsion element; otherwise disjoint supports
provide the desired nontrivial difference of conjugates. -/
theorem branch_generalized_torsion (h : LevelData region G) : GeneralizedTorsion G := by
  classical
  by_cases hr : ∃ v : V,∃ y : Perm X,G.mem y ∧ Rigid region v y ∧ y≠Perm.one
  · obtain ⟨v,y,hy,hy',hyne⟩ := hr
    obtain ⟨g,s,hg,he,hm,hgne⟩ := moving_element region G h v
    obtain ⟨m,hmpos,hrist⟩ := power_in_rist region G h.finiteIndex hg
    obtain ⟨u,hu,hu',hune,hcomm⟩ := rigid_commuting_power region G hy hy' hyne hrist
    refine ⟨Perm.difference g u,G.difference_mem hg hu,
      Perm.difference_nonidentity (rigid_conjugate_ne region he hu' hune hm),
      g,hg,m,hmpos,Perm.telescope_commute hcomm⟩
  · obtain ⟨v,w,hvw⟩ := h.nontrivial
    obtain ⟨g,s,hg,he,hm,hgne⟩ := moving_element region G h v
    obtain ⟨m,hmpos,hrist⟩ := power_in_rist region G h.finiteIndex hg
    obtain ⟨l,hl,he'⟩ := hrist
    have hz : ∀ a∈l,a=Perm.one := by
      intro a ha
      obtain ⟨hG,u,hu⟩ := hl a ha
      by_cases he : a=Perm.one
      · exact he
      · exact False.elim (hr ⟨u,a,hG,hu,he⟩)
    have hprod : Perm.product l=Perm.one := by
      clear hl he'
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [Perm.product,hz a (by simp),ih (fun b hb => hz b (by simp [hb])),Perm.one_mul]
    refine ⟨g,hg,hgne,Perm.one,G.one_mem,m,hmpos,?_⟩
    rw [Perm.conjProduct_one,← he',hprod]

#print axioms branch_generalized_torsion
end BranchTorsion
