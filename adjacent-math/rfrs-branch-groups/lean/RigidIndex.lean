import BranchPermutations

namespace BranchTorsion
variable {X V : Type} (region : X → Option V) (G : Subgroup X)

/-- The actual finite products of supported subgroup elements. This
allows repeated factors at a vertex, so subgroup closure is immediate;
the disjoint-support argument below groups the factors at one vertex. -/
def Rist (a : Perm X) : Prop :=
  ∃ l : List (Perm X),(∀ b∈l,G.mem b ∧ ∃ v,Rigid region v b) ∧ Perm.product l=a

theorem rist_one : Rist region G Perm.one := ⟨[],fun _ h => False.elim (List.not_mem_nil h),rfl⟩

theorem rist_mem {a : Perm X} (h : Rist region G a) : G.mem a := by
  obtain ⟨l,hl,rfl⟩ := h
  exact G.product_mem (fun b hb => (hl b hb).1)

theorem rist_mul {a b : Perm X} (ha : Rist region G a) (hb : Rist region G b) :
    Rist region G (a.mul b) := by
  obtain ⟨l,hl,rfl⟩ := ha
  obtain ⟨m,hm,rfl⟩ := hb
  refine ⟨l++m,fun c hc => (List.mem_append.mp hc).elim (hl c) (hm c),Perm.product_append l m⟩

theorem rist_inv {a : Perm X} (ha : Rist region G a) : Rist region G a.inverse := by
  obtain ⟨l,hl,rfl⟩ := ha
  refine ⟨l.reverse.map Perm.inverse,?_,Perm.product_inverse l⟩
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hG,v,hv⟩ := hl c (List.mem_reverse.mp hc)
  exact ⟨G.inv_mem hG,v,rigid_inverse region hv⟩

/-- Product factors at any fixed vertex can be separated from the
remaining factors, including arbitrary repeated vertex factors. -/
theorem split_rigid_product (v : V) (l : List (Perm X))
    (h : ∀ a∈l,G.mem a ∧ ∃ w,Rigid region w a) :
    ∃ y z,G.mem y ∧ G.mem z ∧ Rigid region v y ∧ Outside region v z ∧
      Perm.product l=y.mul z := by
  classical
  induction l with
  | nil =>
    exact ⟨Perm.one,Perm.one,G.one_mem,G.one_mem,rigid_one region v,outside_one region v,rfl⟩
  | cons a l ih =>
    obtain ⟨ha,w,hw⟩ := h a (by simp)
    obtain ⟨y,z,hy,hz,hy',hz',he⟩ := ih (fun b hb => h b (by simp [hb]))
    by_cases hv : w=v
    · subst w
      refine ⟨a.mul y,z,G.mul_mem ha hy,hz,rigid_mul region hw hy',hz',?_⟩
      simp [Perm.product,he]
    · have ha' := distinct_outside region hw (Ne.symm hv)
      refine ⟨y,a.mul z,hy,G.mul_mem ha hz,hy',outside_mul region ha' hz',?_⟩
      simp only [Perm.product,he,← Perm.mul_assoc]
      rw [disjoint_commute region hy' ha']

theorem commute_split {a : Perm X} (h : Rist region G a) (v : V) :
    ∃ y z,G.mem y ∧ G.mem z ∧ Rigid region v y ∧ Outside region v z ∧ a=y.mul z := by
  obtain ⟨l,hl,rfl⟩ := h
  exact split_rigid_product region G v l hl

/-- Any finite coset cover, using actual rigid products. -/
def FiniteIndex : Prop :=
  ∃ reps : List (Perm X),∀ a,G.mem a → ∃ r∈reps,Rist region G (a.mul r.inverse)

theorem nodup_map_inj {A B : Type} (f : A → B) (l : List A) (h : l.Nodup)
    (hi : ∀ a∈l,∀ b∈l,f a=f b → a=b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hh := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
      have he' := hi a (by simp) b (by simp [hb]) he.symm
      exact hh.1 (he'.symm ▸ hb)
    · exact ih hh.2 (fun b hb c hc he => hi b (by simp [hb]) c (by simp [hc]) he)

/-- Finite-index pigeonhole proof, obtaining a positive power in Rist
from a finite list of cosets, rather than postulating such a power. -/
theorem power_in_rist (h : FiniteIndex region G) {g : Perm X} (hg : G.mem g) :
    ∃ m : Nat,0<m ∧ Rist region G (g.pow m) := by
  classical
  obtain ⟨reps,hreps⟩ := h
  let f : Fin (reps.length+1) → Perm X := fun i => Classical.choose (hreps (g.pow i.val) (G.pow_mem hg _))
  have hf (i : Fin (reps.length+1)) := Classical.choose_spec (hreps (g.pow i.val) (G.pow_mem hg (i.val)))
  have collision : ∃ i j : Fin (reps.length+1),i≠j ∧ f i=f j := by
    by_cases hcol : ∃ i j : Fin (reps.length+1),i≠j ∧ f i=f j
    · exact hcol
    · exfalso
      have hn := nodup_map_inj f (List.finRange (reps.length+1)) (List.nodup_finRange _)
        (by
          intro i _ j _ he
          by_cases hij : i=j
          · exact hij
          · exact False.elim (hcol ⟨i,j,hij,he⟩))
      have hsub : (List.finRange (reps.length+1)).map f ⊆ reps := by
        intro r hr
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
        exact (hf i).1
      have hh := hn.length_le_of_subset hsub
      simp at hh; omega
  obtain ⟨i,j,hij,he⟩ := collision
  have greater (i j : Fin (reps.length+1)) (hlt : i.val<j.val) (he : f i=f j) :
      ∃ m : Nat,0<m ∧ Rist region G (g.pow m) := by
    have hi := (hf i).2
    have hj := (hf j).2
    change Rist region G ((g.pow i.val).mul (f i).inverse) at hi
    change Rist region G ((g.pow j.val).mul (f j).inverse) at hj
    rw [← he] at hj
    have hs := rist_mul region G hj (rist_inv region G hi)
    rw [Perm.mul_inv_order,Perm.inv_inv] at hs
    have hh : ((g.pow j.val).mul (f i).inverse).mul ((f i).mul (g.pow i.val).inverse) =
        (g.pow j.val).mul (g.pow i.val).inverse := by
      apply Perm.ext; intro x
      simp only [Perm.mul_apply,Perm.inv_apply,Perm.left]
    rw [hh] at hs
    let m := j.val-i.val
    have hji : j.val=m+i.val := by dsimp [m]; omega
    have he' : (g.pow j.val).mul (g.pow i.val).inverse=g.pow m := by
      rw [hji,Perm.pow_add]
      simp
    rw [he'] at hs
    exact ⟨m,by dsimp [m]; omega,hs⟩
  by_cases hlt : i.val<j.val
  · exact greater i j hlt he
  · have hne : i.val≠j.val := fun hh => hij (Fin.ext hh)
    exact greater j i (by omega) he.symm

#print axioms power_in_rist
#print axioms commute_split
end BranchTorsion
