import Std

namespace BranchBurning
abbrev Vertex := List Nat
def Pref (x y : Vertex) : Prop := ∃ z, y = x ++ z

theorem pref_refl (x : Vertex) : Pref x x := ⟨[],by simp⟩
theorem pref_trans {x y z : Vertex} (h : Pref x y) (h' : Pref y z) : Pref x z := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := h'
  exact ⟨p++q,by rw [List.append_assoc]⟩

theorem pref_length {x y : Vertex} (h : Pref x y) : x.length ≤ y.length := by
  obtain ⟨p,rfl⟩ := h
  simp

theorem pref_cons_iff {a b : Nat} {x y : Vertex} :
    Pref (a::x) (b::y) ↔ a = b ∧ Pref x y := by
  constructor
  · rintro ⟨z,hz⟩
    have h := List.cons.inj hz
    exact ⟨h.1.symm,z,h.2⟩
  · rintro ⟨rfl,z,rfl⟩
    exact ⟨z,rfl⟩

def common : Vertex → Vertex → Nat
  | a::x,b::y => if a=b then common x y+1 else 0
  | _,_ => 0

theorem common_symm (x y : Vertex) : common x y = common y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      by_cases h : a=b
      · subst b; simp [common,ih]
      · simp [common,h,Ne.symm h]

theorem common_le_left (x y : Vertex) : common x y ≤ x.length := by
  induction x generalizing y with
  | nil => cases y <;> exact Nat.zero_le _
  | cons a x ih =>
    cases y with
    | nil => exact Nat.zero_le _
    | cons b y => simp only [common,List.length_cons]; split; have := ih y; omega; omega

theorem common_le_right (x y : Vertex) : common x y ≤ y.length := by
  rw [common_symm]; exact common_le_left _ _

theorem common_eq_length_iff (x y : Vertex) : common x y = x.length ↔ Pref x y := by
  induction x generalizing y with
  | nil => cases y <;> exact ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl⟩
  | cons a x ih =>
    cases y with
    | nil => exact ⟨fun h => by simp [common] at h,fun h => by have := pref_length h; simp at this⟩
    | cons b y =>
      by_cases h : a=b
      · subst b
        simp only [common,ite_true,List.length_cons,Nat.add_right_cancel_iff,pref_cons_iff,true_and]
        exact ih y
      · simp [common,h,pref_cons_iff]

theorem common_refl (x : Vertex) : common x x = x.length :=
  (common_eq_length_iff _ _).mpr (pref_refl _)

theorem common_triangle (x y z : Vertex) :
    min (common x y) (common y z) ≤ common x z := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp [common]
  | cons a x ih =>
    cases y with
    | nil => cases z <;> simp [common]
    | cons b y =>
      cases z with
      | nil => simp [common]
      | cons c z =>
        by_cases hab : a=b <;> by_cases hbc : b=c
        · subst b; subst c
          simp only [common,ite_true]
          have := ih y z
          omega
        · simp [common,hbc]
        · simp [common,hab]
        · simp [common,hab,hbc]

def dist (x y : Vertex) : Nat := x.length+y.length-2*common x y

theorem dist_symm (x y : Vertex) : dist x y = dist y x := by
  unfold dist
  rw [common_symm x y]; omega

theorem dist_self (x : Vertex) : dist x x = 0 := by
  unfold dist; rw [common_refl]; omega

theorem dist_triangle (x y z : Vertex) : dist x z ≤ dist x y + dist y z := by
  unfold dist
  have h1 := common_triangle x y z
  have h2 := common_le_right x y
  have h3 := common_le_left y z
  have h4 := common_le_left x y
  have h5 := common_le_right y z
  omega

theorem pref_same_length {x y : Vertex} (h : Pref x y) (hlen : x.length=y.length) : x=y := by
  obtain ⟨p,rfl⟩ := h
  have hp : p=[] := by simpa using hlen
  subst p; simp

theorem dist_eq_zero {x y : Vertex} : dist x y = 0 ↔ x=y := by
  constructor
  · intro h
    have h1 := common_le_left x y
    have h2 := common_le_right x y
    unfold dist at h
    have he : common x y=x.length := by omega
    exact pref_same_length ((common_eq_length_iff x y).mp he) (by omega)
  · intro h; subst y; exact dist_self x

instance (x y : Vertex) : Decidable (Pref x y) :=
  decidable_of_iff (common x y = x.length) (common_eq_length_iff x y)

theorem common_append_right (x y : Vertex) (a : Nat) :
    common x (y++[a]) =
      if Pref (y++[a]) x then y.length+1 else common x y := by
  classical
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => simp [common,Pref]
    | cons b x =>
      by_cases he : a=b
      · subst b
        simp [common,Pref]
      · simp [common, pref_cons_iff, he, Ne.symm he]
  | cons b y ih =>
    cases x with
    | nil =>
      have h : ¬Pref (b::(y++[a])) [] := fun h => by have := pref_length h; simp at this
      simp [common,h]
    | cons c x =>
      by_cases h : c=b
      · subst c
        have hp : Pref (b::(y++[a])) (b::x) ↔ Pref (y++[a]) x := by
          change Pref (b::(y++[a])) (b::x) ↔ _
          simp [pref_cons_iff]
        simp only [List.cons_append,common,ite_true,List.length_cons]
        change common x (y++[a])+1 =
          if Pref (b::(y++[a])) (b::x) then y.length+1+1 else common x y+1
        simp only [hp,ih]
        split <;> rfl
      · have hp : ¬Pref (b::(y++[a])) (c::x) := by
          intro hh
          exact h ((pref_cons_iff.mp hh).1.symm)
        simp [common,h,hp]

theorem dist_append {x y : Vertex} (a : Nat) :
    if Pref (y++[a]) x then dist x y = dist x (y++[a])+1
    else dist x (y++[a]) = dist x y+1 := by
  classical
  by_cases h : Pref (y++[a]) x
  · have hp : Pref y x := pref_trans ⟨[a],rfl⟩ h
    have hc : common x y = y.length := by rw [common_symm]; exact (common_eq_length_iff _ _).mpr hp
    have hlen := pref_length h
    simp only [List.length_append,List.length_singleton] at hlen
    simp only [dist,common_append_right,ite_eq_left h,hc,List.length_append,List.length_singleton]
    omega
  · have hc1 := common_le_left x y
    have hc2 := common_le_right x y
    simp only [dist,common_append_right,ite_eq_right h,List.length_append,List.length_singleton]
    omega

theorem dist_adjacent (x : Vertex) (a : Nat) : dist x (x++[a]) = 1 := by
  have h := dist_append (x := x) (y := x) a
  have hp : ¬Pref (x++[a]) x := fun he => by have hh := pref_length he; simp at hh; omega
  simpa [hp,dist_self] using h

structure Tree where
  verts : List Vertex
  nodup : verts.Nodup
  root : [] ∈ verts
  closed : ∀ {x y}, y ∈ verts → Pref x y → x ∈ verts

def Adj (x y : Vertex) : Prop := (∃ a, y=x++[a]) ∨ (∃ a, x=y++[a])

theorem adj_symm {x y : Vertex} : Adj x y → Adj y x := Or.symm

theorem adj_dist {x y : Vertex} (h : Adj x y) : dist x y=1 := by
  rcases h with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · exact dist_adjacent _ a
  · rw [dist_symm]; exact dist_adjacent _ a

theorem snoc_decomposition {x : Vertex} (h : x ≠ []) : ∃ p a, x=p++[a] := by
  induction x with
  | nil => contradiction
  | cons a x ih =>
    cases x with
    | nil => exact ⟨[],a,rfl⟩
    | cons b x =>
      obtain ⟨p,c,hp⟩ := ih (by simp)
      exact ⟨a::p,c,by rw [hp]; simp⟩

theorem closer_neighbor (T : Tree) {c v : Vertex} (hc : c ∈ T.verts)
    (hv : v ∈ T.verts) (hne : c ≠ v) :
    ∃ u, u ∈ T.verts ∧ Adj v u ∧ dist c u+1 = dist c v := by
  classical
  by_cases hp : Pref v c
  · obtain ⟨p,hp⟩ := hp
    cases p with
    | nil => exact False.elim (hne (by simpa using hp))
    | cons a p =>
      let u := v++[a]
      have hu : Pref u c := ⟨p,by rw [hp]; simp [u,List.append_assoc]⟩
      have hh := dist_append (x := c) (y := v) a
      rw [ite_eq_left hu] at hh
      exact ⟨u,T.closed hc hu,Or.inl ⟨a,rfl⟩,hh.symm⟩
  · have hn : v ≠ [] := fun he => hp ⟨c,by simp [he]⟩
    obtain ⟨u,a,rfl⟩ := snoc_decomposition hn
    have h := dist_append (x := c) (y := u) a
    rw [ite_eq_right hp] at h
    exact ⟨u,T.closed hv ⟨[a],rfl⟩,Or.inr ⟨a,rfl⟩,h.symm⟩

-- Every prefix tree has the actual unweighted graph path metric.
inductive Walk (T : Tree) : Vertex → Vertex → Nat → Prop where
  | nil {v : Vertex} (hv : v ∈ T.verts) : Walk T v v 0
  | step {a b c : Vertex} {n : Nat} (ha : a ∈ T.verts) (hE : Adj a b)
      (p : Walk T b c n) : Walk T a c (n+1)

theorem walk_lower {T : Tree} {a b : Vertex} {n : Nat} (h : Walk T a b n) : dist a b ≤ n := by
  induction h with
  | nil h => rw [dist_self]; exact Nat.le_refl _
  | @step a b c n _ hE p ih =>
    have h := dist_triangle a b c
    rw [adj_dist hE] at h
    omega

theorem walk_shortest (T : Tree) {a b : Vertex} (ha : a ∈ T.verts) (hb : b ∈ T.verts) :
    Walk T a b (dist a b) := by
  have aux : ∀ n a, a ∈ T.verts → dist a b = n → Walk T a b n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a ha hn
      by_cases h : a=b
      · subst a
        have he : n=0 := by rw [dist_self] at hn; exact hn.symm
        rw [he]; exact .nil hb
      · obtain ⟨u,hu,hA,hD⟩ := closer_neighbor T hb ha (Ne.symm h)
        rw [dist_symm b u,dist_symm b a,hn] at hD
        have hp := ih (dist u b) (by omega) u hu rfl
        rw [← hD]
        exact .step ha hA hp
  exact aux _ a ha rfl

#print axioms walk_shortest
end BranchBurning
