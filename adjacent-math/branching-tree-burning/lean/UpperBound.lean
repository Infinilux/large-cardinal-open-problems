import TreeCounting

namespace BranchBurning

-- The roots of the induced forest on a set of vertices.
def IsRoot (P : Vertex → Prop) (v : Vertex) : Prop :=
  P v ∧ (v=[] ∨ ¬P (parent v))

noncomputable def roots (T : Tree) (P : Vertex → Prop) : List Vertex :=
  select T.verts (IsRoot P)

theorem roots_nonempty (T : Tree) (P : Vertex → Prop)
    (h : ∃ v ∈ T.verts, P v) : 1 ≤ (roots T P).length := by
  classical
  have aux : ∀ n v, v ∈ T.verts → P v → v.length=n → ∃ w ∈ roots T P, True := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hv hp hn
      by_cases hr : v=[] ∨ ¬P (parent v)
      · exact ⟨v,mem_select.mpr ⟨hv,hp,hr⟩,trivial⟩
      · have hne : v ≠ [] := fun h => hr (Or.inl h)
        have hpar : P (parent v) := Classical.byContradiction (fun hh => hr (Or.inr hh))
        have hlen : (parent v).length < n := by
          obtain ⟨p,a,rfl⟩ := snoc_decomposition hne
          rw [parent_snoc] at *
          simp at hn
          omega
        exact ih _ hlen _ (parent_mem T hv hne) hpar rfl
  obtain ⟨v,hv,hp⟩ := h
  obtain ⟨w,hw,_⟩ := aux _ v hv hp rfl
  have := List.length_pos_of_mem hw
  omega

theorem ball_root_shape (T : Tree) {c v : Vertex} {r : Nat}
    (hv : v ∈ T.verts) (h : IsRoot (fun x => dist c x ≤ r) v) :
    Pref v c ∧ v.length = c.length-r := by
  classical
  obtain ⟨hd,hroot⟩ := h
  by_cases hn : v=[]
  · subst v
    have he : dist c [] = c.length := by cases c <;> simp [dist,common]
    rw [he] at hd
    exact ⟨⟨c,rfl⟩,by simp; omega⟩
  · obtain ⟨p,a,rfl⟩ := snoc_decomposition hn
    have hpar : ¬dist c p ≤ r := by
      have h' := hroot.resolve_left (by simp)
      rwa [parent_snoc] at h'
    have hp : Pref (p++[a]) c := by
      apply Classical.byContradiction
      intro hnp
      have he := dist_append (x := c) (y := p) a
      rw [ite_eq_right hnp] at he
      omega
    have he := dist_append (x := c) (y := p) a
    rw [ite_eq_left hp] at he
    have hcommon : common c (p++[a]) = (p++[a]).length := by
      rw [common_symm]
      exact (common_eq_length_iff _ _).mpr hp
    have hlen := pref_length hp
    have hvdist : dist c (p++[a]) = r := by omega
    unfold dist at hvdist
    exact ⟨hp,by omega⟩

theorem pref_equal_of_length {x y z : Vertex} (hx : Pref x z) (hy : Pref y z)
    (he : x.length = y.length) : x=y := by
  induction x generalizing y z with
  | nil => simpa using he.symm
  | cons a x ih =>
    cases y with
    | nil => simp at he
    | cons b y =>
      cases z with
      | nil => have := pref_length hx; simp at this
      | cons c z =>
        obtain ⟨rfl,hx'⟩ := pref_cons_iff.mp hx
        obtain ⟨rfl,hy'⟩ := pref_cons_iff.mp hy
        simp at he
        rw [ih hx' hy' he]

theorem ball_root_unique (T : Tree) {c x y : Vertex} {r : Nat}
    (hx : x ∈ T.verts) (hy : y ∈ T.verts)
    (hx' : IsRoot (fun v => dist c v ≤ r) x)
    (hy' : IsRoot (fun v => dist c v ≤ r) y) : x=y := by
  obtain ⟨h1,h2⟩ := ball_root_shape T hx hx'
  obtain ⟨h3,h4⟩ := ball_root_shape T hy hy'
  exact pref_equal_of_length h1 h3 (h2.trans h4.symm)

def Covered (B : List (Vertex × Nat)) (v : Vertex) : Prop :=
  ∃ b ∈ B, dist b.1 v ≤ b.2

theorem union_root_bound (T : Tree) (B : List (Vertex × Nat)) (hB : B.Nodup) :
    (roots T (Covered B)).length ≤ B.length := by
  classical
  let L := roots T (Covered B)
  have hex : ∀ v ∈ L, ∃ b ∈ B, IsRoot (fun x => dist b.1 x ≤ b.2) v := by
    intro v hv
    obtain ⟨_,⟨b,hb,hd⟩,hr⟩ := mem_select.mp hv
    exact ⟨b,hb,hd,hr.imp id (fun h hc => h ⟨b,hb,hc⟩)⟩
  let f := fun v => if hv : v ∈ L then Classical.choose (hex v hv) else ([],0)
  have hf : ∀ v ∈ L, f v ∈ B ∧ IsRoot (fun x => dist (f v).1 x ≤ (f v).2) v := by
    intro v hv
    simp only [f,dite_eq_left hv]
    exact Classical.choose_spec (hex v hv)
  have h := fiber_bound L B hB f (fun v hv => (hf v hv).1) 1
  rw [Nat.mul_one] at h
  apply h
  intro b hb
  let F := select L (fun v => f v=b)
  cases hF : F with
  | nil => change F.length ≤ 1; rw [hF]; decide
  | cons v l =>
    have hvF : v∈F := by rw [hF]; simp
    obtain ⟨hvL,hfv⟩ := mem_select.mp hvF
    have hvR := (hf v hvL).2
    rw [hfv] at hvR
    have hsub : ∀ x ∈ F, x ∈ [v] := by
      intro x hx
      obtain ⟨hxL,hfx⟩ := mem_select.mp hx
      have hxR := (hf x hxL).2
      rw [hfx] at hxR
      exact List.mem_singleton.mpr (ball_root_unique T (mem_select.mp hxL).1 (mem_select.mp hvL).1 hxR hvR)
    have hn : F.Nodup := select_nodup (select_nodup T.nodup _) _
    exact hn.length_le_of_subset hsub



theorem select_disj {X : Type} (L : List X) (P Q : X → Prop)
    (h : ∀ x ∈ L, ¬(P x ∧ Q x)) :
    (select L (fun x => P x ∨ Q x)).length =
      (select L P).length + (select L Q).length := by
  classical
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hi := ih (fun x hx => h x (by simp [hx]))
    have ha := h a (by simp)
    by_cases hp : P a <;> by_cases hq : Q a
    · exact False.elim (ha ⟨hp,hq⟩)
    · simp [select,hp,hq] at hi ⊢; omega
    · simp [select,hp,hq] at hi ⊢; omega
    · simp [select,hp,hq] at hi ⊢; omega

theorem sumN_congr {X : Type} (L : List X) (f g : X → Nat)
    (h : ∀ x ∈ L, f x = g x) : sumN f L = sumN g L := by
  apply Nat.le_antisymm
  all_goals
    apply sumN_mono
    intro x hx; rw [h x hx]; exact Nat.le_refl _

theorem sum_nonroot {X : Type} (L : List X) (P : X → Prop) [DecidablePred P] :
    sumN (fun x => if P x then 1 else 0) L = (select L P).length := by
  classical
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases hp : P a <;> simp [select,sumN,hp] at ih ⊢ <;> omega

theorem sum_child (T : Tree) (P : Vertex → Prop) :
    sumN (childCount T) (select T.verts P) =
      (select T.verts (fun v => v ≠ [] ∧ P (parent v))).length := by
  classical
  let L := select T.verts (fun v => v ≠ [] ∧ P (parent v))
  let M := select T.verts P
  have hf : ∀ v ∈ L, parent v ∈ M := by
    intro v hv
    obtain ⟨hvT,hn,hp⟩ := mem_select.mp hv
    exact mem_select.mpr ⟨parent_mem T hvT hn,hp⟩
  rw [fiber_count L M (select_nodup T.nodup _) parent hf]
  apply sumN_congr
  intro u hu
  have hp := (mem_select.mp hu).2
  change (select T.verts (ParentEdge u)).length =
    (select (select T.verts _) (fun v => parent v=u)).length
  rw [select_select]
  congr 1
  apply select_congr
  intro v hv
  constructor
  · rintro ⟨hn,he⟩
    exact ⟨⟨hn,he.symm ▸ hp⟩,he⟩
  · rintro ⟨⟨hn,_⟩,he⟩
    exact ⟨hn,he⟩

theorem sum_degree (T : Tree) (P : Vertex → Prop) :
    sumN (degree T) (select T.verts P) =
    (select T.verts (fun v => v ≠ [] ∧ P (parent v))).length +
      (select T.verts (fun v => P v ∧ v ≠ [])).length := by
  classical
  have he : sumN (degree T) (select T.verts P) =
      sumN (fun v => childCount T v + if v ≠ [] then 1 else 0) (select T.verts P) := by
    apply sumN_congr
    intro v hv
    rw [degree_eq_child T (mem_select.mp hv).1]
    by_cases h : v=[] <;> simp [h]
  rw [he,sumN_add,sum_child,sum_nonroot,select_select]

theorem root_count_degree (T : Tree) (P : Vertex → Prop) :
    sumN (degree T) (select T.verts P) + (roots T P).length + 1 =
      2 * (select T.verts P).length + (roots T (fun v => ¬ P v)).length := by
  classical
  let A := (select T.verts (fun v => P v ∧ v ≠ [] ∧ P (parent v))).length
  let B := (select T.verts (fun v => P v ∧ v ≠ [] ∧ ¬P (parent v))).length
  let C := (select T.verts (fun v => ¬P v ∧ v ≠ [] ∧ P (parent v))).length
  let D := (select T.verts (fun v => P v ∧ v=[])).length
  let E := (select T.verts (fun v => ¬P v ∧ v=[])).length
  have h1 : (select T.verts (fun v => v ≠ [] ∧ P (parent v))).length = A+C := by
    rw [←select_disj T.verts (fun v => P v ∧ v ≠ [] ∧ P (parent v))
      (fun v => ¬P v ∧ v ≠ [] ∧ P (parent v)) (by intro x hx h; exact h.2.1 h.1.1)]
    congr 1
    apply select_congr
    intro x hx; by_cases h : P x <;> simp [h]
  have h2 : (select T.verts (fun v => P v ∧ v ≠ [])).length = A+B := by
    rw [←select_disj T.verts (fun v => P v ∧ v ≠ [] ∧ P (parent v))
      (fun v => P v ∧ v ≠ [] ∧ ¬P (parent v)) (by intro x hx h; exact h.2.2.2 h.1.2.2)]
    congr 1
    apply select_congr
    intro x hx; by_cases h : P (parent x) <;> simp [h]
  have h3 : (select T.verts P).length = A+B+D := by
    rw [←h2,←select_disj T.verts (fun v => P v ∧ v ≠ []) (fun v => P v ∧ v=[])
      (by intro x hx h; exact h.1.2 h.2.2)]
    congr 1
    apply select_congr
    intro x hx; by_cases h : x=[] <;> simp [h]
  have h4 : (roots T P).length = B+D := by
    rw [←select_disj T.verts (fun v => P v ∧ v ≠ [] ∧ ¬P (parent v)) (fun v => P v ∧ v=[])
      (by intro x hx h; exact h.1.2.1 h.2.2)]
    congr 1
    apply select_congr
    intro x hx; by_cases h : x=[] <;> simp [IsRoot,h]
  have h5 : (roots T (fun v => ¬P v)).length = C+E := by
    rw [←select_disj T.verts (fun v => ¬P v ∧ v ≠ [] ∧ P (parent v)) (fun v => ¬P v ∧ v=[])
      (by intro x hx h; exact h.1.2.1 h.2.2)]
    congr 1
    apply select_congr
    intro x hx; by_cases h : x=[] <;> simp [IsRoot,h]
  have h6 : D+E=1 := by
    rw [←select_disj T.verts (fun v => P v ∧ v=[]) (fun v => ¬P v ∧ v=[])
      (by intro x hx h; exact h.2.1 h.1.1)]
    have he : select T.verts (fun v => (P v ∧ v=[]) ∨ (¬P v ∧ v=[])) =
        select T.verts (fun v => v=[]) := by
      apply select_congr
      intro x hx; by_cases h : P x <;> simp [h]
    rw [he]
    have hn : (select T.verts (fun v => v=[])).length ≤ ([[]] : List Vertex).length :=
      (select_nodup T.nodup _).length_le_of_subset (fun v hv => List.mem_singleton.mpr (mem_select.mp hv).2)
    have hm : [] ∈ select T.verts (fun v => v=[]) := mem_select.mpr ⟨T.root,rfl⟩
    have hp := List.length_pos_of_mem hm
    simp at hn
    omega
  rw [sum_degree,h1,h2,h3,h4,h5]
  omega



theorem union_ball_bound (T : Tree) (B : List (Vertex × Nat)) (k : Nat)
    (hcenters : ∀ b ∈ B, b.1 ∈ T.verts)
    (hdeg : ∀ v ∈ T.verts, degree T v ≤ k) :
    (select T.verts (Covered B)).length ≤ sumN (fun b => ballSize k b.2) B := by
  classical
  induction B with
  | nil =>
    have he : select T.verts (Covered []) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      obtain ⟨b,hb,_⟩ := (mem_select.mp hv).2
      simp at hb
    simp [he,sumN]
  | cons b B ih =>
    have h1 := ball_bound T (hcenters b (by simp)) k b.2 hdeg
    have h2 := ih (fun x hx => hcenters x (by simp [hx]))
    have he : select T.verts (Covered (b::B)) =
        select T.verts (fun v => dist b.1 v ≤ b.2 ∨ Covered B v) := by
      apply select_congr
      intro v hv
      constructor
      · rintro ⟨x,hx,hd⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl hd
        · exact Or.inr ⟨x,hx,hd⟩
      · rintro (h | ⟨x,hx,hd⟩)
        · exact ⟨b,by simp,h⟩
        · exact ⟨x,by simp [hx],hd⟩
    rw [he]
    have he' : select T.verts (fun v => dist b.1 v ≤ b.2 ∨ Covered B v) =
        select T.verts (fun v => dist b.1 v ≤ b.2 ∨ (Covered B v ∧ ¬dist b.1 v ≤ b.2)) := by
      apply select_congr
      intro v hv
      by_cases h : dist b.1 v ≤ b.2 <;> simp [h]
    rw [he',select_disj T.verts _ _ (by intro v hv h; exact h.2.2 h.1)]
    have h3 := select_mono T.nodup
        (P := fun v => Covered B v ∧ ¬dist b.1 v ≤ b.2) (Q := Covered B)
        (fun v hv h => h.1)
    change (select T.verts (fun v => dist b.1 v ≤ b.2)).length ≤ ballSize k b.2 at h1
    change _ + _ ≤ ballSize k b.2 + sumN _ B
    omega

-- Exact upper bound for the complement of a union of core balls.
theorem complement_bound (T : Tree) (B : List (Vertex × Nat)) (k : Nat)
    (hk : 3 ≤ k) (hB : B.Nodup) (hBn : 1 ≤ B.length)
    (hdeg : ∀ v ∈ T.verts, degree T v ≤ k)
    (hdef : sumN (fun v => k-degree T v) (select T.verts (fun v => ¬Covered B v)) ≤ 1) :
    (select T.verts (fun v => ¬Covered B v)).length ≤ (B.length-1)/(k-2) := by
  classical
  let P := fun v => ¬Covered B v
  let W := select T.verts P
  let w := W.length
  change sumN (fun v => k-degree T v) W ≤ 1 at hdef
  by_cases hw : w=0
  · change w ≤ _
    rw [hw]; exact Nat.zero_le _
  have hnon : ∃ v ∈ T.verts, P v := by
    cases hW : W with
    | nil => exact False.elim (hw (by change W.length=0; rw [hW]; rfl))
    | cons v l =>
      have hm : v ∈ W := by rw [hW]; simp
      exact ⟨v,(mem_select.mp hm).1,(mem_select.mp hm).2⟩
  have hR := roots_nonempty T P hnon
  have hI := union_root_bound T B hB
  have hr : roots T (fun v => ¬P v) = roots T (Covered B) := by
    apply select_congr
    intro v hv
    simp [IsRoot,P]
  have hcount := root_count_degree T P
  rw [hr] at hcount
  have hsum : sumN (degree T) W + sumN (fun v => k-degree T v) W = w*k := by
    rw [←sumN_add,←sumN_const W k]
    apply sumN_congr
    intro v hv
    have := hdeg v (mem_select.mp hv).1
    omega
  change sumN (degree T) W + (roots T P).length + 1 = 2*w + (roots T (Covered B)).length at hcount
  have hm : w*(k-2) + 2*w = w*k := by
    rw [Nat.mul_comm 2 w,←Nat.mul_add,Nat.sub_add_cancel (by omega : 2≤k)]
  have hmul : w*(k-2) ≤ B.length-1 := by omega
  change w ≤ _
  exact (Nat.le_div_iff_mul_le (by omega : 0 < k-2)).mpr hmul

theorem core_order_bound (T : Tree) (B : List (Vertex × Nat)) (k : Nat)
    (hk : 3≤k) (hB : B.Nodup) (hBn : 1≤B.length)
    (hcenters : ∀ b ∈ B, b.1 ∈ T.verts)
    (hdeg : ∀ v ∈ T.verts, degree T v ≤ k)
    (hdef : sumN (fun v => k-degree T v) (select T.verts (fun v => ¬Covered B v)) ≤ 1) :
    T.verts.length ≤ sumN (fun b => ballSize k b.2) B + (B.length-1)/(k-2) := by
  have h1 := union_ball_bound T B k hcenters hdeg
  have h2 := complement_bound T B k hk hB hBn hdeg hdef
  have h3 := select_partition T.verts (Covered B)
  omega

#print axioms core_order_bound
end BranchBurning
