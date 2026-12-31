import BalancedEdges

namespace AffineWidth

namespace Tree
variable {V : Type}

def oLeaves : Option (Tree V) → List V
  | none => []
  | some t => t.leaves

def oClusters : Option (Tree V) → List (List V)
  | none => []
  | some t => t.clusters

def join : Option (Tree V) → Option (Tree V) → Option (Tree V)
  | none,u => u
  | t,none => t
  | some t,some u => some (.fork t u)

def attach : List V → Option (Tree V) → Option (Tree V)
  | [],t => t
  | v::l,t => join (some (.leaf v)) (attach l t)

theorem leaves_join (t u : Option (Tree V)) :
    oLeaves (join t u)=oLeaves t++oLeaves u := by
  cases t <;> cases u <;> simp [join,oLeaves,leaves]

theorem leaves_attach (l : List V) (t : Option (Tree V)) :
    oLeaves (attach l t)=l++oLeaves t := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [attach,leaves_join,ih]; rfl

theorem clusters_join (t u : Option (Tree V)) {C : List V} (h : C∈oClusters (join t u)) :
    C=oLeaves t++oLeaves u ∨ C∈oClusters t ∨ C∈oClusters u := by
  cases t <;> cases u <;> simp_all [join,oClusters,oLeaves,clusters,leaves]

/-- Attaching marked leaves along an edge only creates singleton
cuts or cuts containing all already-attached descendants, with an
arbitrary suffix of the edge marks. -/
theorem clusters_attach (l : List V) (t : Option (Tree V)) {C : List V}
    (h : C∈oClusters (attach l t)) :
    (∃ v,C=[v]) ∨ C∈oClusters t ∨
      (C⊆l++oLeaves t ∧ oLeaves t⊆C) := by
  induction l with
  | nil => exact .inr (.inl h)
  | cons v l ih =>
    rcases clusters_join (some (.leaf v)) (attach l t) h with he|he|he
    · right; right
      rw [leaves_attach] at he
      change C=[v]++(l++oLeaves t) at he
      subst C
      exact ⟨fun x hx => hx,fun x hx => List.mem_append_right _ (List.mem_append_right _ hx)⟩
    · have hh : C=[v] := List.mem_singleton.mp he
      exact .inl ⟨v,hh⟩
    · rcases ih he with h|h|⟨ha,hb⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨fun x hx => List.mem_cons_of_mem _ (ha hx),hb⟩)

theorem prefix_append_cancel (p q z : Path) :
    (p++q).IsPrefix (p++z) ↔ q.IsPrefix z := by
  constructor
  · rintro ⟨w,he⟩
    exact ⟨w,List.append_cancel_left (as:=p) (by simpa [List.append_assoc] using he)⟩
  · rintro ⟨w,he⟩
    exact ⟨w,by simp [List.append_assoc,he]⟩

theorem prefix_branch (p q : Path) : p.IsPrefix q ↔
    q=p ∨ (p++[false]).IsPrefix q ∨ (p++[true]).IsPrefix q := by
  constructor
  · rintro ⟨z,rfl⟩
    cases z with
    | nil => exact .inl (List.append_nil p)
    | cons b z =>
      cases b
      · exact .inr (.inl ⟨z,by simp [List.append_assoc]⟩)
      · exact .inr (.inr ⟨z,by simp [List.append_assoc]⟩)
  · rintro (rfl|h|h)
    · exact ⟨[],by simp⟩
    · exact (List.prefix_append p [false]).trans h
    · exact (List.prefix_append p [true]).trans h

theorem no_both_child_prefix (p q : Path)
    (h : (p++[false]).IsPrefix q) (h' : (p++[true]).IsPrefix q) : False := by
  obtain ⟨z,rfl⟩ := h
  have hh : [true].IsPrefix (false::z) := (prefix_append_cancel p [true] (false::z)).mp
    (by simpa only [List.append_assoc,List.singleton_append] using h')
  obtain ⟨w,hw⟩ := hh
  simp at hw

theorem strict_child_not_same (p : Path) (b : Bool) :
    ¬(p++[b]).IsPrefix p := by
  intro h
  have hh := h.length_le
  simp at hh; omega

end Tree

open Tree
variable {n r s : Nat}

/-- Edge locations chosen for all original vertices, with actual
balanced cuts on the tree whose leaves are the enlarged graph. -/
structure Placement (t : Tree (BigVertex n r s)) where
  loc : Fin n → Path
  subtree : Fin n → Tree (BigVertex n r s)
  nonroot : ∀ v,loc v≠[]
  valid : ∀ v,t.atPath (loc v)=some (subtree v)
  low : ∀ v,totalWeight r s≤3*weight v (subtree v).leaves
  high : ∀ v,3*weight v (subtree v).leaves≤2*totalWeight r s

noncomputable def choosePlacement (t : Tree (BigVertex n r s)) (h : ValidTree t)
    (hM : 2≤totalWeight r s) : Placement t := by
  let w := fun v : Fin n => balanced_edge t h hM v
  let p := fun v : Fin n => Classical.choose (w v)
  let u := fun v : Fin n => Classical.choose (Classical.choose_spec (w v))
  have he (v : Fin n) := Classical.choose_spec (Classical.choose_spec (w v))
  exact ⟨p,u,fun v => (he v).1,fun v => (he v).2.1,
    fun v => (he v).2.2.1,fun v => (he v).2.2.2⟩

namespace Placement
variable {t : Tree (BigVertex n r s)} (P : Placement t)

noncomputable def marks (p : Path) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (P.loc v=p)

theorem mem_marks (p : Path) (v : Fin n) : v∈P.marks p ↔ P.loc v=p := by
  simp [marks]

theorem marks_nodup (p : Path) : (P.marks p).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange _)

/-- Recursively suppress empty branches, discard all enlarged graph
leaves, and attach original vertex leaves on their chosen edges. -/
noncomputable def build (u : Tree (BigVertex n r s)) (p : Path) : Option (Tree (Fin n)) :=
  match u with
  | .leaf _ => attach (P.marks p) none
  | .fork l r => attach (P.marks p) (join (build l (p++[false])) (build r (p++[true])))

/-- A leaf occurs in a recursively pruned subtree exactly when its
chosen edge lies below (or at) that subtree's address. -/
theorem build_mem (u : Tree (BigVertex n r s)) (p : Path)
    (hp : t.atPath p=some u) (v : Fin n) :
    v∈oLeaves (P.build u p) ↔ p.IsPrefix (P.loc v) := by
  induction u generalizing p with
  | leaf x =>
    rw [build,leaves_attach]
    simp only [oLeaves,List.append_nil,mem_marks]
    constructor
    · intro h; rw [h]; exact ⟨[],by simp⟩
    · rintro ⟨q,hq⟩
      cases q with
      | nil => simpa using hq.symm
      | cons b q =>
        have h := P.valid v
        rw [← hq,Tree.atPath_append,hp] at h
        contradiction
  | fork l r ih ih' =>
    have hl : t.atPath (p++[false])=some l := by rw [Tree.atPath_append,hp]; rfl
    have hr : t.atPath (p++[true])=some r := by rw [Tree.atPath_append,hp]; rfl
    rw [build,leaves_attach,leaves_join,List.mem_append,List.mem_append,mem_marks,ih _ hl,ih' _ hr]
    exact (prefix_branch p (P.loc v)).symm

theorem build_nodup (u : Tree (BigVertex n r s)) (p : Path)
    (hp : t.atPath p=some u) : (oLeaves (P.build u p)).Nodup := by
  induction u generalizing p with
  | leaf x =>
    rw [build,leaves_attach]
    simpa [oLeaves] using P.marks_nodup p
  | fork l r ih ih' =>
    have hl : t.atPath (p++[false])=some l := by rw [Tree.atPath_append,hp]; rfl
    have hr : t.atPath (p++[true])=some r := by rw [Tree.atPath_append,hp]; rfl
    rw [build,leaves_attach,leaves_join]
    apply List.nodup_append.mpr
    refine ⟨P.marks_nodup p,List.nodup_append.mpr ⟨ih _ hl,ih' _ hr,?_⟩,?_⟩
    · intro v hv w hw he
      subst w
      exact no_both_child_prefix p (P.loc v) ((P.build_mem l _ hl v).mp hv)
        ((P.build_mem r _ hr v).mp hw)
    · intro v hv w hw he
      subst w
      have hh := (P.mem_marks p v).mp hv
      rcases List.mem_append.mp hw with h|h
      · have he := (P.build_mem l _ hl v).mp h
        rw [hh] at he
        exact strict_child_not_same p false he
      · have he := (P.build_mem r _ hr v).mp h
        rw [hh] at he
        exact strict_child_not_same p true he

/-- A cluster at an original edge p includes every strict descendant
mark, excludes all other marks, and can choose arbitrarily among
marks attached at p itself (the edge was subdivided). -/
def Fits (p : Path) (C : List (Fin n)) : Prop :=
  (∀ v,p.IsPrefix (P.loc v) → P.loc v≠p → v∈C) ∧
    ∀ v∈C,p.IsPrefix (P.loc v)

theorem build_clusters (u : Tree (BigVertex n r s)) (p : Path)
    (hp : t.atPath p=some u) {C : List (Fin n)}
    (hC : C∈oClusters (P.build u p)) :
    (∃ v,C=[v]) ∨ ∃ q w,t.atPath q=some w ∧ P.Fits q C := by
  induction u generalizing p with
  | leaf x =>
    rw [build] at hC
    rcases clusters_attach _ _ hC with h|h|⟨ha,hb⟩
    · exact .inl h
    · contradiction
    · right
      refine ⟨p,.leaf x,hp,?_,?_⟩
      · intro v hv hn
        obtain ⟨q,hq⟩ := hv
        cases q with
        | nil => exact False.elim (hn (by simpa using hq.symm))
        | cons b q =>
          have he := P.valid v
          rw [← hq,Tree.atPath_append,hp] at he
          contradiction
      · intro v hv
        have hh := ha hv
        simp only [oLeaves,List.append_nil] at hh
        rw [(P.mem_marks p v).mp hh]
        exact ⟨[],by simp⟩
  | fork l r ih ih' =>
    let L := P.build l (p++[false])
    let R := P.build r (p++[true])
    have hl : t.atPath (p++[false])=some l := by rw [Tree.atPath_append,hp]; rfl
    have hr : t.atPath (p++[true])=some r := by rw [Tree.atPath_append,hp]; rfl
    have fits (C : List (Fin n)) (ha : C⊆P.marks p++oLeaves L++oLeaves R)
        (hb : oLeaves L++oLeaves R⊆C) : P.Fits p C := by
      constructor
      · intro v hv hn
        rcases (prefix_branch p (P.loc v)).mp hv with he|he|he
        · contradiction
        · exact hb (List.mem_append_left _ ((P.build_mem l _ hl v).mpr he))
        · exact hb (List.mem_append_right _ ((P.build_mem r _ hr v).mpr he))
      · intro v hv
        have hh := ha hv
        simp only [List.mem_append] at hh
        rcases hh with (hm|hm)|hm
        · rw [(P.mem_marks p v).mp hm]; exact ⟨[],by simp⟩
        · exact (List.prefix_append p [false]).trans ((P.build_mem l _ hl v).mp hm)
        · exact (List.prefix_append p [true]).trans ((P.build_mem r _ hr v).mp hm)
    change C∈oClusters (attach (P.marks p) (join L R)) at hC
    rcases clusters_attach _ _ hC with h|h|⟨ha,hb⟩
    · exact .inl h
    · rcases clusters_join L R h with he|he|he
      · right
        refine ⟨p,.fork l r,hp,fits C ?_ ?_⟩
        · intro v hv; rw [he] at hv; simp only [List.mem_append] at hv ⊢; rcases hv with hv|hv; exact Or.inl (Or.inr hv); exact Or.inr hv
        · exact fun v hv => he.symm ▸ hv
      · exact ih _ hl he
      · exact ih' _ hr he
    · right
      rw [leaves_join] at ha hb
      exact ⟨p,.fork l r,hp,fits C (by simpa [List.append_assoc] using ha) hb⟩

theorem build_root_valid (hn : 0<n) :
    ∃ u,P.build t []=some u ∧ ValidTree u := by
  cases he : P.build t [] with
  | none =>
    have hh := (P.build_mem t [] rfl ⟨0,hn⟩).mpr List.nil_prefix
    rw [he] at hh
    contradiction
  | some u =>
    refine ⟨u,rfl,?_⟩
    have hn' := P.build_nodup t [] rfl
    rw [he] at hn'
    exact ⟨hn',fun v => by
      have hh := (P.build_mem t [] rfl v).mpr List.nil_prefix
      rw [he] at hh
      exact hh⟩

#print axioms choosePlacement
#print axioms build_clusters
#print axioms build_root_valid
end Placement
end AffineWidth
