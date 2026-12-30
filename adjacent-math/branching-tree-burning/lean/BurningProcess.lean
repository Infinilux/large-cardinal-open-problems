import Pruning

namespace BranchBurning

def FinalCovered (P : List (FullVertex × Nat)) (v : FullVertex) : Prop :=
  ∃ b∈P, fullDist b.1 v≤b.2

-- At the round with final radius r, earlier fires have already
-- propagated b.2-r-1 edges before the new ignition occurs.
def Before (P : List (FullVertex × Nat)) (r : Nat) (v : FullVertex) : Prop :=
  ∃ b∈P, fullDist b.1 v+r+1≤b.2

theorem before_redundant {P : List (FullVertex × Nat)} {r : Nat} {c v : FullVertex}
    (h : Before P r c) (hd : fullDist c v≤r) : FinalCovered P v := by
  obtain ⟨b,hb,he⟩ := h
  have ht := fullDist_triangle b.1 c v
  exact ⟨b,hb,by omega⟩

theorem before_final {P : List (FullVertex × Nat)} {r : Nat} {v : FullVertex}
    (h : Before P r v) : FinalCovered P v := by
  exact before_redundant h (by rw [fullDist_self]; exact Nat.zero_le _)

theorem final_add {P : List (FullVertex × Nat)} {b : FullVertex × Nat} {v : FullVertex}
    (h : FinalCovered P v) : FinalCovered (b::P) v := by
  obtain ⟨a,ha,hd⟩ := h
  exact ⟨a,List.mem_cons.mpr (Or.inr ha),hd⟩

-- At most n further legal rounds, with P the already ignited centers
-- and the final radii that their fires will have by the deadline.
inductive LegalRun (T : Tree) (k : Nat) : Nat → List (FullVertex × Nat) → Prop where
  | done {P} (h : ∀ v, OnFull T k v → FinalCovered P v) : LegalRun T k 0 P
  | ignite {r P c} (hc : OnFull T k c) (hn : ¬Before P r c)
      (h : LegalRun T k r ((c,r)::P)) : LegalRun T k (r+1) P
  | stop {r P} (h : ∀ v, OnFull T k v → Before P r v) : LegalRun T k (r+1) P

-- Repair any planned family of centers, one for each remaining radius.
-- A premature ignition is redundant and can be replaced by any
-- unburned vertex, or the process can stop if no such vertex exists.
theorem repair_plan (T : Tree) (k n : Nat) (f : Nat → FullVertex)
    (hf : ∀ r<n, OnFull T k (f r))
    (P : List (FullVertex × Nat))
    (hcover : ∀ v, OnFull T k v → FinalCovered P v ∨ ∃ r<n, fullDist (f r) v≤r) :
    LegalRun T k n P := by
  classical
  induction n generalizing P with
  | zero =>
    apply LegalRun.done
    intro v hv
    rcases hcover v hv with h | ⟨r,hr,_⟩
    · exact h
    · omega
  | succ n ih =>
    have hfn : OnFull T k (f n) := hf n (by omega)
    have hf' : ∀ r<n, OnFull T k (f r) := fun r hr => hf r (by omega)
    by_cases hburn : Before P n (f n)
    · by_cases hstop : ∀ v, OnFull T k v → Before P n v
      · exact LegalRun.stop hstop
      · have hex : ∃ v, OnFull T k v ∧ ¬Before P n v := by
          apply Classical.byContradiction
          intro h
          apply hstop
          intro v hv
          exact Classical.byContradiction (fun hn => h ⟨v,hv,hn⟩)
        obtain ⟨c,hc,hn⟩ := hex
        apply LegalRun.ignite hc hn
        apply ih hf'
        intro v hv
        rcases hcover v hv with h | ⟨r,hr,hd⟩
        · exact Or.inl (final_add h)
        · by_cases he : r=n
          · subst r; exact Or.inl (final_add (before_redundant hburn hd))
          · exact Or.inr ⟨r,by omega,hd⟩
    · apply LegalRun.ignite hfn hburn
      apply ih hf'
      intro v hv
      rcases hcover v hv with h | ⟨r,hr,hd⟩
      · exact Or.inl (final_add h)
      · by_cases he : r=n
        · subst r; exact Or.inl ⟨(f n,n),by simp,hd⟩
        · exact Or.inr ⟨r,by omega,hd⟩

theorem cover_to_legal (T : Tree) (k t : Nat) (S : List (FullVertex × Nat))
    (h : ActualCover T k S) (hr : Radii S t) :
    LegalRun T k t [] := by
  classical
  have hex : ∀ r<t, ∃ b∈S, b.2=r := by
    intro r hr'
    have hm : r∈S.map Prod.snd := hr.mem_iff.mpr (List.mem_range.mpr hr')
    exact List.mem_map.mp hm
  let f := fun r => if hr' : r<t then (Classical.choose (hex r hr')).1 else FullVertex.core []
  have hspec : ∀ r (hr' : r<t), (f r,r)∈S := by
    intro r hr'
    have hh := Classical.choose_spec (hex r hr')
    simp only [f,dite_eq_left hr']
    have he : ((Classical.choose (hex r hr')).1,r)=Classical.choose (hex r hr') :=
      Prod.ext rfl hh.2.symm
    rw [he]; exact hh.1
  apply repair_plan T k t f (fun r hr' => h.1 _ (hspec r hr')) []
  intro v hv
  obtain ⟨b,hb,hd⟩ := h.2 v hv
  have hlt : b.2<t := List.mem_range.mp (hr.mem_iff.mp (List.mem_map.mpr ⟨b,hb,rfl⟩))
  have hn : (S.map Prod.snd).Nodup := (List.Perm.nodup_iff hr).mpr List.nodup_range
  have huniq : ∀ L : List (FullVertex × Nat), (L.map Prod.snd).Nodup →
      ∀ a b : FullVertex × Nat, a∈L → b∈L → a.2=b.2 → a=b := by
    intro L hL a b ha hb hab
    induction L with
    | nil => simp at ha
    | cons x L ih =>
      obtain ⟨hx,hs⟩ := List.nodup_cons.mp hL
      rcases List.mem_cons.mp ha with hae | hat
      · subst a
        rcases List.mem_cons.mp hb with hbe | hbt
        · exact hbe.symm
        · exact False.elim (hx (List.mem_map.mpr ⟨b,hbt,hab.symm⟩))
      · rcases List.mem_cons.mp hb with hbe | hbt
        · subst b
          exact False.elim (hx (List.mem_map.mpr ⟨a,hat,hab⟩))
        · exact ih hs hat hbt
  have hb' := huniq S hn (f b.2,b.2) b (hspec _ hlt) hb rfl
  exact Or.inr ⟨b.2,hlt,by have he : f b.2=b.1 := congrArg Prod.fst hb'; rw [he]; exact hd⟩



theorem run_extension {T : Tree} {k n : Nat} {P : List (FullVertex × Nat)}
    (h : LegalRun T k n P) :
    ∃ R : List (FullVertex × Nat),
      R.map Prod.snd=List.range n ∧
      (∀ b∈R, OnFull T k b.1) ∧
      ∀ v, OnFull T k v → FinalCovered (R++P) v := by
  induction h with
  | done h =>
    exact ⟨[],rfl,by simp,by simpa⟩
  | @ignite r P c hc hn h ih =>
    obtain ⟨R,hr,hR,hcov⟩ := ih
    refine ⟨R++[(c,r)],?_,?_,?_⟩
    · rw [List.map_append,hr,List.range_succ]; rfl
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hR b hb
      · have he := List.mem_singleton.mp hb
        subst b; exact hc
    · intro v hv
      simpa [List.append_assoc] using hcov v hv
  | @stop r P h =>
    let R := (List.range (r+1)).map (fun i => (FullVertex.core [],i))
    refine ⟨R,?_,?_,?_⟩
    · simp [R,List.map_map,Function.comp_def]
    · intro b hb
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      exact T.root
    · intro v hv
      obtain ⟨b,hb,hd⟩ := before_final (h v hv)
      exact ⟨b,List.mem_append.mpr (Or.inr hb),hd⟩

theorem legal_to_cover {T : Tree} {k t : Nat} (h : LegalRun T k t []) :
    ∃ S, ActualCover T k S ∧ Radii S t := by
  obtain ⟨S,hr,hS,hc⟩ := run_extension h
  exact ⟨S,⟨hS,by simpa [FinalCovered] using hc⟩,by unfold Radii; rw [hr]⟩

theorem legal_burning_size_iff (k t m : Nat) (hk : 3≤k) (ht : 2≤t) (hm : 1≤m) :
    (∃ T : Tree, T.verts.length=m ∧ (∀ v∈T.verts, degree T v≤k) ∧ LegalRun T k t []) ↔
      m≤maxCore k t := by
  constructor
  · rintro ⟨T,ho,hd,h⟩
    obtain ⟨S,hS,hr⟩ := legal_to_cover h
    exact (burning_size_iff k t m hk ht hm).mp ⟨T,S,ho,hd,hS,hr⟩
  · intro h
    obtain ⟨T,S,ho,hd,hS,hr⟩ := (burning_size_iff k t m hk ht hm).mpr h
    exact ⟨T,ho,hd,cover_to_legal T k t S hS hr⟩

#print axioms legal_burning_size_iff
end BranchBurning
