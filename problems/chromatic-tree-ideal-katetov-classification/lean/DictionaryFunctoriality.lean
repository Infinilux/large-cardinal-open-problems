import BlockingReflection

namespace IdealHierarchy
open Chromatic (Unbounded Increasing)

def listCode : List Nat → Nat
  | [] => 0
  | a :: p => pairCode (a,listCode p)+1

theorem listCode_injective : Chromatic.Injective listCode := by
  intro p q h
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons a q => simp [listCode] at h
  | cons a p ih =>
    cases q with
    | nil => simp [listCode] at h
    | cons b q =>
      have he : pairCode (a,listCode p) = pairCode (b,listCode q) := by
        simp only [listCode] at h
        omega
      have he' := pairCode_injective he
      have hab := congrArg Prod.fst he'
      have hpq := ih (congrArg Prod.snd he')
      change a = b at hab; rw [hab,hpq]

noncomputable def listDecode (n : Nat) : List Nat := by
  classical
  exact if h : ∃ p, listCode p = n then Classical.choose h else []

theorem listDecode_code (p : List Nat) : listDecode (listCode p) = p := by
  have h : ∃ q, listCode q = listCode p := ⟨p,rfl⟩
  unfold listDecode
  rw [dite_eq_left h]
  exact listCode_injective (Classical.choose_spec h)

noncomputable def prefixAt (n : Nat) : List Nat := listDecode (pairDecode n).1

theorem prefixAt_unbounded (p : List Nat) : Unbounded (fun n => prefixAt n = p) := by
  intro n
  refine ⟨pairCode (listCode p,n),?_,?_⟩
  · have hh := Chromatic.increasing_ge triangular_increasing (listCode p+n)
    change n ≤ triangular (listCode p+n)+listCode p
    omega
  · simp only [prefixAt,decode_code,listDecode_code]

def prepend {X : Type} : List X → BranchOn X → BranchOn X
  | [], b => b
  | a :: p, b => fun i => match i with
    | 0 => a
    | n+1 => prepend p b n

theorem prepend_extends {X : Type} (p : List X) (b : BranchOn X) : Extends (prepend p b) p := by
  induction p with
  | nil => trivial
  | cons a p ih => exact ⟨rfl,ih⟩

theorem prepend_tail {X : Type} (p : List X) (b : BranchOn X) (n : Nat) :
    prepend p b (p.length+n) = b n := by
  induction p with
  | nil => simp [prepend]
  | cons a p ih =>
    have he : (a::p).length+n = p.length+n+1 := by simp; omega
    rw [he]
    exact ih

def ContainsFin (J : Ideal Nat) : Prop := ∀ P, Bounded P → J.small P

theorem reduction_unbounded_range {J K : Ideal Nat} (hJ : ContainsFin J)
    {f : Nat → Nat} (hf : ∀ P, J.small P → K.small (Preimage f P)) :
    ∀ n, ∃ i, n < f i := by
  intro n
  apply Classical.byContradiction
  intro hn
  have hb : J.small (fun x => x ≤ n) :=
    hJ _ ⟨n+1,fun x hx h => by omega⟩
  exact K.proper (K.down (hf _ hb) (fun i _ => Nat.le_of_not_gt (fun h => hn ⟨i,h⟩)))

noncomputable def freshValue (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i)
    (n m : Nat) (prev : (j : Nat) → j < n → BranchOn Nat) : Nat := by
  classical
  let values := fun j => if hj : j < n then f (prev j hj m) else 0
  let N := Classical.choose (Chromatic.finite_bound values n)
  exact Classical.choose (hf N)

theorem freshValue_spec (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i)
    (n m : Nat) (prev : (j : Nat) → j < n → BranchOn Nat) (j : Nat) (hj : j < n) :
    f (prev j hj m) < f (freshValue f hf n m prev) := by
  classical
  let values := fun j => if hj : j < n then f (prev j hj m) else 0
  let N := Classical.choose (Chromatic.finite_bound values n)
  have hN : values j < N := Classical.choose_spec (Chromatic.finite_bound values n) j hj
  have hv : N < f (freshValue f hf n m prev) := Classical.choose_spec (hf N)
  have he : values j = f (prev j hj m) := by simp [values,hj]
  omega

noncomputable def sourceStep (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i)
    (n : Nat) (prev : (j : Nat) → j < n → BranchOn Nat) : BranchOn Nat :=
  prepend (prefixAt n) (fun _ => freshValue f hf n (prefixAt n).length prev)

noncomputable def sourceDict (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) (n : Nat) :
    BranchOn Nat := Nat.lt_wfRel.wf.fix (sourceStep f hf) n

theorem sourceDict_eq (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) (n : Nat) :
    sourceDict f hf n = sourceStep f hf n (fun j _ => sourceDict f hf j) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (sourceStep f hf) n

theorem source_extends (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) (n : Nat) :
    Extends (sourceDict f hf n) (prefixAt n) := by
  rw [sourceDict_eq]
  exact prepend_extends _ _

theorem source_dense (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) :
    DenseDictionary (sourceDict f hf) := by
  intro p n
  obtain ⟨m,hm,hp⟩ := prefixAt_unbounded p n
  exact ⟨m,hm,hp ▸ source_extends f hf m⟩

def coordMap (f : Nat → Nat) (b : BranchOn Nat) : BranchOn Nat := fun n => f (b n)

theorem source_image_distinct (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i)
    (i j : Nat) (hij : i < j) :
    coordMap f (sourceDict f hf i) ≠ coordMap f (sourceDict f hf j) := by
  intro h
  have hh := congrFun h (prefixAt j).length
  change f (sourceDict f hf i (prefixAt j).length) =
    f (sourceDict f hf j (prefixAt j).length) at hh
  rw [sourceDict_eq f hf j] at hh
  unfold sourceStep at hh
  have ht : prepend (prefixAt j) (fun _ => freshValue f hf j (prefixAt j).length
      (fun j _ => sourceDict f hf j)) (prefixAt j).length =
      freshValue f hf j (prefixAt j).length (fun j _ => sourceDict f hf j) := by
    simpa only [Nat.add_zero] using prepend_tail (prefixAt j) _ 0
  rw [ht] at hh
  have hlt := freshValue_spec f hf j (prefixAt j).length (fun j _ => sourceDict f hf j) i hij
  omega

theorem source_image_injective (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) :
    Chromatic.Injective (fun i => coordMap f (sourceDict f hf i)) := by
  intro i j he
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact False.elim (source_image_distinct f hf i j h he)
  · exact h
  · exact False.elim (source_image_distinct f hf j i h he.symm)

theorem source_injective (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) :
    Chromatic.Injective (sourceDict f hf) :=
  fun {_i _j} he => source_image_injective f hf (congrArg (coordMap f) he)

-- Extend the image dictionary to a dense countable dictionary without
-- duplicating branches.  Every additional branch is diagonalized against
-- all image branches and all earlier additional branches.
noncomputable def extraStep (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) (n : Nat)
    (prev : (j : Nat) → j < n → BranchOn Nat) : BranchOn Nat := by
  classical
  let m := (prefixAt n).length
  exact prepend (prefixAt n) (fun k =>
    if k % 2 = 0 then f (sourceDict f hf (k/2) (m+k))+1
    else if h : k/2 < n then prev (k/2) h (m+k)+1 else 0)

noncomputable def extraDict (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) (n : Nat) :
    BranchOn Nat := Nat.lt_wfRel.wf.fix (extraStep f hf) n

theorem extraDict_eq (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) (n : Nat) :
    extraDict f hf n = extraStep f hf n (fun j _ => extraDict f hf j) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (extraStep f hf) n

theorem extra_extends (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) (n : Nat) :
    Extends (extraDict f hf n) (prefixAt n) := by
  rw [extraDict_eq]
  exact prepend_extends _ _

theorem extra_disjoint (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) (n j : Nat) :
    extraDict f hf n ≠ coordMap f (sourceDict f hf j) := by
  intro he
  let m := (prefixAt n).length
  have hh := congrFun he (m+2*j)
  rw [extraDict_eq f hf n] at hh
  change prepend (prefixAt n) _ ((prefixAt n).length+2*j) =
    f (sourceDict f hf j (m+2*j)) at hh
  rw [prepend_tail] at hh
  have h1 : (2*j)%2 = 0 := by omega
  have h2 : (2*j)/2 = j := by omega
  simp [h1,h2,m] at hh

theorem extra_distinct (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i)
    (i j : Nat) (hij : i < j) :
    extraDict f hf i ≠ extraDict f hf j := by
  intro he
  let m := (prefixAt j).length
  have hh := congrFun he (m+(2*i+1))
  rw [extraDict_eq f hf j] at hh
  change extraDict f hf i (m+(2*i+1)) =
    prepend (prefixAt j) _ ((prefixAt j).length+(2*i+1)) at hh
  rw [prepend_tail] at hh
  have h1 : (2*i+1)%2 ≠ 0 := by omega
  have h2 : (2*i+1)/2 = i := by omega
  simp [h2,hij,m] at hh

theorem extra_injective (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) :
    Chromatic.Injective (extraDict f hf) :=
  fun {i j} h => by
    rcases Nat.lt_trichotomy i j with hh | hh | hh
    · exact False.elim (extra_distinct f hf i j hh h)
    · exact hh
    · exact False.elim (extra_distinct f hf j i hh h.symm)

noncomputable def targetDict (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) (n : Nat) :
    BranchOn Nat :=
  if n%2 = 0 then coordMap f (sourceDict f hf (n/2)) else extraDict f hf (n/2)

theorem target_even (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) (i : Nat) :
    targetDict f hf (2*i) = coordMap f (sourceDict f hf i) := by
  unfold targetDict
  have h1 : (2*i)%2 = 0 := by omega
  have h2 : (2*i)/2 = i := by omega
  simp [h1,h2]

theorem target_odd (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) (i : Nat) :
    targetDict f hf (2*i+1) = extraDict f hf i := by
  unfold targetDict
  have h1 : (2*i+1)%2 ≠ 0 := by omega
  have h2 : (2*i+1)/2 = i := by omega
  simp [h2]

theorem target_dense (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) :
    DenseDictionary (targetDict f hf) := by
  intro p n
  obtain ⟨i,hi,hp⟩ := prefixAt_unbounded p n
  exact ⟨2*i+1,by omega,by change Extends (targetDict f hf (2*i+1)) p; rw [target_odd,← hp]; exact extra_extends f hf i⟩

theorem target_injective (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) :
    Chromatic.Injective (targetDict f hf) := by
  intro i j h
  by_cases hi : i%2 = 0 <;> by_cases hj : j%2 = 0
  · have he := source_image_injective f hf (by simpa [targetDict,hi,hj] using h : _)
    omega
  · have he : coordMap f (sourceDict f hf (i/2)) = extraDict f hf (j/2) := by simpa [targetDict,hi,hj] using h
    exact False.elim (extra_disjoint f hf (j/2) (i/2) he.symm)
  · have he : extraDict f hf (i/2) = coordMap f (sourceDict f hf (j/2)) := by simpa [targetDict,hi,hj] using h
    exact False.elim (extra_disjoint f hf (i/2) (j/2) he)
  · have he := extra_injective f hf (by simpa [targetDict,hi,hj] using h : _)
    omega

theorem even_trace_simulation (f : Nat → Nat) (hf : ∀ n, ∃ i, n < f i) (P : Pred Nat) :
    ∀ s, Trace (sourceDict f hf) (Preimage (fun i => 2*i) P) s →
      Trace (targetDict f hf) P (MapNode f s) := by
  intro s ht n
  obtain ⟨i,hi,hP,he⟩ := ht n
  exact ⟨2*i,by omega,hP,by rw [target_even]; exact extends_map he⟩

theorem full_functoriality_on_dictionaries {J K : Ideal Nat}
    (hJ : ContainsFin J) (h : Katetov J K) :
    ∃ eK eJ : Nat → BranchOn Nat, DenseDictionary eK ∧ DenseDictionary eJ ∧
      Chromatic.Injective eK ∧ Chromatic.Injective eJ ∧
      (∀ P, FullSmall J eJ P → FullSmall K eK (Preimage (fun i => 2*i) P)) ∧
      ∀ (I : Type) (lt : I → I → Prop) (wf : WellFounded lt) (i : I) P,
        StageSmall wf J eJ i P → StageSmall wf K eK i (Preimage (fun i => 2*i) P) := by
  obtain ⟨f,hf⟩ := h
  have hrange := reduction_unbounded_range hJ hf
  refine ⟨sourceDict f hrange,targetDict f hrange,source_dense f hrange,target_dense f hrange,
    source_injective f hrange,target_injective f hrange,?_,?_⟩
  · intro P hP ht
    exact hP (core_simulation hf (even_trace_simulation f hrange P) [] ht)
  · intro I lt wf i P hP ht
    exact hP (iterate_simulation wf hf (even_trace_simulation f hrange P) i [] ht)

#print axioms full_functoriality_on_dictionaries
end IdealHierarchy
