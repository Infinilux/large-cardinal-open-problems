import PresentationTransport

namespace IdealHierarchy

abbrev SwapLabels := List Nat → Nat × Nat

def swap (ab : Nat × Nat) (n : Nat) : Nat :=
  if n = ab.1 then ab.2 else if n = ab.2 then ab.1 else n

theorem swap_first (a b : Nat) : swap (a,b) a = b := by simp [swap]
theorem swap_second (a b : Nat) : swap (a,b) b = a := by
  by_cases h : b = a
  · subst b; simp [swap]
  · simp [swap,h]
theorem swap_outside {a b n : Nat} (ha : n ≠ a) (hb : n ≠ b) :
    swap (a,b) n = n := by simp [swap,ha,hb]

theorem swap_invol (ab : Nat × Nat) (n : Nat) : swap ab (swap ab n) = n := by
  rcases ab with ⟨a,b⟩
  by_cases ha : n = a
  · subst n; rw [swap_first,swap_second]
  · by_cases hb : n = b
    · subst n; rw [swap_second,swap_first]
    · rw [swap_outside ha hb,swap_outside ha hb]

theorem swap_inj (ab : Nat × Nat) : Chromatic.Injective (swap ab) :=
  fun {_i _j} h => (swap_invol ab _).symm.trans ((congrArg (swap ab) h).trans (swap_invol ab _))

theorem swap_finite (ab : Nat × Nat) :
    ∃ N, ∀ n ≥ N, swap ab n = n := by
  refine ⟨max ab.1 ab.2+1,fun n hn => ?_⟩
  simp [swap,show n ≠ ab.1 by omega,show n ≠ ab.2 by omega]

theorem swap_source_target (a b : Nat) : swap (a,b) a = b := by simp [swap]

def shift (b : BranchOn Nat) : BranchOn Nat := fun i => b (i+1)

def pref (b : BranchOn Nat) : Nat → List Nat
  | 0 => []
  | n+1 => b 0 :: pref (shift b) n

theorem prefix_length (b : BranchOn Nat) (n : Nat) : (pref b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [pref,ih]

theorem prefix_succ (b : BranchOn Nat) (n : Nat) :
    pref b (n+1) = pref b n ++ [b n] := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    change b 0 :: pref (shift b) (n+1) = b 0 :: (pref (shift b) n ++ [b (n+1)])
    rw [ih (shift b)]; rfl

theorem extends_prefix (b : BranchOn Nat) (n : Nat) : Extends b (pref b n) := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih => exact ⟨rfl,ih (shift b)⟩

theorem extends_iff_prefix (b : BranchOn Nat) (s : List Nat) :
    Extends b s ↔ pref b s.length = s := by
  induction s generalizing b with
  | nil => exact ⟨fun _ => rfl,fun _ => trivial⟩
  | cons a s ih =>
    constructor
    · rintro ⟨h1,h2⟩
      change b 0 :: pref (shift b) s.length = a :: s
      rw [h1,(ih (shift b)).mp h2]
    · intro h
      change b 0 :: pref (shift b) s.length = a :: s at h
      obtain ⟨h1,h2⟩ := List.cons.inj h
      exact ⟨h1,(ih (shift b)).mpr h2⟩

theorem prefix_eq_iff (b c : BranchOn Nat) (n : Nat) :
    pref b n = pref c n ↔ ∀ i < n, b i = c i := by
  induction n generalizing b c with
  | zero => exact ⟨fun _ i hi => by omega,fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro h i hi
      change b 0 :: pref (shift b) n = c 0 :: pref (shift c) n at h
      obtain ⟨h0,ht⟩ := List.cons.inj h
      cases i with
      | zero => exact h0
      | succ i => exact (ih (shift b) (shift c)).mp ht i (by omega)
    · intro h
      change b 0 :: pref (shift b) n = c 0 :: pref (shift c) n
      rw [h 0 (by omega),(ih (shift b) (shift c)).mpr (fun i hi => h (i+1) (by omega))]

theorem prefix_extends_more {b c : BranchOn Nat} {m n : Nat} (hm : m ≤ n)
    (h : pref b n = pref c n) : pref b m = pref c m :=
  (prefix_eq_iff b c m).mpr (fun i hi => (prefix_eq_iff b c n).mp h i (by omega))

def nodeMap (L : SwapLabels) : List Nat → List Nat
  | [] => []
  | a :: p => swap (L []) a :: nodeMap (fun q => L (a :: q)) p

def nodeInv (L : SwapLabels) : List Nat → List Nat
  | [] => []
  | b :: p => let a := swap (L []) b
              a :: nodeInv (fun q => L (a :: q)) p

theorem nodeMap_length (L : SwapLabels) (s : List Nat) : (nodeMap L s).length = s.length := by
  induction s generalizing L with
  | nil => rfl
  | cons a s ih => simp [nodeMap,ih]

theorem nodeInv_length (L : SwapLabels) (s : List Nat) : (nodeInv L s).length = s.length := by
  induction s generalizing L with
  | nil => rfl
  | cons a s ih => simp [nodeInv,ih]

theorem node_left_inv (L : SwapLabels) (s : List Nat) : nodeInv L (nodeMap L s) = s := by
  induction s generalizing L with
  | nil => rfl
  | cons a s ih =>
    simp only [nodeMap,nodeInv,swap_invol]
    rw [ih]

theorem node_right_inv (L : SwapLabels) (s : List Nat) : nodeMap L (nodeInv L s) = s := by
  induction s generalizing L with
  | nil => rfl
  | cons a s ih => simp only [nodeInv,nodeMap,swap_invol,ih]

theorem nodeMap_append (L : SwapLabels) (s : List Nat) (n : Nat) :
    nodeMap L (s ++ [n]) = nodeMap L s ++ [swap (L s) n] := by
  induction s generalizing L with
  | nil => rfl
  | cons a s ih =>
    simp only [List.cons_append,nodeMap]
    rw [ih]

def swapNodeIso (L : SwapLabels) : NodeIso where
  toFun := nodeMap L
  invFun := nodeInv L
  left_inv := node_left_inv L
  right_inv := node_right_inv L
  root := rfl
  localPerm := fun s => swap (L s)
  append_single := nodeMap_append L
  finite_support := fun s => swap_finite (L s)

def branchMap (L : SwapLabels) (b : BranchOn Nat) : BranchOn Nat :=
  fun n => swap (L (pref b n)) (b n)

theorem node_prefix (L : SwapLabels) (b : BranchOn Nat) (n : Nat) :
    nodeMap L (pref b n) = pref (branchMap L b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefix_succ b n,nodeMap_append,prefix_succ,ih]
    rfl

theorem branchMap_injective (L : SwapLabels) : Chromatic.Injective (branchMap L) := by
  intro b c he
  funext n
  have hh : nodeMap L (pref b (n+1)) = nodeMap L (pref c (n+1)) := by
    rw [node_prefix,node_prefix,he]
  have hp := congrArg (nodeInv L) hh
  rw [node_left_inv,node_left_inv] at hp
  exact (prefix_eq_iff b c _).mp hp n (by omega)

theorem branch_cell (L : SwapLabels) (b : BranchOn Nat) (s : List Nat) :
    Extends b s ↔ Extends (branchMap L b) (nodeMap L s) := by
  rw [extends_iff_prefix,extends_iff_prefix,nodeMap_length,← node_prefix]
  exact ⟨congrArg (nodeMap L),fun h => by
    have hh := congrArg (nodeInv L) h
    simpa only [node_left_inv] using hh⟩

structure MatchState (e e' : Nat → BranchOn Nat) where
  labels : SwapLabels
  links : List (Nat × Nat)
  agrees : ∀ ij ∈ links, branchMap labels (e ij.1) = e' ij.2

def Locked {e e' : Nat → BranchOn Nat} (S : MatchState e e') (t : List Nat) : Prop :=
  ∃ ij ∈ S.links, t = pref (e ij.1) t.length

noncomputable def updateLabels {e e' : Nat → BranchOn Nat} (S : MatchState e e')
    (p q : BranchOn Nat) : SwapLabels := by
  classical
  exact fun t => if Locked S t then S.labels t else
    if t = pref p t.length then (p t.length,q t.length) else S.labels t

theorem update_locked {e e' : Nat → BranchOn Nat} (S : MatchState e e')
    {p q : BranchOn Nat} {t : List Nat} (h : Locked S t) :
    updateLabels S p q t = S.labels t := by simp [updateLabels,h]

theorem locked_link {e e' : Nat → BranchOn Nat} (S : MatchState e e')
    {ij : Nat × Nat} (h : ij ∈ S.links) (n : Nat) :
    Locked S (pref (e ij.1) n) :=
  ⟨ij,h,by rw [prefix_length]⟩

theorem update_old_link {e e' : Nat → BranchOn Nat} (S : MatchState e e') (p q : BranchOn Nat)
    {ij : Nat × Nat} (h : ij ∈ S.links) :
    branchMap (updateLabels S p q) (e ij.1) = e' ij.2 := by
  funext n
  change swap (updateLabels S p q (pref (e ij.1) n)) (e ij.1 n) = e' ij.2 n
  rw [update_locked S (locked_link S h n)]
  exact congrFun (S.agrees ij h) n

theorem update_new_link {e e' : Nat → BranchOn Nat} (S : MatchState e e') (p q : BranchOn Nat)
    (h : ∀ n, Locked S (pref p n) → branchMap S.labels p n = q n) :
    branchMap (updateLabels S p q) p = q := by
  classical
  funext n
  by_cases hl : Locked S (pref p n)
  · change swap (updateLabels S p q (pref p n)) (p n) = q n
    rw [update_locked S hl]
    exact h n hl
  · change swap (updateLabels S p q (pref p n)) (p n) = q n
    rw [updateLabels,ite_eq_right hl,prefix_length,ite_eq_left rfl,swap_source_target]

def ExtendsState {e e' : Nat → BranchOn Nat} (S T : MatchState e e') : Prop :=
  (∀ ij ∈ S.links, ij ∈ T.links) ∧ (∀ t, Locked S t → T.labels t = S.labels t)

theorem extendsState_refl {e e' : Nat → BranchOn Nat} (S : MatchState e e') :
    ExtendsState S S := ⟨fun _ h => h,fun _ _ => rfl⟩

theorem locked_mono {e e' : Nat → BranchOn Nat} {S T : MatchState e e'}
    (h : ExtendsState S T) {t : List Nat} (ht : Locked S t) : Locked T t := by
  obtain ⟨ij,hij,he⟩ := ht
  exact ⟨ij,h.1 ij hij,he⟩

theorem extendsState_trans {e e' : Nat → BranchOn Nat} {S T U : MatchState e e'}
    (h : ExtendsState S T) (h' : ExtendsState T U) : ExtendsState S U :=
  ⟨fun _ij hij => h'.1 _ (h.1 _ hij),fun t ht => (h'.2 t (locked_mono h ht)).trans (h.2 t ht)⟩

noncomputable def addLink {e e' : Nat → BranchOn Nat} (S : MatchState e e') (i j : Nat)
    (h : ∀ n, Locked S (pref (e i) n) → branchMap S.labels (e i) n = e' j n) :
    MatchState e e' where
  labels := updateLabels S (e i) (e' j)
  links := (i,j) :: S.links
  agrees := fun ij hij => by
    rcases List.mem_cons.mp hij with rfl | h'
    · exact update_new_link S _ _ h
    · exact update_old_link S _ _ h'

theorem addLink_extends {e e' : Nat → BranchOn Nat} (S : MatchState e e') (i j : Nat)
    (h : ∀ n, Locked S (pref (e i) n) → branchMap S.labels (e i) n = e' j n) :
    ExtendsState S (addLink S i j h) :=
  ⟨fun _ij hij => by simp [addLink,hij],fun _ ht => update_locked S ht⟩


-- A finite family of different branches separates from a new one at a
-- common finite depth; each fixed earlier point is protected forever.
theorem separating_bound (p : BranchOn Nat) (L : List (BranchOn Nat))
    (h : ∀ q ∈ L, p ≠ q) :
    ∃ M, ∀ q ∈ L, pref p M ≠ pref q M := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons q L ih =>
    obtain ⟨m,hm⟩ := Chromatic.firstDiff_of_ne (h q (by simp))
    obtain ⟨N,hN⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨max (m+1) N,fun x hx he => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hm.1 ((prefix_eq_iff _ _ _).mp he m (by omega))
    · exact hN x hx (prefix_extends_more (by omega) he)

theorem forward_exists {e e' : Nat → BranchOn Nat} (hE : Chromatic.Injective e)
    (hD' : DenseDictionary e') (S : MatchState e e') (i : Nat) :
    ∃ T : MatchState e e', ExtendsState S T ∧ ∃ j, (i,j) ∈ T.links := by
  classical
  by_cases hmatch : ∃ j, (i,j) ∈ S.links
  · exact ⟨S,extendsState_refl S,hmatch⟩
  · let p := e i
    have hdiff : ∀ q ∈ S.links.map (fun ij => e ij.1), p ≠ q := by
      intro q hq he
      obtain ⟨ij,hij,rfl⟩ := List.mem_map.mp hq
      have h := hE he
      exact hmatch ⟨ij.2,by cases ij; simp_all⟩
    obtain ⟨M,hM⟩ := separating_bound p (S.links.map (fun ij => e ij.1)) hdiff
    obtain ⟨j,_,hj⟩ := hD' (pref (branchMap S.labels p) M) 0
    have hq : pref (e' j) M = pref (branchMap S.labels p) M := by
      have := (extends_iff_prefix _ _).mp hj
      rwa [prefix_length] at this
    have hlocked : ∀ n, Locked S (pref p n) → branchMap S.labels p n = e' j n := by
      intro n hn
      obtain ⟨ij,hij,he⟩ := hn
      rw [prefix_length] at he
      have hlt : n < M := by
        apply Classical.byContradiction
        intro hh
        have hm : M ≤ n := by omega
        exact hM (e ij.1) (by exact List.mem_map.mpr ⟨ij,hij,rfl⟩) (prefix_extends_more hm he)
      exact ((prefix_eq_iff (e' j) (branchMap S.labels p) M).mp hq n hlt).symm
    exact ⟨addLink S i j hlocked,addLink_extends S i j hlocked,j,by simp [addLink]⟩

theorem backward_exists {e e' : Nat → BranchOn Nat} (hE' : Chromatic.Injective e')
    (hD : DenseDictionary e) (S : MatchState e e') (j : Nat) :
    ∃ T : MatchState e e', ExtendsState S T ∧ ∃ i, (i,j) ∈ T.links := by
  classical
  by_cases hmatch : ∃ i, (i,j) ∈ S.links
  · exact ⟨S,extendsState_refl S,hmatch⟩
  · let q := e' j
    have hdiff : ∀ p ∈ S.links.map (fun ij => e' ij.2), q ≠ p := by
      intro p hp he
      obtain ⟨ij,hij,rfl⟩ := List.mem_map.mp hp
      have h := hE' he
      exact hmatch ⟨ij.1,by cases ij; simp_all⟩
    obtain ⟨M,hM⟩ := separating_bound q (S.links.map (fun ij => e' ij.2)) hdiff
    let s := nodeInv S.labels (pref q M)
    obtain ⟨i,_,hi⟩ := hD s 0
    have hp : pref (e i) M = s := by
      have he := (extends_iff_prefix _ _).mp hi
      have hlen : s.length = M := by change (nodeInv S.labels (pref q M)).length = M; rw [nodeInv_length,prefix_length]
      rw [hlen] at he
      exact he
    have hq : pref (branchMap S.labels (e i)) M = pref q M := by
      rw [← node_prefix,hp]
      exact node_right_inv _ _
    have hlocked : ∀ n, Locked S (pref (e i) n) → branchMap S.labels (e i) n = q n := by
      intro n hn
      obtain ⟨ij,hij,he⟩ := hn
      rw [prefix_length] at he
      have hlt : n < M := by
        apply Classical.byContradiction
        intro hh
        have hp := prefix_extends_more (show M ≤ n by omega) he
        have heq := congrArg (nodeMap S.labels) hp
        rw [node_prefix,node_prefix,S.agrees _ hij,hq] at heq
        exact hM (e' ij.2) (List.mem_map.mpr ⟨ij,hij,rfl⟩) heq
      exact (prefix_eq_iff _ _ M).mp hq n hlt
    exact ⟨addLink S i j hlocked,addLink_extends S i j hlocked,i,by simp [addLink]⟩

def initialState (e e' : Nat → BranchOn Nat) : MatchState e e' where
  labels := fun _ => (0,0)
  links := []
  agrees := fun _ h => False.elim (by simp at h)

noncomputable def forwardStep {e e' : Nat → BranchOn Nat} (hE : Chromatic.Injective e)
    (hD' : DenseDictionary e') (S : MatchState e e') (i : Nat) : MatchState e e' :=
  Classical.choose (forward_exists hE hD' S i)

theorem forwardStep_spec {e e' : Nat → BranchOn Nat} (hE : Chromatic.Injective e)
    (hD' : DenseDictionary e') (S : MatchState e e') (i : Nat) :
    ExtendsState S (forwardStep hE hD' S i) ∧
      ∃ j, (i,j) ∈ (forwardStep hE hD' S i).links :=
  Classical.choose_spec (forward_exists hE hD' S i)

noncomputable def backwardStep {e e' : Nat → BranchOn Nat} (hE' : Chromatic.Injective e')
    (hD : DenseDictionary e) (S : MatchState e e') (j : Nat) : MatchState e e' :=
  Classical.choose (backward_exists hE' hD S j)

theorem backwardStep_spec {e e' : Nat → BranchOn Nat} (hE' : Chromatic.Injective e')
    (hD : DenseDictionary e) (S : MatchState e e') (j : Nat) :
    ExtendsState S (backwardStep hE' hD S j) ∧
      ∃ i, (i,j) ∈ (backwardStep hE' hD S j).links :=
  Classical.choose_spec (backward_exists hE' hD S j)

noncomputable def matchStage {e e' : Nat → BranchOn Nat} (hE : Chromatic.Injective e)
    (hE' : Chromatic.Injective e') (hD : DenseDictionary e) (hD' : DenseDictionary e') :
    Nat → MatchState e e'
  | 0 => initialState e e'
  | n+1 => backwardStep hE' hD (forwardStep hE hD' (matchStage hE hE' hD hD' n) n) n

variable {e e' : Nat → BranchOn Nat}
variable (hE : Chromatic.Injective e) (hE' : Chromatic.Injective e')
variable (hD : DenseDictionary e) (hD' : DenseDictionary e')

theorem matchStage_succ (n : Nat) :
    ExtendsState (matchStage hE hE' hD hD' n) (matchStage hE hE' hD hD' (n+1)) :=
  extendsState_trans (forwardStep_spec hE hD' _ n).1 (backwardStep_spec hE' hD _ n).1

theorem matchStage_mono (m n : Nat) (hmn : m ≤ n) :
    ExtendsState (matchStage hE hE' hD hD' m) (matchStage hE hE' hD hD' n) := by
  induction n with
  | zero =>
    have he : m = 0 := by omega
    subst m; exact extendsState_refl _
  | succ n ih =>
    by_cases he : m = n+1
    · subst m; exact extendsState_refl _
    · exact extendsState_trans (ih (by omega)) (matchStage_succ hE hE' hD hD' n)

theorem matchStage_source (i : Nat) :
    ∃ j, (i,j) ∈ (matchStage hE hE' hD hD' (i+1)).links := by
  obtain ⟨j,hj⟩ := (forwardStep_spec hE hD' (matchStage hE hE' hD hD' i) i).2
  exact ⟨j,(backwardStep_spec hE' hD _ i).1.1 _ hj⟩

theorem matchStage_target (j : Nat) :
    ∃ i, (i,j) ∈ (matchStage hE hE' hD hD' (j+1)).links :=
  (backwardStep_spec hE' hD (forwardStep hE hD' (matchStage hE hE' hD hD' j) j) j).2

theorem eventual_locked (t : List Nat) :
    ∃ n, Locked (matchStage hE hE' hD hD' n) t := by
  obtain ⟨i,_,hi⟩ := hD t 0
  obtain ⟨j,hj⟩ := matchStage_source hE hE' hD hD' i
  exact ⟨i+1,(i,j),hj,((extends_iff_prefix _ _).mp hi).symm⟩

noncomputable def finalLabels : SwapLabels :=
  fun t => (matchStage hE hE' hD hD' (Classical.choose (eventual_locked hE hE' hD hD' t))).labels t

theorem final_agrees (n : Nat) {t : List Nat}
    (ht : Locked (matchStage hE hE' hD hD' n) t) :
    finalLabels hE hE' hD hD' t = (matchStage hE hE' hD hD' n).labels t := by
  let m := Classical.choose (eventual_locked hE hE' hD hD' t)
  have hm : Locked (matchStage hE hE' hD hD' m) t :=
    Classical.choose_spec (eventual_locked hE hE' hD hD' t)
  change (matchStage hE hE' hD hD' m).labels t = _
  by_cases he : n ≤ m
  · exact (matchStage_mono hE hE' hD hD' n m he).2 t ht
  · exact ((matchStage_mono hE hE' hD hD' m n (by omega)).2 t hm).symm

theorem final_link (n : Nat) {ij : Nat × Nat}
    (h : ij ∈ (matchStage hE hE' hD hD' n).links) :
    branchMap (finalLabels hE hE' hD hD') (e ij.1) = e' ij.2 := by
  funext m
  change swap (finalLabels hE hE' hD hD' (pref (e ij.1) m)) (e ij.1 m) = e' ij.2 m
  rw [final_agrees hE hE' hD hD' n (locked_link _ h m)]
  exact congrFun ((matchStage hE hE' hD hD' n).agrees ij h) m

theorem final_source (i : Nat) : ∃ j, branchMap (finalLabels hE hE' hD hD') (e i) = e' j := by
  obtain ⟨j,hj⟩ := matchStage_source hE hE' hD hD' i
  exact ⟨j,final_link hE hE' hD hD' _ hj⟩

theorem final_target (j : Nat) : ∃ i, branchMap (finalLabels hE hE' hD hD') (e i) = e' j := by
  obtain ⟨i,hi⟩ := matchStage_target hE hE' hD hD' j
  exact ⟨i,final_link hE hE' hD hD' _ hi⟩

noncomputable def finalPoint (i : Nat) : Nat :=
  Classical.choose (final_source hE hE' hD hD' i)

noncomputable def finalInvPoint (j : Nat) : Nat :=
  Classical.choose (final_target hE hE' hD hD' j)

theorem finalPoint_spec (i : Nat) :
    branchMap (finalLabels hE hE' hD hD') (e i) = e' (finalPoint hE hE' hD hD' i) :=
  Classical.choose_spec (final_source hE hE' hD hD' i)

theorem finalInvPoint_spec (j : Nat) :
    branchMap (finalLabels hE hE' hD hD') (e (finalInvPoint hE hE' hD hD' j)) = e' j :=
  Classical.choose_spec (final_target hE hE' hD hD' j)

-- Source Lemma 2.3 is now an actual constructed dictionary isomorphism.
-- Every local successor permutation is a single transposition.
noncomputable def dictionaryBackAndForth : DictionaryIso e e' where
  nodes := swapNodeIso (finalLabels hE hE' hD hD')
  point := finalPoint hE hE' hD hD'
  invPoint := finalInvPoint hE hE' hD hD'
  left_inv := fun i => hE (branchMap_injective _
    ((finalInvPoint_spec hE hE' hD hD' (finalPoint hE hE' hD hD' i)).trans
      (finalPoint_spec hE hE' hD hD' i).symm))
  right_inv := fun j => hE' ((finalPoint_spec hE hE' hD hD' (finalInvPoint hE hE' hD hD' j)).symm.trans
    (finalInvPoint_spec hE hE' hD hD' j))
  cell := fun i s => by
    rw [← finalPoint_spec hE hE' hD hD' i]
    exact branch_cell _ _ _

theorem presentation_independence : PresentationIndependence :=
  fun _ _ hD hD' hE hE' => ⟨dictionaryBackAndForth hE hE' hD hD'⟩

theorem forward_any {J K : Ideal Nat} (hJ : ContainsFin J) (hK : ContainsFin K) (h : Katetov J K)
    {eK eJ : Nat → BranchOn Nat} (hDK : DenseDictionary eK) (hDJ : DenseDictionary eJ)
    (hIK : Chromatic.Injective eK) (hIJ : Chromatic.Injective eJ) :
    ∃ f : Nat → Nat, Chromatic.Injective f ∧
      (∀ P, FullSmall J eJ P → FullSmall K eK (Preimage f P)) ∧
      ∀ (I : Type) (lt : I → I → Prop) (wf : WellFounded lt) (i : I) P,
        StageSmall wf J eJ i P → StageSmall wf K eK i (Preimage f P) :=
  forwarding_any_presentation presentation_independence hJ hK h hDK hDJ hIK hIJ

#print axioms dictionaryBackAndForth
#print axioms presentation_independence
#print axioms forward_any
end IdealHierarchy
