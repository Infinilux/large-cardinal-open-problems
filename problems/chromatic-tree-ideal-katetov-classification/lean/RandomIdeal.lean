import PeriodicChain
import AllSplitCanonization

namespace Chromatic
abbrev Graph := Nat → Nat → Bool

def GraphSymmetric (A : Graph) : Prop := ∀ i j, A i j = A j i

def GraphExtension (A : Graph) : Prop :=
  ∀ L : List Nat, L.Nodup → ∀ c : Nat → Bool,
    ∃ v, v ∉ L ∧ ∀ x ∈ L, A v x = c x

def GraphMono (A : Graph) (S : Nat → Prop) (c : Bool) : Prop :=
  ∀ x y, S x → S y → x ≠ y → A x y = c

def GraphSmall (A : Graph) (S : Nat → Prop) : Prop :=
  ∃ L : List (Nat → Prop), (∀ Q ∈ L, ∃ c, GraphMono A Q c) ∧
    ∀ x, S x → ∃ Q ∈ L, Q x

def GraphToChromatic {C : Type} (A : Graph) (v : Nat → C) (B : Branch → Prop) : Prop :=
  ∃ F : Branch → Nat, ∀ S, GraphSmall A S → Small v (fun x => B x ∧ S (F x))

def ChromaticToGraph {C : Type} (u : Nat → C) (A : Graph) (B : Branch → Prop) : Prop :=
  ∃ F : Nat → Branch, (∀ i, B (F i)) ∧
    ∀ S, Small u S → GraphSmall A (fun i => S (F i))

structure GraphPartial (A D : Graph) (n : Nat) where
  vals : Nat → Nat
  inj : ∀ i j, i < n → j < n → vals i = vals j → i = j
  adj : ∀ i j, i < n → j < n → i ≠ j → A (vals i) (vals j) = D i j

theorem graph_extend {A D : Graph} (ha : GraphSymmetric A) (hd : GraphSymmetric D)
    (he : GraphExtension A) {n : Nat} (p : GraphPartial A D n) :
    ∃ q : GraphPartial A D (n+1), ∀ i < n, q.vals i = p.vals i := by
  classical
  let L := (List.range n).map p.vals
  have hL : L.Nodup := by
    have aux : ∀ M : List Nat, M.Nodup → (∀ i ∈ M, i < n) → (M.map p.vals).Nodup := by
      intro M
      induction M with
      | nil => simp
      | cons i M ih =>
        intro hn hm
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,ih (List.nodup_cons.mp hn).2 (fun j hj => hm j (by simp [hj]))⟩
        intro hh
        obtain ⟨j,hj,he⟩ := List.mem_map.mp hh
        have hji := p.inj j i (hm j (by simp [hj])) (hm i (by simp)) he
        subst j
        exact (List.nodup_cons.mp hn).1 hj
    exact aux (List.range n) List.nodup_range (fun i hi => List.mem_range.mp hi)
  let c := fun v => if h : ∃ i < n, p.vals i = v then D n (Classical.choose h) else false
  have hc : ∀ i < n, c (p.vals i) = D n i := by
    intro i hi
    have h : ∃ j < n, p.vals j = p.vals i := ⟨i,hi,rfl⟩
    have he := Classical.choose_spec h
    have hj : Classical.choose h = i := p.inj _ _ he.1 hi he.2
    simp only [c,dite_eq_left h,hj]
  obtain ⟨v,hv,hvadj⟩ := he L hL c
  have hnew : ∀ i < n, v ≠ p.vals i ∧ A v (p.vals i) = D n i := by
    intro i hi
    have hm : p.vals i ∈ L := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    exact ⟨fun h => hv (h ▸ hm),(hvadj _ hm).trans (hc i hi)⟩
  let q := fun i => if i = n then v else p.vals i
  have hold : ∀ i < n, q i = p.vals i := fun i hi => by simp [q,show i ≠ n by omega]
  have hq : q n = v := by simp [q]
  refine ⟨⟨q,?_,?_⟩,hold⟩
  · intro i j hi hj hh
    by_cases hei : i = n
    · subst i
      by_cases hej : j = n
      · exact hej.symm
      · rw [hq,hold j (by omega)] at hh
        exact False.elim ((hnew j (by omega)).1 hh)
    · by_cases hej : j = n
      · subst j
        rw [hold i (by omega),hq] at hh
        exact False.elim ((hnew i (by omega)).1 hh.symm)
      · rw [hold i (by omega),hold j (by omega)] at hh
        exact p.inj i j (by omega) (by omega) hh
  · intro i j hi hj hne
    by_cases hei : i = n
    · subst i
      rw [hq,hold j (by omega)]
      exact (hnew j (by omega)).2
    · by_cases hej : j = n
      · subst j
        rw [hold i (by omega),hq,ha,hd i n]
        exact (hnew i (by omega)).2
      · rw [hold i (by omega),hold j (by omega)]
        exact p.adj i j (by omega) (by omega) hne

noncomputable def graphStage {A D : Graph} (ha : GraphSymmetric A)
    (hd : GraphSymmetric D) (he : GraphExtension A) :
    (n : Nat) → GraphPartial A D n
  | 0 => ⟨id,fun i _ hi _ _ => by omega,fun i _ hi _ _ => by omega⟩
  | n+1 => Classical.choose (graph_extend ha hd he (graphStage ha hd he n))

theorem graphStage_agrees {A D : Graph} (ha : GraphSymmetric A)
    (hd : GraphSymmetric D) (he : GraphExtension A) (m n i : Nat)
    (hi : i < m) (hmn : m ≤ n) :
    (graphStage ha hd he n).vals i = (graphStage ha hd he m).vals i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m = n+1
    · subst m; rfl
    · have hstep : (graphStage ha hd he (n+1)).vals i = (graphStage ha hd he n).vals i :=
        Classical.choose_spec (graph_extend ha hd he (graphStage ha hd he n)) i (by omega)
      exact hstep.trans (ih (by omega))

theorem graph_universal {A D : Graph} (ha : GraphSymmetric A)
    (hd : GraphSymmetric D) (he : GraphExtension A) :
    ∃ f : Nat → Nat, Injective f ∧ ∀ i j, i ≠ j → A (f i) (f j) = D i j := by
  let f := fun i => (graphStage ha hd he (i+1)).vals i
  have hF : ∀ i n, i < n → f i = (graphStage ha hd he n).vals i :=
    fun i n h => (graphStage_agrees ha hd he (i+1) n i (by omega) (by omega)).symm
  refine ⟨f,?_,?_⟩
  · intro i j h
    let n := max (i+1) (j+1)
    rw [hF i n (by omega),hF j n (by omega)] at h
    exact (graphStage ha hd he n).inj i j (by omega) (by omega) h
  · intro i j h
    let n := max (i+1) (j+1)
    rw [hF i n (by omega),hF j n (by omega)]
    exact (graphStage ha hd he n).adj i j (by omega) (by omega) h

-- The random graph ideal reduces to any two-color chromatic ideal.
theorem random_to_two {A : Graph} (ha : GraphSymmetric A) (hA : GraphExtension A)
    {v : Nat → Fin 2} {B : Branch → Prop} {e : Nat → Branch} (he : Enumerates e B) :
    GraphToChromatic A v B := by
  classical
  let D : Graph := fun i j => (v (dist e i j)).val = 1
  have hD : GraphSymmetric D := fun i j => by simp only [D,dist_symm i j]
  obtain ⟨f,hf,hEmb⟩ := graph_universal ha hD hA
  let F : Branch → Nat := fun x => if hx : B x then f (Classical.choose (he.2.2 x hx)) else 0
  have hF : ∀ i, F (e i) = f i := by
    intro i
    have h := he.2.1 i
    have hchoose : Classical.choose (he.2.2 (e i) h) = i :=
      he.1 (Classical.choose_spec (he.2.2 (e i) h))
    simp only [F,dite_eq_left h,hchoose]
  refine ⟨F,fun S hs => ?_⟩
  obtain ⟨L,hm,hc⟩ := hs
  let pre := fun (Q : Nat → Prop) x => B x ∧ Q (F x)
  refine ⟨L.map pre,?_,fun x hx => ?_⟩
  · intro T hT
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hT
    obtain ⟨c,hcQ⟩ := hm Q hQ
    let col : Fin 2 := if c then 1 else 0
    refine ⟨col,fun x y hx hy n hn => ?_⟩
    obtain ⟨i,rfl⟩ := he.2.2 x hx.1
    obtain ⟨j,rfl⟩ := he.2.2 y hy.1
    have hij : i ≠ j := fun h => by subst j; exact hn.1 rfl
    have hh := hcQ (F (e i)) (F (e j)) hx.2 hy.2
      (fun h => by rw [hF,hF] at h; exact hij (hf h))
    rw [hF,hF,hEmb i j hij] at hh
    have heq := firstDiff_unique (dist_spec (fun h => hij (he.1 h))) hn
    change decide ((v (dist e i j)).val = 1) = c at hh
    rw [heq] at hh
    apply Fin.ext
    have hb := (v n).isLt
    cases c <;> simp [col] at hh ⊢ <;> omega
  · obtain ⟨Q,hQ,hxQ⟩ := hc _ hx.2
    exact ⟨pre Q,List.mem_map.mpr ⟨Q,hQ,rfl⟩,hx.1,hxQ⟩


def tupleCode : (d : Nat) → (Fin d → Nat) → Nat
  | 0, _ => 0
  | d+1, x => pairTag (x 0) (tupleCode d (fun i => x i.succ))

theorem tupleCode_injective (d : Nat) : Injective (tupleCode d) := by
  induction d with
  | zero => exact fun {x y} _ => funext fun i => Fin.elim0 i
  | succ d ih =>
    intro x y h
    obtain ⟨h0,ht⟩ := pairTag_inj h
    have hh := ih ht
    funext i
    exact Fin.cases h0 (fun j => congrFun hh j) i

def LexLess {d : Nat} (x y : Fin d → Nat) : Prop :=
  ∃ i, FinFirstDiff x y i ∧ x i < y i

theorem finFirstDiff_symm {d : Nat} {x y : Fin d → Nat} {i : Fin d}
    (h : FinFirstDiff x y i) : FinFirstDiff y x i :=
  ⟨Ne.symm h.1,fun j hj => (h.2 j hj).symm⟩

theorem finFirstDiff_unique {d : Nat} {x y : Fin d → Nat} {i j : Fin d}
    (h : FinFirstDiff x y i) (h' : FinFirstDiff x y j) : i = j := by
  rcases Nat.lt_trichotomy i.val j.val with hh | hh | hh
  · exact False.elim (h.1 (h'.2 i hh))
  · exact Fin.ext hh
  · exact False.elim (h'.1 (h.2 j hh))

theorem lex_asymm {d : Nat} {x y : Fin d → Nat} (h : LexLess x y) :
    ¬ LexLess y x := by
  obtain ⟨i,hi,hlt⟩ := h
  rintro ⟨j,hj,hgt⟩
  have h := finFirstDiff_unique hi (finFirstDiff_symm hj)
  subst j
  omega

noncomputable def tupleDecode (d n : Nat) : Fin d → Nat := by
  classical
  exact if h : ∃ x, tupleCode d x = n then Classical.choose h else fun _ => 0

theorem decode_code {d : Nat} (x : Fin d → Nat) :
    tupleDecode d (tupleCode d x) = x := by
  have h : ∃ y, tupleCode d y = tupleCode d x := ⟨x,rfl⟩
  unfold tupleDecode
  rw [dite_eq_left h]
  exact tupleCode_injective d (Classical.choose_spec h)

noncomputable def LexGraph (d : Nat) : Graph := by
  classical
  exact fun i j => if i < j then decide (LexLess (tupleDecode d i) (tupleDecode d j))
    else if j < i then decide (LexLess (tupleDecode d j) (tupleDecode d i)) else false

theorem lexGraph_symmetric (d : Nat) : GraphSymmetric (LexGraph d) := by
  intro i j
  rcases Nat.lt_trichotomy i j with h | h | h
  · simp [LexGraph,h,show ¬ j < i by omega]
  · subst j; rfl
  · simp [LexGraph,h,show ¬ i < j by omega]

theorem lexGraph_forward {d : Nat} {x y : Fin d → Nat} (h : LexLess x y) :
    LexGraph d (tupleCode d x) (tupleCode d y) = decide (tupleCode d x < tupleCode d y) := by
  classical
  obtain ⟨i,hi,hlt⟩ := h
  have hn : tupleCode d x ≠ tupleCode d y := fun hh =>
    hi.1 (congrFun (tupleCode_injective d hh) i)
  rcases Nat.lt_or_gt_of_ne hn with he | he
  · simp [LexGraph,he,decode_code,show LexLess x y from ⟨i,hi,hlt⟩]
  · simp [LexGraph,he,show ¬ tupleCode d x < tupleCode d y by omega,decode_code,
      lex_asymm (show LexLess x y from ⟨i,hi,hlt⟩)]

theorem unbounded_inj_image {S : Nat → Prop} (hs : Unbounded S)
    {f : Nat → Nat} (hf : Injective f) (bound : Nat) :
    ∃ i, S i ∧ bound < f i := by
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨a,ha,hm⟩ := unbounded_enumeration hs
  have hle : ∀ i, f (a i) ≤ bound := fun i => Nat.le_of_not_gt (fun hh => hn ⟨a i,hm i,hh⟩)
  let g : Fin (bound+2) → Fin (bound+1) := fun i => ⟨f (a i.val),by have := hle i.val; omega⟩
  have hg : Injective g := fun {i j} he => Fin.ext
    (increasing_injective ha (hf (congrArg Fin.val he)))
  have := fin_inj_size g hg
  omega

theorem row_values_injective {d : Nat} {s : Nat → Nat → (Fin d → Nat)}
    {r t : Fin d} (hs : TupleLattice s r t) (i : Nat) :
    Injective (fun j => s i j t) := by
  intro j l h
  apply Classical.byContradiction
  intro hn
  exact (hs.2 i j l hn).1 h

theorem row_codes_injective {d : Nat} {s : Nat → Nat → (Fin d → Nat)}
    {r t : Fin d} (hs : TupleLattice s r t) (i : Nat) :
    Injective (fun j => tupleCode d (s i j)) := by
  intro j l h
  apply Classical.byContradiction
  intro hn
  exact (hs.2 i j l hn).1 (congrFun (tupleCode_injective d h) t)

theorem same_row_prefix {d : Nat} {s : Nat → Nat → (Fin d → Nat)}
    {r t : Fin d} (hrt : r < t) (hs : TupleLattice s r t) (i j : Nat) :
    s i j r = s i 0 r := by
  by_cases he : j = 0
  · rw [he]
  · exact (hs.2 i j 0 he).2 r hrt

-- A discordant (false) homogeneous set cannot meet any row unboundedly.
theorem discordant_row_bounded {d : Nat} {s : Nat → Nat → (Fin d → Nat)}
    {r t : Fin d} (hs : TupleLattice s r t) {P : Nat → Nat → Prop}
    (hm : ∀ i j k l, P i j → P k l → (i ≠ k ∨ j ≠ l) →
      LexGraph d (tupleCode d (s i j)) (tupleCode d (s k l)) = false) :
    ∀ i, ¬ Unbounded (P i) := by
  intro i hub
  have he : ∃ j, P i j := by obtain ⟨j,_,hj⟩ := hub 0; exact ⟨j,hj⟩
  obtain ⟨m,hmP,hmin⟩ := least_nat (P := fun n => ∃ j, P i j ∧ tupleCode d (s i j) = n)
    (by obtain ⟨j,hj⟩ := he; exact ⟨_,j,hj,rfl⟩)
  obtain ⟨j,hj,hcode⟩ := hmP
  obtain ⟨l,hl,hgt⟩ := unbounded_inj_image hub (row_values_injective hs i) (s i j t)
  have hjl : j ≠ l := fun h => by subst l; omega
  have hlex : LexLess (s i j) (s i l) := ⟨t,hs.2 i j l hjl,hgt⟩
  have h := hm i j i l hj hl (Or.inr hjl)
  rw [lexGraph_forward hlex] at h
  have hle : m ≤ tupleCode d (s i l) := hmin _ ⟨l,hl,rfl⟩
  have hne : tupleCode d (s i j) ≠ tupleCode d (s i l) :=
    fun he => hjl (row_codes_injective hs i he)
  simp only [decide_eq_false_iff_not] at h
  omega

-- A concordant (true) homogeneous set has at most one unbounded row.
theorem concordant_unique_row {d : Nat} {s : Nat → Nat → (Fin d → Nat)}
    {r t : Fin d} (hrt : r < t) (hs : TupleLattice s r t) {P : Nat → Nat → Prop}
    (hm : ∀ i j k l, P i j → P k l → (i ≠ k ∨ j ≠ l) →
      LexGraph d (tupleCode d (s i j)) (tupleCode d (s k l)) = true) :
    ∀ i k, Unbounded (P i) → Unbounded (P k) → i = k := by
  have bad : ∀ i k, i ≠ k → s i 0 r < s k 0 r →
      Unbounded (P i) → Unbounded (P k) → False := by
    intro i k hik hlt hi hk
    obtain ⟨l,_,hl⟩ := hk 0
    obtain ⟨j,hj,hgt⟩ := unbounded_inj_image hi (row_codes_injective hs i) (tupleCode d (s k l))
    have hlex : LexLess (s i j) (s k l) :=
      ⟨r,hs.1 i k j l hik,by rw [same_row_prefix hrt hs i j,same_row_prefix hrt hs k l]; exact hlt⟩
    have h := hm i j k l hj hl (Or.inl hik)
    rw [lexGraph_forward hlex] at h
    simp only [decide_eq_true_eq] at h
    omega
  intro i k hi hk
  apply Classical.byContradiction
  intro hik
  have hne := (hs.1 i k 0 0 hik).1
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact bad i k hik h hi hk
  · exact bad k i (Ne.symm hik) h hk hi

-- A finite collection of families, each with at most one unbounded row,
-- cannot cover the full countable lattice.
theorem finite_rows_not_cover {L : List (Nat → Nat → Prop)}
    (h : ∀ P ∈ L, ∀ i k, Unbounded (P i) → Unbounded (P k) → i = k) :
    ∃ i j, ∀ P ∈ L, ¬ P i j := by
  classical
  have hbound : ∀ L : List (Nat → Nat → Prop),
      (∀ P ∈ L, ∀ i k, Unbounded (P i) → Unbounded (P k) → i = k) →
      ∃ N, ∀ i ≥ N, ∀ P ∈ L, ¬ Unbounded (P i) := by
    intro L
    induction L with
    | nil => simp
    | cons P L ih =>
      intro h
      obtain ⟨N,hN⟩ := ih (fun Q hQ => h Q (by simp [hQ]))
      by_cases he : ∃ i, Unbounded (P i)
      · obtain ⟨k,hk⟩ := he
        refine ⟨max N (k+1),fun i hi Q hQ hu => ?_⟩
        rcases List.mem_cons.mp hQ with rfl | hQ
        · have := h Q (by simp) i k hu hk
          omega
        · exact hN i (by omega) Q hQ hu
      · refine ⟨N,fun i hi Q hQ hu => ?_⟩
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact he ⟨i,hu⟩
        · exact hN i hi Q hQ hu
  obtain ⟨i,hi⟩ := hbound L h
  have hrow : ∀ P ∈ L, ¬ Unbounded (P i) := hi i (Nat.le_refl _)
  have aux : ∀ L : List (Nat → Nat → Prop), (∀ P ∈ L, ¬ Unbounded (P i)) →
      ∃ M, ∀ j ≥ M, ∀ P ∈ L, ¬ P i j := by
    intro L
    induction L with
    | nil => simp
    | cons P L ih =>
      intro hh
      obtain ⟨N,hN⟩ := not_unbounded_bound (hh P (by simp))
      obtain ⟨M,hM⟩ := ih (fun Q hQ => hh Q (by simp [hQ]))
      refine ⟨max N M,fun j hj Q hQ hq => ?_⟩
      rcases List.mem_cons.mp hQ with rfl | hQ
      · exact hN j (by omega) hq
      · exact hM j (by omega) Q hQ hq
  obtain ⟨j,hj⟩ := aux L hrow
  exact ⟨i,j,hj j (Nat.le_refl _)⟩

theorem lex_lattice_positive {d : Nat} {s : Nat → Nat → (Fin d → Nat)}
    {r t : Fin d} (hrt : r < t) (hs : TupleLattice s r t) :
    ¬ GraphSmall (LexGraph d) (fun z => ∃ i j, tupleCode d (s i j) = z) := by
  rintro ⟨L,hm,hc⟩
  let rows := fun (Q : Nat → Prop) i j => Q (tupleCode d (s i j))
  have hunique : ∀ P ∈ L.map rows, ∀ i k, Unbounded (P i) → Unbounded (P k) → i = k := by
    intro P hP
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hP
    obtain ⟨c,hcol⟩ := hm Q hQ
    have hpair : ∀ i j k l, rows Q i j → rows Q k l → (i ≠ k ∨ j ≠ l) →
        LexGraph d (tupleCode d (s i j)) (tupleCode d (s k l)) = c := by
      intro i j k l hj hl hne
      have hneq : tupleCode d (s i j) ≠ tupleCode d (s k l) := by
        intro he
        have hh := tupleCode_injective d he
        by_cases hik : i = k
        · subst k
          rcases hne with h | h
          · exact h rfl
          · exact (hs.2 i j l h).1 (congrFun hh t)
        · exact (hs.1 i k j l hik).1 (congrFun hh r)
      exact hcol _ _ hj hl hneq
    cases c with
    | false => exact fun i k hi hk => False.elim (discordant_row_bounded hs hpair i hi)
    | true => exact concordant_unique_row hrt hs hpair
  obtain ⟨i,j,hij⟩ := finite_rows_not_cover hunique
  obtain ⟨Q,hQ,h⟩ := hc _ ⟨i,j,rfl⟩
  exact hij (rows Q) (List.mem_map.mpr ⟨Q,hQ,rfl⟩) h

theorem graph_small_pullback {A D : Graph} {f : Nat → Nat} (hf : Injective f)
    (he : ∀ i j, i ≠ j → A (f i) (f j) = D i j)
    {S : Nat → Prop} (hs : GraphSmall A S) :
    GraphSmall D (fun i => S (f i)) := by
  obtain ⟨L,hm,hc⟩ := hs
  let pre := fun (Q : Nat → Prop) i => Q (f i)
  refine ⟨L.map pre,?_,fun i hi => ?_⟩
  · intro Q hQ
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hQ
    obtain ⟨c,hc⟩ := hm R hR
    exact ⟨c,fun x y hx hy hxy => (he x y hxy).symm.trans
      (hc _ _ hx hy (fun h => hxy (hf h)))⟩
  · obtain ⟨Q,hQ,h⟩ := hc (f i) hi
    exact ⟨pre Q,List.mem_map.mpr ⟨Q,hQ,rfl⟩,h⟩

theorem graph_small_mono {A : Graph} {S Q : Nat → Prop}
    (h : GraphSmall A Q) (he : ∀ i, S i → Q i) : GraphSmall A S := by
  obtain ⟨L,hm,hc⟩ := h
  exact ⟨L,hm,fun i hi => hc i (he i hi)⟩

theorem chromatic_not_to_random {k : Nat} (hk : 1 ≤ k) {u : Nat → Fin k}
    {A : Graph} (ha : GraphSymmetric A) (hA : GraphExtension A) {B : Branch → Prop} :
    ¬ ChromaticToGraph u A B := by
  rintro ⟨F,hmap,hF⟩
  let d := k+1
  obtain ⟨f,hf,hEmb⟩ := graph_universal ha (lexGraph_symmetric d) hA
  let g : (Fin d → Nat) → Branch := fun x _ => f (tupleCode d x)
  let T := RawTree.ofGrid d g
  let mapF : Branch → Branch := fun b => F (b 0)
  obtain ⟨U,hU,hgood⟩ := marking_exists T mapF
  obtain ⟨E,hE,hsep⟩ := hU.embed
  have hUeval : ∀ x, U.erase.eval x = g (E x) := by
    intro x
    rw [← hE x,RawTree.eval_ofGrid]
  have hobs : NoMonoAll u mapF U := by
    intro r t hrt s hs c hc
    let S : Branch → Prop := fun z => ∃ i j, mapF (U.erase.eval (s i j)) = z
    have hsmall := hF S (mono_small hc)
    have hpre := graph_small_pullback hf hEmb hsmall
    apply lex_lattice_positive hrt (s := fun i j => E (s i j))
      ⟨fun i k j l h => hsep _ _ _ (hs.1 i k j l h),fun i j l h => hsep _ _ _ (hs.2 i j l h)⟩
    apply graph_small_mono hpre
    intro z hz
    obtain ⟨i,j,rfl⟩ := hz
    exact ⟨i,j,by rw [hUeval]⟩
  obtain ⟨W,hW,colors,hc⟩ := all_split_canonize k U hgood hobs (fun h => by omega)
  have hcard := fin_inj_size colors (all_split_colors_injective (noMonoAll_prune hobs hW) hc)
  omega

#print axioms graph_universal
#print axioms random_to_two
#print axioms lex_lattice_positive
#print axioms chromatic_not_to_random
end Chromatic
