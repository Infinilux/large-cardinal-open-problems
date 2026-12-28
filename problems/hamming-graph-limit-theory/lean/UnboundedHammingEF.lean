import UnboundedHammingMatching

/-! The full finite-radius back-and-forth argument with independent
alphabet sizes and independently varying direction sets. -/
namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v w u' v' w'
variable {F : VariableFrame.{u,v,w}} {G : VariableFrame.{u',v',w'}}

def VarGood {n : ℕ} (r B : ℕ) (a : Fin n→VarVertex F) (b : Fin n→VarVertex G) : Prop :=
  ∀ i, ∃ P : VarPatch (a i) (b i), P.left.card≤B ∧
    (∀ j, varClose r (a i) (a j) ↔ varClose r (b i) (b j)) ∧
    VarAligned P a b {j | varClose r (a i) (a j)}

namespace VarGood
variable {n r B : ℕ} {a : Fin n→VarVertex F} {b : Fin n→VarVertex G}

theorem symm (h : VarGood r B a b) : VarGood r B b a := by
  intro i
  obtain ⟨P,hP,hc,ha⟩ := h i
  refine ⟨P.symm,by rw [show P.symm.left=P.right from rfl,← P.card_eq]; exact hP,
    fun j => (hc j).symm,?_⟩
  exact (ha.symm P).mono P.symm (fun j hj => (hc j).mpr hj)

theorem shrink (h : VarGood r B a b) {s C : ℕ} (hs : s≤r) (hBC : B≤C) :
    VarGood s C a b := by
  intro i
  obtain ⟨P,hP,hc,ha⟩ := h i
  refine ⟨P,hP.trans hBC,?_,ha.mono P (fun j hj => varClose_mono hj hs)⟩
  have hi : i∈{j | varClose r (a i) (a j)} := varClose_refl _ _
  intro j
  constructor
  · intro hj
    exact (ha.close_iff P hi (varClose_mono hj hs) s).mp hj
  · intro hj
    exact (ha.close_iff P hi ((hc j).mpr (varClose_mono hj hs)) s).mpr hj

theorem close_iff (h : VarGood r B a b) {s : ℕ} (hs : s≤r) (i j : Fin n) :
    varClose s (a i) (a j) ↔ varClose s (b i) (b j) := by
  obtain ⟨_,_,h',_⟩ := h.shrink hs le_rfl i
  exact h' j

theorem atomic (h : VarGood r B a b) (hr : 1≤r) :
    (∀ i j, a i=a j ↔ b i=b j) ∧
      (∀ i j, (varHamming F).Adj (a i) (a j) ↔ (varHamming G).Adj (b i) (b j)) := by
  have h₀ (i j : Fin n) := h.close_iff (Nat.zero_le _) i j
  have h₁ (i j : Fin n) := h.close_iff hr i j
  exact ⟨fun i j => (varClose_zero _ _).symm.trans ((h₀ i j).trans (varClose_zero _ _)),
    fun i j => by rw [varAdj_close,varAdj_close,h₀ i j,h₁ i j]⟩

/-- An isolated new tuple member has the empty direction patch. -/
theorem singleton_aligned [Nonempty F.dirs.D] [Nonempty G.dirs.D]
    (z : VarVertex F) (t : VarVertex G) :
    VarAligned (Patch.empty (dirAnchor z) (dirAnchor t) : VarPatch z t)
      (Fin.snoc a z) (Fin.snoc b t) ({Fin.last n} : Set (Fin (n+1))) := by
  refine ⟨fun j hj => ?_,fun j hj k hk d hd => ?_⟩
  · have he : j=Fin.last n := Set.mem_singleton_iff.mp hj
    subst j
    simp [Patch.empty,show varUnequal z z=∅ from by ext i; simp,show varUnequal t t=∅ from by ext i; simp]
  · exact False.elim (Finset.notMem_empty _ hd)

/-- One back-and-forth move: enlarge the finite patch at a nearby
anchor, choose new matching symbols within it, and recenter the
resulting patch for surviving local neighborhoods. -/
theorem extend [Nonempty F.dirs.D] [Nonempty G.dirs.D] [Nonempty G.dirs.C]
    {N M : ℕ} (h : VarGood (3*r) B a b)
    (hG : Enough G.dirs N) (hV : EnoughValues G M)
    (hcap : B+r≤N) (hfar : n*(r+1)≤N) (hvals : n<M) (h₂ : 2≤M)
    (z : VarVertex F) : ∃ t : VarVertex G, VarGood r (B+r) (Fin.snoc a z) (Fin.snoc b t) := by
  have hsmall := h.shrink (s:=r) (C:=B+r) (by omega) (by omega)
  by_cases hn : ∃ i : Fin n, varClose r (a i) z
  · obtain ⟨i,hiz⟩ := hn
    obtain ⟨P,hPsize,hPc,hPa⟩ := h i
    let U := varUnequal z (a i)
    have hU (d : F.dirs.D) (hd : d∈U) : d∈F.dirs.allowed (a i).comp := by
      exact hiz.1.symm ▸ var_diff_allowed hiz.1.symm hd
    have hUsize : U.card≤r := by
      change varDist z (a i)≤r
      rw [varDist_comm]
      exact hiz.2
    obtain ⟨Q,hQext,hQ⟩ := P.extendTo U hU N hG (by omega)
    have hQsize : Q.left.card≤B+r := by
      rw [hQ]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hPsize hUsize)
    have hQa := hPa.extendPatch P hQext
    obtain ⟨t,ht⟩ := hQa.append_point Q z hiz.1.symm (by rw [hQ]; exact Finset.subset_union_right)
      hV hvals
    let I : Set (Fin (n+1)) := appendIndices {j | varClose (3*r) (a i) (a j)}
    have hq (j : Fin n) (hj : varClose (3*r) (a i) (a j)) : j.castSucc∈I :=
      (appendIndices_cast _ _).mpr hj
    have hl : Fin.last n∈I := appendIndices_last _
    have hi : i.castSucc∈I := hq i (varClose_refl _ _)
    have hiw : varClose r (b i) t := by
      have he := ht.close_iff Q hi hl r
      simpa only [Fin.snoc_castSucc,Fin.snoc_last] using he.mp (by simpa only [Fin.snoc_castSucc,Fin.snoc_last] using hiz)
    have hnew (j : Fin n) : varClose r (a j) z ↔ varClose r (b j) t := by
      constructor
      · intro hj
        have hij := varClose_mono (varClose_triangle hiz (varClose_symm hj)) (by omega : r+r≤3*r)
        have he := ht.close_iff Q (hq j hij) hl r
        simpa only [Fin.snoc_castSucc,Fin.snoc_last] using he.mp (by simpa only [Fin.snoc_castSucc,Fin.snoc_last] using hj)
      · intro hj
        have hij := varClose_mono (varClose_triangle hiw (varClose_symm hj)) (by omega : r+r≤3*r)
        have he := ht.close_iff Q (hq j ((hPc j).mpr hij)) hl r
        simpa only [Fin.snoc_castSucc,Fin.snoc_last] using he.mpr (by simpa only [Fin.snoc_castSucc,Fin.snoc_last] using hj)
    refine ⟨t,fun j => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last,Fin.snoc_last]
      have hc : ∀ k : Fin (n+1), varClose r z (Fin.snoc (α := fun _ : Fin (n+1) => VarVertex F) a z k) ↔ varClose r t (Fin.snoc (α := fun _ : Fin (n+1) => VarVertex G) b t k) := by
        intro k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · simp only [Fin.snoc_last]
          exact iff_of_true (varClose_refl _ _) (varClose_refl _ _)
        · simp only [Fin.snoc_castSucc]
          exact varClose_comm.trans ((hnew k).trans varClose_comm)
      have hsub : {k | varClose r z (Fin.snoc (α := fun _ : Fin (n+1) => VarVertex F) a z k)}⊆I := by
        intro k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · intro _; exact hl
        · intro hk
          have he : varClose r z (a k) := by simpa only [Set.mem_ofPred_eq,Fin.snoc_castSucc] using hk
          exact hq k (varClose_mono (varClose_triangle hiz he) (by omega))
      refine ⟨VarPatch.reanchor Q (by simpa only [Fin.snoc_last] using (ht.1 _ hl).1) (by simpa only [Fin.snoc_last] using (ht.1 _ hl).2.1),hQsize,hc,?_⟩
      have ha := ht.reanchor Q hl hsub
      simpa only [VarAligned,VarPatch.reanchor,Fin.snoc_last] using ha
    · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
      have hC : ∀ k : Fin (n+1), varClose r (a j) (Fin.snoc (α := fun _ : Fin (n+1) => VarVertex F) a z k) ↔ varClose r (b j) (Fin.snoc (α := fun _ : Fin (n+1) => VarVertex G) b t k) := by
        intro k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · simpa only [Fin.snoc_last] using hnew j
        · simpa only [Fin.snoc_castSucc] using h.close_iff (by omega : r≤3*r) j k
      by_cases hj : varClose r (a j) z
      · have hij := varClose_mono (varClose_triangle hiz (varClose_symm hj)) (by omega : r+r≤3*r)
        have hjI := hq j hij
        have hsub : {k | varClose r (a j) (Fin.snoc (α := fun _ : Fin (n+1) => VarVertex F) a z k)}⊆I := by
          intro k
          refine Fin.lastCases ?_ (fun k => ?_) k
          · intro _; exact hl
          · intro hk
            have he : varClose r (a j) (a k) := by simpa only [Set.mem_ofPred_eq,Fin.snoc_castSucc] using hk
            exact hq k (varClose_mono (varClose_triangle (varClose_triangle hiz (varClose_symm hj)) he) (by omega))
        refine ⟨VarPatch.reanchor Q (by simpa only [Fin.snoc_castSucc] using (ht.1 _ hjI).1) (by simpa only [Fin.snoc_castSucc] using (ht.1 _ hjI).2.1),hQsize,hC,?_⟩
        have ha := ht.reanchor Q hjI hsub
        simpa only [VarAligned,VarPatch.reanchor,Fin.snoc_castSucc] using ha
      · obtain ⟨R,hR,_,hRa⟩ := hsmall j
        have hsub : {k | varClose r (a j) (Fin.snoc (α := fun _ : Fin (n+1) => VarVertex F) a z k)}⊆oldIndices {k | varClose r (a j) (a k)} := by
          intro k
          refine Fin.lastCases ?_ (fun k => ?_) k
          · intro hk
            exact False.elim (hj (by simpa only [Set.mem_ofPred_eq,Fin.snoc_last] using hk))
          · intro hk
            exact (oldIndices_cast _ _).mpr (by simpa only [Set.mem_ofPred_eq,Fin.snoc_castSucc] using hk)
        exact ⟨R,hR,hC,(hRa.append_ignore R z t).mono R hsub⟩
  · push Not at hn
    obtain ⟨t,ht⟩ := var_exists_far b hG (hV.mono h₂) hfar
    refine ⟨t,fun j => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last,Fin.snoc_last]
      let P := Patch.empty (dirAnchor z) (dirAnchor t)
      have hC : ∀ k : Fin (n+1), varClose r z (Fin.snoc (α := fun _ : Fin (n+1) => VarVertex F) a z k) ↔ varClose r t (Fin.snoc (α := fun _ : Fin (n+1) => VarVertex G) b t k) := by
        intro k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · simp only [Fin.snoc_last]
          exact iff_of_true (varClose_refl _ _) (varClose_refl _ _)
        · simp only [Fin.snoc_castSucc]
          exact iff_of_false (fun hk => hn k (varClose_symm hk)) (fun hk => ht k (varClose_symm hk))
      have hsub : {k | varClose r z (Fin.snoc (α := fun _ : Fin (n+1) => VarVertex F) a z k)}⊆({Fin.last n} : Set (Fin (n+1))) := by
        intro k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · simp
        · intro hk
          exact False.elim (hn k (varClose_symm (by simpa only [Set.mem_ofPred_eq,Fin.snoc_castSucc] using hk)))
      exact ⟨P,by change 0≤B+r; omega,hC,(singleton_aligned z t (a:=a) (b:=b)).mono P hsub⟩
    · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
      obtain ⟨P,hP,hPc,hPa⟩ := hsmall j
      have hC : ∀ k : Fin (n+1), varClose r (a j) (Fin.snoc (α := fun _ : Fin (n+1) => VarVertex F) a z k) ↔ varClose r (b j) (Fin.snoc (α := fun _ : Fin (n+1) => VarVertex G) b t k) := by
        intro k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · simp only [Fin.snoc_last]
          exact iff_of_false (hn j) (ht j)
        · simpa only [Fin.snoc_castSucc] using hPc k
      have hsub : {k | varClose r (a j) (Fin.snoc (α := fun _ : Fin (n+1) => VarVertex F) a z k)}⊆oldIndices {k | varClose r (a j) (a k)} := by
        intro k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · intro hk
          exact False.elim (hn j (by simpa only [Set.mem_ofPred_eq,Fin.snoc_last] using hk))
        · intro hk; exact (oldIndices_cast _ _).mpr (by simpa only [Set.mem_ofPred_eq,Fin.snoc_castSucc] using hk)
      exact ⟨P,hP,hC,(hPa.append_ignore P z t).mono P hsub⟩

end VarGood

/-- Match atomic formulas and allow k further moves. -/
def VarBF : (k : ℕ) → {n : ℕ} → (Fin n→VarVertex F) → (Fin n→VarVertex G) → Prop
  | 0,_,a,b => (∀ i j, a i=a j ↔ b i=b j) ∧
      (∀ i j, (varHamming F).Adj (a i) (a j) ↔ (varHamming G).Adj (b i) (b j))
  | k+1,_,a,b =>
      ((∀ i j, a i=a j ↔ b i=b j) ∧
        (∀ i j, (varHamming F).Adj (a i) (a j) ↔ (varHamming G).Adj (b i) (b j))) ∧
      (∀ z, ∃ t, VarBF k (Fin.snoc a z) (Fin.snoc b t)) ∧
      (∀ t, ∃ z, VarBF k (Fin.snoc a z) (Fin.snoc b t))

theorem VarBF.atomic {k n : ℕ} {a : Fin n→VarVertex F} {b : Fin n→VarVertex G}
    (h : VarBF k a b) :
    (∀ i j, a i=a j ↔ b i=b j) ∧
      (∀ i j, (varHamming F).Adj (a i) (a j) ↔ (varHamming G).Adj (b i) (b j)) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem VarGood.bf [Nonempty F.dirs.C] [Nonempty G.dirs.C]
    [Nonempty F.dirs.D] [Nonempty G.dirs.D]
    {k n B : ℕ} {a : Fin n→VarVertex F} {b : Fin n→VarVertex G}
    (h : VarGood (3^k) B a b)
    (hF : Enough F.dirs (Needed n B k)) (hG : Enough G.dirs (Needed n B k))
    (hVF : EnoughValues F (n+k+2)) (hVG : EnoughValues G (n+k+2)) :
    VarBF k a b := by
  induction k generalizing n B with
  | zero => exact h.atomic (by simp)
  | succ k ih =>
    have hR : VarGood (3*(3^k)) B a b := by simpa only [pow_succ,Nat.mul_comm] using h
    have hcap : B+3^k≤Needed n B (k+1) := le_max_left _ _
    have hfar : n*(3^k+1)≤Needed n B (k+1) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hnext : Needed (n+1) (B+3^k) k≤Needed n B (k+1) :=
      (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨h.atomic (Nat.one_le_pow _ _ (by decide)),?_,?_⟩
    · intro z
      obtain ⟨t,ht⟩ := hR.extend hG hVG hcap hfar (by omega) (by omega) z
      exact ⟨t,ih ht (hF.mono hnext) (hG.mono hnext) (hVF.mono (by omega)) (hVG.mono (by omega))⟩
    · intro t
      obtain ⟨z,hz⟩ := hR.symm.extend hF hVF hcap hfar (by omega) (by omega) t
      exact ⟨z,ih hz.symm (hF.mono hnext) (hG.mono hnext) (hVF.mono (by omega)) (hVG.mono (by omega))⟩

def VarRealizes (F : VariableFrame.{u,v,w}) {n : ℕ} (φ : GFormula n) (a : Fin n→VarVertex F) : Prop :=
  @BoundedFormula.Realize Language.graph _ (varHamming F).structure Empty n φ Empty.elim a

theorem VarBF.realize_iff {n k : ℕ} {a : Fin n→VarVertex F} {b : Fin n→VarVertex G}
    (h : VarBF k a b) (φ : GFormula n) (hr : qRank φ≤k) :
    VarRealizes F φ a ↔ VarRealizes G φ b := by
  induction φ generalizing k with
  | falsum => rfl
  | equal t₁ t₂ =>
    obtain ⟨i,rfl⟩ := graph_term_variable t₁
    obtain ⟨j,rfl⟩ := graph_term_variable t₂
    exact h.atomic.1 i j
  | rel R ts =>
    let _ : Language.graph.Structure (VarVertex F) := (varHamming F).structure
    let _ : Language.graph.Structure (VarVertex G) := (varHamming G).structure
    cases R
    obtain ⟨i,hi⟩ := graph_term_variable (ts 0)
    obtain ⟨j,hj⟩ := graph_term_variable (ts 1)
    change (varHamming F).Adj ((ts 0).realize (Sum.elim Empty.elim a)) ((ts 1).realize (Sum.elim Empty.elim a)) ↔
      (varHamming G).Adj ((ts 0).realize (Sum.elim Empty.elim b)) ((ts 1).realize (Sum.elim Empty.elim b))
    rw [hi,hj]
    exact h.atomic.2 i j
  | imp φ ψ ih₁ ih₂ =>
    have h₁ : qRank φ≤k := (le_max_left _ _).trans hr
    have h₂ : qRank ψ≤k := (le_max_right _ _).trans hr
    exact (ih₁ h h₁).imp (ih₂ h h₂)
  | all φ ih =>
    cases k with
    | zero => have h' := hr; simp [qRank] at h'
    | succ k =>
      change (∀ z : VarVertex F, VarRealizes F φ (Fin.snoc a z)) ↔
        (∀ t : VarVertex G, VarRealizes G φ (Fin.snoc b t))
      have hh : qRank φ≤k := Nat.le_of_succ_le_succ hr
      constructor
      · intro ha t
        obtain ⟨z,hz⟩ := h.2.2 t
        exact (ih hz hh).mp (ha z)
      · intro hb z
        obtain ⟨t,ht⟩ := h.2.1 z
        exact (ih ht hh).mpr (hb t)

theorem var_sentence_equiv [Nonempty F.dirs.C] [Nonempty G.dirs.C]
    [Nonempty F.dirs.D] [Nonempty G.dirs.D]
    (φ : Language.graph.Sentence)
    (hF : Enough F.dirs (Needed 0 0 (qRank φ))) (hG : Enough G.dirs (Needed 0 0 (qRank φ)))
    (hVF : EnoughValues F (qRank φ+2)) (hVG : EnoughValues G (qRank φ+2)) :
    @Sentence.Realize Language.graph _ (varHamming F).structure φ ↔
      @Sentence.Realize Language.graph _ (varHamming G).structure φ := by
  have h : VarGood (3^qRank φ) 0 (Fin.elim0 : Fin 0→VarVertex F) (Fin.elim0 : Fin 0→VarVertex G) :=
    fun i => Fin.elim0 i
  have he := (h.bf hF hG (by simpa using hVF) (by simpa using hVG)).realize_iff φ le_rfl
  unfold Sentence.Realize Formula.Realize VarRealizes at *
  rwa [show (default : Empty→VarVertex F)=Empty.elim from Subsingleton.elim _ _,
    show (default : Fin 0→VarVertex F)=Fin.elim0 from Subsingleton.elim _ _,
    show (default : Empty→VarVertex G)=Empty.elim from Subsingleton.elim _ _,
    show (default : Fin 0→VarVertex G)=Fin.elim0 from Subsingleton.elim _ _]

#print axioms VarBF.realize_iff
#print axioms VarGood.extend
end
end HammingLimit
