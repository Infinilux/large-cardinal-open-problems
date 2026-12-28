import UnboundedHammingBase

/-! Matching finite families in corresponding finite direction patches.
The only alphabet invariant is equality of values on marked points. -/
namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v w u' v' w'
variable {F : VariableFrame.{u,v,w}} {G : VariableFrame.{u',v',w'}}
variable {x : VarVertex F} {y : VarVertex G} (P : VarPatch x y)

def VarAligned {n : ℕ} (a : Fin n→VarVertex F) (b : Fin n→VarVertex G)
    (I : Set (Fin n)) : Prop :=
  (∀ j∈I, (a j).comp=x.comp ∧ (b j).comp=y.comp ∧
    varUnequal (a j) x⊆P.left ∧ varUnequal (b j) y⊆P.right) ∧
  ∀ j∈I, ∀ k∈I, ∀ d∈P.left,
      (a j).coord d=(a k).coord d ↔
        (b j).coord (P.toFun d)=(b k).coord (P.toFun d)

namespace VarAligned
variable {n : ℕ} {a : Fin n→VarVertex F} {b : Fin n→VarVertex G}
variable {I J : Set (Fin n)}

theorem mono (h : VarAligned P a b I) (hJI : J⊆I) : VarAligned P a b J :=
  ⟨fun j hj => h.1 j (hJI hj),
    fun j hj k hk d hd => h.2 j (hJI hj) k (hJI hk) d hd⟩

theorem symm (h : VarAligned P a b I) :
    VarAligned (P.symm : VarPatch y x) b a I := by
  refine ⟨fun j hj => ⟨(h.1 j hj).2.1,(h.1 j hj).1,(h.1 j hj).2.2.2,(h.1 j hj).2.2.1⟩,?_⟩
  intro j hj k hk d hd
  have h' := h.2 j hj k hk (P.invFun d) (P.right_inv d hd).1
  rw [(P.right_inv d hd).2] at h'
  exact h'.symm

theorem distance (h : VarAligned P a b I) {j k : Fin n} (hj : j∈I) (hk : k∈I) :
    varDist (a j) (a k)=varDist (b j) (b k) := by
  apply P.matched_card
  · have hs := varUnequal_triangle_subset (a j) x (a k)
    have he : varUnequal x (a k)=varUnequal (a k) x := by ext i; simp [ne_comm]
    rw [he] at hs
    exact hs.trans (Finset.union_subset (h.1 j hj).2.2.1 (h.1 k hk).2.2.1)
  · have hs := varUnequal_triangle_subset (b j) y (b k)
    have he : varUnequal y (b k)=varUnequal (b k) y := by ext i; simp [ne_comm]
    rw [he] at hs
    exact hs.trans (Finset.union_subset (h.1 j hj).2.2.2 (h.1 k hk).2.2.2)
  · intro d hd
    rw [mem_varUnequal,mem_varUnequal]
    exact not_congr (h.2 j hj k hk d hd)

theorem close_iff (h : VarAligned P a b I) {j k : Fin n} (hj : j∈I) (hk : k∈I) (r : ℕ) :
    varClose r (a j) (a k) ↔ varClose r (b j) (b k) := by
  have ha : (a j).comp=(a k).comp := (h.1 j hj).1.trans (h.1 k hk).1.symm
  have hb : (b j).comp=(b k).comp := (h.1 j hj).2.1.trans (h.1 k hk).2.1.symm
  simp [varClose,ha,hb,h.distance P hj hk]

/-- Enlarging the direction patch does not disturb previously matched
families: previously unrecorded directions were constant on each side. -/
theorem extendPatch (h : VarAligned P a b I) {Q : VarPatch x y} (he : P.Extends Q) :
    VarAligned Q a b I := by
  refine ⟨fun j hj => ⟨(h.1 j hj).1,(h.1 j hj).2.1,
    (h.1 j hj).2.2.1.trans he.1,(h.1 j hj).2.2.2.trans he.2.1⟩,?_⟩
  intro j hj k hk d hd
  by_cases hd' : d∈P.left
  · rw [he.2.2 d hd']
    exact h.2 j hj k hk d hd'
  · have he' : Q.toFun d∉P.right := by
      intro hmem
      let d' := P.invFun (Q.toFun d)
      have hd'₂ : d'∈P.left := (P.right_inv _ hmem).1
      have hQ : Q.toFun d'=Q.toFun d := (he.2.2 _ hd'₂).trans (P.right_inv _ hmem).2
      exact hd' (Q.injectiveOn (he.1 hd'₂) hd hQ ▸ hd'₂)
    have ha (l : Fin n) (hl : l∈I) : (a l).coord d=x.coord d := by
      by_contra hn
      exact hd' ((h.1 l hl).2.2.1 (mem_varUnequal.mpr hn))
    have hb (l : Fin n) (hl : l∈I) : (b l).coord (Q.toFun d)=y.coord (Q.toFun d) := by
      by_contra hn
      exact he' ((h.1 l hl).2.2.2 (mem_varUnequal.mpr hn))
    rw [ha j hj,ha k hk,hb j hj,hb k hk]
    exact iff_of_true rfl rfl

/-- Reanchor at any matched tuple member and restrict to any
subfamily of the already matched tuple. -/
theorem reanchor (h : VarAligned P a b I) {j : Fin n} (hj : j∈I) (hJI : J⊆I) :
    VarAligned (P.reanchor (h.1 j hj).1 (h.1 j hj).2.1) a b J := by
  refine ⟨fun k hk => ?_,?_⟩
  · have hk' := h.1 k (hJI hk)
    have hj' := h.1 j hj
    refine ⟨hk'.1.trans hj'.1.symm,hk'.2.1.trans hj'.2.1.symm,?_,?_⟩
    · have hs := varUnequal_triangle_subset (a k) x (a j)
      have he : varUnequal x (a j)=varUnequal (a j) x := by ext i; simp [ne_comm]
      rw [he] at hs
      exact hs.trans (Finset.union_subset hk'.2.2.1 hj'.2.2.1)
    · have hs := varUnequal_triangle_subset (b k) y (b j)
      have he : varUnequal y (b j)=varUnequal (b j) y := by ext i; simp [ne_comm]
      rw [he] at hs
      exact hs.trans (Finset.union_subset hk'.2.2.2 hj'.2.2.2)
  · exact fun k hk l hl d hd => h.2 k (hJI hk) l (hJI hl) d hd

end VarAligned

def appendIndices {n : ℕ} (I : Set (Fin n)) : Set (Fin (n+1)) :=
  {i | Fin.lastCases True (fun j => j∈I) i}

@[simp] theorem appendIndices_last {n : ℕ} (I : Set (Fin n)) :
    Fin.last n∈appendIndices I := by simp [appendIndices]

@[simp] theorem appendIndices_cast {n : ℕ} (I : Set (Fin n)) (j : Fin n) :
    j.castSucc∈appendIndices I ↔ j∈I := by simp [appendIndices]

def oldIndices {n : ℕ} (I : Set (Fin n)) : Set (Fin (n+1)) :=
  {i | Fin.lastCases False (fun j => j∈I) i}

@[simp] theorem oldIndices_last {n : ℕ} (I : Set (Fin n)) :
    Fin.last n∉oldIndices I := by simp [oldIndices]

@[simp] theorem oldIndices_cast {n : ℕ} (I : Set (Fin n)) (j : Fin n) :
    j.castSucc∈oldIndices I ↔ j∈I := by simp [oldIndices]

/-- Existing tuple pieces remain matched if a new, unmatched tuple
member is appended outside their index set. -/
theorem VarAligned.append_ignore {n : ℕ} {a : Fin n→VarVertex F} {b : Fin n→VarVertex G}
    {I : Set (Fin n)} (h : VarAligned P a b I) (z : VarVertex F) (t : VarVertex G) :
    VarAligned P (Fin.snoc a z) (Fin.snoc b t) (oldIndices I) := by
  refine ⟨fun j => ?_,fun j => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simpa using h.1 j
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · intro hj k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp
      · intro hk
        simpa only [oldIndices_cast,Fin.snoc_castSucc] using
          h.2 j ((oldIndices_cast I j).mp hj) k ((oldIndices_cast I k).mp hk)

/-- Match a new point whose changed directions are already present
in the patch. At each recorded direction, use a previously matched
symbol if it coincides with an old one; otherwise choose a fresh
symbol. The alphabets need not have the same cardinality. -/
theorem VarAligned.append_point {n N : ℕ} {a : Fin n→VarVertex F} {b : Fin n→VarVertex G}
    {I : Set (Fin n)} (h : VarAligned P a b I)
    (z : VarVertex F) (hc : z.comp=x.comp) (hz : varUnequal z x⊆P.left)
    (hG : EnoughValues G N) (hn : n<N) :
    ∃ t : VarVertex G, VarAligned P (Fin.snoc a z) (Fin.snoc b t) (appendIndices I) := by
  have hnew (e : G.dirs.D) (he : e∈P.right) :
      ∃ v : Option (G.alphabet e), ∀ j∈I,
        z.coord (P.invFun e)=(a j).coord (P.invFun e) ↔ v=(b j).coord e := by
    let d := P.invFun e
    have hd : d∈P.left := (P.right_inv e he).1
    have hde : P.toFun d=e := (P.right_inv e he).2
    by_cases hsome : ∃ j∈I, z.coord d=(a j).coord d
    · obtain ⟨j,hj,hzj⟩ := hsome
      refine ⟨(b j).coord e,fun k hk => ?_⟩
      have heq := h.2 j hj k hk d hd
      rw [hde] at heq
      exact hzj ▸ heq
    · let S := Finset.univ.image (fun j : Fin n => (b j).coord e)
      have hs : S.card<N := by
        have hl : S.card≤n := by
          exact Finset.card_image_le.trans_eq (by simp)
        omega
      obtain ⟨v,hv⟩ := hG e S hs
      exact ⟨v,fun j hj => ⟨fun he => False.elim (hsome ⟨j,hj,he⟩),
        fun he => False.elim (hv (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he.symm⟩))⟩⟩
  choose v hv using hnew
  let f (e : G.dirs.D) : Option (G.alphabet e) :=
    if he : e∈P.right then v e he else y.coord e
  let t : VarVertex G := varOnFinset y.comp (y.support∪P.right) f
    (fun e he => by
      by_cases hp : e∈P.right
      · exact Finset.mem_union_right _ hp
      · exact Finset.mem_union_left _ ((y.mem_support e).mpr (by simpa [f,hp] using he)))
    (fun e he => (Finset.mem_union.mp he).elim (y.valid e) (P.right_allowed e))
  have ht : varUnequal t y⊆P.right := by
    intro e he
    by_contra hn
    exact (mem_varUnequal.mp he) (by change f e=y.coord e; simp [f,hn])
  have hmatch (j : Fin n) (hj : j∈I) (d : F.dirs.D) (hd : d∈P.left) :
      z.coord d=(a j).coord d ↔ t.coord (P.toFun d)=(b j).coord (P.toFun d) := by
    have he := (P.left_inv d hd).1
    have h' := hv (P.toFun d) he j hj
    rw [(P.left_inv d hd).2] at h'
    change _ ↔ f (P.toFun d) = _
    simpa [f,he] using h'
  refine ⟨t,⟨fun j => ?_,fun j => ?_⟩⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _
      simpa only [Fin.snoc_last] using And.intro hc (And.intro (show t.comp=y.comp from rfl) (And.intro hz ht))
    · intro hj
      simpa only [Fin.snoc_castSucc] using h.1 j ((appendIndices_cast I j).mp hj)
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _ k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp
      · intro hk d hd
        simpa only [Fin.snoc_last,Fin.snoc_castSucc] using hmatch k ((appendIndices_cast I k).mp hk) d hd
    · intro hj k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · intro _ d hd
        simp only [Fin.snoc_last,Fin.snoc_castSucc]
        have hm := hmatch j ((appendIndices_cast I j).mp hj) d hd
        exact ⟨fun he => (hm.mp he.symm).symm,fun he => (hm.mpr he.symm).symm⟩
      · intro hk d hd
        simpa only [Fin.snoc_castSucc] using h.2 j ((appendIndices_cast I j).mp hj)
          k ((appendIndices_cast I k).mp hk) d hd

#print axioms VarAligned.append_point
#print axioms VarAligned.reanchor
end
end HammingLimit
