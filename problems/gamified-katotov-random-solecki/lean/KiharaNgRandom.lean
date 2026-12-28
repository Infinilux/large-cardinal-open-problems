import KiharaNgGame

namespace KiharaNg
open Set
open Classical

/-- Extension property characterizing the Rado graph on a countably
infinite domain. Each finite adjacency pattern has a fresh realizer. -/
def Rado (G : SimpleGraph ℕ) : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ → Prop), ∃ v, v ∉ S ∧ ∀ u ∈ S, G.Adj v u ↔ p u

def RowPattern (G : SimpleGraph ℕ) (n : ℕ) (f : Fin n → ℕ) : Prop :=
  Function.Injective f ∧ ∀ i j : Fin n, i ≠ j →
    (G.Adj (f i) (f j) ↔ (Nat.unpair i.val).1 = (Nat.unpair j.val).1)

noncomputable def patternStep {G : SimpleGraph ℕ} (hG : Rado G) {n : ℕ}
    (f : Fin n → ℕ) (hf : RowPattern G n f) :
    {g : Fin (n+1) → ℕ // RowPattern G (n+1) g ∧ ∀ i, g i.castSucc = f i} := by
  classical
  let S := Finset.univ.image f
  let p := fun x => ∃ i : Fin n, f i=x ∧ (Nat.unpair i.val).1 = (Nat.unpair n).1
  let v := (hG S p).choose
  have hv : v ∉ S := (hG S p).choose_spec.1
  have hp : ∀ u∈S, G.Adj v u ↔ p u := (hG S p).choose_spec.2
  let g : Fin (n+1) → ℕ := Fin.lastCases (motive:=fun _ => ℕ) v f
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i',rfl⟩|rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j',rfl⟩|rfl
    · exact congrArg Fin.castSucc (hf.1 (by simpa [g] using hij))
    · have hm : f i' ∈ S := Finset.mem_image.mpr ⟨i',Finset.mem_univ _,rfl⟩
      have eq : f i' = v := by simpa [g] using hij
      exact (hv (eq ▸ hm)).elim
    · have hm : f j' ∈ S := Finset.mem_image.mpr ⟨j',Finset.mem_univ _,rfl⟩
      have eq : v = f j' := by simpa [g] using hij
      exact (hv (eq.symm ▸ hm)).elim
    · rfl
  · intro i j hneq
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i',rfl⟩|rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j',rfl⟩|rfl
    · simpa [g] using hf.2 i' j' (fun eq => hneq (congrArg Fin.castSucc eq))
    · have hm : f i' ∈ S := Finset.mem_image.mpr ⟨i',Finset.mem_univ _,rfl⟩
      change G.Adj (g i'.castSucc) (g (Fin.last n)) ↔ _
      simp only [g,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_castSucc,Fin.val_last]
      rw [G.adj_comm, hp _ hm]
      exact ⟨fun ⟨k,hk,h⟩ => hf.1 hk ▸ h,fun h => ⟨i',rfl,h⟩⟩
    · have hm : f j' ∈ S := Finset.mem_image.mpr ⟨j',Finset.mem_univ _,rfl⟩
      simp only [g,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_castSucc,Fin.val_last]
      rw [hp _ hm]
      exact ⟨fun ⟨k,hk,h⟩ => (hf.1 hk ▸ h).symm,fun h => ⟨j',rfl,h.symm⟩⟩
    · exact (hneq rfl).elim
  · intro i
    simp [g]

noncomputable def patterns {G : SimpleGraph ℕ} (hG : Rado G) :
    (n : ℕ) → {f : Fin n → ℕ // RowPattern G n f}
  | 0 => ⟨Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩⟩
  | n+1 =>
    let a := patterns hG n
    let b := patternStep hG a.val a.prop
    ⟨b.val,b.prop.1⟩

theorem patterns_succ {G : SimpleGraph ℕ} (hG : Rado G) (n : ℕ) (i : Fin n) :
    (patterns hG (n+1)).val i.castSucc = (patterns hG n).val i :=
  (patternStep hG (patterns hG n).val (patterns hG n).prop).prop.2 i

theorem patterns_coherent {G : SimpleGraph ℕ} (hG : Rado G) {n m : ℕ} (hnm : n≤m) (i : Fin n) :
    (patterns hG m).val (Fin.castLE hnm i) = (patterns hG n).val i := by
  induction m with
  | zero =>
      have eq : n=0 := by omega
      subst n; exact i.elim0
  | succ m ih =>
      by_cases eq : n=m+1
      · subst n; rfl
      · have hm : n≤m := by omega
        exact (patterns_succ hG m (Fin.castLE hm i)).trans (ih hm)

noncomputable def rowEmbedding {G : SimpleGraph ℕ} (hG : Rado G) (x : ℕ × ℕ) : ℕ :=
  (patterns hG (Nat.pair x.1 x.2+1)).val ⟨Nat.pair x.1 x.2,by omega⟩

theorem rowEmbedding_eq {G : SimpleGraph ℕ} (hG : Rado G) (x : ℕ×ℕ) (m : ℕ)
    (hx : Nat.pair x.1 x.2 < m) :
    rowEmbedding hG x = (patterns hG m).val ⟨Nat.pair x.1 x.2,hx⟩ := by
  exact (patterns_coherent hG (show Nat.pair x.1 x.2+1≤m from hx) ⟨_,by omega⟩).symm

theorem rowEmbedding_injective {G : SimpleGraph ℕ} (hG : Rado G) :
    Function.Injective (rowEmbedding hG) := by
  intro x y h
  let m := max (Nat.pair x.1 x.2) (Nat.pair y.1 y.2)+1
  have hx : Nat.pair x.1 x.2 < m := by simp [m]
  have hy : Nat.pair y.1 y.2 < m := by simp [m]
  rw [rowEmbedding_eq hG x m hx,rowEmbedding_eq hG y m hy] at h
  have eq := congrArg Fin.val ((patterns hG m).prop.1 h)
  apply Prod.ext
  · simpa using congrArg (fun n => (Nat.unpair n).1) eq
  · simpa using congrArg (fun n => (Nat.unpair n).2) eq

theorem rowEmbedding_adj {G : SimpleGraph ℕ} (hG : Rado G) {x y : ℕ×ℕ} (hne : x≠y) :
    G.Adj (rowEmbedding hG x) (rowEmbedding hG y) ↔ x.1=y.1 := by
  let m := max (Nat.pair x.1 x.2) (Nat.pair y.1 y.2)+1
  have hx : Nat.pair x.1 x.2 < m := by simp [m]
  have hy : Nat.pair y.1 y.2 < m := by simp [m]
  rw [rowEmbedding_eq hG x m hx,rowEmbedding_eq hG y m hy]
  have hne' : (⟨Nat.pair x.1 x.2,hx⟩ : Fin m) ≠ ⟨Nat.pair y.1 y.2,hy⟩ := by
    intro h
    apply hne
    simpa using congrArg (fun i : Fin m => Nat.unpair i.val) h
  simpa using (patterns hG m).prop.2 _ _ hne'

def Homogeneous (G : SimpleGraph ℕ) (A : Set ℕ) : Prop :=
  (∀ x∈A, ∀ y∈A, x≠y → G.Adj x y) ∨
  (∀ x∈A, ∀ y∈A, x≠y → ¬ G.Adj x y)

def RandomSmall (G : SimpleGraph ℕ) (A : Set ℕ) : Prop :=
  ∃ F : Finset (Set ℕ), (∀ C∈F, Homogeneous G C) ∧
    A ⊆ ⋃ C ∈ F, C

def RowSection (A : Set (ℕ×ℕ)) (i : ℕ) : Set ℕ := {j | (i,j)∈A}
def RowSmall (A : Set (ℕ×ℕ)) : Prop := {i | ¬ (RowSection A i).Finite}.Finite

theorem rowSmall_mono {A B : Set (ℕ×ℕ)} (h : A⊆B) (hB : RowSmall B) : RowSmall A :=
  hB.subset (fun _ hi hf => hi (hf.subset fun _ hj => h hj))

theorem rowSmall_union {A B : Set (ℕ×ℕ)} (hA : RowSmall A) (hB : RowSmall B) :
    RowSmall (A∪B) := by
  apply (hA.union hB).subset
  intro i hi
  by_contra hn
  have ha : (RowSection A i).Finite := Classical.byContradiction (fun ha => hn (Or.inl ha))
  have hb : (RowSection B i).Finite := Classical.byContradiction (fun hb => hn (Or.inr hb))
  exact hi (ha.union hb)

theorem rowSmall_finUnion {F : Finset (Set (ℕ×ℕ))} (hF : ∀ A∈F, RowSmall A) :
    RowSmall (⋃ A∈F,A) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [RowSmall,RowSection]
  | insert a F ha ih =>
      rw [Finset.set_biUnion_insert]
      exact rowSmall_union (hF a (Finset.mem_insert_self _ _)) (ih (fun A hA => hF A (Finset.mem_insert_of_mem hA)))

theorem rowSmall_homogeneous {G : SimpleGraph ℕ} (hG : Rado G) {A : Set ℕ}
    (hA : Homogeneous G A) : RowSmall (rowEmbedding hG ⁻¹' A) := by
  rcases hA with hA|hA
  · by_cases hnon : (rowEmbedding hG ⁻¹' A).Nonempty
    · obtain ⟨⟨i,j⟩,hij⟩ := hnon
      apply (Set.finite_singleton i).subset
      intro k hk
      by_contra hn
      have empty : RowSection (rowEmbedding hG ⁻¹' A) k = ∅ := by
        ext l
        simp only [RowSection,mem_ofPred_eq,mem_empty_iff_false,iff_false]
        intro hkl
        have ne : (i,j) ≠ (k,l) := fun eq => hn (congrArg Prod.fst eq).symm
        exact hn ((rowEmbedding_adj hG ne).mp (hA _ hij _ hkl (fun eq => ne (rowEmbedding_injective hG eq)))).symm
      exact hk (empty ▸ Set.finite_empty)
    · have he : rowEmbedding hG ⁻¹' A = ∅ := Set.not_nonempty_iff_eq_empty.mp hnon
      simp [he,RowSmall,RowSection]
  · have finite i : (RowSection (rowEmbedding hG ⁻¹' A) i).Finite := by
      apply Set.Subsingleton.finite
      intro j hj k hk
      by_contra hne
      have hne' : (i,j) ≠ (i,k) := fun eq => hne (congrArg Prod.snd eq)
      exact hA _ hj _ hk (fun eq => hne' (rowEmbedding_injective hG eq)) ((rowEmbedding_adj hG hne').mpr rfl)
    simp [RowSmall,finite]

theorem random_preimage_rowSmall {G : SimpleGraph ℕ} (hG : Rado G) {A : Set ℕ}
    (hA : RandomSmall G A) : RowSmall (rowEmbedding hG ⁻¹' A) := by
  obtain ⟨F,hF,hsub⟩ := hA
  classical
  let C := F.image (fun S => rowEmbedding hG ⁻¹' S)
  have hc := rowSmall_finUnion (F:=C) (fun B hB => by
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hB
    exact rowSmall_homogeneous hG (hF S hS))
  apply rowSmall_mono (B:=⋃ B∈C,B) _ hc
  intro p hp
  obtain ⟨S,hS,hpS⟩ := Set.mem_iUnion₂.mp (hsub hp)
  exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_image.mpr ⟨S,hS,rfl⟩,hpS⟩

noncomputable def randomIdeal (G : SimpleGraph ℕ) (hG : Rado G) : IdealOn ℕ where
  small := RandomSmall G
  finite := by
    intro A hA
    classical
    let F := hA.toFinset.image (fun i => ({i} : Set ℕ))
    refine ⟨F,?_,?_⟩
    · intro C hC
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hC
      exact Or.inl (by simp)
    · intro i hi
      exact Set.mem_iUnion₂.mpr ⟨{i},Finset.mem_image.mpr ⟨i,by simpa using hi,rfl⟩,by simp⟩
  mono := fun h hB => ⟨hB.choose,hB.choose_spec.1,h.trans hB.choose_spec.2⟩
  union := by
    classical
    rintro A B ⟨F,hF,hA⟩ ⟨K,hK,hB⟩
    refine ⟨F∪K,fun C hC => (Finset.mem_union.mp hC).elim (hF C) (hK C),?_⟩
    intro x hx
    rcases hx with hx|hx
    · obtain ⟨C,hC,hxC⟩ := Set.mem_iUnion₂.mp (hA hx)
      exact Set.mem_iUnion₂.mpr ⟨C,Finset.mem_union_left _ hC,hxC⟩
    · obtain ⟨C,hC,hxC⟩ := Set.mem_iUnion₂.mp (hB hx)
      exact Set.mem_iUnion₂.mpr ⟨C,Finset.mem_union_right _ hC,hxC⟩
  proper := by
    intro h
    have hbad := random_preimage_rowSmall hG h
    simp [RowSmall,RowSection,Set.infinite_univ] at hbad

end KiharaNg
