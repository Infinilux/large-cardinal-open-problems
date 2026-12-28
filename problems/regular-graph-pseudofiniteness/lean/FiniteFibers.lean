import CorrespondenceTransport

/-! Finite fibers cannot use a copy of the regular action not already
named by the source tuple or parameters. Otherwise moving that entire
copy to any fresh natural-number index yields infinitely many witnesses.
-/
namespace GarciaRegular
open ActTerm
open scoped Classical
universe u v w
variable {G : Type u} [Group G] {P : Type v} [Fintype P] {F : Type w} [Fintype F]

def KeyInvariant (ρ : P → Point G) (C : Set (Tup G F n × Tup G F m)) : Prop :=
  ∀ x y x' y', key ρ (join x y)=key ρ (join x' y') → ((x,y)∈C ↔ (x',y')∈C)

def changeLabel (f : ℕ → ℕ) (z : Point G) : Point G := (z.1,f z.2)
def changeTuple (f : ℕ → ℕ) (x : Tup G F n) : Tup G F n := fun i => (changeLabel f (x i).1,(x i).2)

omit [Group G] [Fintype P] [Fintype F] in
lemma value_change (ρ : P → Point G) (f : ℕ → ℕ) (x : Tup G F n)
    (hf : ∀ p, f (ρ p).2=(ρ p).2) (u : Fin n ⊕ P) :
    value ρ (points (changeTuple f x)) u=changeLabel f (value ρ (points x) u) := by
  cases u with
  | inl i => rfl
  | inr p => exact Prod.ext rfl (hf p).symm

omit [Group G] [Fintype F] in
lemma all_label_mem (ρ : P → Point G) (x : Tup G F n) (u : Fin n ⊕ P) :
    (value ρ (points x) u).2∈varLabels (points x) ∪ paramLabels ρ := by
  cases u with
  | inl i => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  | inr p => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩)

omit [Fintype F] in
lemma key_change_eq (ρ : P → Point G) (f : ℕ → ℕ) (x : Tup G F n)
    (hf : ∀ p, f (ρ p).2=(ρ p).2)
    (inj : Set.InjOn f ↑(varLabels (points x) ∪ paramLabels ρ)) :
    key ρ (changeTuple f x)=key ρ x := by
  refine Prod.ext ?_ ?_
  · rfl
  · ext e
    simp only [key,completeType,Set.mem_ofPred_eq,eval,act,Prod.mk.injEq,value_change ρ f x hf,changeLabel]
    exact and_congr_right fun _ => ⟨fun h => inj (all_label_mem ρ x e.1.name) (all_label_mem ρ x e.2.name) h,
      congrArg f⟩

omit [Group G] [Fintype F] in
lemma labels_join (x : Tup G F n) (y : Tup G F m) :
    varLabels (points (join x y)) = varLabels (points x) ∪ varLabels (points y) := by
  ext z
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    revert hi
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> intro h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simpa [points] using h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simpa [points] using h⟩)
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨Fin.castAdd m i,Finset.mem_univ _,by simpa [points] using hi⟩
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨Fin.natAdd n i,Finset.mem_univ _,by simpa [points] using hi⟩

omit [Group G] [Fintype F] in
lemma join_change (f : ℕ → ℕ) (x : Tup G F n) (y : Tup G F m) :
    changeTuple f (join x y)=join (changeTuple f x) (changeTuple f y) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [changeTuple]

omit [Group G] [Fintype F] in
lemma tdim_join_of_represented (ρ : P → Point G) (x : Tup G F n) (y : Tup G F m)
    (h : ∀ j, (points y j).2 ∈ varLabels (points x) ∪ paramLabels ρ) :
    tdim ρ (join x y)=tdim ρ x := by
  unfold tdim dim freeLabels
  rw [labels_join]
  congr 1
  ext l
  constructor
  · intro hl
    obtain ⟨hm,hp⟩ := Finset.mem_sdiff.mp hl
    refine Finset.mem_sdiff.mpr ⟨?_,hp⟩
    rcases Finset.mem_union.mp hm with hleft|hright
    · exact hleft
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hright
      exact (Finset.mem_union.mp (h j)).elim id (fun hc => (hp hc).elim)
  · intro hl
    obtain ⟨hx,hp⟩ := Finset.mem_sdiff.mp hl
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx,hp⟩

/- The actual finiteness of a correspondence fiber implies a
representation of every target by translated source/parameter terms. -/
omit [Fintype F] in
theorem represented_of_finite (ρ : P → Point G) {C : Set (Tup G F n × Tup G F m)}
    (inv : KeyInvariant ρ C) (x : Tup G F n) (y : Tup G F m) (hy : (x,y)∈C)
    (finite : {y' : Tup G F m | (x,y')∈C}.Finite) :
    ∀ j, (points y j).2∈varLabels (points x) ∪ paramLabels ρ := by
  classical
  intro i
  by_contra hn
  let ℓ := (points y i).2
  let S := varLabels (points (join x y)) ∪ paramLabels ρ
  have freshInfinite : (↑S : Set ℕ)ᶜ.Infinite := S.finite_toSet.infinite_compl
  have hInf : Infinite {r : ℕ // r ∉ S} := freshInfinite.to_subtype
  let f (r : {r : ℕ // r ∉ S}) (z : ℕ) := if z=ℓ then r.val else z
  have hfp (r : {r : ℕ // r ∉ S}) (p : P) : f r (ρ p).2=(ρ p).2 := by
    have hne : (ρ p).2≠ℓ := fun e => hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,e⟩))
    simp [f,hne]
  have hfx (r : {r : ℕ // r ∉ S}) : changeTuple (f r) x=x := by
    funext j
    have hne : (x j).1.2≠ℓ := by
      intro e
      exact hn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩))
    simp [changeTuple,changeLabel,f,hne]
  have hinj (r : {r : ℕ // r ∉ S}) : Set.InjOn (f r) ↑S := by
    intro a ha b hb he
    change a∈S at ha
    change b∈S at hb
    by_cases h1 : a=ℓ <;> by_cases h2 : b=ℓ
    · exact h1.trans h2.symm
    · simp [f,h1,h2] at he
      exact (r.property (he.symm ▸ hb)).elim
    · simp [f,h1,h2] at he
      exact (r.property (he ▸ ha)).elim
    · simpa [f,h1,h2] using he
  have hm (r : {r : ℕ // r ∉ S}) : (x,changeTuple (f r) y)∈C := by
    have ek := key_change_eq ρ (f r) (join x y) (hfp r) (hinj r)
    rw [join_change,hfx] at ek
    exact (inv _ _ _ _ ek.symm).mp hy
  let em (r : {r : ℕ // r ∉ S}) : ↥{y' : Tup G F m | (x,y')∈C} := ⟨changeTuple (f r) y,hm r⟩
  have eminj : Function.Injective em := by
    intro r s h
    have he := congrArg (fun t : ↥{y' : Tup G F m | (x,y')∈C} => ((t.val i).1).2) h
    apply Subtype.ext
    simpa [em,changeTuple,changeLabel,f,ℓ,points] using he
  exact (Infinite.of_injective em eminj).not_finite finite.to_subtype

#print axioms represented_of_finite
end GarciaRegular
