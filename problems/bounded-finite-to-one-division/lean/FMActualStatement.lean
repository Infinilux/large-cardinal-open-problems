import FMTransferScope

/-! Final statement using only the actual point sets, member pairs, and
full HS function graphs, independently of their external index types. -/
namespace FiniteDivision.FM
open Set

noncomputable def pointEquiv {n : ℕ} {α : Type} (code : α → Rank n)
    (inj : Function.Injective code) :
    α ≃ {x : Rank n // mem x (pointSet code)} :=
  Equiv.ofBijective (fun x => ⟨code x,⟨x,rfl⟩⟩)
    ⟨fun _ _ h => inj (congrArg Subtype.val h),fun ⟨_,⟨x,e⟩⟩ => ⟨x,Subtype.ext e⟩⟩

@[simp] theorem pointEquiv_val {n : ℕ} {α : Type} (code : α → Rank n)
    (inj : Function.Injective code) (a : α) : (pointEquiv code inj a).val=code a := rfl

def ActualFunctionGraph {n : ℕ} (D E : Rank (n+1)) (G : Rank (n+3)) : Prop :=
  (∃ s : Set (Rank (n+2)), G=node s) ∧
  (∀ p, mem p G → ∃ a b, mem a D ∧ mem b E ∧ p=pair a b) ∧
  ∀ a : {x : Rank n // mem x D}, ∃! b : {y : Rank n // mem y E}, mem (pair a.val b.val) G

theorem actual_function_iff {n : ℕ} {α β : Type} {ac : α → Rank n} {bc : β → Rank n}
    (ai : Function.Injective ac) (bi : Function.Injective bc) (G : Rank (n+3)) :
    ActualFunctionGraph (pointSet ac) (pointSet bc) G ↔ FunctionalGraph ac bc G := by
  constructor
  · rintro ⟨hs,hmem,func⟩
    refine ⟨hs,fun p hp => ?_,fun a => ?_⟩
    · obtain ⟨_,_,⟨a,rfl⟩,⟨b,rfl⟩,eq⟩ := hmem p hp
      exact ⟨a,b,eq⟩
    · obtain ⟨b,hb,hu⟩ := func (pointEquiv ac ai a)
      obtain ⟨b',rfl⟩ := (pointEquiv bc bi).surjective b
      exact ⟨b',hb,fun y hy => (pointEquiv bc bi).injective (hu (pointEquiv bc bi y) hy)⟩
  · rintro ⟨hs,hmem,func⟩
    refine ⟨hs,fun p hp => ?_,fun a => ?_⟩
    · obtain ⟨x,y,eq⟩ := hmem p hp
      exact ⟨ac x,bc y,⟨x,rfl⟩,⟨y,rfl⟩,eq⟩
    · obtain ⟨a',rfl⟩ := (pointEquiv ac ai).surjective a
      obtain ⟨b,hb,hu⟩ := func a'
      refine ⟨pointEquiv bc bi b,hb,fun y hy => ?_⟩
      obtain ⟨y',rfl⟩ := (pointEquiv bc bi).surjective y
      exact congrArg (pointEquiv bc bi) (hu y' hy)

def ActualAtMost {n : ℕ} (k : ℕ) (D E : Rank (n+1)) (G : Rank (n+3)) : Prop :=
  ∀ b : {y : Rank n // mem y E},
    ¬ ∃ a : Fin (k+1) ↪ {x : Rank n // mem x D}, ∀ i, mem (pair (a i).val b.val) G

def ActualExactly {n : ℕ} (k : ℕ) (D E : Rank (n+1)) (G : Rank (n+3)) : Prop :=
  ∀ b : {y : Rank n // mem y E},
    ∃ a : Fin k ↪ {x : Rank n // mem x D}, (∀ i, mem (pair (a i).val b.val) G) ∧
      ∀ x : {z : Rank n // mem z D}, mem (pair x.val b.val) G → ∃ i, a i=x

theorem actual_bound_iff {n : ℕ} {α β : Type} {ac : α → Rank n} {bc : β → Rank n}
    (ai : Function.Injective ac) (bi : Function.Injective bc) (G : Rank (n+3)) (k : ℕ) :
    ActualAtMost k (pointSet ac) (pointSet bc) G ↔ GraphAtMost k ac bc G := by
  constructor
  · intro h b ⟨e,he⟩
    exact h (pointEquiv bc bi b) ⟨e.trans (pointEquiv ac ai).toEmbedding,he⟩
  · intro h b ⟨e,he⟩
    obtain ⟨b',rfl⟩ := (pointEquiv bc bi).surjective b
    refine h b' ⟨e.trans (pointEquiv ac ai).symm.toEmbedding,fun i => ?_⟩
    have hx := he i
    have eq : (pointEquiv ac ai ((pointEquiv ac ai).symm (e i))) = e i :=
      (pointEquiv ac ai).apply_symm_apply _
    have eq' : ac ((pointEquiv ac ai).symm (e i)) = (e i).val := congrArg Subtype.val eq
    change mem (pair (ac ((pointEquiv ac ai).symm (e i))) (bc b')) G
    rw [eq']
    exact hx

theorem actual_exact {n : ℕ} {α β : Type} {ac : α → Rank n} {bc : β → Rank n}
    (ai : Function.Injective ac) (bi : Function.Injective bc) (G : Rank (n+3)) (k : ℕ)
    (h : GraphExactly k ac bc G) : ActualExactly k (pointSet ac) (pointSet bc) G := by
  intro b
  obtain ⟨b',rfl⟩ := (pointEquiv bc bi).surjective b
  obtain ⟨e,he,hcover⟩ := h b'
  refine ⟨e.trans (pointEquiv ac ai).toEmbedding,he,fun x hx => ?_⟩
  obtain ⟨x',rfl⟩ := (pointEquiv ac ai).surjective x
  obtain ⟨i,hi⟩ := hcover x' hx
  exact ⟨i,congrArg (pointEquiv ac ai) hi⟩

/-- This is exactly the finite-rank assertion of the counterexample in
the FM model: all quantifiers over points are actual members of the
indicated sets, and all graph candidates range over the full ambient
rank, restricted only by hereditary symmetry. -/
theorem question5_2_actual :
    FilterHS 3 Two ∧ FilterHS 3 Aset ∧ FilterHS 3 Bset ∧ FilterHS 5 A2set ∧ FilterHS 5 B2set ∧
    (∀ p : Rank 4, mem p A2set ↔ ∃ x y, mem x Two ∧ mem y Aset ∧ p=pair x y) ∧
    (∀ p : Rank 4, mem p B2set ↔ ∃ x y, mem x Two ∧ mem y Bset ∧ p=pair x y) ∧
    (∃ H : Rank 7, FilterHS 7 H ∧ ActualFunctionGraph A2set B2set H ∧
      ActualExactly 16 A2set B2set H ∧ ActualAtMost 16 A2set B2set H) ∧
    (∀ F : Rank 5, FilterHS 5 F → ActualFunctionGraph Aset Bset F →
      ¬ ActualAtMost 16 Aset Bset F) ∧
    (∃ F : Rank 5, FilterHS 5 F ∧ ActualFunctionGraph Aset Bset F ∧ ActualAtMost 17 Aset Bset F) := by
  obtain ⟨ht,ha,hb,ha2,hb2,hpa,hpb,⟨H,hH,hfun,he,hbound⟩,hn,⟨F,hF,hff,h17⟩⟩ :=
    question5_2_transfer_data
  exact ⟨ht,ha,hb,ha2,hb2,hpa,hpb,
    ⟨H,hH,(actual_function_iff a2Code_inj b2Code_inj H).mpr hfun,
      actual_exact a2Code_inj b2Code_inj H 16 he,(actual_bound_iff a2Code_inj b2Code_inj H 16).mpr hbound⟩,
    fun F hF hf h16 => hn F hF ((actual_function_iff aCode_inj bCode_inj F).mp hf)
      ((actual_bound_iff aCode_inj bCode_inj F 16).mp h16),
    ⟨F,hF,(actual_function_iff aCode_inj bCode_inj F).mpr hff,
      (actual_bound_iff aCode_inj bCode_inj F 17).mpr h17⟩⟩

#print axioms question5_2_actual
#print axioms actual_function_iff
#print axioms actual_bound_iff
#print axioms actual_exact

end FiniteDivision.FM
