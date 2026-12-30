import KimTreeRank
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.ModelTheory.Types

/-! Kim Q8.12 infrastructure: arbitrarily deep finite binary trees for a
single genuine first-order formula force too many types at every infinite
cardinal. All compactness expansions are actual Mathlib theories. -/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open scoped Cardinal
namespace KimTreeInstability
universe u v w
variable {X : Type u} {Y : Type v}

abbrev Node (B : Type w) [Preorder B] := Σ t : B, (Set.Iio t → Bool)
abbrev Branch (B : Type w) := B → Bool

def Prefix {B : Type w} [Preorder B] (s : Node B) (b : Branch B) : Prop :=
  ∀ j : Set.Iio s.1, s.2 j = b j.val

/-- Finite-depth rank gives simultaneous assignments on a finite set of
levels of a possibly enormous well-order. Branches and nodes need not be
chosen injectively; only genuine prefix requirements matter. -/
theorem finite_assignment {B : Type w} [LinearOrder B] [Nonempty Y]
    (φ : X → Y → Prop) {D : Finset B} {S : Set X}
    (h : TreeRank φ D.card S) :
    ∃ a : Branch B → X, ∃ c : Node B → Y,
      (∀ b, a b ∈ S) ∧
      ∀ (s : Node B) (b : Branch B), s.1 ∈ D → Prefix s b →
        (φ (a b) (c s) ↔ b s.1 = true) := by
  classical
  obtain ⟨q⟩ : Nonempty Y := inferInstance
  let recProof (n : ℕ) (ih : ∀ m < n, ∀ D : Finset B, D.card = m → ∀ S : Set X,
      TreeRank φ m S →
      ∃ a : Branch B → X, ∃ c : Node B → Y, (∀ b, a b ∈ S) ∧
        ∀ (s : Node B) (b : Branch B), s.1 ∈ D → Prefix s b →
          (φ (a b) (c s) ↔ b s.1 = true))
      (D : Finset B) (hd : D.card = n) (S : Set X) (h : TreeRank φ n S) :
      ∃ a : Branch B → X, ∃ c : Node B → Y, (∀ b, a b ∈ S) ∧
        ∀ (s : Node B) (b : Branch B), s.1 ∈ D → Prefix s b →
          (φ (a b) (c s) ↔ b s.1 = true) := by
    cases n with
    | zero =>
      have he : D = ∅ := Finset.card_eq_zero.mp hd
      obtain ⟨x,hx⟩ := h
      exact ⟨fun _ => x,fun _ => q,fun _ => hx,fun s _ hs => (by simp [he] at hs : False).elim⟩
    | succ n =>
      have ne : D.Nonempty := Finset.card_pos.mp (by omega)
      let t := D.min' ne
      have ht : t ∈ D := D.min'_mem ne
      let E := D.erase t
      have hE : E.card = n := by
        simp only [E,Finset.card_erase_of_mem ht,hd]
        omega
      obtain ⟨y,hl,hr⟩ := h
      obtain ⟨a₁,c₁,hm₁,hc₁⟩ := ih n (Nat.lt_succ_self _) E hE _ hl
      obtain ⟨a₀,c₀,hm₀,hc₀⟩ := ih n (Nat.lt_succ_self _) E hE _ hr
      let a : Branch B → X := fun b => if b t = true then a₁ b else a₀ b
      let c : Node B → Y := fun s => if hts : t < s.1 then
        if s.2 ⟨t,hts⟩ = true then c₁ s else c₀ s else y
      refine ⟨a,c,fun b => ?_,fun s b hs hp => ?_⟩
      · by_cases hbt : b t = true
        · simpa [a,hbt] using (hm₁ b).1
        · simpa [a,hbt] using (hm₀ b).1
      · by_cases heq : s.1 = t
        · have hnot : ¬t < s.1 := heq ▸ lt_irrefl t
          by_cases hbt : b t = true
          · simpa [a,c,hnot,heq,hbt] using (hm₁ b).2
          · simp [a,c,heq,hbt,(hm₀ b).2]
        · have hlt : t < s.1 := lt_of_le_of_ne (D.min'_le _ hs) (Ne.symm heq)
          have hmem : s.1 ∈ E := Finset.mem_erase.mpr ⟨heq,hs⟩
          have hb := hp ⟨t,hlt⟩
          by_cases hbt : b t = true
          · simpa [a,c,hlt,hb,hbt] using hc₁ s b hmem hp
          · simpa [a,c,hlt,hb,hbt] using hc₀ s b hmem hp
  exact Nat.strongRecOn (motive := fun n =>
    ∀ D : Finset B, D.card = n → ∀ S : Set X, TreeRank φ n S →
      ∃ a : Branch B → X, ∃ c : Node B → Y, (∀ b, a b ∈ S) ∧
        ∀ (s : Node B) (b : Branch B), s.1 ∈ D → Prefix s b →
          (φ (a b) (c s) ↔ b s.1 = true)) D.card recProof D rfl S h

section CompactTree
variable {L : Language.{0,0}} {α β : Type} {M : Type u} [L.Structure M] [Nonempty M]

abbrev Sem (φ : L.Formula (α ⊕ β)) (a : α → M) (b : β → M) :=
  φ.Realize (Sum.elim a b)

abbrev Constants (B : Type v) [Preorder B] (α β : Type) :=
  (Branch B × α) ⊕ (Node B × β)

abbrev Request (B : Type v) [Preorder B] :=
  {p : Branch B × Node B // Prefix p.2 p.1}

noncomputable def ask {B : Type v} [Preorder B] (φ : L.Formula (α ⊕ β))
    (p : Request B) : (L[[Constants B α β]]).Sentence :=
  let ψ := φ.relabel (Sum.map (fun i => (p.val.1,i)) (fun j => (p.val.2,j)))
  Formula.equivSentence (if p.val.1 p.val.2.1 = true then ψ else ψ.not)

omit [Nonempty M] in
theorem ask_read {B : Type v} [Preorder B] (φ : L.Formula (α ⊕ β))
    [L[[Constants B α β]].Structure M] [(L.lhomWithConstants (Constants B α β)).IsExpansionOn M]
    (p : Request B) :
    M ⊨ ask φ p ↔
      (Sem φ (fun i => (L.con (Sum.inl (p.val.1,i) : Constants B α β) : M))
        (fun j => (L.con (Sum.inr (p.val.2,j) : Constants B α β) : M)) ↔ p.val.1 p.val.2.1 = true) := by
  -- Explicit parentheses matter: the sentence asserts a biconditional.
  simp only [ask,Formula.realize_equivSentence]
  have he : (fun x : α ⊕ β => (L.con (Sum.map (fun i => (p.val.1,i)) (fun j => (p.val.2,j)) x) : M)) =
      Sum.elim (fun i => (L.con (Sum.inl (p.val.1,i) : Constants B α β) : M))
        (fun j => (L.con (Sum.inr (p.val.2,j) : Constants B α β) : M)) := by
    funext x; cases x <;> rfl
  by_cases h : p.val.1 p.val.2.1 = true
  · simp [h,Formula.realize_relabel,Sem,Function.comp_def,he]
  · simp [h,Formula.realize_relabel,Sem,Function.comp_def,he]

theorem finite_levels {B : Type v} [Preorder B] [DecidableEq B]
    (φ : L.Formula (α ⊕ β)) (T : L.Theory)
    (F : Finset (L[[Constants B α β]].Sentence))
    (hF : (F : Set _) ⊆ (L.lhomWithConstants (Constants B α β)).onTheory T ∪ Set.range (ask (B := B) φ)) :
    ∃ D : Finset B, ∀ s ∈ F, s ∈ (L.lhomWithConstants (Constants B α β)).onTheory T ∨
      ∃ p : Request B, p.val.2.1 ∈ D ∧ ask φ p = s := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨∅,by simp⟩
  | @insert s F hs ih =>
    obtain ⟨D,hD⟩ := ih (fun s hs => hF (Finset.mem_insert_of_mem hs))
    rcases hF (Finset.mem_insert_self s F) with hb | ⟨p,hp⟩
    · exact ⟨D,fun t ht => (Finset.mem_insert.mp ht).elim
        (fun e => Or.inl (e.symm ▸ hb)) (hD t)⟩
    · refine ⟨insert p.val.2.1 D,fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Or.inr ⟨p,Finset.mem_insert_self _ _,hp⟩
      · exact (hD t ht).elim Or.inl (fun ⟨q,hq,heq⟩ => Or.inr ⟨q,Finset.mem_insert_of_mem hq,heq⟩)

theorem compact_tree (T : L.Theory) [M ⊨ T]
    (φ : L.Formula (α ⊕ β)) (h : ∀ k, TreeRank (Sem φ (M := M)) k Set.univ)
    (B : Type v) [LinearOrder B] :
    ∃ N : T.ModelType.{0,0,v}, ∃ a : Branch B → α → N,
      ∃ c : Node B → β → N, ∀ (s : Node B) (b : Branch B),
        Prefix s b → (Sem φ (a b) (c s) ↔ b s.1 = true) := by
  classical
  let C := Constants B α β
  let S : (L[[C]]).Theory := (L.lhomWithConstants C).onTheory T ∪ Set.range (ask (B := B) φ)
  have fs : S.IsFinitelySatisfiable := by
    intro F hF
    obtain ⟨D,hD⟩ := finite_levels φ T F hF
    obtain ⟨a,c,_,hassign⟩ := finite_assignment (Sem φ (M := M)) (D := D) (h D.card)
    let v : C → M := Sum.elim (fun p => a p.1 p.2) (fun p => c p.1 p.2)
    let := constantsOn.structure v
    let := Language.withConstantsStructure (L := L) (M := M) C
    let : M ⊨ (L.lhomWithConstants C).onTheory T := (LHom.onTheory_model (L.lhomWithConstants C) T).mpr inferInstance
    have hM : M ⊨ (F : (L[[C]]).Theory) := by
      constructor
      intro s hs
      rcases hD s hs with hb | ⟨p,hp,e⟩
      · exact Theory.realize_sentence_of_mem ((L.lhomWithConstants C).onTheory T) hb
      · subst s
        apply (ask_read φ p).mpr
        -- evaluate the actual interpretations of the constant symbols
        change Sem φ (a p.val.1) (c p.val.2) ↔ p.val.1 p.val.2.1 = true
        exact hassign p.val.2 p.val.1 hp p.property
    exact Theory.Model.isSatisfiable M
  obtain ⟨Q⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr fs
  let Q₀ := Q.subtheoryModel (Set.subset_union_left : (L.lhomWithConstants C).onTheory T ⊆ S)
  let : L.Structure Q := (L.lhomWithConstants C).reduct Q
  let N := Q₀.reduct (L.lhomWithConstants C)
  let a : Branch B → α → N := fun b i => (L.con (Sum.inl (b,i) : C) : Q)
  let c : Node B → β → N := fun s j => (L.con (Sum.inr (s,j) : C) : Q)
  refine ⟨N,a,c,fun s b hp => ?_⟩
  have hreq : Q ⊨ ask φ (⟨(b,s),hp⟩ : Request B) :=
    Theory.realize_sentence_of_mem S (Or.inr ⟨_,rfl⟩ : ask φ (⟨(b,s),hp⟩ : Request B) ∈ S)
  exact (ask_read (M := Q) φ _).mp hreq

end CompactTree

/-- At any infinite cardinal K, choose a least θ with 2^θ>K.
All proper levels of the full θ-binary tree have at most K nodes. -/
theorem small_tree_many_branches (K : Cardinal.{v}) (hK : ℵ₀ ≤ K) :
    ∃ (B : Type v) (_ : LinearOrder B) (_ : WellFoundedLT B),
      # (Node B) ≤ K ∧ K < #(Branch B) := by
  classical
  let S : Set Cardinal.{v} := {c | K < 2^c}
  have ne : S.Nonempty := ⟨K,Cardinal.cantor K⟩
  let c := wellFounded_lt.min S ne
  have hc : K < 2^c := wellFounded_lt.min_mem S ne
  have hcK : c ≤ K := le_of_not_gt (fun h => (wellFounded_lt.not_lt_min S (Cardinal.cantor K : K ∈ S)) h)
  have least : ∀ t < c, 2^t ≤ K := by
    intro t ht
    exact le_of_not_gt (fun he => (wellFounded_lt.not_lt_min S (show t ∈ S from he)) ht)
  let B := c.ord.ToType
  refine ⟨B,inferInstance,inferInstance,?_,?_⟩
  · have hf (t : B) : #(Set.Iio t → Bool) ≤ K := by
      rw [Cardinal.mk_arrow,Cardinal.mk_bool,Cardinal.lift_two,Cardinal.lift_uzero]
      apply least
      have hh : (#B).ord = Ordinal.type (· < · : B → B → Prop) := by simp [B]
      have ht := Cardinal.mk_Iio_lt t hh
      simpa [B] using ht
    calc
      #(Node B) = Cardinal.sum (fun t : B => #(Set.Iio t → Bool)) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : B => K) := Cardinal.sum_le_sum _ _ hf
      _ = #B * K := Cardinal.sum_const' B K
      _ ≤ K := Cardinal.mul_le_of_le hK (by simpa [B] using hcK) le_rfl
  · simpa [Branch,Cardinal.mk_arrow,Cardinal.mk_bool,B] using hc

/-- Distinct branches have distinct types: take the first differing bit.
No assumption that the labeling of nodes is injective is used. -/
theorem first_difference {B : Type v} [LinearOrder B] [WellFoundedLT B]
    {b b' : Branch B} (h : b ≠ b') :
    ∃ s : Node B, Prefix s b ∧ Prefix s b' ∧ b s.1 ≠ b' s.1 := by
  classical
  have nz : ∃ i, b i ≠ b' i := by
    by_contra! hh; exact h (funext hh)
  let D : Set B := {i | b i ≠ b' i}
  have hD : D.Nonempty := nz
  let s := wellFounded_lt.min D hD
  have hs : s ∈ D := wellFounded_lt.min_mem D hD
  have lower : ∀ t < s, b t = b' t := by
    intro t ht
    by_contra hn
    exact wellFounded_lt.not_lt_min D (show t ∈ D from hn) ht
  exact ⟨⟨s,fun i => b i⟩,fun _ => rfl,fun i => lower i i.property,hs⟩

section CardinalStability
variable {L : Language.{0,0}} {α β : Type} [Finite α] [Finite β]
variable {M : Type u} [L.Structure M] [Nonempty M]

/-- The actual elementary diagram of N with each element of A named,
in the ordinary language expansion by constants. -/
noncomputable def namedTheory (T : L.Theory) (N : T.ModelType.{0,0,v}) (A : Set N) :
    (L[[A]]).Theory :=
  letI := constantsOn.structure (Subtype.val : A → N)
  (L[[A]]).completeTheory N

/-- The standard cardinal type bound defining stability at κ: in every
model of the theory, every parameter set of size at most κ has at most κ
complete types in any finite tuple of variables. The CompleteType here
is Mathlib's maximally consistent type, not just a relation-valued proxy. -/
def StableAt (T : L.Theory) (K : Cardinal.{v}) : Prop :=
  ∀ (N : T.ModelType.{0,0,v}) (A : Set N), #A ≤ K →
    ∀ (δ : Type) [Finite δ], #(Theory.CompleteType (namedTheory T N A) δ) ≤ K

/-- Failure of every standard infinite-cardinal stability bound. -/
theorem tree_unstable (T : L.Theory) [M ⊨ T]
    (φ : L.Formula (α ⊕ β)) (h : ∀ k, TreeRank (Sem φ (M := M)) k Set.univ)
    (K : Cardinal.{v}) (hK : ℵ₀ ≤ K) : ¬StableAt T K := by
  classical
  intro stable
  obtain ⟨B,iB,wB,hnode,hbranch⟩ := small_tree_many_branches K hK
  let := iB
  let := wB
  obtain ⟨N,a,c,hreal⟩ := compact_tree T φ h B
  let A : Set N := Set.range (fun p : Node B × β => c p.1 p.2)
  have hp : #(Node B × β) ≤ K := by
    rw [Cardinal.mk_prod]
    apply Cardinal.mul_le_of_le hK
    · simpa using hnode
    · exact (by simp : Cardinal.lift.{v} #β ≤ ℵ₀).trans hK
  have hA : #A ≤ K := Cardinal.mk_range_le.trans hp
  let S := namedTheory T N A
  let := constantsOn.structure (Subtype.val : A → N)
  let := Language.withConstantsStructure (L := L) (M := N) A
  let : N ⊨ S := Language.model_completeTheory
  let p : Branch B → Theory.CompleteType S α := fun b => S.typeOf (a b)
  have test (s : Node B) : ∃ χ : (L[[A]]).Formula α, ∀ b, χ.Realize (a b) ↔ Sem φ (a b) (c s) := by
    let q : β → A := fun j => ⟨c s j,⟨(s,j),rfl⟩⟩
    let ψ : L.Formula (A ⊕ α) := φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ q))
    let χ : (L[[A]]).Formula α := BoundedFormula.constantsVarsEquiv.symm ψ
    refine ⟨χ,fun b => ?_⟩
    have hr := BoundedFormula.realize_constantsVarsEquiv (φ := χ) (v := a b) (xs := Fin.elim0)
    rw [show BoundedFormula.constantsVarsEquiv χ = ψ from Equiv.apply_symm_apply _ _] at hr
    have henv : (Sum.elim (fun i => (L.con i : N)) (a b)) ∘ (Sum.elim Sum.inr (Sum.inl ∘ q)) =
         Sum.elim (a b) (c s) := by
      funext z; cases z <;> rfl
    exact hr.symm.trans (by
      change ψ.Realize (Sum.elim (fun i => (L.con i : N)) (a b)) ↔ Sem φ (a b) (c s)
      change (φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ q))).Realize _ ↔ _
      rw [Formula.realize_relabel,henv])
  have inj : Function.Injective p := by
    intro b b' hh
    by_contra ne
    obtain ⟨s,hs,hs',hd⟩ := first_difference ne
    obtain ⟨χ,hχ⟩ := test s
    change S.typeOf (a b) = S.typeOf (a b') at hh
    have he : χ.Realize (a b) ↔ χ.Realize (a b') :=
      (Theory.CompleteType.formula_mem_typeOf (T := S) (v := a b) (φ := χ)).symm.trans
        (hh ▸ (Theory.CompleteType.formula_mem_typeOf (T := S) (v := a b') (φ := χ)))
    have heq : (b s.1 = true) ↔ (b' s.1 = true) :=
      (hreal s b hs).symm.trans ((hχ b).symm.trans (he.trans ((hχ b').trans (hreal s b' hs'))))
    exact hd (by cases hb : b s.1 <;> cases hb' : b' s.1 <;> simp_all)
  exact not_le_of_gt hbranch ((Cardinal.mk_le_of_injective inj).trans (stable N A hA α))

end CardinalStability

#print axioms small_tree_many_branches
#print axioms tree_unstable
#print axioms compact_tree
#print axioms finite_assignment
end KimTreeInstability
