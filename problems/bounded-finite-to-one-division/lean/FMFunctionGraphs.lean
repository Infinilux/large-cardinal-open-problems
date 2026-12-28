import FiniteRankFM
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fin.Embedding

namespace FiniteDivision.FM
open Set

/-- Every finite tuple of hereditarily symmetric objects has a finite
support, by the actual union of its finitely many supports. -/
theorem finiteNode_HS {n : ℕ} {s : Set (Rank n)} (hs : s.Finite)
    (h : ∀ x∈s, HS n x) : HS (n+1) (node s) := by
  classical
  let : Fintype s := hs.fintype
  choose S hS using fun x : s => hs_supported (h x.val x.property)
  let U : Finset Atom := Finset.univ.biUnion S
  have fixed (g : Move) (hg : Fixes g U) (x : s) : rankPerm g.atomPerm n x.val = x.val :=
    hS x g (fun a ha => hg a (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ x,ha⟩))
  refine ⟨⟨U,fun g hg => ?_⟩,h⟩
  rw [act_node]
  apply congrArg node
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact fixed g hg ⟨x,hx⟩ ▸ hx
  · intro hz
    exact ⟨z,hz,fixed g hg ⟨z,hz⟩⟩

theorem finiteTuple_HS {n : ℕ} {k : ℕ} (f : Fin k → Rank n) (hf : ∀ i, HS n (f i)) :
    HS (n+1) (node (Set.range f)) :=
  by
  apply finiteNode_HS (Set.finite_range f)
  intro x hx
  obtain ⟨i,hi⟩ := hx
  exact hi ▸ hf i

def pointSet {n : ℕ} {α : Type} (code : α → Rank n) : Rank (n+1) :=
  node (Set.range code)

theorem invariantPointSet {n : ℕ} {α : Type} (code : α → Rank n)
    (act : Move → α → α) (surj : ∀ g, Function.Surjective (act g))
    (equiv : ∀ g a, rankPerm g.atomPerm n (code a) = code (act g a))
    (hs : ∀ a, HS n (code a)) : HS (n+1) (pointSet code) := by
  change Symmetric (node (Set.range code)) ∧ (∀ x∈Set.range code, HS n x)
  refine ⟨⟨∅,fun g _ => ?_⟩,fun x hx => ?_⟩
  · rw [act_node]
    apply congrArg node
    ext p
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨act g a,(equiv g a).symm⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨b,hb⟩ := surj g a
      exact ⟨code b,⟨b,rfl⟩,(equiv g b).trans (congrArg code hb)⟩
  · obtain ⟨a,ha⟩ := hx
    exact ha ▸ hs a

def actA (g : Move) : A → A := g.onA
def actB (g : Move) : B → B := g.onB
def actA2 (g : Move) (a : Fin 2 × A) : Fin 2 × A := (a.1,g.onA a.2)
def actB2 (g : Move) (b : Fin 2 × B) : Fin 2 × B := (b.1,g.onB b.2)

theorem actA_surj (g : Move) : Function.Surjective (actA g) :=
  fun x => ⟨g.inv.onA x,g.onA_inv x⟩
theorem actB_surj (g : Move) : Function.Surjective (actB g) :=
  fun x => ⟨g.inv.onB x,g.onB_inv x⟩
theorem actA2_surj (g : Move) : Function.Surjective (actA2 g) := fun ⟨e,a⟩ =>
  ⟨(e,g.inv.onA a),Prod.ext rfl (g.onA_inv a)⟩
theorem actB2_surj (g : Move) : Function.Surjective (actB2 g) := fun ⟨e,b⟩ =>
  ⟨(e,g.inv.onB b),Prod.ext rfl (g.onB_inv b)⟩

def Aset : Rank 3 := pointSet aCode
def Bset : Rank 3 := pointSet bCode
def Two : Rank 3 := pointSet tag
def A2set : Rank 5 := pointSet a2Code
def B2set : Rank 5 := pointSet b2Code

theorem Aset_HS : HS 3 Aset :=
  invariantPointSet aCode actA actA_surj act_a aCode_HS
theorem Bset_HS : HS 3 Bset :=
  invariantPointSet bCode actB actB_surj act_b bCode_HS
theorem Two_HS : HS 3 Two := finiteTuple_HS tag tag_HS
theorem A2set_HS : HS 5 A2set :=
  invariantPointSet a2Code actA2 actA2_surj act_a2 a2Code_HS
theorem B2set_HS : HS 5 B2set :=
  invariantPointSet b2Code actB2 actB2_surj act_b2 b2Code_HS

theorem A_B_disjoint (x : Rank 2) : ¬ (mem x Aset ∧ mem x Bset) := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  have eq := atom_injective 2 (ha.trans hb.symm)
  change (Sum.inl a : Atom) = Sum.inr b at eq
  exact Sum.inl_ne_inr eq

/-- Exactly the Cartesian product, not an artificial replacement. -/
theorem A2_product (p : Rank 4) :
    mem p A2set ↔ ∃ x y, mem x Two ∧ mem y Aset ∧ p=pair x y := by
  constructor
  · rintro ⟨⟨e,a⟩,rfl⟩
    exact ⟨tag e,aCode a,⟨e,rfl⟩,⟨a,rfl⟩,rfl⟩
  · rintro ⟨x,y,⟨e,rfl⟩,⟨a,rfl⟩,rfl⟩
    exact ⟨(e,a),rfl⟩

theorem B2_product (p : Rank 4) :
    mem p B2set ↔ ∃ x y, mem x Two ∧ mem y Bset ∧ p=pair x y := by
  constructor
  · rintro ⟨⟨e,b⟩,rfl⟩
    exact ⟨tag e,bCode b,⟨e,rfl⟩,⟨b,rfl⟩,rfl⟩
  · rintro ⟨x,y,⟨e,rfl⟩,⟨b,rfl⟩,rfl⟩
    exact ⟨(e,b),rfl⟩

/-- Set-theoretic function graphs represented by genuine sets of
Kuratowski pairs. The object type is the complete ambient rank n+3. -/
def graph {n : ℕ} {α β : Type} (ac : α → Rank n) (bc : β → Rank n)
    (f : α → β) : Rank (n+3) :=
  node (Set.range fun a => pair (ac a) (bc (f a)))

def Rel {n : ℕ} {α β : Type} (ac : α → Rank n) (bc : β → Rank n)
    (G : Rank (n+3)) (a : α) (b : β) : Prop :=
  mem (pair (ac a) (bc b)) G

def FunctionalGraph {n : ℕ} {α β : Type} (ac : α → Rank n) (bc : β → Rank n)
    (G : Rank (n+3)) : Prop :=
  (∃ R : Set (Rank (n+2)), G=node R) ∧
  (∀ p, mem p G → ∃ a b, p=pair (ac a) (bc b)) ∧
  (∀ a, ∃! b, Rel ac bc G a b)

theorem graph_read {n : ℕ} {α β : Type} {ac : α → Rank n} {bc : β → Rank n}
    (ai : Function.Injective ac) (bi : Function.Injective bc)
    (f : α → β) (a : α) (b : β) : Rel ac bc (graph ac bc f) a b ↔ f a=b := by
  constructor
  · rintro ⟨x,hx⟩
    have ⟨e,e'⟩ := pair_inj hx
    exact (ai e ▸ bi e')
  · rintro rfl
    exact ⟨a,rfl⟩

theorem graph_functional {n : ℕ} {α β : Type} {ac : α → Rank n} {bc : β → Rank n}
    (ai : Function.Injective ac) (bi : Function.Injective bc) (f : α → β) :
    FunctionalGraph ac bc (graph ac bc f) := by
  refine ⟨⟨_,rfl⟩,fun p ⟨a,ha⟩ => ⟨a,f a,ha.symm⟩,fun a => ?_⟩
  exact ⟨f a,(graph_read ai bi f a (f a)).mpr rfl,fun b hb => ((graph_read ai bi f a b).mp hb).symm⟩

/-- Exhaustion of all possible set-theoretic graphs at the bounded rank:
there cannot be an additional internal function missed by considering
ambient functions and imposing hereditary symmetry. -/
theorem graph_decode {n : ℕ} {α β : Type} {ac : α → Rank n} {bc : β → Rank n}
    {G : Rank (n+3)} (h : FunctionalGraph ac bc G) :
    ∃ f : α → β, G=graph ac bc f := by
  classical
  obtain ⟨⟨R,rfl⟩,hR,func⟩ := h
  choose f hf huniq using func
  refine ⟨f,?_⟩
  apply congrArg node
  ext p
  constructor
  · intro hp
    obtain ⟨a,b,rfl⟩ := hR p hp
    exact ⟨a,congrArg (fun b' => pair (ac a) (bc b')) (huniq a b hp).symm⟩
  · rintro ⟨a,rfl⟩
    exact hf a

theorem graph_support_iff {n : ℕ} {α β : Type}
    {ac : α → Rank n} {bc : β → Rank n}
    (ai : Function.Injective ac) (bi : Function.Injective bc)
    (aAct : Move → α → α) (bAct : Move → β → β)
    (asurj : ∀ g, Function.Surjective (aAct g))
    (ae : ∀ g a, rankPerm g.atomPerm n (ac a) = ac (aAct g a))
    (be : ∀ g b, rankPerm g.atomPerm n (bc b) = bc (bAct g b))
    (f : α → β) (S : Finset Atom) :
    HasSupport (graph ac bc f) S ↔
      ∀ g, Fixes g S → ∀ a, f (aAct g a) = bAct g (f a) := by
  constructor
  · intro support g hg a
    have e := support g hg
    change node (rankPerm g.atomPerm (n+2) '' Set.range (fun a => pair (ac a) (bc (f a)))) =
      node (Set.range (fun a => pair (ac a) (bc (f a)))) at e
    have e' := node_injective e
    have hmem : pair (ac (aAct g a)) (bc (bAct g (f a))) ∈ Set.range (fun a => pair (ac a) (bc (f a))) := by
      rw [←e']
      exact ⟨pair (ac a) (bc (f a)),⟨a,rfl⟩,by rw [act_pair,ae,be]⟩
    exact (graph_read ai bi f (aAct g a) (bAct g (f a))).mp hmem
  · intro equiv g hg
    change node (rankPerm g.atomPerm (n+2) '' Set.range (fun a => pair (ac a) (bc (f a)))) =
      node (Set.range (fun a => pair (ac a) (bc (f a))))
    apply congrArg node
    ext p
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨aAct g a,by simp only [act_pair,ae,be,equiv g hg a]⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨a',rfl⟩ := asurj g a
      exact ⟨pair (ac a') (bc (f a')),⟨a',rfl⟩,by simp only [act_pair,ae,be,equiv g hg a']⟩

theorem graph_HS {n : ℕ} {α β : Type} {ac : α → Rank n} {bc : β → Rank n}
    {f : α → β} {S : Finset Atom} (hs : HasSupport (graph ac bc f) S)
    (ha : ∀ a, HS n (ac a)) (hb : ∀ b, HS n (bc b)) : HS (n+3) (graph ac bc f) := by
  change Symmetric (graph ac bc f) ∧ (∀ x∈Set.range (fun a => pair (ac a) (bc (f a))), HS (n+2) x)
  refine ⟨⟨S,hs⟩,fun x hx => ?_⟩
  obtain ⟨a,he⟩ := hx
  exact he ▸ pair_HS (ha a) (hb (f a))

/-- Bounded finite fibres expressed by a finite number of distinct
inverse images, and exact fibres by finite exhaustive lists. These
tests quantify over true internal elements (the image of the point
codes); finite tuples of them themselves are HS by finiteTuple_HS. -/
def GraphAtMost {n : ℕ} {α β : Type} (k : ℕ) (ac : α → Rank n)
    (bc : β → Rank n) (G : Rank (n+3)) : Prop :=
  ∀ b, ¬ ∃ a : Fin (k+1) ↪ α, ∀ i, Rel ac bc G (a i) b

def GraphExactly {n : ℕ} {α β : Type} (k : ℕ) (ac : α → Rank n)
    (bc : β → Rank n) (G : Rank (n+3)) : Prop :=
  ∀ b, ∃ a : Fin k ↪ α, (∀ i, Rel ac bc G (a i) b) ∧
    ∀ x, Rel ac bc G x b → ∃ i, a i=x

theorem small_of_no_large {α : Type} {k : ℕ} (h : ¬Nonempty (Fin (k+1) ↪ α)) :
    Nonempty (α ↪ Fin k) := by
  classical
  cases fintypeOrInfinite α with
  | inl ft =>
    let : Fintype α := ft
    by_cases le : Fintype.card α ≤ k
    · exact ⟨(Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb le)⟩
    · exact (h ⟨(Fin.castLEEmb (Nat.succ_le_of_lt (Nat.lt_of_not_ge le))).trans
        (Fintype.equivFin α).symm.toEmbedding⟩).elim
  | inr hi =>
    let : Infinite α := hi
    exact (h ⟨Fin.valEmbedding.trans (Infinite.natEmbedding α)⟩).elim

theorem graph_bounded_iff {n : ℕ} {α β : Type} {ac : α → Rank n} {bc : β → Rank n}
    (ai : Function.Injective ac) (bi : Function.Injective bc) (f : α → β) (k : ℕ) :
    GraphAtMost k ac bc (graph ac bc f) ↔ AtMost k f := by
  constructor
  · intro h b
    apply small_of_no_large
    rintro ⟨e⟩
    exact h b ⟨⟨fun i => (e i).val,fun i j h => e.injective (Subtype.ext h)⟩,
      fun i => (graph_read ai bi f _ b).mpr (e i).property⟩
  · intro h b ⟨e,he⟩
    obtain ⟨emb⟩ := h b
    let r : Fin (k+1) ↪ {x // f x=b} :=
      ⟨fun i => ⟨e i,(graph_read ai bi f _ b).mp (he i)⟩,fun i j h => e.injective (congrArg Subtype.val h)⟩
    have le := Fintype.card_le_of_injective (r.trans emb) (r.trans emb).injective
    simp only [Fintype.card_fin] at le
    omega

theorem graph_exact {n : ℕ} {α β : Type} {ac : α → Rank n} {bc : β → Rank n}
    (ai : Function.Injective ac) (bi : Function.Injective bc) {f : α → β} {k : ℕ}
    (h : Exactly k f) : GraphExactly k ac bc (graph ac bc f) := by
  intro b
  obtain ⟨e⟩ := h b
  refine ⟨⟨fun i => (e.symm i).val,fun i j h => e.symm.injective (Subtype.ext h)⟩,
    fun i => (graph_read ai bi f _ b).mpr (e.symm i).property,?_⟩
  intro x hx
  exact ⟨e ⟨x,(graph_read ai bi f x b).mp hx⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩

/-- Real graphs in the actual HS hierarchy attain doubled bound 16 and
undoubled bound 17, whereas every HS graph of an undoubled total
function fails bound 16. -/
theorem question5_2_fm :
    HS 3 Two ∧ HS 3 Aset ∧ HS 3 Bset ∧ HS 5 A2set ∧ HS 5 B2set ∧
    (∃ H : Rank 7, HS 7 H ∧ FunctionalGraph a2Code b2Code H ∧
      GraphExactly 16 a2Code b2Code H) ∧
    (∀ F : Rank 5, HS 5 F → FunctionalGraph aCode bCode F →
      ¬ GraphAtMost 16 aCode bCode F) ∧
    (∃ F : Rank 5, HS 5 F ∧ FunctionalGraph aCode bCode F ∧ GraphAtMost 17 aCode bCode F) := by
  refine ⟨Two_HS,Aset_HS,Bset_HS,A2set_HS,B2set_HS,?_,?_,?_⟩
  · have sup : HasSupport (graph a2Code b2Code twice) ∅ :=
      (graph_support_iff a2Code_inj b2Code_inj actA2 actB2 actA2_surj act_a2 act_b2 twice ∅).mpr
        (fun g _ a => twice_equivariant g a)
    exact ⟨graph a2Code b2Code twice,graph_HS sup a2Code_HS b2Code_HS,
      graph_functional a2Code_inj b2Code_inj twice,graph_exact a2Code_inj b2Code_inj twice_exactly16⟩
  · intro F hF func bound
    obtain ⟨f,rfl⟩ := graph_decode func
    obtain ⟨S,hS⟩ := hs_supported hF
    have hs : Supports S f :=
      (graph_support_iff aCode_inj bCode_inj actA actB actA_surj act_a act_b f S).mp hS
    exact no_supported_bounded f S hs ((graph_bounded_iff aCode_inj bCode_inj f 16).mp bound)
  · have sup : HasSupport (graph aCode bCode near) ∅ :=
      (graph_support_iff aCode_inj bCode_inj actA actB actA_surj act_a act_b near ∅).mpr
        (fun g _ a => near_equivariant g a)
    exact ⟨graph aCode bCode near,graph_HS sup aCode_HS bCode_HS,
      graph_functional aCode_inj bCode_inj near,(graph_bounded_iff aCode_inj bCode_inj near 17).mpr near_atMost17⟩

#print axioms question5_2_fm
#print axioms graph_decode
#print axioms graph_support_iff
#print axioms finiteTuple_HS
#print axioms A2_product
#print axioms B2_product

end FiniteDivision.FM
