import YesMetaZFC.SetTheory.FlatPairing.Functions
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

/-!
Native rank-safe pairing/transfer ingredient for Osinski Q7.4.
All pair codes, predicate membership, and maps are set-theoretic objects
of a genuine background ZF model, not Lean-type surrogates.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention} (I : C.Interpretation M)

theoremₛ ue_embed_flat_pair (hZF : M.Models ZF)
    {ω ν X B j x y p x' y' p'} (hω : M.IsOmega ω)
    (hV : V_d I ν X) (hωX : M.mem ω X)
    (emb : Spred_emb_d I ω X B X B j)
    (hx : M.PairMember I x x' j) (hy : M.PairMember I y y' j)
    (hp : M.PairMember I p p' j) :
    Fp_pair_d ω x y p ↔ Fp_pair_d ω x' y' p' := by
  obtain_dep ⟨c,R,d,S,hX,hY,hj⟩ := emb
  let nc : Nonempty {a : M.Domain // M.mem a X} := ⟨⟨ω,hωX⟩⟩
  let xp : (rt_model_l X nc).Domain := ⟨x,hj.1.1.input_mem_of_pairMember hx⟩
  let yp : (rt_model_l X nc).Domain := ⟨y,hj.1.1.input_mem_of_pairMember hy⟩
  let pp : (rt_model_l X nc).Domain := ⟨p,hj.1.1.input_mem_of_pairMember hp⟩
  let xq : (rt_model_l X nc).Domain := ⟨x',hj.1.1.output_mem_of_pairMember hx⟩
  let yq : (rt_model_l X nc).Domain := ⟨y',hj.1.1.output_mem_of_pairMember hy⟩
  let pq : (rt_model_l X nc).Domain := ⟨p',hj.1.1.output_mem_of_pairMember hp⟩
  let ρ : Env (rt_model_l X nc) 3 := ⟨Fin.cases pp (Fin.cases xp (fun _ => yp)),fun _ => pp⟩
  let η : Env (rt_model_l X nc) 3 := ⟨Fin.cases pq (Fin.cases xq (fun _ => yq)),fun _ => pq⟩
  let φ : Formula 1 3 := FlatPairing.code (.bound 0) (.bound 1) (.bound 2)
  have closed : φ.FreeClosed := FlatPairing.code_freeClosed _ _ _ rfl rfl rfl
  have pairmap := spred_source_l I hZF hω ⟨c,R,d,S,hX,hY,hj⟩ nc nc φ closed ρ η
    (Fin.cases hp (Fin.cases hx (fun _ => hy)))
  exact (fp_rank_code_l I hZF hω hV hωX nc ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    (pairmap.trans (fp_rank_code_l I hZF hω hV hωX nc η (.bound 0) (.bound 1) (.bound 2)))

theoremₛ ue_embed_flat_pair_membership (hZF : M.Models ZF)
    {ω ν X B j x y p x' y' p'} (hω : M.IsOmega ω)
    (hV : V_d I ν X) (hωX : M.mem ω X)
    (emb : Spred_emb_d I ω X B X B j)
    (hx : M.PairMember I x x' j) (hy : M.PairMember I y y' j)
    (hp : M.PairMember I p p' j)
    (pair : Fp_pair_d ω x y p) (hB : M.mem p B) :
    Fp_pair_d ω x' y' p' ∧ M.mem p' B :=
  ⟨(ue_embed_flat_pair I hZF hω hV hωX emb hx hy hp).mp pair,
   (spred_predicate_l I hZF hω emb hp).mp hB⟩

/-- Rank-bounded triples used in the counterexample-family predicate;
the triple is obtained by two actual flat pairs. -/
theoremₛ ue_embed_flat_triple_membership (hZF : M.Models ZF)
    {ω ν X B j x y z p q x' y' z' p' q'} (hω : M.IsOmega ω)
    (hV : V_d I ν X) (hωX : M.mem ω X)
    (emb : Spred_emb_d I ω X B X B j)
    (hx : M.PairMember I x x' j) (hy : M.PairMember I y y' j)
    (hz : M.PairMember I z z' j)
    (hp : M.PairMember I p p' j) (hq : M.PairMember I q q' j)
    (inner : Fp_pair_d ω y z q)
    (outer : Fp_pair_d ω x q p)
    (hB : M.mem p B) :
    Fp_pair_d ω y' z' q' ∧ Fp_pair_d ω x' q' p' ∧ M.mem p' B :=
  ⟨(ue_embed_flat_pair I hZF hω hV hωX emb hy hz hq).mp inner,
    ue_embed_flat_pair_membership I hZF hω hV hωX emb hx hq hp outer hB⟩

#print axioms ue_embed_flat_pair
#print axioms ue_embed_flat_triple_membership

/-- Finite, arbitrarily nested symbolic trees. A fixed finite alphabet
of syntax tags can be included among the leaf labels. -/
inductive UeTree (A : Type u) where
  | leaf : A → UeTree A
  | branch : UeTree A → UeTree A → UeTree A

def UeTree.rename {A : Type u} (j : A → A) : UeTree A → UeTree A
  | .leaf x => .leaf (j x)
  | .branch l r => .branch (l.rename j) (r.rename j)

section tree
variable (hZF : M.Models ZF) {ω ν X : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d I ν X)
    (hωX : M.mem ω X)
local_alias "Rk" => {x : M.Domain // M.mem x X}
include I hZF hω hV hωX

private theorem ue_code_exists (x y : Rk) :
    ∃ p : Rk, Fp_pair_d ω x.val y.val p.val := by
  obtain_dep ⟨p,hp⟩ := fp_pair_exists_l (ZF.modelsKP hZF) hω.1 x.val y.val
  have hων : M.MemberSubset ω ν := (v_ordinal_l I hV).transitive ω
    (ZF.v_ordinal_height_l hZF hV (hω.isOrdinal (ZF.modelsKP hZF)) hωX)
  exact ⟨⟨p,hp.rank_mem_l I hZF hω hV hων x.property y.property⟩,hp⟩

noncomputable def ue_pair (x y : Rk) : Rk :=
  (ue_code_exists I hZF hω hV hωX x y).choose

theorem ue_pair_spec (x y : Rk) :
    Fp_pair_d ω x.val y.val (ue_pair I hZF hω hV hωX x y).val :=
  (ue_code_exists I hZF hω hV hωX x y).choose_spec

theorem ue_pair_inj (x y x' y' : Rk)
    (eq : ue_pair I hZF hω hV hωX x y = ue_pair I hZF hω hV hωX x' y') :
    x = x' ∧ y = y' := by
  have h := ue_pair_spec I hZF hω hV hωX x y
  have h' := ue_pair_spec I hZF hω hV hωX x' y'
  have eqv := congrArg Subtype.val eq
  have out := h.injective_l (ZF.modelsKP hZF) hω.1
    (hω.members_areOrdinals (ZF.modelsKP hZF)) (eqv.symm ▸ h')
  exact ⟨Subtype.ext out.1,Subtype.ext out.2⟩

/-- Tagged leaves and branches have a uniform internal rank bound, not
a bound depending on how many syntax constructors occur. -/
noncomputable def ue_tree_code (leafTag branchTag : Rk) : UeTree Rk → Rk
  | .leaf x => ue_pair I hZF hω hV hωX leafTag x
  | .branch l r => ue_pair I hZF hω hV hωX branchTag
      (ue_pair I hZF hω hV hωX (ue_tree_code leafTag branchTag l)
        (ue_tree_code leafTag branchTag r))

theorem ue_tree_code_injective (leafTag branchTag : Rk) (hne : leafTag ≠ branchTag) :
    Function.Injective (ue_tree_code I hZF hω hV hωX leafTag branchTag) := by
  intro a
  induction a with
  | leaf x =>
    intro b he
    cases b with
    | leaf y =>
      have h := ue_pair_inj I hZF hω hV hωX _ _ _ _ he
      exact congrArg UeTree.leaf h.2
    | branch t s =>
      exact (hne (ue_pair_inj I hZF hω hV hωX _ _ _ _ he).1).elim
  | branch l r il ir =>
    intro b he
    cases b with
    | leaf x =>
      exact (hne (ue_pair_inj I hZF hω hV hωX _ _ _ _ he).1.symm).elim
    | branch t s =>
      have h := (ue_pair_inj I hZF hω hV hωX _ _ _ _ he).2
      have h' := ue_pair_inj I hZF hω hV hωX _ _ _ _ h
      rw [il h'.1, ir h'.2]

variable {B j : M.Domain} (emb : Spred_emb_d I ω X B X B j)
    (e : Rk → Rk) (hgraph : ∀ a : Rk, M.PairMember I a.val (e a).val j)
include emb hgraph

theorem ue_pair_image (a b : Rk) :
    e (ue_pair I hZF hω hV hωX a b) = ue_pair I hZF hω hV hωX (e a) (e b) := by
  apply Subtype.ext
  exact ((ue_embed_flat_pair I hZF hω hV hωX emb (hgraph a) (hgraph b) (hgraph _)).mp
    (ue_pair_spec I hZF hω hV hωX a b)).unique_l hZF.1 (ue_pair_spec I hZF hω hV hωX (e a) (e b))

theorem ue_tree_image (leafTag branchTag : Rk)
    (hl : e leafTag = leafTag) (hb : e branchTag = branchTag) (t : UeTree Rk) :
    e (ue_tree_code I hZF hω hV hωX leafTag branchTag t) =
      ue_tree_code I hZF hω hV hωX leafTag branchTag (t.rename e) := by
  induction t with
  | leaf a =>
    simp only [ue_tree_code, UeTree.rename, ue_pair_image I hZF hω hV hωX emb e hgraph, hl]
  | branch l r il ir =>
    simp only [ue_tree_code, UeTree.rename, ue_pair_image I hZF hω hV hωX emb e hgraph, hb, il, ir]
end tree

#print axioms ue_tree_code_injective
#print axioms ue_tree_image
end YesMetaZFC.SetTheory.Internal
