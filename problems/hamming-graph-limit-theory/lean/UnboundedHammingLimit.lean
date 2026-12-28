import UnboundedHammingEF

/-! The simultaneous-unbounded limit of the actual finite H(d,q), and
elementary equivalence of all variable-alphabet infinite products. -/
namespace HammingLimit
open Set Function Finsupp FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v w
variable {K : Type w} [AddCommGroup K] {F : Frame.{u,v}}

abbrev uniformVarFrame (K : Type w) [AddCommGroup K] (F : Frame.{u,v}) :
    VariableFrame.{u,v,w} := ⟨F,fun _ => {k : K // k≠0}⟩

def uniformEncode (x : VarVertex (uniformVarFrame K F)) : Vertex K F :=
  ⟨x.comp,Finsupp.onFinset x.support (fun d => Equiv.optionSubtypeNe (0:K) (x.coord d))
    (fun d hd => (x.mem_support d).mpr (fun he => hd (by rw [he,Equiv.optionSubtypeNe_none]))),
    fun d hd => x.valid d ((x.mem_support d).mpr (fun he => hd (by rw [Finsupp.onFinset_apply,he,Equiv.optionSubtypeNe_none])))⟩

theorem uniformEncode_coord (x : VarVertex (uniformVarFrame K F)) (d : F.D) :
    (uniformEncode x).coord d=Equiv.optionSubtypeNe (0:K) (x.coord d) := rfl

def uniformDecode (x : Vertex K F) : VarVertex (uniformVarFrame K F) :=
  ⟨x.comp,fun d => (Equiv.optionSubtypeNe (0:K)).symm (x.coord d),
    x.coord.support,fun d => by
      rw [Finsupp.mem_support_iff]
      exact not_congr ((Equiv.symm_apply_eq _).trans (by rw [Equiv.optionSubtypeNe_none])).symm,
    fun d hd => x.valid d (Finsupp.mem_support_iff.mp hd)⟩

def uniformVarEquiv : VarVertex (uniformVarFrame K F) ≃ Vertex K F where
  toFun := uniformEncode
  invFun := uniformDecode
  left_inv x := by
    refine VarVertex.ext' rfl ?_
    funext d
    change (Equiv.optionSubtypeNe (0:K)).symm ((uniformEncode x).coord d)=x.coord d
    rw [uniformEncode_coord,Equiv.symm_apply_apply]
  right_inv x := by
    refine Vertex.ext' rfl ?_
    apply Finsupp.ext
    intro d
    rw [uniformEncode_coord]
    exact (Equiv.optionSubtypeNe (0:K)).apply_symm_apply (x.coord d)

theorem uniformVarEquiv_adj (x y : VarVertex (uniformVarFrame K F)) :
    (varHamming (uniformVarFrame K F)).Adj x y ↔
      (hammingGraph K F).Adj (uniformVarEquiv x) (uniformVarEquiv y) := by
  change x.comp=y.comp ∧ (varUnequal x y).card=1 ↔
    x.comp=y.comp ∧ ((uniformEncode x).coord-(uniformEncode y).coord).support.card=1
  have hs : varUnequal x y=((uniformEncode x).coord-(uniformEncode y).coord).support := by
    ext d
    rw [mem_varUnequal,Finsupp.mem_support_iff,Finsupp.sub_apply,sub_ne_zero,
      uniformEncode_coord,uniformEncode_coord]
    exact not_congr (Equiv.optionSubtypeNe (0:K)).injective.eq_iff.symm
  rw [hs]

def uniformVarFOEquiv :
    @Language.Equiv Language.graph (VarVertex (uniformVarFrame K F)) (Vertex K F)
      (varHamming (uniformVarFrame K F)).structure (hammingGraph K F).structure :=
  graphFOEquiv _ _ uniformVarEquiv uniformVarEquiv_adj

theorem uniformEnoughValues_finite [Fintype K] {N : ℕ} (hN : N≤Fintype.card K) :
    EnoughValues (uniformVarFrame K F) N := by
  intro i S hs
  by_contra! hn
  have he : S=Finset.univ := Finset.eq_univ_of_forall hn
  have hc : Fintype.card (Option ((uniformVarFrame K F).alphabet i))=Fintype.card K :=
    Fintype.card_congr (Equiv.optionSubtypeNe (0:K))
  rw [he,Finset.card_univ,hc] at hs
  omega

abbrev unboundedFrame : VariableFrame.{0,0,0} := uniformVarFrame ℤ standardInfiniteFrame

theorem unboundedAlphabet_infinite (i : unboundedFrame.dirs.D) :
    Infinite (unboundedFrame.alphabet i) := by
  let f (n : ℕ) : unboundedFrame.alphabet i := ⟨(n:ℤ)+1,by omega⟩
  exact Infinite.of_injective f (fun m n h => by
    have he := congrArg Subtype.val h
    change (m:ℤ)+1=(n:ℤ)+1 at he
    omega)

instance : Nonempty (VarVertex unboundedFrame) := ⟨varZero _ ()⟩

def unboundedLimitTheory : Language.graph.Theory :=
  @completeTheory Language.graph _ (varHamming unboundedFrame).structure

theorem unboundedLimit_complete : unboundedLimitTheory.IsComplete := by
  let _ : Language.graph.Structure (VarVertex unboundedFrame) := (varHamming unboundedFrame).structure
  exact completeTheory.isComplete _ _

/-- For every sentence, truth eventually stabilizes in the joint
regime min(d,q) tends to infinity. The finite graphs in the statement
are exactly the original Hamming Cartesian graphs. -/
theorem unbounded_dq_limit (φ : Language.graph.Sentence) :
    ∃ N : ℕ, ∀ d q, N≤d → N≤q →
      (@Sentence.Realize Language.graph _ (finiteHamming (ZMod q) d).structure φ ↔
        @Sentence.Realize Language.graph _ (varHamming unboundedFrame).structure φ) := by
  refine ⟨max (Needed 0 0 (qRank φ)+1) (qRank φ+2),fun d q hd hq => ?_⟩
  have : NeZero d := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  let _ : Language.graph.Structure (VarVertex (uniformVarFrame (ZMod q) (finiteFrame d))) :=
    (varHamming (uniformVarFrame (ZMod q) (finiteFrame d))).structure
  let _ : Language.graph.Structure (Vertex (ZMod q) (finiteFrame d)) := (hammingGraph (ZMod q) (finiteFrame d)).structure
  let _ : Language.graph.Structure (Fin d→ZMod q) := (finiteHamming (ZMod q) d).structure
  have hu := StrongHomClass.realize_sentence (uniformVarFOEquiv (K:=ZMod q) (F:=finiteFrame d)) φ
  have hf := StrongHomClass.realize_sentence (finiteHammingFOEquiv (ZMod q) d) φ
  refine hf.symm.trans (hu.symm.trans ?_)
  apply var_sentence_equiv
  · exact finiteFrame_enough (by omega)
  · exact infiniteFrame_enough _
  · apply uniformEnoughValues_finite
    rw [ZMod.card q]
    omega
  · exact enoughValues_of_infinite unboundedAlphabet_infinite _

theorem unbounded_frame_theory (G : VariableFrame.{u,v,w}) [Nonempty G.dirs.C]
    (hD : ∀ c, (G.dirs.allowed c).Infinite) (hA : ∀ i, Infinite (G.alphabet i)) :
    @completeTheory Language.graph _ (varHamming G).structure = unboundedLimitTheory := by
  obtain ⟨c⟩ := ‹Nonempty G.dirs.C›
  have : Nonempty G.dirs.D := Nonempty.map Subtype.val (hD c).nonempty.to_subtype
  ext φ
  exact var_sentence_equiv φ (enough_of_infinite G.dirs hD _) (infiniteFrame_enough _)
    (enoughValues_of_infinite hA _) (enoughValues_of_infinite unboundedAlphabet_infinite _)

theorem unbounded_canonical_sameTheory :
    SameTheory (varHamming unboundedFrame) (hammingGraph ℤ standardInfiniteFrame) := by
  let _ : Language.graph.Structure (VarVertex unboundedFrame) := (varHamming unboundedFrame).structure
  let _ : Language.graph.Structure (Vertex ℤ standardInfiniteFrame) := (hammingGraph ℤ standardInfiniteFrame).structure
  intro φ
  exact StrongHomClass.realize_sentence (uniformVarFOEquiv (K:=ℤ) (F:=standardInfiniteFrame)) φ

#print axioms unbounded_dq_limit
#print axioms unbounded_frame_theory
end
end HammingLimit
