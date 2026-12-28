import UnboundedHammingLimit
import FixedDimensionClassification

/-! All models of the simultaneous-unbounded limit are reconstructed
from their actual connected components and the independent infinite
neighbor classes of a root. -/
namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} (H : SimpleGraph V)

structure UnboundedLayout : Prop where
  dir_trans : ∀ o a b c, H.Adj o a → H.Adj o b → H.Adj o c →
    DirEq H a b → DirEq H b c → DirEq H a c
  many_symbols : ∀ o a, H.Adj o a → ∀ n, ∃ p : Fin n→V, Injective p ∧
    ∀ i, H.Adj o (p i) ∧ DirEq H (p i) a
  many_dirs : ∀ o n, ∃ p : Fin n→V, Transversal H o p
  profile_enum : ∀ o x r, graphDistEq H r o x →
    ∃ p : Fin r→V, Transversal H o p ∧ EnumProfile H o x p
  transversal_realized : ∀ o r (p : Fin r→V), Transversal H o p →
    ∃ x, graphDistEq H r o x ∧ EnumProfile H o x p
  profile_identifies : ∀ o x y r, graphDistEq H r o x → graphDistEq H r o y →
    (∀ a, Profile H r o x a ↔ Profile H r o y a) → x=y
  profile_adj : ∀ o x y r s, graphDistEq H r o x → graphDistEq H s o y →
    (H.Adj x y ↔ ProfileAdj H r s o x y)

theorem unboundedLayout_transfer {W : Type v} (J : SimpleGraph W)
    (h : SameTheory H J) (hj : UnboundedLayout J) : UnboundedLayout H := by
  constructor
  · let φ : GFormula 4 := (adjForm 0 1).imp ((adjForm 0 2).imp
      ((adjForm 0 3).imp ((dirForm 1 2).imp ((dirForm 2 3).imp (dirForm 1 3)))))
    have hJ (v : Fin 4→W) : sat J φ v := by
      simpa [φ] using hj.dir_trans (v 0) (v 1) (v 2) (v 3)
    have hH := (sameTheory_transfer_forall H h φ).mpr hJ
    intro o a b c
    simpa [φ] using hH ![o,a,b,c]
  · intro o a ha n
    have hJ (v : Fin 2→W) : sat J (manySymbolsAxiom n) v :=
      (sat_manySymbolsAxiom J n v).mpr (fun hh => hj.many_symbols (v 0) (v 1) hh n)
    have hH := (sameTheory_transfer_forall H h (manySymbolsAxiom n)).mpr hJ
    exact (sat_manySymbolsAxiom H n ![o,a]).mp (hH ![o,a]) ha
  · intro o n
    have hH := (sameTheory_transfer_forall H h (manyDirsAxiom n)).mpr
      (fun v => (sat_manyDirsAxiom J n v).mpr (hj.many_dirs (v 0) n))
    simpa using (sat_manyDirsAxiom H n ![o]).mp (hH ![o])
  · intro o x r
    have hH := (sameTheory_transfer_forall H h (profileEnumAxiom r)).mpr
      (fun v => (sat_profileEnumAxiom J r v).mpr (hj.profile_enum (v 0) (v 1) r))
    simpa using (sat_profileEnumAxiom H r ![o,x]).mp (hH ![o,x])
  · intro o r p
    have hH := (sameTheory_transfer_forall H h (transversalRealizedAxiom r)).mpr
      (fun v => (sat_transversalRealizedAxiom J r v).mpr
        (hj.transversal_realized (v (Fin.castAdd r 0)) r (v ∘ Fin.natAdd 1)))
    have hvec : (Fin.append ![o] p ∘ Fin.natAdd 1)=p := by funext i; simp
    simpa [hvec] using (sat_transversalRealizedAxiom H r (Fin.append ![o] p)).mp
      (hH (Fin.append ![o] p))
  · intro o x y r
    let φ : GFormula 3 := (distanceForm r 0 1).imp ((distanceForm r 0 2).imp
      ((profileEqualForm r 0 1 2).imp (eqForm 1 2)))
    have hH := (sameTheory_transfer_forall H h φ).mpr (fun v => by
      simpa [φ] using hj.profile_identifies (v 0) (v 1) (v 2) r)
    simpa [φ] using hH ![o,x,y]
  · intro o x y r s
    let φ : GFormula 3 := (distanceForm r 0 1).imp ((distanceForm s 0 2).imp
      (iffForm (adjForm 1 2) (profileAdjForm r s 0 1 2)))
    have hH := (sameTheory_transfer_forall H h φ).mpr (fun v => by
      simpa [φ] using hj.profile_adj (v 0) (v 1) (v 2) r s)
    simpa [φ] using hH ![o,x,y]

theorem canonical_unbounded_layout :
    UnboundedLayout (hammingGraph ℤ standardInfiniteFrame) := by
  constructor
  · exact canonical_dir_trans
  · intro o a ha n
    obtain ⟨i,k,hi,hk,rfl⟩ := adj_neighbor_rep ha
    let p (j : Fin n) := neighborAt o i ((j.val:ℤ)+1) hi
    have hn (j : Fin n) : (j.val:ℤ)+1≠0 := by omega
    refine ⟨p,?_,fun j => ⟨neighborAt_adj _ _ _ _ (hn j),
      (neighbor_direction_iff _ _ _ _ _ _ _ (hn j) hk).mpr rfl⟩⟩
    intro j l he
    have hv := congrArg (fun x : Vertex ℤ (standardInfiniteFrame) => (x.coord-o.coord) i) he
    change ((neighborAt o i ((j.val:ℤ)+1) hi).coord-o.coord) i =
      ((neighborAt o i ((l.val:ℤ)+1) hi).coord-o.coord) i at hv
    rw [neighborAt_diff,neighborAt_diff,Finsupp.single_eq_same,Finsupp.single_eq_same] at hv
    apply Fin.ext
    omega
  · intro o n
    let p (i : Fin n) := neighborAt o i.val (1:ℤ) (by simp [standardInfiniteFrame])
    refine ⟨p,fun _ => neighborAt_adj _ _ _ _ (by decide),fun i j hij h => ?_⟩
    exact hij (Fin.ext ((neighbor_direction_iff _ _ _ _ _ _ _ (by decide) (by decide)).mp h))
  · exact canonical_profile_enum
  · exact canonical_transversal_realized
  · exact canonical_profile_identifies
  · exact canonical_profile_adj

theorem unbounded_layout_of_model (M : Type u)
    [Language.graph.Structure M] [M ⊨ unboundedLimitTheory] [Nonempty M]
    (H : SimpleGraph M) (hH : H.structure=(inferInstance : Language.graph.Structure M)) :
    UnboundedLayout H := by
  let J := hammingGraph ℤ standardInfiniteFrame
  have hSame : SameTheory H J := by
    intro φ
    rw [hH]
    let _ : Language.graph.Structure (VarVertex unboundedFrame) := (varHamming unboundedFrame).structure
    let _ : (VarVertex unboundedFrame) ⊨ unboundedLimitTheory := ⟨fun _ h => h⟩
    have hφ : M ⊨ φ ↔ (VarVertex unboundedFrame) ⊨ φ :=
      (unboundedLimit_complete.realize_sentence_iff φ M).trans
        (unboundedLimit_complete.realize_sentence_iff φ (VarVertex unboundedFrame)).symm
    exact hφ.trans (unbounded_canonical_sameTheory φ)
  exact unboundedLayout_transfer H J hSame canonical_unbounded_layout

section Reconstruction
variable (h : UnboundedLayout H) (o : V)

def ubNeighbourSetoid : Setoid (Neighbour H o) where
  r a b := DirEq H a.val b.val
  iseqv := ⟨fun _ => Or.inl rfl,
    fun hr => hr.elim (fun he => Or.inl he.symm) (fun ha => Or.inr ha.symm),
    fun {a b c} hab hbc => h.dir_trans o a.1 b.1 c.1 a.2 b.2 c.2 hab hbc⟩

abbrev UnboundedDirections := Quotient (ubNeighbourSetoid H h o)

def ubDirection (a : Neighbour H o) : UnboundedDirections H h o :=
  Quotient.mk (ubNeighbourSetoid H h o) a

theorem ubDirection_eq_iff {a b : Neighbour H o} :
    ubDirection H h o a = ubDirection H h o b ↔ DirEq H a.1 b.1 :=
  Quotient.eq

abbrev UnboundedClass (q : UnboundedDirections H h o) :=
  {a : Neighbour H o // ubDirection H h o a=q}

theorem ubClass_infinite (q : UnboundedDirections H h o) : Infinite (UnboundedClass H h o q) := by
  by_contra! hf
  let _ : Fintype (UnboundedClass H h o q) := Fintype.ofFinite _
  obtain ⟨a,ha⟩ := Quotient.exists_rep q
  obtain ⟨p,hp,hpa⟩ := h.many_symbols o a.val a.2 (Fintype.card (UnboundedClass H h o q)+1)
  let f (i : Fin (Fintype.card (UnboundedClass H h o q)+1)) : UnboundedClass H h o q :=
    ⟨⟨p i,(hpa i).1⟩,((ubDirection_eq_iff H h o).mpr (hpa i).2).trans ha⟩
  have hinj : Injective f := fun i j he => hp (congrArg (fun b : UnboundedClass H h o q => b.1.1) he)
  have hh := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hh
  omega

def ubProfileEnum (x : Rooted H o) : Fin (radius H x)→V :=
  (h.profile_enum o x.val (radius H x) (radius_spec H x)).choose

theorem ubProfileEnum_trans (x : Rooted H o) : Transversal H o (ubProfileEnum H h o x) :=
  (h.profile_enum o x.val (radius H x) (radius_spec H x)).choose_spec.1

theorem ubProfileEnum_exact (x : Rooted H o) : EnumProfile H o x.val (ubProfileEnum H h o x) :=
  (h.profile_enum o x.val (radius H x) (radius_spec H x)).choose_spec.2

def ubEnumNeighbour (x : Rooted H o) (i : Fin (radius H x)) : Neighbour H o :=
  ⟨ubProfileEnum H h o x i,(ubProfileEnum_trans H h o x).1 i⟩

def ubEnumDir (x : Rooted H o) (i : Fin (radius H x)) : UnboundedDirections H h o :=
  ubDirection H h o (ubEnumNeighbour H h o x i)

theorem ubEnumDir_injective (x : Rooted H o) : Injective (ubEnumDir H h o x) := by
  intro i j he
  by_contra hn
  exact (ubProfileEnum_trans H h o x).2 i j hn ((ubDirection_eq_iff H h o).mp he)

theorem ubUnique_profile {x : Rooted H o} {a b : Neighbour H o}
    (hd : ubDirection H h o a=ubDirection H h o b)
    (ha : Profile H (radius H x) o x.val a.val)
    (hb : Profile H (radius H x) o x.val b.val) : a=b := by
  obtain ⟨i,hi⟩ := (ubProfileEnum_exact H h o x _).mp ha
  obtain ⟨j,hj⟩ := (ubProfileEnum_exact H h o x _).mp hb
  have hi' : ubEnumNeighbour H h o x i=a := Subtype.ext hi
  have hj' : ubEnumNeighbour H h o x j=b := Subtype.ext hj
  have he : ubEnumDir H h o x i=ubEnumDir H h o x j := by
    unfold ubEnumDir
    rwa [hi',hj']
  have hij := ubEnumDir_injective H h o x he
  exact hi'.symm.trans (hij.symm ▸ hj')

def ubHasProfile (x : Rooted H o) (q : UnboundedDirections H h o) : Prop :=
  ∃ a : UnboundedClass H h o q, Profile H (radius H x) o x.val a.1.1

/-- No uniform labelling of the infinite alphabets is imposed:
each class is augmented with an independent zero symbol. -/
def ubCoord (x : Rooted H o) (q : UnboundedDirections H h o) : Option (UnboundedClass H h o q) :=
  if hq : ubHasProfile H h o x q then some hq.choose else none

theorem ubCoord_some_iff (x : Rooted H o) (q : UnboundedDirections H h o) (a : UnboundedClass H h o q) :
    ubCoord H h o x q=some a ↔ Profile H (radius H x) o x.val a.1.1 := by
  by_cases hq : ubHasProfile H h o x q
  · rw [ubCoord,dite_eq_left hq]
    constructor
    · intro he
      exact Option.some.inj he ▸ hq.choose_spec
    · intro ha
      have he : hq.choose.1=a.1 := ubUnique_profile H h o
        (hq.choose.2.trans a.2.symm) hq.choose_spec ha
      exact congrArg some (Subtype.ext he)
  · rw [ubCoord,dite_eq_right hq]
    constructor
    · intro h; cases h
    · intro h; exact False.elim (hq ⟨a,h⟩)

theorem ubCoord_notNone_iff (x : Rooted H o) (q : UnboundedDirections H h o) :
    ubCoord H h o x q≠none ↔ ubHasProfile H h o x q := by
  by_cases hq : ubHasProfile H h o x q <;> simp [ubCoord,hq]

theorem ubHasProfile_iff_enum (x : Rooted H o) (q : UnboundedDirections H h o) :
    ubHasProfile H h o x q ↔ ∃ i, ubEnumDir H h o x i=q := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨i,hi⟩ := (ubProfileEnum_exact H h o x a.1.1).mp ha
    have hi' : ubEnumNeighbour H h o x i=a.1 := Subtype.ext hi
    exact ⟨i,(congrArg (ubDirection H h o) hi').trans a.2⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨ubEnumNeighbour H h o x i,hi⟩,(ubProfileEnum_exact H h o x _).mpr ⟨i,rfl⟩⟩

theorem ubDirections_infinite : Infinite (UnboundedDirections H h o) := by
  by_contra! hfin
  let _ : Fintype (UnboundedDirections H h o) := Fintype.ofFinite _
  obtain ⟨p,hp⟩ := h.many_dirs o (Fintype.card (UnboundedDirections H h o)+1)
  let f (i : Fin (Fintype.card (UnboundedDirections H h o)+1)) :=
    ubDirection H h o ⟨p i,hp.1 i⟩
  have hf : Injective f := fun i j he => by
    by_contra hn
    exact hp.2 i j hn ((ubDirection_eq_iff H h o).mp he)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

end Reconstruction
#print axioms unbounded_layout_of_model
#print axioms ubDirections_infinite
end
end HammingLimit
