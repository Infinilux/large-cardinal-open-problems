import Mitchell.UniversalColored

/-! # Joint Mitchell and Laver application universality

The positive comparisons in the sparse construction are literal
applications, not merely some abstract embedding into the ultrapower.
Negative comparisons exclude even bounded readability.
-/
namespace Mitchell
universe u v

theorem application_cancel {X : Type u} [Rank X] {f g h : X → X}
    (hf : Map f) (hg : Elementary g) (hh : Elementary h) (e : f ⋆ g = f ⋆ h) :
    g = h := by
  funext x
  apply hf.inj
  rw [← braid hf hg x,← braid hf hh x,e]

namespace Cuts
variable {X : Type u} [Rank X] {j : X → X}
variable {P : Type v} {r : P → P → Prop} (C : Cuts r)

theorem application_iff (hj : Start j) (hr : Strict r) (s t : P) :
    (∃ k, Good k ∧ C.map j s = C.map j t ⋆ k) ↔ r s t := by
  constructor
  · rintro ⟨k,hk,e⟩
    apply (C.comparison hj hr s t).mp
    rw [e]
    exact (image_below (C.good hj t).toMap hk.toElementary).1
  · exact C.edge hj hr

/-- Every positive comparison has a unique good application preimage;
the witness is not hidden in the definition of Mitchell comparison. -/
theorem unique_application_iff (hj : Start j) (hr : Strict r) (s t : P) :
    (∃ k, Good k ∧ C.map j s = C.map j t ⋆ k ∧
      ∀ l, Good l → C.map j s = C.map j t ⋆ l → l = k) ↔ r s t := by
  constructor
  · rintro ⟨k,hk,e,_⟩
    exact (C.application_iff hj hr s t).mp ⟨k,hk,e⟩
  · intro h
    obtain ⟨k,hk,e⟩ := C.edge hj hr h
    exact ⟨k,hk,e,fun l hl el =>
      application_cancel (C.good hj t).toMap hl.toElementary hk.toElementary (el.symm.trans e)⟩

theorem graph_iff (hj : Start j) (hr : Strict r) (s t : P) :
    InUlt (C.map j t) (Graph (C.map j s)) ↔ r s t := by
  constructor
  · intro h
    exact C.exact_read hj (read_graph (C.good hj t).toElementary h)
  · intro h
    obtain ⟨k,hk,e⟩ := C.edge hj hr h
    rw [e]
    exact (image_below (C.good hj t).toMap hk.toElementary).2

theorem readable_iff (hj : Start j) (hr : Strict r) (s t : P) :
    Readable (C.map j t) (C.map j s) ↔ r s t :=
  ⟨C.exact_read hj,fun h => read_graph (C.good hj t).toElementary
    ((C.graph_iff hj hr s t).mpr h)⟩

end Cuts

/-- Every countably separated/coloured order is realized simultaneously
as the ordinary Mitchell relation, literal good-map application (with a
unique preimage), full graph membership and bounded readability. -/
theorem joint_relation_realization {j : V.{u} → V.{u}} {M} {κ lam : V.{u}}
    {P : Type v} {r : P → P → Prop} (H : I2 j M κ lam) (hr : Strict r) (C : Cuts r)
    (s t : P) :
    ((H.scaled C t).target (H.ladder.groupedCode (H.scaled C s).good) ↔ r s t) ∧
    ((∃ k, Good k ∧ C.map H.embedding.restrict s = C.map H.embedding.restrict t ⋆ k ∧
        ∀ l, Good l → C.map H.embedding.restrict s = C.map H.embedding.restrict t ⋆ l → l = k) ↔ r s t) ∧
    (InUlt (C.map H.embedding.restrict t) (Graph (C.map H.embedding.restrict s)) ↔ r s t) ∧
    (Readable (C.map H.embedding.restrict t) (C.map H.embedding.restrict s) ↔ r s t) :=
  ⟨(H.ladder.groupedCode_derived_iff H.start (H.scaled C s).good
      (H.scaled C t).good).trans (H.scaled_order C hr s t),
    C.unique_application_iff H.start hr s t,C.graph_iff H.start hr s t,C.readable_iff H.start hr s t⟩

end Mitchell

#print axioms Mitchell.application_cancel
#print axioms Mitchell.joint_relation_realization
