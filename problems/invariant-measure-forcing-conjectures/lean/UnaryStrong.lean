import UnaryFraisse

namespace UnaryRandomCounterexample
open FirstOrder FirstOrder.Language CategoryTheory Set
noncomputable section
open scoped Classical

/-- Strong amalgamation, with no extra identification of elements. -/
def StrongAP : Prop :=
  ∀ (M N P : Bundled.{0} L.Structure), M ∈ K → N ∈ K → P ∈ K →
  ∀ (f : M ↪[L] N) (g : M ↪[L] P), ∃ (Q : Bundled.{0} L.Structure), Q ∈ K ∧
     ∃ (u : N ↪[L] Q) (v : P ↪[L] Q),
      (∀ m, u (f m) = v (g m)) ∧
      Set.range u ∩ Set.range v = Set.range (fun m => u (f m))

theorem K_strongAP : StrongAP := by
  intro M N P hM hN hP f g
  let _ : Finite N := hN
  let _ : Finite P := hP
  let Extra := {n : N // n ∉ Set.range f}
  let Q := P ⊕ Extra
  let q : Q → Bool := Sum.elim color (fun x => color x.val)
  let _ : L.Structure Q := unaryStructure q
  let u0 (n : N) : Q := if h : ∃ m, f m = n then Sum.inl (g h.choose) else Sum.inr ⟨n,h⟩
  have huf (m : M) : u0 (f m) = Sum.inl (g m) := by
    simp [u0]
  have hu0 : Function.Injective u0 := by
    intro a b hab
    by_cases ha : ∃ m, f m = a
    · by_cases hb : ∃ m, f m = b
      · have e : Sum.inl (g ha.choose) = (Sum.inl (g hb.choose) : Q) := by
          simpa only [u0,ha,hb,↓reduceDIte] using hab
        rw [← ha.choose_spec, ← hb.choose_spec,g.injective (Sum.inl.inj e)]
      · have e : Sum.inl (g ha.choose) = (Sum.inr ⟨b,hb⟩ : Q) := by simpa only [u0,ha,hb,↓reduceDIte] using hab
        cases e
    · by_cases hb : ∃ m, f m = b
      · have e : Sum.inr ⟨a,ha⟩ = (Sum.inl (g hb.choose) : Q) := by simpa only [u0,ha,hb,↓reduceDIte] using hab
        cases e
      · have e : Sum.inr ⟨a,ha⟩ = (Sum.inr ⟨b,hb⟩ : Q) := by simpa only [u0,ha,hb,↓reduceDIte] using hab
        exact congrArg Subtype.val (Sum.inr.inj e)
  have huColor (n : N) : color (u0 n) = color n := by
    change @color Q (unaryStructure q) (u0 n) = color n
    rw [color_of]
    by_cases h : ∃ m, f m = n
    · have hc := embedding_color g h.choose
      rw [← h.choose_spec]
      rw [huf]
      exact hc.trans (embedding_color f h.choose).symm
    · simp [u0,h,q]
  let u := coloredEmbedding (⟨u0,hu0⟩ : N ↪ Q) huColor
  let v := coloredEmbedding (⟨Sum.inl,Sum.inl_injective⟩ : P ↪ Q) (fun x => color_of q (Sum.inl x))
  refine ⟨Bundled.of Q, (inferInstance : Finite Q),u,v,fun m => huf m,?_⟩
  ext x
  constructor
  · rintro ⟨⟨n,hn⟩,⟨p,hp⟩⟩
    change u0 n = x at hn
    change Sum.inl p = x at hp
    by_cases h : ∃ m, f m = n
    · exact ⟨h.choose,by change u0 (f h.choose) = x; rw [h.choose_spec,hn]⟩
    · have he : (Sum.inr ⟨n,h⟩ : Q) = Sum.inl p := by simpa [u0,h] using hn.trans hp.symm
      cases he
  · rintro ⟨m,rfl⟩
    exact ⟨⟨f m,rfl⟩,⟨g m,(huf m).symm⟩⟩

/-- All compatible labelled finite unary structures glue on the union;
all inclusion maps are actual first-order structure embeddings. -/
theorem native_nDAP {Ω : Type} (n : ℕ) (D : Fin n → Finset Ω)
    (S : ∀ i : Fin n, L.Structure ↥(D i))
    (h : ∀ i j (x : Ω) (hi : x ∈ D i) (hj : x ∈ D j),
          @color _ (S i) ⟨x,hi⟩ = @color _ (S j) ⟨x,hj⟩) :
    ∃ (s : L.Structure ↥(Finset.univ.biUnion D)),
      (@Bundled.of L.Structure ↥(Finset.univ.biUnion D) s ∈ K) ∧
      ∀ i, ∃ e : @L.Embedding ↥(D i) ↥(Finset.univ.biUnion D) (S i) s,
        ∀ x, (e x).val = x.val := by
  obtain ⟨q,hq⟩ := every_nDAP n D (fun i => @color _ (S i)) h
  let s := unaryStructure q
  refine ⟨s,?_,?_⟩
  · exact inferInstanceAs (Finite ↥(Finset.univ.biUnion D))
  · intro i
    let _ : L.Structure ↥(D i) := S i
    let _ : L.Structure ↥(Finset.univ.biUnion D) := s
    let f : ↥(D i) ↪ ↥(Finset.univ.biUnion D) :=
      ⟨fun x => ⟨x.val,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,x.property⟩⟩,
       fun a b h => Subtype.ext (congrArg (fun z : ↥(Finset.univ.biUnion D) => z.val) h)⟩
    have hf (x : ↥(D i)) : color (f x) = color x := (color_of q (f x)).trans (hq i x)
    exact ⟨coloredEmbedding f hf,fun x => rfl⟩

#print axioms K_strongAP
#print axioms native_nDAP
end
end UnaryRandomCounterexample
