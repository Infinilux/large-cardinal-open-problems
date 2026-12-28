import C81Class

open FirstOrder FirstOrder.Language CategoryTheory Set
open scoped Classical
namespace FraisseForcingSeparation
noncomputable section
variable {I S : Type} {pat : S → I → Prop}

/-- Embeddings of native structures in the class preserve their uniquely
represented colors. -/
theorem color_preserved (hp : Function.Injective pat) {A B : Type} [(L I).Structure A] [(L I).Structure B]
    (a : A → S) (b : B → S) (ha : ∀ (i : I) x, atom i x ↔ pat (a x) i)
    (hb : ∀ (i : I) x, atom i x ↔ pat (b x) i) (e : A ↪[L I] B) (x : A) : b (e x)=a x := by
  apply hp
  funext i
  apply propext
  exact (hb i (e x)).symm.trans ((embedding_atom e i x).trans (ha i x))

/-- Actual strong amalgamation of the source classes; no additional
vertices of the input structures are identified. -/
def StrongAP {I : Type} (K : Set (Bundled.{0} (L I).Structure)) : Prop :=
  ∀ (A B C : Bundled.{0} (L I).Structure), A∈K → B∈K → C∈K →
    ∀ (f : A ↪[L I] B) (g : A ↪[L I] C), ∃ (P : Bundled.{0} (L I).Structure), P∈K ∧
      ∃ (e : B ↪[L I] P) (d : C ↪[L I] P),
        (∀ x, e (f x)=d (g x)) ∧ Set.range e ∩ Set.range d = Set.range (fun x => e (f x))

theorem strong_amalgamation (hp : Function.Injective pat) : StrongAP (K pat) := by
  intro A B C hA hB hC f g
  obtain ⟨_,a,ha⟩ := (mem_iff_coloring pat A).mp hA
  obtain ⟨hBf,b,hb⟩ := (mem_iff_coloring pat B).mp hB
  obtain ⟨hCf,c,hc⟩ := (mem_iff_coloring pat C).mp hC
  let _ : Finite B := hBf
  let _ : Finite C := hCf
  let Extra := {y : B // y∉Set.range f}
  let P := C ⊕ Extra
  let q : P → S := Sum.elim c (fun x => b x.val)
  let _ : (L I).Structure P := coloredStructure pat q
  let u0 (y : B) : P := if h : ∃ x, f x=y then Sum.inl (g h.choose) else Sum.inr ⟨y,h⟩
  have huf (x : A) : u0 (f x)=Sum.inl (g x) := by simp [u0]
  have hu0 : Function.Injective u0 := by
    intro y z he
    by_cases hy : ∃ x, f x=y
    · by_cases hz : ∃ x, f x=z
      · have hh : Sum.inl (g hy.choose) = (Sum.inl (g hz.choose) : P) := by simpa only [u0,hy,hz,↓reduceDIte] using he
        rw [←hy.choose_spec,←hz.choose_spec,g.injective (Sum.inl.inj hh)]
      · have hh : Sum.inl (g hy.choose) = (Sum.inr ⟨z,hz⟩ : P) := by simpa only [u0,hy,hz,↓reduceDIte] using he
        cases hh
    · by_cases hz : ∃ x, f x=z
      · have hh : Sum.inr ⟨y,hy⟩ = (Sum.inl (g hz.choose) : P) := by simpa only [u0,hy,hz,↓reduceDIte] using he
        cases hh
      · have hh : Sum.inr ⟨y,hy⟩ = (Sum.inr ⟨z,hz⟩ : P) := by simpa only [u0,hy,hz,↓reduceDIte] using he
        exact congrArg Subtype.val (Sum.inr.inj hh)
  have hu (y : B) : q (u0 y)=b y := by
    by_cases h : ∃ x, f x=y
    · have hp1 := color_preserved hp a b ha hb f h.choose
      have hp2 := color_preserved hp a c ha hc g h.choose
      rw [←h.choose_spec,huf]
      exact hp2.trans hp1.symm
    · simp [u0,h,q]
  let u : B ↪[L I] P := unaryEmbedding ⟨u0,hu0⟩ (fun i y =>
    (atom_of pat q (u0 y) i).trans ((by rw [hu y] : pat (q (u0 y)) i ↔ pat (b y) i).trans (hb i y).symm))
  let v : C ↪[L I] P := unaryEmbedding ⟨Sum.inl,Sum.inl_injective⟩ (fun i y =>
    (atom_of pat q (Sum.inl y) i).trans (hc i y).symm)
  have hP : (@Bundled.of (L I).Structure P inferInstance)∈K pat := (mem_iff_coloring pat _).mpr ⟨inferInstanceAs (Finite P),q,fun i x => atom_of pat q x i⟩
  refine ⟨Bundled.of P,hP,u,v,fun x => huf x,?_⟩
  ext z
  constructor
  · rintro ⟨⟨y,hy⟩,⟨x,hx⟩⟩
    change u0 y=z at hy
    change Sum.inl x=z at hx
    by_cases h : ∃ w, f w=y
    · exact ⟨h.choose,by change u0 (f h.choose)=z; rw [h.choose_spec,hy]⟩
    · have hh : (Sum.inr ⟨y,h⟩ : P)=Sum.inl x := by simpa [u0,h] using hy.trans hx.symm
      cases hh
  · rintro ⟨x,rfl⟩
    exact ⟨⟨f x,rfl⟩,⟨g x,(huf x).symm⟩⟩

#print axioms strong_amalgamation
end
end FraisseForcingSeparation
