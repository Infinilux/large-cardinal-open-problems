import Mathlib.ModelTheory.Fraisse
import Mathlib.Logic.Equiv.Fintype
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.Sum

open FirstOrder FirstOrder.Language CategoryTheory Set
open scoped Classical Cardinal
namespace FraisseForcingSeparation
noncomputable section

/-- The native relational language with one unary predicate for each i. -/
def L (I : Type) : Language := ⟨fun _ => Empty, fun n => PLift (n=1) × I⟩
instance (I : Type) : (L I).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

def U {I : Type} (i : I) : (L I).Relations 1 := (⟨rfl⟩,i)

def atom {I A : Type} [ (L I).Structure A ] (i : I) (x : A) : Prop :=
  Structure.RelMap (U i) (fun _ => x)

/-- Every predicate is interpreted according to the color pattern. -/
@[instance_reducible] def coloredStructure {I S A : Type} (pat : S → I → Prop) (c : A → S) : (L I).Structure A where
  funMap := fun {_} r => Empty.elim r
  RelMap := fun r v => ∀ j, pat (c (v j)) r.2

theorem atom_of {I S A : Type} (pat : S → I → Prop) (c : A → S) (x : A) (i : I) :
    @atom I A (coloredStructure pat c) i x ↔ pat (c x) i := by
  change (∀ _ : Fin 1, pat (c x) i) ↔ pat (c x) i
  exact ⟨fun h => h 0,fun h _ => h⟩

theorem rel_iff_atom {I A : Type} [(L I).Structure A] {n : ℕ} (r : (L I).Relations n) (v : Fin n → A) :
    Structure.RelMap r v ↔ ∀ j, atom r.2 (v j) := by
  obtain ⟨⟨h⟩,i⟩ := r
  subst n
  have hv : v = fun _ => v 0 := funext (fun j => congrArg v (Subsingleton.elim j 0))
  rw [hv]
  change atom i (v 0) ↔ ∀ _ : Fin 1, atom i (v 0)
  exact ⟨fun h _ => h, fun h => h 0⟩

theorem embedding_atom {I A B : Type} [(L I).Structure A] [(L I).Structure B] (e : A ↪[L I] B) (i : I) (x : A) :
    atom i (e x) ↔ atom i x := e.map_rel (U i) (fun _ => x)

def unaryEmbedding {I A B : Type} [(L I).Structure A] [(L I).Structure B]
    (f : A ↪ B) (h : ∀ (i : I) (x : A), atom i (f x) ↔ atom i x) : A ↪[L I] B where
  toEmbedding := f
  map_fun' := fun {_} r => Empty.elim r
  map_rel' := by intro n r v; simp [rel_iff_atom,Function.comp_def,h]

def unaryEquiv {I A B : Type} [(L I).Structure A] [(L I).Structure B]
    (f : A ≃ B) (h : ∀ (i : I) (x : A), atom i (f x) ↔ atom i x) : A ≃[L I] B where
  toEquiv := f
  map_fun' := fun {_} r => Empty.elim r
  map_rel' := by intro n r v; simp [rel_iff_atom,Function.comp_def,h]

variable {I S : Type} (pat : S → I → Prop)

@[instance_reducible] def std : (L I).Structure (ℕ × S) := coloredStructure pat Prod.snd

def K : Set (Bundled.{0} (L I).Structure) := @Language.age (L I) (ℕ × S) (std pat)

/-- Actual finite structures and native colorings describe exactly the age. -/
theorem mem_iff_coloring (A : Bundled.{0} (L I).Structure) : A∈K pat ↔
    Finite A ∧ ∃ c : A → S, ∀ i x, atom i x ↔ pat (c x) i := by
  constructor
  · intro h
    obtain ⟨hfg,⟨e⟩⟩ := h
    let _ : (L I).Structure (ℕ × S) := std pat
    exact ⟨Structure.fg_iff_finite.mp hfg,fun x => (e x).2,fun i x =>
      (embedding_atom e i x).symm.trans (atom_of pat Prod.snd (e x) i)⟩
  · rintro ⟨hf,c,hc⟩
    let _ : Finite A := hf
    let _ : (L I).Structure (ℕ × S) := std pat
    obtain ⟨f⟩ := nonempty_embedding_nat A
    let e : A ↪ (ℕ × S) := ⟨fun x => (f x,c x),fun x y h => f.injective (congrArg Prod.fst h)⟩
    refine ⟨Structure.FG.of_finite,⟨unaryEmbedding e ?_⟩⟩
    intro i x
    exact (atom_of pat Prod.snd (e x) i).trans (hc i x).symm

/-- The standard colored structure is ultrahomogeneous even when S is
uncountable. Mathlib's countable Fraisse class restriction is not used. -/
theorem std_ultrahomogeneous (hp : Function.Injective pat) : @IsUltrahomogeneous (L I) (ℕ × S) (std pat) := by
  let _ : (L I).Structure (ℕ × S) := std pat
  intro D hD f
  let _ : Finite D := hD.finite
  have hpres (x : D) : (f x).2 = x.val.2 := by
    apply hp
    funext i
    apply propext
    exact (atom_of pat Prod.snd (f x) i).symm.trans ((embedding_atom f i x).trans
      ((embedding_atom D.subtype i x).symm.trans (atom_of pat Prod.snd x.val i)))
  let fiber (s : S) := {x : ℕ × S // x.2=s}
  let dom (s : S) := {x : D // x.val.2=s}
  have he (s : S) : ∃ e : Equiv.Perm (fiber s), ∀ x : dom s,
      e ⟨x.val.val,x.property⟩ = ⟨f x.val,(hpres x.val).trans x.property⟩ := by
    let a : dom s → fiber s := fun x => ⟨x.val.val,x.property⟩
    let b : dom s → fiber s := fun x => ⟨f x.val,(hpres x.val).trans x.property⟩
    exact Equiv.Perm.exists_extending_pair a b
      (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : fiber s => z.val) h)))
      (fun x y h => Subtype.ext (f.injective (congrArg (fun z : fiber s => z.val) h)))
  choose e he using he
  let g : (ℕ × S) ≃ (ℕ × S) := (Equiv.sigmaFiberEquiv (Prod.snd : ℕ × S → S)).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv Prod.snd))
  have hg (x : ℕ × S) : (g x).2=x.2 := (e x.2 ⟨x,rfl⟩).property
  let G := unaryEquiv g (fun i x => (atom_of pat Prod.snd (g x) i).trans
    ((by rw [hg x] : pat (g x).2 i ↔ pat x.2 i).trans (atom_of pat Prod.snd x i).symm))
  refine ⟨G,?_⟩
  apply Language.Embedding.ext
  intro x
  change f x = g x.val
  exact (congrArg Subtype.val (he x.val.2 ⟨x,rfl⟩)).symm

/-- Source Fraisse definition has no countability-of-isomorphism-types
clause; the cardinal bound is an explicit separate hypothesis in C8.1. -/
def SourceFraisse {I : Type} (K : Set (Bundled.{0} (L I).Structure)) : Prop :=
  K.Nonempty ∧ (∀ A∈K, Finite A) ∧ Hereditary K ∧ JointEmbedding K ∧ Amalgamation K

theorem source_fraisse (hp : Function.Injective pat) : SourceFraisse (K pat) := by
  let _ : (L I).Structure (ℕ × S) := std pat
  exact ⟨age.nonempty _,fun A h => (mem_iff_coloring pat A).mp h |>.1,
    age.hereditary _,age.jointEmbedding _,(std_ultrahomogeneous pat hp).amalgamation_age⟩

/-- Any finite list of colors represents a native finite structure. -/
def ofList (s : List S) : Bundled.{0} (L I).Structure :=
  @Bundled.of (L I).Structure (Fin s.length) (coloredStructure pat (fun j => s.get j))

theorem ofList_mem (s : List S) : ofList pat s∈K pat := by
  apply (mem_iff_coloring pat _).mpr
  exact ⟨inferInstanceAs (Finite (Fin s.length)),fun j => s.get j,fun i x => atom_of pat _ x i⟩

/-- Each isomorphism type in the age is represented by a finite list of
colors. This is the exact source isomorphism-type bound. -/
theorem list_covers (A : Bundled.{0} (L I).Structure) (hA : A∈K pat) :
    ∃ s : List S, Nonempty (A ≃[L I] ofList pat s) := by
  obtain ⟨hf,c,hc⟩ := (mem_iff_coloring pat A).mp hA
  let _ : Finite A := hf
  let _ : Fintype A := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let s := List.ofFn (fun j => c (e.symm j))
  have hlen : s.length=Fintype.card A := List.length_ofFn
  let t : A ≃ Fin s.length := e.trans (finCongr hlen.symm)
  let _ : (L I).Structure (Fin s.length) := coloredStructure pat (fun j => s.get j)
  have ht (x : A) : s.get (t x)=c x := by
    simp [s,t,e]
  refine ⟨s,⟨unaryEquiv t ?_⟩⟩
  intro i x
  exact (atom_of pat (fun j => s.get j) (t x) i).trans (by rw [ht]; exact (hc i x).symm)

/-- Cardinality of the actual Mathlib quotient of bundled structures by
isomorphism, restricted to the class. -/
theorem iso_bound : #(↥(Quotient.mk' '' K pat)) ≤ Cardinal.lift.{1} #(List S) := by
  let f : ULift.{1} (List S) → ↥(Quotient.mk' '' K pat) := fun s => ⟨Quotient.mk' (ofList pat s.down),⟨_,ofList_mem pat s.down,rfl⟩⟩
  rw [← Cardinal.mk_uLift]
  apply Cardinal.mk_le_of_surjective (f:=f)
  intro q
  obtain ⟨A,hA,hq⟩ := q.property
  obtain ⟨s,he⟩ := list_covers pat A hA
  exact ⟨⟨s⟩,Subtype.ext ((Quotient.sound he).symm.trans hq)⟩

/-- Existence of single-point disagreement in a named predicate, so the
source literal on nonrepeating tuples is nontrivial. -/
def Nontrivial {I : Type} (K : Set (Bundled.{0} (L I).Structure)) : Prop :=
  ∃ (i : I) (A B : Bundled.{0} (L I).Structure), A∈K ∧ B∈K ∧ ∃ (x : A) (y : B), atom i x ∧ ¬ atom i y

theorem nontrivial_of_pattern {s t : S} {i : I} (hs : pat s i) (ht : ¬pat t i) : Nontrivial (K pat) := by
  let A : Bundled.{0} (L I).Structure := @Bundled.of (L I).Structure Unit (coloredStructure pat (fun _ => s))
  let B : Bundled.{0} (L I).Structure := @Bundled.of (L I).Structure Unit (coloredStructure pat (fun _ => t))
  refine ⟨i,A,B,?_,?_,(),(),?_,?_⟩
  · apply (mem_iff_coloring pat A).mpr
    exact ⟨inferInstanceAs (Finite Unit),fun _ => s,fun j x => atom_of pat (fun _ : Unit => s) x j⟩
  · apply (mem_iff_coloring pat B).mpr
    exact ⟨inferInstanceAs (Finite Unit),fun _ => t,fun j x => atom_of pat (fun _ : Unit => t) x j⟩
  · exact (atom_of pat (fun _ : Unit => s) () i).mpr hs
  · exact fun h => ht ((atom_of pat (fun _ : Unit => t) () i).mp h)

#print axioms source_fraisse
#print axioms iso_bound
#print axioms nontrivial_of_pattern
end
end FraisseForcingSeparation
