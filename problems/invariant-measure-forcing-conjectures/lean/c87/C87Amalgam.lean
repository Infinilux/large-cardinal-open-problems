import C87Random

open FirstOrder FirstOrder.Language CategoryTheory Set
open scoped Classical
namespace InvariantMeasureSeparator
noncomputable section
universe u v w
variable {L : Language.{u,v}} [L.IsRelational]

/-- Pull back the relational structure along a map, and along injections
obtain an actual first-order structure embedding. -/
@[instance_reducible] def pull {A B : Type w} [L.Structure B] (f : A → B) : L.Structure A where
  funMap := fun {_} g => isEmptyElim g
  RelMap := fun r v => Structure.RelMap r (f ∘ v)

def pullEmbedding {A B : Type w} [L.Structure B] (f : A ↪ B) : @L.Embedding A B (pull f) inferInstance := by
  let _ : L.Structure A := pull f
  exact {toEmbedding := f, map_fun' := fun {_} g => isEmptyElim g, map_rel' := fun _ _ => Iff.rfl}

abbrev Class (L : Language.{u,v}) := Set (Bundled.{w} L.Structure)

/-- Source hereditary property, also allowing uncountably many isomorphism
types, as in Definition 2.30. -/
def HP (K : Class L) : Prop :=
  ∀ (A B : Bundled.{w} L.Structure), Finite A → B ∈ K → Nonempty (A ↪[L] B) → A ∈ K

def JEP (K : Class L) : Prop :=
  ∀ (A B : Bundled.{w} L.Structure), A ∈ K → B ∈ K →
    ∃ (P : Bundled.{w} L.Structure), P ∈ K ∧ Nonempty (A ↪[L] P) ∧ Nonempty (B ↪[L] P)

def SAP (K : Class L) : Prop :=
  ∀ (A B C : Bundled.{w} L.Structure), A ∈ K → B ∈ K → C ∈ K →
    ∀ (f : A ↪[L] B) (g : A ↪[L] C), ∃ (P : Bundled.{w} L.Structure), P ∈ K ∧
      ∃ (e : B ↪[L] P) (d : C ↪[L] P),
        (∀ a, e (f a)=d (g a)) ∧ Set.range e ∩ Set.range d = Set.range (fun a => e (f a))

/-- Strong disjoint joint embedding follows by amalgamating the common
empty substructure. JEP deals also with nullary predicates. -/
theorem disjoint_jep (K : Class L) (hh : HP K) (hj : JEP K) (hs : SAP K)
    (A B : Bundled.{w} L.Structure) (hA : A∈K) (hB : B∈K) :
    ∃ (P : Bundled.{w} L.Structure), P∈K ∧ ∃ (e : A ↪[L] P) (d : B ↪[L] P),
      Disjoint (Set.range e) (Set.range d) := by
  obtain ⟨P,hP,⟨e⟩,⟨d⟩⟩ := hj A B hA hB
  let E : Type w := PEmpty
  let f0 : E ↪ A := ⟨PEmpty.elim,fun x _ _ => x.elim⟩
  let _ : L.Structure E := pull f0
  let f : E ↪[L] A := pullEmbedding f0
  let g : E ↪[L] B := {
    toEmbedding := ⟨PEmpty.elim,fun x _ _ => x.elim⟩
    map_fun' := fun {_} g => isEmptyElim g
    map_rel' := by
      intro n r v
      have he : e ∘ f ∘ v = d ∘ PEmpty.elim ∘ v := funext fun i => (v i).elim
      have h1 := e.map_rel r (f ∘ v)
      have h2 := d.map_rel r (PEmpty.elim ∘ v)
      rw [← he] at h2
      exact h2.symm.trans (h1.trans (f.map_rel r v)) }
  let E0 : Bundled.{w} L.Structure := @Bundled.of L.Structure E inferInstance
  have hE : E0 ∈ K := hh E0 A (inferInstanceAs (Finite E)) hA ⟨f⟩
  obtain ⟨Q,hQ,e',d',_,hd⟩ := hs E0 A B hE hA hB f g
  refine ⟨Q,hQ,e',d',?_⟩
  rw [Set.disjoint_iff_inter_eq_empty,hd]
  ext x; constructor
  · rintro ⟨y,_⟩; exact y.elim
  · exact False.elim

/-- Finite labelled structures belonging to the actual class K. -/
structure Condition (K : Class L) (X : Type w) where
  dom : Finset X
  str : L.Structure ↥dom
  mem : @Bundled.of L.Structure ↥dom str ∈ K

/-- Strengthening preserves the old interpretation and its vertex labels. -/
def Extends {K : Class L} {X : Type w} (q p : Condition K X) : Prop :=
  ∃ e : @L.Embedding ↥p.dom ↥q.dom p.str q.str, ∀ x, (e x).val = x.val

omit [L.IsRelational] in
theorem extends_refl {K : Class L} {X : Type w} (p : Condition K X) : Extends p p := by
  let _ := p.str
  exact ⟨Language.Embedding.refl L _,fun _ => rfl⟩

omit [L.IsRelational] in
theorem extends_trans {K : Class L} {X : Type w} {r q p : Condition K X}
    (h : Extends r q) (g : Extends q p) : Extends r p := by
  let _ := p.str
  let _ := q.str
  let _ := r.str
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := g
  exact ⟨e.comp d,fun x => (he (d x)).trans (hd x)⟩

theorem combine {K : Class L} {X : Type w} (hh : HP K) (hj : JEP K) (hs : SAP K)
    (p q : Condition K X) (hd : Disjoint p.dom q.dom) :
    ∃ t : Condition K X, t.dom = p.dom ∪ q.dom ∧ Extends t p ∧ Extends t q := by
  let _ := p.str
  let _ := q.str
  obtain ⟨P,hP,e,f,hef⟩ := disjoint_jep K hh hj hs (Bundled.of ↥p.dom) (Bundled.of ↥q.dom) p.mem q.mem
  let D := p.dom ∪ q.dom
  let g0 (x : ↥D) : P := if h : x.val ∈ p.dom then e ⟨x.val,h⟩ else
    f ⟨x.val,(Finset.mem_union.mp x.property).resolve_left h⟩
  let ip : ↥p.dom ↪ ↥D := ⟨fun x => ⟨x.val,Finset.mem_union_left _ x.property⟩,
    fun x y h => Subtype.ext (congrArg (fun z : ↥D => z.val) h)⟩
  let iq : ↥q.dom ↪ ↥D := ⟨fun x => ⟨x.val,Finset.mem_union_right _ x.property⟩,
    fun x y h => Subtype.ext (congrArg (fun z : ↥D => z.val) h)⟩
  have hep (x : ↥p.dom) : g0 (ip x) = e x := by
    simp only [g0,show (ip x).val ∈ p.dom from x.property,↓reduceDIte]
    rfl
  have hfp (x : ↥q.dom) : g0 (iq x) = f x := by
    have hn : x.val ∉ p.dom := fun h => (Finset.disjoint_left.mp hd) h x.property
    simp only [g0,show (iq x).val ∉ p.dom from hn,↓reduceDIte]
    rfl
  have hg : Function.Injective g0 := by
    intro x y h
    by_cases hx : x.val ∈ p.dom <;> by_cases hy : y.val ∈ p.dom
    · have he' : e ⟨x.val,hx⟩ = e ⟨y.val,hy⟩ := by simpa [g0,hx,hy] using h
      exact Subtype.ext (congrArg (fun z : ↥p.dom => z.val) (e.injective he'))
    · have he' : e ⟨x.val,hx⟩ = f ⟨y.val,(Finset.mem_union.mp y.property).resolve_left hy⟩ := by
        simpa [g0,hx,hy] using h
      exact (Set.disjoint_left.mp hef ⟨_,rfl⟩ ⟨_,he'.symm⟩).elim
    · have he' : f ⟨x.val,(Finset.mem_union.mp x.property).resolve_left hx⟩ = e ⟨y.val,hy⟩ := by
        simpa [g0,hx,hy] using h
      exact (Set.disjoint_left.mp hef ⟨_,rfl⟩ ⟨_,he'⟩).elim
    · have he' : f ⟨x.val,(Finset.mem_union.mp x.property).resolve_left hx⟩ =
          f ⟨y.val,(Finset.mem_union.mp y.property).resolve_left hy⟩ := by simpa [g0,hx,hy] using h
      exact Subtype.ext (congrArg (fun z : ↥q.dom => z.val) (f.injective he'))
  let g : ↥D ↪ P := ⟨g0,hg⟩
  let _ : L.Structure ↥D := pull g
  let t : Condition K X := ⟨D,pull g,hh (Bundled.of ↥D) P (inferInstanceAs (Finite ↥D)) hP ⟨pullEmbedding g⟩⟩
  let ep : ↥p.dom ↪[L] ↥D := {
    toEmbedding := ip
    map_fun' := fun {_} r => isEmptyElim r
    map_rel' := by
      intro n r v
      change Structure.RelMap r (g ∘ ip ∘ v) ↔ Structure.RelMap r v
      have he' : g ∘ ip ∘ v = e ∘ v := funext (fun i => hep (v i))
      rw [he']; exact e.map_rel r v }
  let eq : ↥q.dom ↪[L] ↥D := {
    toEmbedding := iq
    map_fun' := fun {_} r => isEmptyElim r
    map_rel' := by
      intro n r v
      change Structure.RelMap r (g ∘ iq ∘ v) ↔ Structure.RelMap r v
      have he' : g ∘ iq ∘ v = f ∘ v := funext (fun i => hfp (v i))
      rw [he']; exact f.map_rel r v }
  exact ⟨t,rfl,⟨ep,fun _ => rfl⟩,⟨eq,fun _ => rfl⟩⟩

/-- Combine finitely many mutually disjoint labelled structures with a
base condition disjoint from their labels. No extra vertices are added. -/
theorem combine_many {K : Class L} {X : Type w} {ι : Type} (hh : HP K) (hj : JEP K) (hs : SAP K)
    (p : Condition K X) (q : ι → Condition K X) (F : Finset ι)
    (hd : ∀ i ∈ F, Disjoint p.dom (q i).dom)
    (hdd : ∀ i ∈ F, ∀ j ∈ F, i≠j → Disjoint (q i).dom (q j).dom) :
    ∃ t : Condition K X, t.dom=p.dom ∪ F.biUnion (fun i => (q i).dom) ∧
      Extends t p ∧ ∀ i∈F, Extends t (q i) := by
  classical
  revert hd hdd
  induction F using Finset.induction_on with
  | empty => intro _ _; exact ⟨p,by simp,extends_refl _,by simp⟩
  | @insert i F hi ih =>
      intro hd hdd
      obtain ⟨t,ht,htp,htq⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk hn => hdd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hn)
      have hti : Disjoint t.dom (q i).dom := by
        rw [ht,Finset.disjoint_union_left]
        refine ⟨hd _ (Finset.mem_insert_self _ _),?_⟩
        apply Finset.disjoint_left.mpr
        intro x hx hy
        obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hx
        exact Finset.disjoint_left.mp (hdd j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)
          (fun he => hi (he ▸ hj))) hx hy
      obtain ⟨z,hz,hzt,hzi⟩ := combine hh hj hs t (q i) hti
      refine ⟨z,?_,extends_trans hzt htp,?_⟩
      · rw [hz,ht,Finset.biUnion_insert]
        ac_rfl
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hzi
        · exact extends_trans hzt (htq j hj)

#print axioms disjoint_jep
#print axioms combine_many
end
end InvariantMeasureSeparator
