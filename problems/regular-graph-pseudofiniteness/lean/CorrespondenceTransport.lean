import TaggedTopTypes

/-! Exact complete-type projections and transport. A target whose points
lie in source or parameter copies has a tuple of actual translated
source terms. This gives the fiber bijection on maximal types. -/
namespace GarciaRegular
open ActTerm
open scoped Classical
universe u v w
variable {G : Type u} [Group G] {P : Type v} [Fintype P] {F : Type w} [Fintype F]

omit [Fintype P] [Fintype F] in
def ActTerm.reindex (f : Fin n → Fin m) (t : ActTerm G P n) : ActTerm G P m :=
  ⟨t.coeff,t.name.map f id⟩

omit [Fintype P] [Fintype F] in
lemma ActTerm.eval_reindex (f : Fin n → Fin m) (t : ActTerm G P n) (ρ : P → Point G) (x : Fin m → Point G) :
    (t.reindex f).eval ρ x=t.eval ρ (x ∘ f) := by
  rcases t with ⟨g,i|p⟩ <;> rfl

def restrictKey (f : Fin n → Fin m) (K : TKey G P F m) : TKey G P F n :=
  (K.1 ∘ f,{e | (e.1.reindex f,e.2.reindex f)∈K.2})

omit [Fintype P] [Fintype F] in
lemma restrict_key (ρ : P → Point G) (f : Fin n → Fin m) (x : Tup G F m) :
    restrictKey f (key ρ x)=key ρ (x∘f) := by
  apply Prod.ext
  · rfl
  · ext e
    simp [restrictKey,key,completeType,ActTerm.eval_reindex,points,Function.comp_def]
    rfl

/-- Combine two tuples in order, using standard finite concatenation. -/
def join (x : Tup G F n) (y : Tup G F m) : Tup G F (n+m) := Fin.append x y
omit [Group G] [Fintype F] in
@[simp] lemma join_left (x : Tup G F n) (y : Tup G F m) (i : Fin n) : join x y (Fin.castAdd m i)=x i := by simp [join]
omit [Group G] [Fintype F] in
@[simp] lemma join_right (x : Tup G F n) (y : Tup G F m) (i : Fin m) : join x y (Fin.natAdd n i)=y i := by simp [join]

omit [Group G] [Fintype F] in
lemma split_join (z : Tup G F (n+m)) : join (z ∘ Fin.castAdd m) (z ∘ Fin.natAdd n)=z := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Function.comp_def]

omit [Fintype P] [Fintype F] in
lemma left_key (ρ : P → Point G) (x : Tup G F n) (y : Tup G F m) :
    restrictKey (Fin.castAdd m) (key ρ (join x y))=key ρ x := by
  rw [restrict_key]
  congr 1
  funext i; simp
omit [Fintype P] [Fintype F] in
lemma right_key (ρ : P → Point G) (x : Tup G F n) (y : Tup G F m) :
    restrictKey (Fin.natAdd n) (key ρ (join x y))=key ρ y := by
  rw [restrict_key]
  congr 1
  funext i; simp

/- A point in a source or parameter copy is a genuine translation
of one source or parameter value. -/
omit [Fintype F] in
lemma exists_term_of_label (ρ : P → Point G) (x : Tup G F n) (z : Point G)
    (h : z.2∈varLabels (points x) ∪ paramLabels ρ) : ∃ t : ActTerm G P n, t.eval ρ (points x)=z := by
  classical
  obtain ⟨v,hv⟩ : ∃ v : Fin n ⊕ P, (value ρ (points x) v).2=z.2 := by
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact ⟨.inl i,hi⟩
    · obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
      exact ⟨.inr p,hp⟩
  refine ⟨⟨z.1*(value ρ (points x) v).1⁻¹,v⟩,?_⟩
  exact Prod.ext (by simp [eval,act,mul_assoc]) hv

def lower (r : Fin m → ActTerm G P n) (t : ActTerm G P (n+m)) : ActTerm G P n :=
  match t.name with
  | .inr p => ⟨t.coeff,.inr p⟩
  | .inl i => Fin.addCases (fun j => ⟨t.coeff,.inl j⟩) (fun j => (r j).shift t.coeff) i

omit [Fintype P] [Fintype F] in
lemma eval_lower (ρ : P → Point G) (x : Tup G F n) (y : Tup G F m) (r : Fin m → ActTerm G P n)
    (hr : ∀ j, (r j).eval ρ (points x)=(y j).1) (t : ActTerm G P (n+m)) :
    (lower r t).eval ρ (points x)=t.eval ρ (points (join x y)) := by
  rcases t with ⟨g,i|p⟩
  · refine Fin.addCases ?_ (fun j => ?_) i
    · intro j
      simp [lower,eval,value,points]
    · simp only [lower,Fin.addCases_right,eval_shift]
      rw [hr]
      simp [eval,value,points]
  · rfl

/- Same source complete type allows exact transport of the whole pair
whenever every target copy is already in the source/parameter tuple. -/
omit [Fintype F] in
theorem transport_target (ρ : P → Point G) {x x' : Tup G F n} (y : Tup G F m)
    (he : key ρ x=key ρ x') (hy : ∀ j, (points y j).2∈varLabels (points x) ∪ paramLabels ρ) :
    ∃ y', key ρ (join x y)=key ρ (join x' y') := by
  classical
  choose r hr using fun j => exists_term_of_label ρ x (points y j) (hy j)
  let y' : Tup G F m := fun j => ((r j).eval ρ (points x'),tags y j)
  have et : tags x=tags x' := congrArg Prod.fst he
  have ep : completeType ρ (points x)=completeType ρ (points x') := congrArg Prod.snd he
  refine ⟨y',Prod.ext ?_ ?_⟩
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [key,tags] using congrFun et j
    · simp [key,tags,y']
  · ext e
    change e.1.eval ρ (points (join x y)) = e.2.eval ρ (points (join x y)) ↔
      e.1.eval ρ (points (join x' y')) = e.2.eval ρ (points (join x' y'))
    rw [←eval_lower ρ x y r hr e.1,←eval_lower ρ x y r hr e.2,
        ←eval_lower ρ x' y' r (fun _ => rfl) e.1,←eval_lower ρ x' y' r (fun _ => rfl) e.2]
    exact Set.ext_iff.mp ep (lower r e.1,lower r e.2)

/- Over a fixed source tuple, such a target is uniquely determined
by the complete type of the pair. -/
omit [Fintype F] in
theorem target_type_injective (ρ : P → Point G) (x : Tup G F n) {y y' : Tup G F m}
    (hy : ∀ j, (points y j).2∈varLabels (points x) ∪ paramLabels ρ)
    (h : key ρ (join x y)=key ρ (join x y')) : y=y' := by
  funext j
  have ht : tags (join x y)=tags (join x y') := congrArg Prod.fst h
  have hp : completeType ρ (points (join x y))=completeType ρ (points (join x y')) := congrArg Prod.snd h
  apply Prod.ext
  · obtain ⟨t,ht0⟩ := exists_term_of_label ρ x (points y j) (hy j)
    let v : ActTerm G P (n+m) := ⟨1,.inl (Fin.natAdd n j)⟩
    let lt := t.reindex (Fin.castAdd m)
    have hv : v.eval ρ (points (join x y))=(y j).1 := by simp [v,eval,act,value,points]
    have hv' : v.eval ρ (points (join x y'))=(y' j).1 := by simp [v,eval,act,value,points]
    have read (z : Tup G F m) : lt.eval ρ (points (join x z))=t.eval ρ (points x) := by
      rw [ActTerm.eval_reindex]
      congr 1
      funext i; simp [points]
    have he : (v,lt)∈completeType ρ (points (join x y)) := by
      change v.eval ρ _=lt.eval ρ _
      rw [hv,read,ht0]; rfl
    have he' : (v,lt)∈completeType ρ (points (join x y')) := hp ▸ he
    change v.eval ρ _=lt.eval ρ _ at he'
    rw [hv',read,ht0] at he'
    exact he'.symm
  · simpa [tags] using congrFun ht (Fin.natAdd n j)

#print axioms transport_target
#print axioms target_type_injective
end GarciaRegular
