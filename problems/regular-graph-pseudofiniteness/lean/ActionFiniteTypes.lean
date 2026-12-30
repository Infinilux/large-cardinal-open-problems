import ActionTopTypes

/-! Finite maximal-dimensional complete atomic type space, with no
assumption that all types of the regular action are finite. -/
namespace GarciaRegular
open ActTerm
open scoped Classical
universe u v
variable {G : Type u} [Group G] {P : Type v} [Fintype P]

abbrev Atom (G : Type u) (P : Type v) (n : ℕ) := ActTerm G P n × ActTerm G P n

def completeType (ρ : P → Point G) (x : Fin n → Point G) : Set (Atom G P n) :=
  {e | e.1.eval ρ x = e.2.eval ρ x}

def ratio (ρ : P → Point G) (x : Fin n → Point G) (u v : Fin n ⊕ P) : G :=
  (value ρ x u).1 * (value ρ x v).1⁻¹

omit [Fintype P] in
lemma atom_ratio {ρ : P → Point G} {x : Fin n → Point G} {a b : ActTerm G P n}
    (h : a.eval ρ x=b.eval ρ x) : ratio ρ x a.name b.name = a.coeff⁻¹*b.coeff := by
  have e : a.coeff * (value ρ x a.name).1 = b.coeff * (value ρ x b.name).1 := congrArg (fun z : Point G => z.1) h
  unfold ratio
  calc
    _ = a.coeff⁻¹ * (a.coeff * (value ρ x a.name).1) * (value ρ x b.name).1⁻¹ := by group
    _ = _ := by rw [e]; group

omit [Fintype P] in
lemma atom_of_ratio {ρ : P → Point G} {x : Fin n → Point G} {a b : ActTerm G P n}
    (h : ratio ρ x a.name b.name = a.coeff⁻¹*b.coeff)
    (hl : (value ρ x a.name).2=(value ρ x b.name).2) : a.eval ρ x=b.eval ρ x := by
  apply Prod.ext
  · change a.coeff*(value ρ x a.name).1=b.coeff*(value ρ x b.name).1
    calc
      _ = a.coeff * ratio ρ x a.name b.name * (value ρ x b.name).1 := by unfold ratio; group
      _ = _ := by rw [h]; group
  · exact hl

omit [Fintype P] in
lemma connected_other {ρ : P → Point G} {q : ActionQF G P n} {x y : Fin n → Point G}
    (agree : ∀ a b, (a,b) ∈ q.atoms → (a.eval ρ x=b.eval ρ x ↔ a.eval ρ y=b.eval ρ y))
    {u v : Fin n ⊕ P} (h : Connected ρ x q u v) :
    Connected ρ y q u v ∧ ratio ρ x u v = ratio ρ y u v := by
  induction h with
  | rel u v h =>
    rcases h with ⟨a,b,ha,rfl,rfl,he⟩|⟨p,p',rfl,rfl,he⟩
    · have he' := (agree a b ha).mp he
      exact ⟨connected_edge (Or.inl ⟨a,b,ha,rfl,rfl,he'⟩),(atom_ratio he).trans (atom_ratio he').symm⟩
    · exact ⟨connected_edge (Or.inr ⟨p,p',rfl,rfl,he⟩),rfl⟩
  | refl => exact ⟨connected_refl ρ y q _,by simp [ratio]⟩
  | symm u v _ ih =>
    refine ⟨ih.1.symm,?_⟩
    have eq := congrArg Inv.inv ih.2
    simpa [ratio,mul_inv_rev] using eq
  | trans u v w _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1,?_⟩
    calc
      ratio ρ x u w = ratio ρ x u v * ratio ρ x v w := by unfold ratio; group
      _ = ratio ρ y u v * ratio ρ y v w := by rw [ih.2,ih'.2]
      _ = ratio ρ y u w := by unfold ratio; group

/-- Any two maximal-dimensional tuples with identical truth on the
finitely many displayed atoms have exactly the same complete type. -/
theorem top_type_agree (ρ : P → Point G) (q : ActionQF G P n) {x y : Fin n → Point G}
    (hx : MaxDim ρ q x) (hy : MaxDim ρ q y)
    (h : ∀ a b, (a,b) ∈ q.atoms → (a.eval ρ x=b.eval ρ x ↔ a.eval ρ y=b.eval ρ y)) :
    completeType ρ x = completeType ρ y := by
  have forward (x y : Fin n → Point G) (hx : MaxDim ρ q x)
      (h : ∀ a b, (a,b) ∈ q.atoms → (a.eval ρ x=b.eval ρ x ↔ a.eval ρ y=b.eval ρ y))
      (a b : ActTerm G P n) (ha : a.eval ρ x=b.eval ρ x) : a.eval ρ y=b.eval ρ y := by
    have hl : (a.eval ρ x).2 = (b.eval ρ x).2 := congrArg (fun z : Point G => z.2) ha
    have conn := top_connected ρ q x hx a.name b.name hl
    obtain ⟨conn',ratioEq⟩ := connected_other h conn
    exact atom_of_ratio (ratioEq.symm.trans (atom_ratio ha)) conn'.sameLabel
  ext e
  exact ⟨forward x y hx h e.1 e.2,forward y x hy (fun a b hab => (h a b hab).symm) e.1 e.2⟩

def TopTypes (ρ : P → Point G) (q : ActionQF G P n) : Set (Set (Atom G P n)) :=
  {T | ∃ x, MaxDim ρ q x ∧ completeType ρ x = T}

/-- The full atomic types of maximal dimension form a finite set,
although arbitrary lower-dimensional types need not. -/
theorem finite_top_types (ρ : P → Point G) (q : ActionQF G P n) : (TopTypes ρ q).Finite := by
  classical
  let trace (T : Set (Atom G P n)) := (q.atoms.toFinset).filter fun e => e∈T
  apply Set.Finite.of_injOn (f:=trace) (t:=↑q.atoms.toFinset.powerset)
  · intro T hT
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · rintro T ⟨x,hx,rfl⟩ U ⟨y,hy,rfl⟩ he
    apply top_type_agree ρ q hx hy
    intro a b hab
    have hm : (a,b)∈q.atoms.toFinset := List.mem_toFinset.mpr hab
    have e := Finset.ext_iff.mp he (a,b)
    simpa [trace,Finset.mem_filter,hm,completeType] using e
  · exact Finset.finite_toSet _

#print axioms finite_top_types
end GarciaRegular
