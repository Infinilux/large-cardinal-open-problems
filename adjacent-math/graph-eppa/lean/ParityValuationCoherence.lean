import ParityValuationEPPA

namespace GraphEPPA.Parity

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
variable {G : SimpleGraph α}

/-- The domain and range are written as parameters so composition is typed. -/
structure PartIso (G : SimpleGraph α) (D R : Finset α) where
  bij : {i // i ∈ D} ≃ {i // i ∈ R}
  preserves : ∀ i j, G.Adj (bij i).val (bij j).val ↔ G.Adj i.val j.val

namespace PartIso

def refl (D : Finset α) : PartIso G D D :=
  ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩

def trans {D R S : Finset α} (e : PartIso G D R) (f : PartIso G R S) : PartIso G D S :=
  ⟨e.bij.trans f.bij,fun i j => (f.preserves (e.bij i) (e.bij j)).trans (e.preserves i j)⟩

def symm {D R : Finset α} (e : PartIso G D R) : PartIso G R D :=
  ⟨e.bij.symm, fun i j => by
    have he := e.preserves (e.bij.symm i) (e.bij.symm j)
    simpa using he.symm⟩

omit [Fintype α] [DecidableEq α] [LinearOrder α] in
theorem ext_bij {D R : Finset α} (e f : PartIso G D R) (h : ∀ i, e.bij i = f.bij i) : e=f := by
  cases e
  cases f
  congr
  exact Equiv.ext h

def toPartial {D R : Finset α} (e : PartIso G D R) : PartialAut G :=
  ⟨D,R,e.bij,e.preserves⟩

end PartIso

noncomputable abbrev Witness (G : SimpleGraph α) := valuationGraph (row (baseline G))
noncomputable abbrev WVertex (G : SimpleGraph α) := Vertex (row (baseline G))
noncomputable abbrev Anchor (G : SimpleGraph α) := embedBaseline G

def ExtendsIso {D R : Finset α} (e : PartIso G D R)
    (u : Automorphism (Witness G)) : Prop :=
  ∀ i : {i // i ∈ D}, u.toEquiv (Anchor G i.val) = Anchor G (e.bij i).val

theorem some_extension {D R : Finset α} (e : PartIso G D R) :
    ∃ u : Automorphism (Witness G), ExtendsIso e u := witness_extends G e.toPartial

def fixExterior {D : Finset α} (e : PartIso G D D) : Equiv.Perm α :=
  e.bij.subtypeCongr (Equiv.refl _)

omit [Fintype α] [LinearOrder α] in
theorem fix_inside {D : Finset α} (e : PartIso G D D) (i : α) (hi : i ∈ D) :
    fixExterior e i = (e.bij ⟨i,hi⟩).val :=
  Equiv.Perm.subtypeCongr.left_apply e.bij (Equiv.refl _) hi

omit [Fintype α] [LinearOrder α] in
theorem fix_outside {D : Finset α} (e : PartIso G D D) (i : α) (hi : i ∉ D) :
    fixExterior e i = i :=
  Equiv.Perm.subtypeCongr.right_apply e.bij (Equiv.refl _) hi

omit [Fintype α] [LinearOrder α] in
theorem fix_mem {D : Finset α} (e : PartIso G D D) (i : α) :
    fixExterior e i ∈ D ↔ i ∈ D := by
  by_cases hi : i∈D
  · rw [fix_inside e i hi]
    exact ⟨fun _ => hi,fun _ => (e.bij _).property⟩
  · simp [fix_outside e i hi,hi]

omit [Fintype α] [LinearOrder α] in
theorem fix_comp {D : Finset α} (e f : PartIso G D D) :
    fixExterior (e.trans f) = (fixExterior e).trans (fixExterior f) := by
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ D
  · rw [fix_inside _ i hi]
    change (f.bij (e.bij ⟨i,hi⟩)).val = fixExterior f (fixExterior e i)
    rw [fix_inside e i hi, fix_inside f _ (e.bij ⟨i,hi⟩).property]
  · simp [fix_outside,hi]

noncomputable def loopFlip {D : Finset α} (e : PartIso G D D) : α → α → Bit :=
  prescribed (baseline G) D (fixExterior e)

omit [Fintype α] in
theorem loopFlip_diag {D : Finset α} (e : PartIso G D D) (i : α) : loopFlip e i i=0 := by
  simp [loopFlip,prescribed]

private theorem cancellation {a b c d : Bit} (h : a+b=c+d) : a+c=b+d := by
  have hz : (a+c)+(b+d)=0 := by
    calc
      _ = (a+b)+(c+d) := by ac_rfl
      _ = 0 := by rw [h,bit_double]
  calc
    a+c = (a+c)+(b+d)+(b+d) := by rw [add_assoc,bit_double,add_zero]
    _ = b+d := by rw [hz,zero_add]

omit [Fintype α] in
theorem loopFlip_symm {D : Finset α} (e : PartIso G D D) (i j : α) :
    loopFlip e i j=loopFlip e j i := by
  by_cases hi : i∈D <;> by_cases hj : j∈D <;> simp [loopFlip,prescribed,hi,hj]
  apply cancellation
  rw [baseline_pair,baseline_pair,fix_inside e i hi,fix_inside e j hj]
  classical
  by_cases hh : G.Adj i j
  · have he := (e.preserves ⟨i,hi⟩ ⟨j,hj⟩).mpr hh
    simp [edgeBit,hh,he]
  · have he : ¬ G.Adj (e.bij ⟨i,hi⟩).val (e.bij ⟨j,hj⟩).val := fun he =>
      hh ((e.preserves _ _).mp he)
    simp [edgeBit,hh,he]

theorem loopFlip_sum {D : Finset α} (e : PartIso G D D) (i : α) :
    (∑ j, loopFlip e i j) = row (baseline G) i + row (baseline G) (fixExterior e i) := by
  by_cases hi : i∈D
  · simp [loopFlip,prescribed,hi,row,Finset.sum_add_distrib,(fixExterior e).sum_comp]
  · rw [fix_outside e i hi,bit_double]
    let b := fun j => if j ∈ D then baseline G j i else 0
    have h (j : α) : loopFlip e i j = b j + b (fixExterior e j) := by
      by_cases hj : j ∈ D
      · have hp := (fix_mem e j).mpr hj
        simp [loopFlip,prescribed,hi,hj,b,hp,fix_outside e i hi]
      · have hp := mt (fix_mem e j).mp hj
        simp [loopFlip,prescribed,hi,hj,b,hp]
    simp [h,Finset.sum_add_distrib,(fixExterior e).sum_comp]

noncomputable def loopLift {D : Finset α} (e : PartIso G D D) : Automorphism (Witness G) :=
  valuationAutomorphism (row (baseline G)) (fixExterior e) (loopFlip e)
    (loopFlip_diag e) (loopFlip_sum e) (loopFlip_symm e)

omit [DecidableEq α] in
private theorem wVertex_eq (v w : WVertex G) (hi : v.1=w.1)
    (hf : ∀ j, v.2.val j=w.2.val j) : v=w := by
  rcases v with ⟨i,f⟩
  rcases w with ⟨j,g⟩
  change i=j at hi
  subst j
  have hh : f=g := Subtype.ext (funext hf)
  cases hh
  rfl

theorem loopLift_extends {D : Finset α} (e : PartIso G D D) : ExtendsIso e (loopLift e) := by
  intro i
  apply wVertex_eq
  · exact fix_inside e _ i.property
  · intro k
    let π := fixExterior e
    change baseline G i.val (π.symm k) + loopFlip e i.val (π.symm k) = baseline G (e.bij i).val k
    have hb : loopFlip e i.val (π.symm k) =
        baseline G i.val (π.symm k) + baseline G (π i.val) (π (π.symm k)) := by
      simp [π,loopFlip,prescribed,i.property]
    rw [hb,π.apply_symm_apply,← add_assoc,bit_double,zero_add,fix_inside e _ i.property]

omit [Fintype α] in
theorem flip_comp {D : Finset α} (e f : PartIso G D D) (i j : α) :
    loopFlip (e.trans f) i j = loopFlip e i j + loopFlip f (fixExterior e i) (fixExterior e j) := by
  unfold loopFlip
  simp only [fix_comp,Equiv.trans_apply,prescribed,fix_mem]
  by_cases hi : i∈D <;> by_cases hj : j∈D <;>
    simp only [hi,hj,ite_true,ite_false,add_zero]
  all_goals
    rw [add_assoc,← add_assoc (baseline G _ _) (baseline G _ _) (baseline G _ _),bit_double,zero_add]

/-- The canonical lift for a fixed induced subgraph is functorial. -/
theorem loopLift_comp {D : Finset α} (e f : PartIso G D D) :
    (loopLift (e.trans f)).toEquiv = (loopLift e).toEquiv.trans (loopLift f).toEquiv := by
  apply Equiv.ext
  intro v
  apply wVertex_eq
  · have h := congrArg (fun p : Equiv.Perm α => p v.1) (fix_comp e f)
    exact h
  · intro k
    let a := fixExterior e
    let b := fixExterior f
    let t := fixExterior (e.trans f)
    change v.2.val (t.symm k) + loopFlip (e.trans f) v.1 (t.symm k) =
      (v.2.val (a.symm (b.symm k)) + loopFlip e v.1 (a.symm (b.symm k))) +
        loopFlip f (a v.1) (b.symm k)
    have h : t = a.trans b := fix_comp e f
    rw [h,Equiv.symm_trans_apply,flip_comp]
    change v.2.val (a.symm (b.symm k)) +
      (loopFlip e v.1 (a.symm (b.symm k)) + loopFlip f (a v.1) (a (a.symm (b.symm k)))) = _
    rw [a.apply_symm_apply,add_assoc]

#print axioms loopLift_comp


namespace PartIso

def castEq {D R : Finset α} (h : D=R) : PartIso G D R := by
  subst R
  exact refl D

end PartIso

namespace Automorphism

def trans {β : Type*} {H : SimpleGraph β} (e f : Automorphism H) : Automorphism H :=
  ⟨e.toEquiv.trans f.toEquiv,fun i j => (f.preserves _ _).trans (e.preserves i j)⟩

def symm {β : Type*} {H : SimpleGraph β} (e : Automorphism H) : Automorphism H :=
  ⟨e.toEquiv.symm,fun i j => by
    have he := e.preserves (e.toEquiv.symm i) (e.toEquiv.symm j)
    simpa using he.symm⟩

end Automorphism

private def normalizeIso {P Q D R : Finset α} (h : P=Q)
    (a : PartIso G P D) (b : PartIso G Q R) (e : PartIso G D R) : PartIso G P P :=
  ((a.trans e).trans b.symm).trans (PartIso.castEq h.symm)

private noncomputable def conjugateLift {P Q D R : Finset α} (h : P=Q)
    (a : PartIso G P D) (b : PartIso G Q R) (e : PartIso G D R)
    (A B : Automorphism (Witness G)) : Automorphism (Witness G) :=
  (A.symm.trans (loopLift (normalizeIso h a b e))).trans B

private theorem conjugate_extends {P Q D R : Finset α} (h : P=Q)
    (a : PartIso G P D) (b : PartIso G Q R) (e : PartIso G D R)
    (A B : Automorphism (Witness G)) (ha : ExtendsIso a A) (hb : ExtendsIso b B) :
    ExtendsIso e (conjugateLift h a b e A B) := by
  subst Q
  intro i
  have hA : A.toEquiv.symm (Anchor G i.val) = Anchor G (a.bij.symm i).val := by
    rw [Equiv.symm_apply_eq,ha]
    simp
  change B.toEquiv ((loopLift (normalizeIso rfl a b e)).toEquiv
    (A.toEquiv.symm (Anchor G i.val))) = Anchor G (e.bij i).val
  rw [hA,loopLift_extends, hb]
  simp [normalizeIso,PartIso.trans,PartIso.castEq,PartIso.refl,PartIso.symm]

private theorem conjugate_comp {P Q U D R S : Finset α} (h₁ : P=Q) (h₂ : Q=U)
    (a : PartIso G P D) (b : PartIso G Q R) (c : PartIso G U S)
    (e : PartIso G D R) (f : PartIso G R S) (A B C : Automorphism (Witness G)) :
    (conjugateLift (h₁.trans h₂) a c (e.trans f) A C).toEquiv =
      (conjugateLift h₁ a b e A B).toEquiv.trans (conjugateLift h₂ b c f B C).toEquiv := by
  subst Q
  subst U
  have hnorm : normalizeIso rfl a c (e.trans f) =
      (normalizeIso rfl a b e).trans (normalizeIso rfl b c f) := by
    apply PartIso.ext_bij
    intro i
    simp [normalizeIso,PartIso.trans,PartIso.castEq,PartIso.refl,PartIso.symm]
  apply Equiv.ext
  intro x
  change C.toEquiv ((loopLift (normalizeIso rfl a c (e.trans f))).toEquiv (A.toEquiv.symm x)) =
    C.toEquiv ((loopLift (normalizeIso rfl b c f)).toEquiv
      (B.toEquiv.symm (B.toEquiv ((loopLift (normalizeIso rfl a b e)).toEquiv (A.toEquiv.symm x)))))
  rw [B.toEquiv.symm_apply_apply, hnorm, loopLift_comp]
  rfl

def isoClass (G : SimpleGraph α) : Setoid (Finset α) where
  r D R := Nonempty (PartIso G D R)
  iseqv := ⟨fun D => ⟨PartIso.refl D⟩,
    fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

omit [Fintype α] [DecidableEq α] [LinearOrder α] in
private theorem class_has_rep (G : SimpleGraph α) (q : Quotient (isoClass G)) :
    ∃ D, Quotient.mk (isoClass G) D = q := by
  refine Quotient.inductionOn q ?_
  intro D
  exact ⟨D,rfl⟩

private noncomputable def representative (G : SimpleGraph α) (q : Quotient (isoClass G)) : Finset α :=
  Classical.choose (class_has_rep G q)

private noncomputable def representativeIso (G : SimpleGraph α) (D : Finset α) :
    PartIso G (representative G (Quotient.mk (isoClass G) D)) D := by
  have he := Classical.choose_spec (class_has_rep G (Quotient.mk (isoClass G) D))
  have h := Quotient.exact he
  exact h.some

omit [Fintype α] [DecidableEq α] [LinearOrder α] in
private theorem representative_eq {D R : Finset α} (e : PartIso G D R) :
    representative G (Quotient.mk (isoClass G) D) =
      representative G (Quotient.mk (isoClass G) R) :=
  congrArg (representative G) (Quotient.sound ⟨e⟩)

private noncomputable def representativeLift (G : SimpleGraph α) (D : Finset α) :
    Automorphism (Witness G) := Classical.choose (some_extension (representativeIso G D))

private theorem representativeLift_extends (G : SimpleGraph α) (D : Finset α) :
    ExtendsIso (representativeIso G D) (representativeLift G D) :=
  Classical.choose_spec (some_extension (representativeIso G D))

/-- Choose one anchor per isomorphism class and conjugate the local lift.
This is a concrete proof of the groupoid assembly, not an invocation of
the paper's external coherent-EPPA lemma. -/
noncomputable def coherentLift {D R : Finset α} (e : PartIso G D R) :
    Automorphism (Witness G) :=
  conjugateLift (representative_eq e) (representativeIso G D) (representativeIso G R) e
    (representativeLift G D) (representativeLift G R)

theorem coherentLift_extends {D R : Finset α} (e : PartIso G D R) :
    ExtendsIso e (coherentLift e) :=
  conjugate_extends _ _ _ _ _ _ (representativeLift_extends G D) (representativeLift_extends G R)

theorem coherentLift_comp {D R S : Finset α} (e : PartIso G D R) (f : PartIso G R S) :
    (coherentLift (e.trans f)).toEquiv = (coherentLift e).toEquiv.trans (coherentLift f).toEquiv :=
  conjugate_comp (representative_eq e) (representative_eq f) _ _ _ _ _ _ _ _

theorem coherent_parity_eppa {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    Fintype.card (WVertex G) = n*2^(n-2) ∧
    ∃ L : ∀ (D R : Finset (Fin n)), PartIso G D R → Automorphism (Witness G),
      (∀ D R e, ExtendsIso e (L D R e)) ∧
      (∀ D R S (e : PartIso G D R) (f : PartIso G R S),
        (L D S (e.trans f)).toEquiv = (L D R e).toEquiv.trans (L R S f).toEquiv) :=
  ⟨vertex_card hn _, fun _ _ e => coherentLift e,
    fun _ _ e => coherentLift_extends e,fun _ _ _ e f => coherentLift_comp e f⟩

#print axioms coherent_parity_eppa

end GraphEPPA.Parity
