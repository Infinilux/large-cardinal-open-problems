import KYOriginal33DedekindTransfer

/-! The Dedekind-finite fibers test is scoped to a single rank segment.
Once verified on the source rows, it applies to every active target
stage, including stages not in the direct image. -/
namespace KYGroundModel.FiniteRowTransfer
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open ZFSyntax InternalZF GroundHS
set_option Elab.async false
set_option maxHeartbeats 650000
universe u
variable {A : Type u} (R : A → A → Prop)

def IsRowFiber (C a B : A) : Prop := ∀ y, R y B ↔ Edge R C a y

def rowFiberAt {n} (C a B : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 B.succ) (pairMemAt C.succ a.succ 0))

theorem realize_rowFiberAt {n} (C a B : Fin n) (ρ : Fin n → A) :
    realize R (rowFiberAt C a B) ρ ↔ IsRowFiber R (ρ C) (ρ a) (ρ B) := by
  simp only [rowFiberAt,IsRowFiber,Axioms.realize_all,Axioms.realize_equiv,realize_edge,realize]
  rfl

def allRowDFAt {n} (C I ω : Fin n) : Formula n :=
  ba I (.ex ((rowFiberAt C.succ.succ 1 0).and (noFragmentInjAt ω.succ.succ 0)))

theorem realize_allRowDFAt {n} (C I ω : Fin n) (ρ : Fin n → A) :
    realize R (allRowDFAt C I ω) ρ ↔
    ∀ a, R a (ρ I) → ∃ X, IsRowFiber R (ρ C) a X ∧
      ¬∃ g, FragmentInj R g (ρ ω) X := by
  simp only [allRowDFAt,realize_ba,realize,realize_rowFiberAt,realize_noFragmentInjAt]
  rfl

variable {D N : A → Prop}
theorem clip_rowFiber (tr : Transitive R D) (C a B : Subtype D)
    (h : IsRowFiber R C.val a.val B.val) : IsRowFiber (On R) C a B :=
  fun y => (h y.val).trans (edge_subtype_iff tr C a y).symm

theorem unclip_rowFiber (tr : Transitive R D) (C a B : Subtype D)
    (h : IsRowFiber (On R) C a B) : IsRowFiber R C.val a.val B.val := by
  intro y
  constructor
  · intro hy
    let y' : Subtype D := ⟨y,tr hy B.property⟩
    exact (edge_subtype_iff tr C a y').1 ((h y').1 hy)
  · intro hy
    let y' : Subtype D := ⟨y,(edge_mem_coordinates tr C.property hy).2⟩
    exact (h y').2 ((edge_subtype_iff tr C a y').2 hy)

theorem closed_target_row_has_no_owned_omega
    (trD : Transitive R D) (trN : Transitive R N)
    (e : Subtype D → Subtype N) (hE : InternalSeed.Elementary (On R) (On R) e)
    (C I ω : Subtype D) (fix : (e ω).val=ω.val)
    (old : ∀ a, R a I.val → ∃ B, D B ∧ IsRowFiber R C.val a B ∧
      ¬∃ g, FragmentInj R g ω.val B)
    (M : WModelOfZF R) (clos : ClosedAt R N ω.val)
    {a B : A} (ha : R a (e I).val) (hB : IsRowFiber R (e C).val a B) :
    ¬∃ g, CodedInjection R M ω.val B g := by
  let ρ : Fin 3 → Subtype D := ![C,I,ω]
  have hSource : realize (On R) (allRowDFAt (0 : Fin 3) 1 2) ρ := by
    apply (realize_allRowDFAt (On R) 0 1 2 ρ).2
    intro s hs
    obtain ⟨X,hX,hRead,hDF⟩ := old s.val hs
    let X' : Subtype D := ⟨X,hX⟩
    exact ⟨X',clip_rowFiber R trD C s X' hRead,
      fun ⟨g,hg⟩ => hDF ⟨g.val,(fragmentInj_restrict_iff R trD g ω X').1 hg⟩⟩
  have hTarget :=
    (realize_allRowDFAt (On R) 0 1 2 (e ∘ ρ)).1 ((hE _ ρ).2 hSource)
  let a' : Subtype N := ⟨a,trN ha (e I).property⟩
  obtain ⟨X,hX,hDF⟩ := hTarget a' ha
  have hRead := unclip_rowFiber R trN (e C) a' X hX
  have eq : B=X.val := ext R M _ _ (fun y => (hB y).trans (hRead y).symm)
  rintro ⟨g,hg⟩
  have inp : CodedInjection R M (e ω).val X.val g := by
    simpa only [fix] using (eq ▸ hg)
  have z := not_closed_of_target_no_omega R trN (e ω) X hDF M g inp
  exact z (fix.symm ▸ clos)

#print axioms closed_target_row_has_no_owned_omega
end KYGroundModel.FiniteRowTransfer
