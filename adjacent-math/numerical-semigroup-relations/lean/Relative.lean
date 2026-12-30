import Boundary

namespace TangentCone
open Lean.Grind Std
variable {V R : Type} [IntModule R]

theorem sumDeletes_congr (ts : List (DeleteTerm V)) {f g : List V → R}
    (h : ∀ t∈ts,f t.rest=g t.rest) : sumDeletes ts f=sumDeletes ts g := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [sumDeletes,h t (by simp),ih (fun r hr => h r (by simp [hr]))]

theorem boundaryEval_delete_congr (F : List V) {f g : List V → R}
    (h : ∀ t∈deletions F,f t.rest=g t.rest) : boundaryEval F f=boundaryEval F g := by
  rw [boundaryEval_deletions,boundaryEval_deletions]
  exact sumDeletes_congr _ h

namespace Generators
variable {e : Nat} (S : Generators e) {R : Type} [IntModule R]

abbrev Cochain (e : Nat) (R : Type) := Face e → R

def supported (s d : Nat) (f : Cochain e R) : Prop :=
  ∀ F,¬ S.active s d F → f F=0

noncomputable def restrict (s d : Nat) (f : Cochain e R) : Cochain e R := by
  classical
  exact fun F => if S.active s d F then f F else 0

theorem restrict_supported (s d : Nat) (f : Cochain e R) :
    S.supported s d (S.restrict s d f) := by
  intro F hF
  simp [restrict,hF]

theorem restrict_eq {s d : Nat} {f : Cochain e R} (h : S.supported s d f) :
    S.restrict s d f=f := by
  funext F
  by_cases hF : S.active s d F
  · simp [restrict,hF]
  · simp [restrict,hF,h F hF]

/-- Actual dual relative boundary (coboundary) on coordinates. Together
with the wedge signed-list bijection this gives the same finite matrices
as the relative Koszul component; finite-dimensional homology/cohomology
duality is a standard separate linear-algebra step. -/
noncomputable def coboundary (s d : Nat) (f : Cochain e R) : Cochain e R :=
  S.restrict s d (fun F => boundaryEval F (S.restrict s d f))

theorem coboundary_supported (s d : Nat) (f : Cochain e R) :
    S.supported s d (S.coboundary s d f) := S.restrict_supported _ _ _

theorem coboundary_at {s d : Nat} {f : Cochain e R} {F : Face e}
    (hF : S.active s d F) (hf : S.supported s d f) :
    S.coboundary s d f F=boundaryEval F f := by
  unfold coboundary
  rw [S.restrict_eq hf]
  simp [restrict,hF]

theorem deletion_sublist {F : Face e} {t : DeleteTerm (Fin (e+1))} (h : t∈deletions F) :
    t.rest.Sublist F := by
  obtain ⟨u,v,hF,hrest⟩ := deletion_split h
  rw [hrest,hF]
  exact List.Sublist.append (List.Sublist.refl u) (List.sublist_cons_self t.vertex v)

theorem inner_boundary_zero {s d : Nat} {f : Cochain e R} (hf : S.supported s d f)
    {F : Face e} (hF : S.delta s (d+1) F) : boundaryEval F f=0 := by
  rw [boundaryEval_deletions]
  apply sumDeletes_zero
  intro t ht
  apply hf t.rest
  intro ha
  exact ((S.active_relative s d _).mp ha).2 (S.delta_down (deletion_sublist ht) hF)

theorem coboundary_squared (s d : Nat) (f : Cochain e R) :
    S.coboundary s d (S.coboundary s d f)=fun _ => 0 := by
  classical
  funext F
  by_cases hF : S.active s d F
  · rw [S.coboundary_at hF (S.coboundary_supported s d f)]
    have he : boundaryEval F (S.coboundary s d f)=
        boundaryEval F (fun U => boundaryEval U (S.restrict s d f)) := by
      apply boundaryEval_delete_congr
      intro t ht
      by_cases ht' : S.active s d t.rest
      · simp [coboundary,restrict,ht']
      · have hout := S.delta_down (deletion_sublist ht) ((S.active_relative s d F).mp hF).1
        have hin : S.delta s (d+1) t.rest := by
          by_cases hh : S.delta s (d+1) t.rest
          · exact hh
          · exact False.elim (ht' ((S.active_relative s d _).mpr ⟨hout,hh⟩))
        rw [S.coboundary_supported s d f t.rest ht',S.inner_boundary_zero (S.restrict_supported s d f) hin]
    rw [he,boundaryEval_squared]
  · exact S.coboundary_supported _ _ _ _ hF

def sumRelative : List (Int×Face e) → Cochain e R → R
  | [],_ => 0
  | t::ts,f => t.1 • f t.2+sumRelative ts f

/-- Evaluation of the explicit relative signed-list matrix is the dual
relative boundary on its active rows. -/
theorem eval_relative {s d : Nat} (F : Face e) (f : Cochain e R) :
    sumRelative (S.relativeBoundary s d F) f=boundaryEval F (S.restrict s d f) := by
  classical
  rw [boundaryEval_deletions]
  unfold relativeBoundary
  generalize deletions F=ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : S.active s d t.rest
    · simp only [List.filterMap_cons,h,ite_true,sumRelative,sumDeletes,restrict,ih]
    · simp only [List.filterMap_cons,h,ite_false,sumDeletes,restrict,IntModule.zsmul_zero,ih]
      grind

/-- Coning operator on cochains, evaluated by prepending the smallest
vertex on a face not already containing it. -/
def coneH (f : Cochain e R) : Cochain e R :=
  fun F => if (0:Fin (e+1))∈F then 0 else f (0::F)

theorem coneH_of_not_mem (f : Cochain e R) (F : Face e) (h : (0:Fin (e+1))∉F) :
    coneH f F=f (0::F) := by simp [coneH,h]

theorem coneH_of_mem (f : Cochain e R) (F : Face e) (h : (0:Fin (e+1))∈F) :
    coneH f F=0 := by simp [coneH,h]

theorem coneH_supported {s d : Nat} (hn : S.Numerical) (hs : S.cutoff≤s)
    {f : Cochain e R} (hf : S.supported s d f) : S.supported s d (coneH f) := by
  intro F hF
  by_cases hm : (0:Fin (e+1))∈F
  · exact coneH_of_mem f F hm
  · rw [coneH_of_not_mem f F hm]
    apply hf
    intro ha
    have hv : valid F := (List.sublist_cons_self 0 F).trans ha.1
    exact hF ((S.cutoff_active_cone hn hs d F hv hm).mp ha)

/-- The ordinary cone cancellation identity restricted to canonically
oriented faces. -/
theorem cone_identity (F : Face e) (hv : valid F) (f : Cochain e R) :
    boundaryEval F (coneH f)+coneH (fun U => boundaryEval U f) F=f F := by
  by_cases h : (0:Fin (e+1))∈F
  · obtain ⟨U,rfl,hn⟩ := valid_head_zero hv h
    rw [coneH_of_mem _ _ (by simp)]
    change coneH f U-boundaryEval U (fun W => coneH f (0::W))+0=f (0::U)
    rw [coneH_of_not_mem _ _ hn]
    have he : (fun W => coneH f (0::W))=fun _ => 0 :=
      funext fun W => coneH_of_mem _ _ (by simp)
    rw [he,boundaryEval_zero]
    grind
  · rw [coneH_of_not_mem _ _ h]
    change boundaryEval F (coneH f)+(f F-boundaryEval F (fun U => f (0::U)))=f F
    have he : boundaryEval F (coneH f)=boundaryEval F (fun U => f (0::U)) := by
      apply boundaryEval_congr
      intro U hU
      exact coneH_of_not_mem _ _ (fun hmem => h (hU.subset hmem))
    rw [he]; grind

/-- At every semigroup degree past the explicit cutoff, the *relative*
augmented complex is contractible. The pairing preserves exact
filtration values, so both active and inactive coordinates behave
correctly. -/
theorem cutoff_contraction {s d : Nat} (hn : S.Numerical) (hs : S.cutoff≤s)
    {f : Cochain e R} (hf : S.supported s d f) (F : Face e) :
    S.coboundary s d (coneH f) F+coneH (S.coboundary s d f) F=f F := by
  by_cases hF : S.active s d F
  · rw [S.coboundary_at hF (S.coneH_supported hn hs hf)]
    have he : coneH (S.coboundary s d f) F=coneH (fun U => boundaryEval U f) F := by
      by_cases hm : (0:Fin (e+1))∈F
      · rw [coneH_of_mem _ _ hm,coneH_of_mem _ _ hm]
      · rw [coneH_of_not_mem _ _ hm,coneH_of_not_mem _ _ hm,
          S.coboundary_at ((S.cutoff_active_cone hn hs d F hF.1 hm).mpr hF) hf]
    rw [he]
    exact cone_identity F hF.1 f
  · rw [S.coboundary_supported s d _ F hF,
      S.coneH_supported hn hs (S.coboundary_supported s d f) F hF,hf F hF]
    grind

/-- All relative cocycles beyond the cutoff are coboundaries: an explicit
primitive is supplied by the coning operator. -/
theorem cutoff_cocycle_exact {s d : Nat} (hn : S.Numerical) (hs : S.cutoff≤s)
    {f : Cochain e R} (hf : S.supported s d f) (hc : ∀ F,S.coboundary s d f F=0) :
    ∃ g,S.supported s d g ∧ S.coboundary s d g=f := by
  refine ⟨coneH f,S.coneH_supported hn hs hf,?_⟩
  funext F
  have hh := S.cutoff_contraction hn hs hf F
  have he : S.coboundary s d f=fun _ => 0 := funext hc
  rw [he] at hh
  have hzero : coneH (fun _ : Face e => (0:R)) F=0 := by unfold coneH; split <;> rfl
  rw [hzero] at hh
  grind

#print axioms coboundary_squared
#print axioms cutoff_cocycle_exact
end Generators
end TangentCone
