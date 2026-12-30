import UnboundedHammingStability
import FixedDimensionMorley
import FixedDimensionMonadic

namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v w
variable {F : VariableFrame.{u,v,w}}

def varUpdate (x : VarVertex F) (i : F.dirs.D) (v : Option (F.alphabet i))
    (hi : i∈F.dirs.allowed x.comp) : VarVertex F :=
  varOnFinset x.comp (insert i x.support) (Function.update x.coord i v)
    (fun d hn => by
      by_cases hd : d=i
      · simp [hd]
      · rw [Function.update_of_ne hd] at hn
        exact Finset.mem_insert_of_mem ((x.mem_support _).mpr hn))
    (fun d hd => (Finset.mem_insert.mp hd).elim (fun h => h.symm ▸ hi) (x.valid d))

theorem varUpdate_adj (x : VarVertex F) (i : F.dirs.D) (v : Option (F.alphabet i))
    (hi : i∈F.dirs.allowed x.comp) (hne : x.coord i≠v) :
    (varHamming F).Adj x (varUpdate x i v hi) := by
  refine ⟨rfl,?_⟩
  have he : varUnequal x (varUpdate x i v hi)={i} := by
    ext d
    rw [mem_varUnequal,Finset.mem_singleton]
    change x.coord d ≠ Function.update x.coord i v d ↔ d=i
    by_cases hd : d=i
    · subst d; simpa using hne
    · simp [hd]
  simp [varDist,he]

theorem varUpdate_unequal (x y : VarVertex F) (i : F.dirs.D)
    (hi : i∈F.dirs.allowed x.comp) :
    varUnequal (varUpdate x i (y.coord i) hi) y=(varUnequal x y).erase i := by
  ext d
  rw [Finset.mem_erase,mem_varUnequal,mem_varUnequal]
  change Function.update x.coord i (y.coord i) d≠y.coord d ↔ _
  by_cases hd : d=i
  · subst d; simp
  · simp [hd]

theorem graphClose_var_iff (r : ℕ) (x y : VarVertex F) :
    graphClose (varHamming F) r x y ↔ varClose r x y := by
  induction r generalizing x y with
  | zero => exact (varClose_zero _ _).symm
  | succ r ih =>
    constructor
    · rintro (h|⟨z,hxz,hzy⟩)
      · exact varClose_mono ((ih x y).mp h) (Nat.le_succ _)
      · have h₁ : varClose 1 x z := ((varAdj_close _ _).mp hxz).1
        exact varClose_mono (varClose_triangle h₁ ((ih z y).mp hzy)) (by omega)
    · intro h
      by_cases hr : varDist x y≤r
      · exact Or.inl ((ih x y).mpr ⟨h.1,hr⟩)
      · have hpos : 0<varDist x y := by omega
        obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
        let hd := var_diff_allowed h.1 hi
        let z := varUpdate x i (y.coord i) hd
        refine Or.inr ⟨z,varUpdate_adj _ _ _ _ (mem_varUnequal.mp hi),(ih z y).mpr ⟨h.1,?_⟩⟩
        change (varUnequal z y).card≤r
        rw [varUpdate_unequal,Finset.card_erase_of_mem hi]
        have hh := h.2
        change (varUnequal x y).card≤r+1 at hh
        omega

theorem graphDistEq_var_iff (r : ℕ) (x y : VarVertex F) :
    graphDistEq (varHamming F) r x y ↔ x.comp=y.comp ∧ varDist x y=r := by
  cases r with
  | zero =>
    rw [graphDistEq_zero,← varClose_zero]
    simp [varClose]
  | succ r =>
    rw [graphDistEq_succ,graphClose_var_iff,graphClose_var_iff]
    simp only [varClose]
    constructor
    · rintro ⟨⟨hc,hl⟩,hn⟩
      exact ⟨hc,by have hd : ¬varDist x y≤r := fun h => hn ⟨hc,h⟩; omega⟩
    · rintro ⟨hc,he⟩
      exact ⟨⟨hc,he.le⟩,fun h => by have := h.2; omega⟩

theorem varDist_zeroRoot (c : F.dirs.C) (x : VarVertex F) :
    varDist x (varZero F c)=x.support.card := by
  unfold varDist
  congr 1
  ext d
  rw [mem_varUnequal,x.mem_support]
  rfl

def varNeighbor (c : F.dirs.C) (i : F.dirs.D) (v : F.alphabet i)
    (hi : i∈F.dirs.allowed c) : VarVertex F :=
  varUpdate (varZero F c) i (some v) hi

theorem varNeighbor_distance (c : F.dirs.C) (i : F.dirs.D) (v : F.alphabet i)
    (hi : i∈F.dirs.allowed c) (x : VarVertex F) :
    varDist x (varNeighbor c i v hi) =
      (x.support.erase i).card + if x.coord i=some v then 0 else 1 := by
  have he : varUnequal x (varNeighbor c i v hi) =
      if x.coord i=some v then x.support.erase i else insert i (x.support.erase i) := by
    ext d
    rw [mem_varUnequal]
    change x.coord d≠Function.update (fun _ => none) i (some v) d ↔ _
    by_cases hd : d=i
    · subst d
      by_cases hv : x.coord i=some v <;> simp [hv]
    · rw [Function.update_of_ne hd]
      by_cases hv : x.coord i=some v <;> simp [hv,hd,x.mem_support]
  unfold varDist
  rw [he]
  split
  · simp
  · rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]

def varSwap (o x : VarVertex F) : VarVertex F :=
  if hc : x.comp=o.comp then
    varOnFinset x.comp (x.support∪o.support)
      (fun d => Equiv.swap none (o.coord d) (x.coord d))
      (fun d hn => by
        by_contra hh
        rw [Finset.mem_union,not_or] at hh
        have hx : x.coord d=none := not_not.mp (fun h => hh.1 ((x.mem_support _).mpr h))
        have ho : o.coord d=none := not_not.mp (fun h => hh.2 ((o.mem_support _).mpr h))
        exact hn (by simp [hx,ho]))
      (fun d hd => (Finset.mem_union.mp hd).elim (x.valid d) (fun h => hc.symm ▸ o.valid d h))
  else x

theorem varSwap_comp (o x : VarVertex F) : (varSwap o x).comp=x.comp := by
  by_cases h : x.comp=o.comp <;> simp [varSwap,h,varOnFinset]

theorem varSwap_coord (o x : VarVertex F) (d : F.dirs.D) :
    (varSwap o x).coord d =
      if x.comp=o.comp then Equiv.swap none (o.coord d) (x.coord d) else x.coord d := by
  by_cases h : x.comp=o.comp <;> simp [varSwap,h,varOnFinset]

theorem varSwap_invol (o : VarVertex F) : Involutive (varSwap o) := by
  intro x
  refine VarVertex.ext' (by rw [varSwap_comp,varSwap_comp]) ?_
  funext d
  rw [varSwap_coord,varSwap_comp,varSwap_coord]
  by_cases h : x.comp=o.comp <;> simp [h]

def varSwapEquiv (o : VarVertex F) : VarVertex F ≃ VarVertex F :=
  (varSwap_invol o).toPerm _

theorem varSwap_adj (o x y : VarVertex F) :
    (varHamming F).Adj x y ↔
      (varHamming F).Adj (varSwapEquiv o x) (varSwapEquiv o y) := by
  change x.comp=y.comp ∧ varDist x y=1 ↔
    (varSwap o x).comp=(varSwap o y).comp ∧ varDist (varSwap o x) (varSwap o y)=1
  rw [varSwap_comp,varSwap_comp]
  apply and_congr_right
  intro hc
  have he : varUnequal (varSwap o x) (varSwap o y)=varUnequal x y := by
    ext d
    rw [mem_varUnequal,mem_varUnequal,varSwap_coord,varSwap_coord]
    by_cases h : x.comp=o.comp
    · rw [ite_eq_left h,ite_eq_left (hc.symm.trans h)]
      exact not_congr (Equiv.swap none (o.coord d)).injective.eq_iff
    · rw [ite_eq_right h,ite_eq_right (fun he => h (hc.trans he))]
  simp [varDist,he]

theorem varSphere_swap (o x : VarVertex F) (r : ℕ) :
    graphDistEq (varHamming F) r (varZero F o.comp) x ↔
      graphDistEq (varHamming F) r o (varSwapEquiv o x) := by
  rw [graphDistEq_var_iff,graphDistEq_var_iff]
  change o.comp=x.comp ∧ varDist (varZero F o.comp) x=r ↔
    o.comp=(varSwap o x).comp ∧ varDist o (varSwap o x)=r
  rw [varSwap_comp]
  apply and_congr_right
  intro hc
  have he : varUnequal o (varSwap o x)=varUnequal (varZero F o.comp) x := by
    ext d
    rw [mem_varUnequal,mem_varUnequal,varSwap_coord,ite_eq_left hc.symm]
    change o.coord d≠Equiv.swap none (o.coord d) (x.coord d) ↔ none≠x.coord d
    rw [← Equiv.swap_apply_left none (o.coord d)]
    exact not_congr (Equiv.swap none (o.coord d)).injective.eq_iff
  simp [varDist,he]

local instance : Language.graph.Structure (VarVertex F) := (varHamming F).structure

theorem varDist_definable (r : ℕ) (o : VarVertex F) :
    ModelUnaryDef {x | graphDistEq (varHamming F) r x o} := by
  let ψ : GFormula 2 := distanceForm r 0 1
  let f : Empty ⊕ Fin 2 → VarVertex F ⊕ Unit :=
    Sum.elim Empty.elim ![Sum.inr (),Sum.inl o]
  refine ⟨ψ.toFormula.relabel f,fun x => ?_⟩
  rw [Formula.realize_relabel,BoundedFormula.realize_toFormula]
  have he₀ : (Sum.elim id (fun _ : Unit => x) ∘ f) ∘ Sum.inl = Empty.elim :=
    Subsingleton.elim _ _
  have he₁ : (Sum.elim id (fun _ : Unit => x) ∘ f) ∘ Sum.inr = ![x,o] := by
    funext i; fin_cases i <;> rfl
  rw [he₀,he₁]
  exact (sat_distanceForm (varHamming F) r (0:Fin 2) 1 ![x,o]).symm

/-- One unary expansion of the canonical unbounded limit already has IP. -/
theorem unbounded_not_monadically_dependent :
    ∃ P : Set (VarVertex unboundedFrame), ∃ a : ℕ→VarVertex unboundedFrame, Injective a ∧
      ∀ s : Finset ℕ, ∃ b : VarVertex unboundedFrame, ∀ m,
        (@BoundedFormula.Realize unaryGraphLanguage _
          (graphUnaryExpansion (varHamming unboundedFrame) P) Empty 2
          monadicIPFormula Empty.elim ![a m,b] ↔ m∈s) := by
  obtain ⟨P,a,ha,hP⟩ := monadic_independence (K:=ℤ)
  let e : VarVertex unboundedFrame ≃ StandardVertex ℤ := uniformVarEquiv
  refine ⟨e ⁻¹' P,e.symm ∘ a,e.symm.injective.comp ha,fun s => ?_⟩
  obtain ⟨b,hb⟩ := hP s
  refine ⟨e.symm b,fun i => ?_⟩
  rw [graphUnaryIP_realize,← hb i,monadicIPFormula_realize]
  constructor
  · rintro ⟨z,hz,h1,h2⟩
    refine ⟨e z,hz,?_,?_⟩
    · simpa [e] using (uniformVarEquiv_adj (e.symm (a i)) z).mp h1
    · simpa [e] using (uniformVarEquiv_adj (e.symm b) z).mp h2
  · rintro ⟨z,hz,h1,h2⟩
    refine ⟨e.symm z,by simpa using hz,?_,?_⟩
    · exact (uniformVarEquiv_adj _ _).mpr (by simpa [e] using h1)
    · exact (uniformVarEquiv_adj _ _).mpr (by simpa [e] using h2)

#print axioms graphDistEq_var_iff
#print axioms varSphere_swap
#print axioms varDist_definable
#print axioms unbounded_not_monadically_dependent
end
end HammingLimit
