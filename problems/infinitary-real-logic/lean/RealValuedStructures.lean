import QuantitativeDiagramSeparation
import Mathlib.ModelTheory.Encoding
import Mathlib.Topology.ContinuousOn

/-!
The actual one-sort real-valued vocabulary of Question 31, including
function symbols, bounded predicates with arbitrary nonnegative real
bounds, and the separate logical unity constant. Finite terms use
Mathlib's first-order term datatype; no classical equality predicate
is added.
-/
namespace QuantitativeRepresentation

open Set Function Filter FirstOrder
open scoped Topology
noncomputable section

structure Vocabulary where
  L : FirstOrder.Language.{0,0}
  bound : (Σ n, L.Relations n)→ℝ
  bound_nonneg : ∀ p, 0≤bound p
  countFunctions : Countable (Σ n, L.Functions n)
  countPredicates : Countable (Σ n, L.Relations n)

attribute [instance] Vocabulary.countFunctions Vocabulary.countPredicates

abbrev FuncSym (V : Vocabulary) := Σ n, V.L.Functions n
abbrev PredSym (V : Vocabulary) := Σ n, V.L.Relations n

abbrev FuncInterpret (V : Vocabulary) := ∀ f : FuncSym V, (Fin f.1→ℕ)→ℕ
abbrev PredInterpret (V : Vocabulary) :=
  ∀ p : PredSym V, (Fin p.1→ℕ)→Set.Icc (-V.bound p) (V.bound p)
abbrev Model (V : Vocabulary) := FuncInterpret V × PredInterpret V

instance modelPolish (V : Vocabulary) : PolishSpace (Model V) := by
  have hf : Countable (FuncSym V) := V.countFunctions
  have hp : Countable (PredSym V) := V.countPredicates
  have hF : ∀ f : FuncSym V, PolishSpace ((Fin f.1→ℕ)→ℕ) := fun _ => inferInstance
  have hP : ∀ p : PredSym V, PolishSpace ((Fin p.1→ℕ)→Set.Icc (-V.bound p) (V.bound p)) :=
    fun _ => inferInstance
  change PolishSpace ((∀ f : FuncSym V, (Fin f.1→ℕ)→ℕ) ×
    (∀ p : PredSym V, (Fin p.1→ℕ)→Set.Icc (-V.bound p) (V.bound p)))
  infer_instance

instance modelMeasurable (V : Vocabulary) : MeasurableSpace (Model V) := borel _
instance modelBorel (V : Vocabulary) : BorelSpace (Model V) := ⟨rfl⟩

abbrev Atom (V : Vocabulary) (α : Type) :=
  Unit ⊕ (Σ n, V.L.Relations n × (Fin n→V.L.Term α))

def Atom.bound {V α} : Atom V α→ℝ
  | .inl _ => 1
  | .inr ⟨n,p,_⟩ => V.bound ⟨n,p⟩

lemma Atom.bound_nonneg {V α} (a : Atom V α) : 0≤a.bound := by
  rcases a with u|⟨n,p,t⟩
  · norm_num [Atom.bound]
  · exact V.bound_nonneg _

def termEval {V α} (M : Model V) (u : α→ℕ) : V.L.Term α→ℕ
  | .var i => u i
  | .func f ts => M.1 ⟨_,f⟩ (fun i => termEval M u (ts i))

def atomEval {V α} (M : Model V) (u : α→ℕ) : Atom V α→ℝ
  | .inl _ => 1
  | .inr ⟨n,p,ts⟩ => (M.2 ⟨n,p⟩ (fun i => termEval M u (ts i))).val

lemma atomEval_bounded {V α} (M : Model V) (u : α→ℕ) (a : Atom V α) :
    |atomEval M u a|≤a.bound := by
  rcases a with u'|⟨n,p,ts⟩
  · norm_num [atomEval,Atom.bound]
  · exact abs_le.2 (M.2 ⟨n,p⟩ _).property

def Atom.rename {V α β} (g : α→β) : Atom V α→Atom V β
  | .inl _ => .inl ()
  | .inr ⟨n,p,ts⟩ => .inr ⟨n,p,fun i => (ts i).relabel g⟩

@[simp] lemma Atom.bound_rename {V α β} (g : α→β) (a : Atom V α) :
    (a.rename g).bound=a.bound := by rcases a with _|⟨n,p,ts⟩ <;> rfl

lemma termEval_rename {V α β} (M : Model V) (g : α→β) (u : β→ℕ) (t : V.L.Term α) :
    termEval M u (t.relabel g)=termEval M (u∘g) t := by
  induction t with
  | var => rfl
  | func f ts ih =>
    simp only [FirstOrder.Language.Term.relabel,termEval]
    apply congrArg (M.1 _)
    funext i
    exact ih i

lemma atomEval_rename {V α β} (M : Model V) (g : α→β) (u : β→ℕ) (a : Atom V α) :
    atomEval M u (a.rename g)=atomEval M (u∘g) a := by
  rcases a with _|⟨n,p,ts⟩
  · rfl
  · simp only [Atom.rename,atomEval,termEval_rename]

def Atom.vars {V} : Atom V ℕ→Finset ℕ
  | .inl _ => ∅
  | .inr ⟨_,_,ts⟩ => Finset.univ.biUnion fun i => (ts i).varFinset

lemma termEval_congr {V} (M : Model V) (u v : ℕ→ℕ) (t : V.L.Term ℕ)
    (h : ∀ i∈t.varFinset,u i=v i) : termEval M u t=termEval M v t := by
  induction t with
  | var i => exact h i (Finset.mem_singleton_self _)
  | func f ts ih =>
    simp only [termEval]
    apply congrArg (M.1 _)
    funext i
    exact ih i (fun j hj => h j (Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,hj⟩))

lemma atomEval_congr {V} (M : Model V) (u v : ℕ→ℕ) (a : Atom V ℕ)
    (h : ∀ i∈a.vars,u i=v i) : atomEval M u a=atomEval M v a := by
  rcases a with _|⟨n,p,ts⟩
  · rfl
  · simp only [atomEval]
    apply congrArg (fun u => (M.2 ⟨n,p⟩ u).val)
    funext i
    exact termEval_congr M _ _ _ (fun j hj => h j (Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,hj⟩))

lemma term_rename_congr {V : Vocabulary} (u v : ℕ→ℕ) (t : V.L.Term ℕ)
    (h : ∀ i∈t.varFinset,u i=v i) : t.relabel u=t.relabel v := by
  induction t with
  | var i => exact congrArg FirstOrder.Language.Term.var (h i (Finset.mem_singleton_self _))
  | func f ts ih =>
    simp only [FirstOrder.Language.Term.relabel]
    congr 1
    funext i
    exact ih i (fun j hj => h j (Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,hj⟩))

lemma Atom.rename_congr {V} (u v : ℕ→ℕ) (a : Atom V ℕ)
    (h : ∀ i∈a.vars,u i=v i) : a.rename u=a.rename v := by
  rcases a with _|⟨n,p,ts⟩
  · rfl
  · simp only [Atom.rename]
    congr 3
    funext i
    exact term_rename_congr u v _ (fun j hj => h j (Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,hj⟩))

/-- A variable tuple depending continuously on a point is locally
constant, since its range is a finite product of discrete naturals. -/
lemma tuple_eventually_eq {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : X→(Fin n→ℕ)} (hf : Continuous f) (x : X) :
    ∀ᶠ y in 𝓝 x, f y=f x :=
  hf.continuousAt.eventually ((isOpen_discrete ({f x}:Set (Fin n→ℕ))).mem_nhds rfl)

lemma termEval_continuous {V α} (u : α→ℕ) (t : V.L.Term α) :
    Continuous (fun M : Model V => termEval M u t) := by
  induction t with
  | var => exact continuous_const
  | @func n f ts ih =>
    have hc : Continuous (fun M : Model V => fun i : Fin n => termEval M u (ts i)) :=
      continuous_pi ih
    apply continuous_iff_continuousAt.2
    intro M
    have he := tuple_eventually_eq hc M
    have hg : Continuous (fun N : Model V => N.1 ⟨n,f⟩ (fun i => termEval M u (ts i))) :=
      (continuous_apply _).comp ((continuous_apply _).comp continuous_fst)
    apply hg.continuousAt.congr
    filter_upwards [he] with N hN
    change N.1 ⟨n,f⟩ (fun i => termEval M u (ts i)) =
      N.1 ⟨n,f⟩ (fun i => termEval N u (ts i))
    exact congrArg (N.1 ⟨n,f⟩) hN.symm

lemma atomEval_continuous {V α} (u : α→ℕ) (a : Atom V α) :
    Continuous (fun M : Model V => atomEval M u a) := by
  rcases a with _|⟨n,p,ts⟩
  · exact continuous_const
  · have hc : Continuous (fun M : Model V => fun i : Fin n => termEval M u (ts i)) :=
      continuous_pi (fun i => termEval_continuous u (ts i))
    apply continuous_iff_continuousAt.2
    intro M
    have he := tuple_eventually_eq hc M
    have hg : Continuous (fun N : Model V => (N.2 ⟨n,p⟩ (fun i => termEval M u (ts i))).val) :=
      continuous_subtype_val.comp ((continuous_apply _).comp ((continuous_apply _).comp continuous_snd))
    apply hg.continuousAt.congr
    filter_upwards [he] with N hN
    change (N.2 ⟨n,p⟩ (fun i => termEval M u (ts i))).val =
      (N.2 ⟨n,p⟩ (fun i => termEval N u (ts i))).val
    exact congrArg (fun u => (N.2 ⟨n,p⟩ u).val) hN.symm

abbrev PosAtom (V : Vocabulary) := {a : Atom V ℕ // 0<a.bound}
def atomR (V : Vocabulary) (a : PosAtom V) : ℝ := a.val.bound

abbrev AtomicDiagram (V : Vocabulary) := Diagram (atomR V)

def diag (V : Vocabulary) (M : Model V) : AtomicDiagram V :=
  fun a => ⟨atomEval M id a.val,abs_le.1 (atomEval_bounded M id a.val)⟩

lemma diag_continuous (V : Vocabulary) : Continuous (diag V) := by
  apply continuous_pi
  intro a
  exact (atomEval_continuous id a.val).subtype_mk _

def reindexAtom {V} (g : Baire) (a : PosAtom V) : PosAtom V :=
  ⟨a.val.rename g,by simpa using a.property⟩

def reindex {V} (g : Baire) (y : AtomicDiagram V) : AtomicDiagram V :=
  fun a => ⟨(y (reindexAtom g a)).val,by simpa [atomR,reindexAtom] using (y (reindexAtom g a)).property⟩

lemma reindex_depends {V} (a : PosAtom V) (y : AtomicDiagram V) (g h : Baire)
    (he : ∀ i∈a.val.vars,g i=h i) :
    coordinate (reindex g y) a=coordinate (reindex h y) a := by
  have he' : reindexAtom g a=reindexAtom h a := Subtype.ext (a.val.rename_congr g h he)
  exact congrArg (fun i => (y i).val) he'

lemma reindex_continuous {V} (y : AtomicDiagram V) : Continuous (fun g : Baire => reindex g y) := by
  apply continuous_pi
  intro a
  apply continuous_iff_continuousAt.2
  intro g
  have h : ∀ i, ∀ᶠ k in 𝓝 g, k i=g i := fun i =>
    (continuous_apply i).continuousAt.eventually ((isOpen_discrete ({g i}:Set ℕ)).mem_nhds rfl)
  have h' : ∀ᶠ k in 𝓝 g, ∀ i∈a.val.vars,k i=g i :=
    (eventually_all_finset a.val.vars).2 (fun i _ => h i)
  apply (continuousAt_const (y := reindex g y a)).congr
  filter_upwards [h'] with k hk
  apply Subtype.ext
  exact reindex_depends a y g k (fun i hi => (hk i hi).symm)

def pullback {V} (g : Baire) (hg : Surjective g) (M : Model V) : Model V :=
  ⟨fun f u => Nat.find (hg (M.1 f (g∘u))),fun p u => M.2 p (g∘u)⟩

lemma termEval_pullback {V α} (g : Baire) (hg : Surjective g)
    (M : Model V) (u : α→ℕ) (t : V.L.Term α) :
    g (termEval (pullback g hg M) u t)=termEval M (g∘u) t := by
  induction t with
  | var => rfl
  | @func n f ts ih =>
    calc
      g (termEval (pullback g hg M) u (.func f ts)) =
        M.1 ⟨n,f⟩ (g ∘ fun i => termEval (pullback g hg M) u (ts i)) :=
          Nat.find_spec (hg _)
      _ = termEval M (g∘u) (.func f ts) := by
        change M.1 ⟨n,f⟩ _ = M.1 ⟨n,f⟩ _
        apply congrArg (M.1 ⟨n,f⟩)
        funext i
        exact ih i

lemma atomEval_pullback {V α} (g : Baire) (hg : Surjective g)
    (M : Model V) (u : α→ℕ) (a : Atom V α) :
    atomEval (pullback g hg M) u a=atomEval M (g∘u) a := by
  rcases a with _|⟨n,p,ts⟩
  · rfl
  · simp only [atomEval,pullback]
    apply congrArg (fun u => (M.2 ⟨n,p⟩ u).val)
    funext i
    exact termEval_pullback g hg M u (ts i)

lemma diag_pullback {V} (g : Baire) (hg : Surjective g) (M : Model V) :
    diag V (pullback g hg M)=reindex g (diag V M) := by
  funext a
  apply Subtype.ext
  change atomEval (pullback g hg M) id a.val = atomEval M id (a.val.rename g)
  rw [atomEval_pullback,atomEval_rename]
  rfl

/-- The source's finite back-and-forth systems at error r. -/
structure BackForth {V} (M N : Model V) (r : ℝ) where
  I : ∀ n : ℕ, (Fin n→ℕ)→(Fin n→ℕ)→Prop
  root : I 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  agree : ∀ n x y, I n x y → ∀ a : Atom V (Fin n),
    |atomEval M x a-atomEval N y a|≤r*a.bound
  forth : ∀ n x y, I n x y → ∀ k, ∃ j, I (n+1) (Fin.snoc x k) (Fin.snoc y j)
  back : ∀ n x y, I n x y → ∀ j, ∃ k, I (n+1) (Fin.snoc x k) (Fin.snoc y j)

def delta {V} (M N : Model V) : ℝ :=
  sInf {r : ℝ | 0<r ∧ Nonempty (BackForth M N r)}

lemma delta_nonempty {V} (M N : Model V) : ({r : ℝ | 0<r ∧ Nonempty (BackForth M N r)}).Nonempty := by
  refine ⟨2,by norm_num,⟨?_⟩⟩
  refine ⟨fun _ _ _ => True,trivial,?_,?_,?_⟩
  · intro n x y h a
    exact (abs_sub _ _).trans (by linarith [atomEval_bounded M x a,atomEval_bounded N y a])
  · exact fun _ _ _ _ _ => ⟨0,trivial⟩
  · exact fun _ _ _ _ _ => ⟨0,trivial⟩

lemma delta_nonneg {V} (M N : Model V) : 0≤delta M N :=
  le_csInf (delta_nonempty M N) (fun _ h => h.1.le)

lemma delta_le_of_backForth {V} {M N : Model V} {r : ℝ} (hr : 0<r)
    (h : BackForth M N r) : delta M N≤r :=
  csInf_le ⟨0,fun _ hx => hx.1.le⟩ ⟨hr,⟨h⟩⟩

lemma delta_le_rho {V} (M N : Model V) :
    delta M N≤rho (diag V M) (diag V N) := by
  by_contra hn
  have hlt := lt_of_not_ge hn
  obtain ⟨r,hr,hr'⟩ := exists_between hlt
  have hr0 : 0<r := (rho_nonneg (fun a => a.property) _ _).trans_lt hr
  have h : BackForth M N r := by
    refine ⟨fun _ x y => x=y,rfl,?_,?_,?_⟩
    · intro n x y h a
      subst y
      by_cases hb : 0<a.bound
      · let i : PosAtom V := ⟨a.rename x,by simpa using hb⟩
        have hi := rho_coordinate (fun a : PosAtom V => a.property) (diag V M) (diag V N) i
        change |atomEval M id (a.rename x)-atomEval N id (a.rename x)|/(a.rename x).bound≤_ at hi
        rw [Atom.bound_rename,atomEval_rename,atomEval_rename] at hi
        have h' := (div_le_iff₀ hb).1 hi
        exact h'.trans (mul_le_mul_of_nonneg_right hr.le hb.le)
      · have hzero : a.bound=0 := le_antisymm (le_of_not_gt hb) a.bound_nonneg
        have hM := atomEval_bounded M x a
        have hN := atomEval_bounded N x a
        rw [hzero] at hM hN ⊢
        have hm : atomEval M x a=0 := abs_eq_zero.1 (le_antisymm hM (abs_nonneg _))
        have hn : atomEval N x a=0 := abs_eq_zero.1 (le_antisymm hN (abs_nonneg _))
        simp [hm,hn]
    · intro n x y h k
      subst y; exact ⟨k,rfl⟩
    · intro n x y h k
      subst y; exact ⟨k,rfl⟩
  exact hr'.not_ge (delta_le_of_backForth hr0 h)

lemma delta_pullback {V} (g : Baire) (hg : Surjective g) (M : Model V) :
    delta (pullback g hg M) M=0 := by
  apply le_antisymm _ (delta_nonneg _ _)
  by_contra hn
  have hh := lt_of_not_ge hn
  let r := delta (pullback g hg M) M/2
  have hr : 0<r := by dsimp [r]; linarith
  have h : BackForth (pullback g hg M) M r := by
    refine ⟨fun _ x y => y=g∘x,funext fun i => Fin.elim0 i,?_,?_,?_⟩
    · intro n x y he a
      subst y
      rw [atomEval_pullback,sub_self,abs_zero]
      exact mul_nonneg hr.le a.bound_nonneg
    · intro n x y he k
      subst y
      refine ⟨g k,?_⟩
      exact (Fin.comp_snoc g x k).symm
    · intro n x y he j
      subst y
      obtain ⟨k,rfl⟩ := hg j
      exact ⟨k,(Fin.comp_snoc g x k).symm⟩
  have he := delta_le_of_backForth hr h
  dsimp [r] at he
  linarith

#print axioms delta_le_rho
#print axioms delta_pullback
#print axioms diag_pullback

end
end QuantitativeRepresentation
