import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.List
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Hart–van Mill, Topology and its Applications 364 (2025), Problem 47.
Mutual continuous images do not imply ambient homeomorphism, assuming a
selective ultrafilter. -/

open Set Filter Topology
namespace MutualContinuousImages

abbrev Cantor (I : Type) := I→Bool
abbrev C := Cantor ℕ
abbrev Grid := Cantor (ℕ×ℕ)

def support {I : Type} (x : Cantor I) : Set I := {i | x i=true}
def FinSupport (x : C) : Prop := (support x).Finite
def Free (U : Ultrafilter ℕ) : Prop := ∀ A : Set ℕ, A.Finite → A∉U

def Selective (U : Ultrafilter ℕ) : Prop :=
  Free U ∧ ∀ c : ℕ→ℕ→Bool, ∃ Y∈U, ∃ r : Bool,
    ∀ i∈Y, ∀ j∈Y, i<j → c i j=r

lemma member_infinite {U : Ultrafilter ℕ} (hU : Free U) {A : Set ℕ} (hA : A∈U) :
    A.Infinite := by
  intro hf
  exact hU A hf hA

lemma tail_mem {U : Ultrafilter ℕ} (hU : Free U) {A : Set ℕ} (hA : A∈U) (n : ℕ) :
    A\Iic n∈U :=
  inter_mem hA (U.compl_mem_iff_notMem.mpr (hU _ (finite_Iic n)))

lemma tail_mem' {U : Ultrafilter ℕ} (hU : Free U) {A : Set ℕ} (hA : A∈U) (n : ℕ) :
    A\Iio n∈U :=
  inter_mem hA (U.compl_mem_iff_notMem.mpr (hU _ (finite_Iio n)))

lemma selective_pseudointersection {U : Ultrafilter ℕ} (hU : Selective U)
    (A : ℕ→Set ℕ) (hA : ∀ n, A n∈U) :
    ∃ Y∈U, ∀ n, (Y\A n).Finite := by
  classical
  let c : ℕ→ℕ→Bool := fun i j => decide (∀ k : Fin (i+1), j∈A k)
  obtain ⟨Y,hY,r,hr⟩ := hU.2 c
  have hrtrue : r=true := by
    obtain ⟨i,hi⟩ := (member_infinite hU.1 hY).nonempty
    have hI : (⋂ k : Fin (i+1), A k)∈U := Filter.iInter_mem.2 (fun k => hA k)
    have hT : (Y\Iic i) ∩ (⋂ k : Fin (i+1), A k)∈U := inter_mem (tail_mem hU.1 hY i) hI
    obtain ⟨j,hj⟩ := (member_infinite hU.1 hT).nonempty
    have hh := hr i hi j hj.1.1 (lt_of_not_ge hj.1.2)
    have htrue : c i j=true := decide_eq_true (fun k => mem_iInter.mp hj.2 k)
    exact hh.symm.trans htrue
  refine ⟨Y,hY,fun n => ?_⟩
  obtain ⟨i,hi,hni⟩ := (member_infinite hU.1 hY).exists_gt n
  apply (finite_Iic i).subset
  intro j hj
  change j ≤ i
  by_contra! h
  have hji : i<j := h
  have he : c i j=true := (hr i hi j hj.1 hji).trans hrtrue
  have hm : ∀ k:Fin (i+1), j∈A k := of_decide_eq_true he
  exact hj.2 (hm ⟨n,by omega⟩)

def p (U : Ultrafilter ℕ) : Set (C×C) := {x | support x.1∈U}
def row (X : Grid) (n : ℕ) : Set ℕ := {m | X (n,m)=true}
def q (U : Ultrafilter ℕ) : Set Grid := {X | {n | row X n∈U}∈U}

def forward (x : C×C) : Grid :=
  fun nm => (decide (nm.1<nm.2) && x.1 nm.1 && x.1 nm.2) || x.2 (Nat.pairEquiv nm)

lemma forward_continuous : Continuous forward := by
  apply continuous_pi
  intro nm
  let h : C×C → Bool×Bool×Bool := fun x => (x.1 nm.1,x.1 nm.2,x.2 (Nat.pairEquiv nm))
  let g : Bool×Bool×Bool→Bool := fun b => (decide (nm.1<nm.2) && b.1 && b.2.1) || b.2.2
  have hh : Continuous h :=
    ((continuous_apply nm.1).comp continuous_fst).prodMk
      (((continuous_apply nm.2).comp continuous_fst).prodMk
        ((continuous_apply (Nat.pairEquiv nm)).comp continuous_snd))
  exact (continuous_of_discreteTopology (f := g)).comp hh

lemma forward_surjective : Function.Surjective forward := by
  intro X
  refine ⟨(fun _ => false,fun n => X (Nat.pairEquiv.symm n)),?_⟩
  funext i
  simp only [forward,Bool.and_false,Bool.false_or,Equiv.symm_apply_apply]

lemma forward_into {U : Ultrafilter ℕ} (hU : Free U) {x : C×C} (hx : x∈p U) :
    forward x∈q U := by
  apply Filter.mem_of_superset hx
  intro n hn
  refine Filter.mem_of_superset (tail_mem hU hx n) ?_
  intro m hm
  change forward x (n,m)=true
  have hnm : n<m := lt_of_not_ge hm.2
  simp [forward,hnm,show x.1 n=true from hn,show x.1 m=true from hm.1]

lemma forward_hits {U : Ultrafilter ℕ} (hU : Selective U) {X : Grid} (hX : X∈q U) :
    ∃ x∈p U, forward x=X := by
  classical
  let A : Set ℕ := {n | row X n∈U}
  have hA : A∈U := hX
  obtain ⟨Y0,hY0,r,hr⟩ := hU.2 (fun i j => X (i,j))
  let Y := Y0∩A
  have hY : Y∈U := inter_mem hY0 hA
  have hrtrue : r=true := by
    obtain ⟨n,hn⟩ := (member_infinite hU.1 hY).nonempty
    have hrow : row X n∈U := hn.2
    obtain ⟨m,hm⟩ := (member_infinite hU.1 (inter_mem (tail_mem hU.1 hY n) hrow)).nonempty
    exact (hr n hn.1 m hm.1.1.1 (lt_of_not_ge hm.1.2)).symm.trans hm.2
  let y : C := fun n => decide (n∈Y)
  have hy : support y=Y := by ext n; simp [support,y]
  let w : C := fun n => X (Nat.pairEquiv.symm n)
  refine ⟨(y,w),by change support y∈U; rw [hy]; exact hY,?_⟩
  funext nm
  change ((decide (nm.1<nm.2) && y nm.1 && y nm.2) || w (Nat.pairEquiv nm)) = X nm
  have hw : w (Nat.pairEquiv nm)=X nm := by exact congrArg X (Nat.pairEquiv.symm_apply_apply nm)
  rw [hw]
  cases he : X nm
  · by_cases h : nm.1<nm.2
    · by_cases h1 : nm.1∈Y
      · have h2 : nm.2∉Y := by intro h2; exact Bool.noConfusion (he.symm.trans ((hr _ h1.1 _ h2.1 h).trans hrtrue))
        simp [h,y,h1,h2]
      · simp [h,y,h1]
    · simp [h]
  · simp

lemma forward_image {U : Ultrafilter ℕ} (hU : Selective U) : forward '' p U = q U := by
  exact subset_antisymm (by rintro X ⟨x,hx,rfl⟩; exact forward_into hU.1 hx)
    (by intro X hX; exact forward_hits hU hX)

def H (X : Grid) (m : ℕ) : Bool :=
  decide (∃ n : Fin (m+1), X (n,m)=true)

def backward (X : Grid) : C×C :=
  (H X,fun n => X (n+1,0))

lemma backward_continuous : Continuous backward := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro m
    let f : Grid→(Fin (m+1)→Bool) := fun X n => X (n,m)
    let g : (Fin (m+1)→Bool)→Bool := fun a => decide (∃ n, a n=true)
    exact (continuous_of_discreteTopology (f:=g)).comp (continuous_pi (fun n => continuous_apply (n.val,m)))
  · exact continuous_pi (fun n => continuous_apply (n+1,0))

def backwardWitness (Y W : C) : Grid :=
  fun nm => if nm.1≤nm.2 then Y nm.2 else if nm.2=0 then W (nm.1-1) else false

lemma backward_inverse (Y W : C) : backward (backwardWitness Y W)=(Y,W) := by
  apply Prod.ext
  · funext m
    change H (backwardWitness Y W) m=Y m
    cases he : Y m
    · have hh : ¬∃ n : Fin (m+1), backwardWitness Y W (n,m)=true := by
        rintro ⟨n,hn⟩
        have hnle : n.val≤m := by have := n.isLt; omega
        simp [backwardWitness,hnle,he] at hn
      simp [H,hh]
    · have hh : ∃ n : Fin (m+1), backwardWitness Y W (n,m)=true :=
        ⟨0,by simp [backwardWitness,he]⟩
      simp [H,hh]
  · funext n
    change backwardWitness Y W (n+1,0)=W n
    simp [backwardWitness]

lemma backward_surjective : Function.Surjective backward :=
  fun ⟨Y,W⟩ => ⟨backwardWitness Y W,backward_inverse Y W⟩

lemma backward_into {U : Ultrafilter ℕ} (hU : Free U) {X : Grid} (hX : X∈q U) :
    backward X∈p U := by
  obtain ⟨n,hn⟩ := (member_infinite hU hX).nonempty
  refine Filter.mem_of_superset (tail_mem' hU hn n) ?_
  intro m hm
  change H X m=true
  have hnle : n≤m := le_of_not_gt hm.2
  exact decide_eq_true ⟨⟨n,by omega⟩,hm.1⟩

lemma backwardWitness_in_q {U : Ultrafilter ℕ} (hU : Free U)
    {Y W : C} (hY : support Y∈U) : backwardWitness Y W∈q U := by
  refine Filter.mem_of_superset (Filter.univ_mem (f:= (U:Filter ℕ))) ?_
  intro n _
  refine Filter.mem_of_superset (tail_mem' hU hY n) ?_
  intro m hm
  change backwardWitness Y W (n,m)=true
  have hnle : n≤m := le_of_not_gt (show ¬m<n from hm.2)
  simp [backwardWitness,hnle,show Y m=true from hm.1]

lemma backward_image {U : Ultrafilter ℕ} (hU : Free U) : backward '' q U=p U := by
  refine subset_antisymm (by rintro x ⟨X,hX,rfl⟩; exact backward_into hU hX) ?_
  rintro ⟨Y,W⟩ hY
  exact ⟨backwardWitness Y W,backwardWitness_in_q hU hY,backward_inverse Y W⟩

/-- The interval-code embedding used in the paper proof. -/
def intervalCode (x : C) : Grid :=
  fun nm => decide (nm.1≤nm.2 ∧ ∀ k : Fin (nm.2+1), nm.1≤k.val → x k=false)

lemma intervalCode_continuous : Continuous intervalCode := by
  apply continuous_pi
  intro nm
  let f : C→(Fin (nm.2+1)→Bool) := fun x k => x k
  let g : (Fin (nm.2+1)→Bool)→Bool :=
    fun a => decide (nm.1≤nm.2 ∧ ∀ k : Fin (nm.2+1), nm.1≤k.val → a k=false)
  exact (continuous_of_discreteTopology (f:=g)).comp (continuous_pi (fun k => continuous_apply k.val))

lemma intervalCode_mem_iff {U : Ultrafilter ℕ} (hU : Free U) (x : C) :
    intervalCode x∈q U ↔ FinSupport x := by
  constructor
  · intro h
    by_contra hn
    have hi : (support x).Infinite := hn
    have hbad : ∀ n, row (intervalCode x) n∉U := by
      intro n
      obtain ⟨k,hk,hnk⟩ := hi.exists_gt n
      have hs : row (intervalCode x) n⊆Iio k := by
        intro m hm
        change m<k
        by_contra! hmk
        have hh : n≤m ∧ ∀ l : Fin (m+1), n≤l.val → x l=false := of_decide_eq_true hm
        have hfalse := hh.2 ⟨k,Nat.lt_succ_of_le hmk⟩ hnk.le
        exact Bool.noConfusion (hfalse.symm.trans hk)
      exact hU _ ((finite_Iio k).subset hs)
    have he : {n | row (intervalCode x) n∈U} = ∅ := by
      ext n
      simp [hbad n]
    change {n | row (intervalCode x) n∈U}∈U at h
    rw [he] at h
    exact U.empty_notMem h
  · intro hx
    obtain ⟨N,hN⟩ := hx.exists_le
    refine Filter.mem_of_superset (tail_mem hU (Filter.univ_mem (f:= (U:Filter ℕ))) N) ?_
    intro n hn
    refine Filter.mem_of_superset (tail_mem' hU (Filter.univ_mem (f:= (U:Filter ℕ))) n) ?_
    intro m hm
    change intervalCode x (n,m)=true
    apply decide_eq_true
    refine ⟨le_of_not_gt (show ¬m<n from hm.2),?_⟩
    intro k hk
    cases he : x k
    · rfl
    · have hle := hN k.val he
      have hlt : N<n := lt_of_not_ge hn.2
      omega

def Agree (x y : C) (m : ℕ) : Prop := ∀ i<m, x i=y i

lemma Agree.mono {x y : C} {m n : ℕ} (h : Agree x y n) (hm : m≤n) : Agree x y m :=
  fun i hi => h i (hi.trans_le hm)

lemma Agree.symm {x y : C} {m : ℕ} (h : Agree x y m) : Agree y x m :=
  fun i hi => (h i hi).symm

lemma Agree.trans {x y z : C} {m : ℕ} (h : Agree x y m) (h' : Agree y z m) :
    Agree x z m := fun i hi => (h i hi).trans (h' i hi)

lemma continuous_prefix (F : C→C) (hF : Continuous F) (x : C) (n : ℕ) :
    ∃ m : ℕ, ∀ y : C, Agree y x m → Agree (F y) (F x) n := by
  let V := F⁻¹' PiNat.cylinder (F x) n
  have hV : IsOpen V := (PiNat.isOpen_cylinder (fun _ => Bool) (F x) n).preimage hF
  have hx : x∈V := PiNat.self_mem_cylinder _ _
  obtain ⟨W,⟨z,m,rfl⟩,hxW,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx hV
  refine ⟨m,fun y hy => ?_⟩
  apply PiNat.mem_cylinder_iff.mp (hsub ?_)
  exact PiNat.mem_cylinder_iff.mpr (hy.trans (PiNat.mem_cylinder_iff.mp hxW))

lemma finSupport_zero : FinSupport (fun _ : ℕ => false) := by
  have h : support (fun _ : ℕ => false) = ∅ := by ext n; simp [support]
  rw [FinSupport,h]
  exact finite_empty

lemma finSupport_update {x : C} (hx : FinSupport x) (m : ℕ) :
    FinSupport (Function.update x m true) := by
  refine (hx.union (finite_singleton m)).subset ?_
  intro i hi
  by_cases he : i=m
  · exact Or.inr he
  · exact Or.inl (by simpa only [support,mem_ofPred_eq,Function.update_of_ne he] using hi)

lemma update_agree (x : C) (m : ℕ) : Agree (Function.update x m true) x m :=
  fun _i hi => Function.update_of_ne hi.ne _ _

lemma finSupport_countable : Countable {x : C // FinSupport x} := by
  classical
  let f : {x : C // FinSupport x}→Finset ℕ := fun x => x.property.toFinset
  apply Function.Injective.countable (f := f)
  intro x y he
  apply Subtype.ext
  funext i
  have hh : i∈f x ↔ i∈f y := by rw [he]
  change i∈x.property.toFinset ↔ i∈y.property.toFinset at hh
  simp only [Set.Finite.mem_toFinset,support,mem_ofPred_eq] at hh
  cases hx : x.val i <;> cases hy : y.val i <;> simp_all

lemma all_finSupport_pseudointersection {U : Ultrafilter ℕ} (hU : Selective U)
    (F : C→C) (hF : ∀ x, FinSupport x → support (F x)∈U) :
    ∃ Y∈U, ∀ x, FinSupport x → (Y\support (F x)).Finite := by
  let : Countable {x : C // FinSupport x} := finSupport_countable
  let : Nonempty {x : C // FinSupport x} := ⟨⟨fun _ => false,finSupport_zero⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat {x : C // FinSupport x}
  obtain ⟨Y,hY,hYfin⟩ := selective_pseudointersection hU
    (fun n => support (F (e n).val)) (fun n => hF (e n).val (e n).property)
  refine ⟨Y,hY,fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := he ⟨x,hx⟩
  simpa only [hn] using hYfin n

lemma tail_agrees_of_finite {Y : Set ℕ} {x : C} (h : (Y\support x).Finite) :
    ∃ n : ℕ, ∀ i≥n, i∈Y → x i=true := by
  obtain ⟨m,hm⟩ := h.exists_le
  refine ⟨m+1,fun i hi hY => ?_⟩
  by_contra hfalse
  have hle := hm i ⟨hY,hfalse⟩
  omega

structure State (F : C→C) (Y : Set ℕ) (n0 : ℕ) where
  x : C
  y : C
  finX : FinSupport x
  finY : FinSupport y
  m : ℕ
  n : ℕ
  cover : ∀ i≥n0, i∈Y → F x i=true ∨ F y i=true
  tail : ∀ i≥n, i∈Y → F x i=true ∧ F y i=true
  lockX : ∀ a : C, Agree a x m → Agree (F a) (F x) n
  lockY : ∀ a : C, Agree a y m → Agree (F a) (F y) n

lemma lock_state (F : C→C) (hF : Continuous F) (Y : Set ℕ) (n0 : ℕ)
    (hYfin : ∀ x, FinSupport x → (Y\support (F x)).Finite)
    (x y : C) (hx : FinSupport x) (hy : FinSupport y)
    (hcover : ∀ i≥n0, i∈Y → F x i=true ∨ F y i=true)
    (mmin nmin : ℕ) :
    ∃ s : State F Y n0, s.x=x ∧ s.y=y ∧ mmin≤s.m ∧ nmin≤s.n := by
  obtain ⟨nx,hnx⟩ := tail_agrees_of_finite (hYfin x hx)
  obtain ⟨ny,hny⟩ := tail_agrees_of_finite (hYfin y hy)
  let n := max nmin (max nx ny)
  obtain ⟨mx,hmx⟩ := continuous_prefix F hF x n
  obtain ⟨my,hmy⟩ := continuous_prefix F hF y n
  let m := max mmin (max mx my)
  let s : State F Y n0 :=
    { x:=x, y:=y, finX:=hx, finY:=hy, m:=m, n:=n, cover:=hcover,
      tail:=fun i hi h => ⟨hnx i (by dsimp [n] at hi; omega) h,hny i (by dsimp [n] at hi; omega) h⟩,
      lockX:=fun a ha => hmx a (ha.mono (by dsimp [m]; omega)),
      lockY:=fun a ha => hmy a (ha.mono (by dsimp [m]; omega)) }
  exact ⟨s,rfl,rfl,le_max_left ..,le_max_left ..⟩

lemma advance_state (F : C→C) (hF : Continuous F) (Y : Set ℕ) (n0 : ℕ)
    (hYfin : ∀ x, FinSupport x → (Y\support (F x)).Finite)
    (s : State F Y n0) :
    ∃ t : State F Y n0, s.m<t.m ∧ s.n<t.n ∧ Agree t.x s.x s.m ∧ Agree t.y s.y s.m ∧
      t.x s.m=true ∧ ∃ i, s.m ≤ i ∧ i < t.m ∧ t.y i=true := by
  let xp := Function.update s.x s.m true
  have hxp : Agree xp s.x s.m := update_agree _ _
  have hcov1 : ∀ i≥n0, i∈Y → F xp i=true ∨ F s.y i=true := by
    intro i hi hYi
    by_cases h : i<s.n
    · rw [s.lockX xp hxp i h]
      exact s.cover i hi hYi
    · exact Or.inr (s.tail i (le_of_not_gt h) hYi).2
  obtain ⟨u,hux,huy,hum,hun⟩ := lock_state F hF Y n0 hYfin xp s.y
    (finSupport_update s.finX _) s.finY hcov1 (s.m+1) (s.n+1)
  let yp := Function.update u.y u.m true
  have hyp : Agree yp u.y u.m := update_agree _ _
  have hcov2 : ∀ i≥n0, i∈Y → F u.x i=true ∨ F yp i=true := by
    intro i hi hYi
    by_cases h : i<u.n
    · rw [u.lockY yp hyp i h]
      exact u.cover i hi hYi
    · exact Or.inl (u.tail i (le_of_not_gt h) hYi).1
  obtain ⟨t,htx,hty,htm,htn⟩ := lock_state F hF Y n0 hYfin u.x yp
    u.finX (finSupport_update u.finY _) hcov2 (u.m+1) (u.n+1)
  refine ⟨t,by omega,by omega,?_ ,?_ ,?_ ,u.m,by omega,by omega,?_⟩
  · rw [htx,hux]
    exact hxp
  · rw [hty]
    intro i hi
    rw [hyp i (by omega),huy]
  · rw [htx,hux]
    exact Function.update_self ..
  · rw [hty]
    exact Function.update_self ..

lemma agree_chain {X : ℕ→C} {m : ℕ→ℕ} (hm : Monotone m)
    (h : ∀ i, Agree (X (i+1)) (X i) (m i)) {i j : ℕ} (hij : i≤j) :
    Agree (X j) (X i) (m i) := by
  induction j,hij using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ j hj ih => exact ((h j).mono (hm hj)).trans ih

lemma lock_growth {m : ℕ→ℕ} (hm : StrictMono m) (n : ℕ) : n≤m n := by
  induction n with
  | zero => omega
  | succ n ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (hm (Nat.lt_succ_self n)))

/-- A P-point that is an ultrafilter cannot be continuously preimaged as
the ideal of finite subsets. The two limits are both infinite; their images
together contain a member of the given ultrafilter. -/
theorem no_continuous_fin_reduction {U : Ultrafilter ℕ} (hU : Selective U)
    (F : C→C) (hF : Continuous F) :
    ¬ ∀ x : C, support (F x)∈U ↔ FinSupport x := by
  intro he
  classical
  obtain ⟨Y,hY,hYfin⟩ := all_finSupport_pseudointersection hU F (fun x hx => (he x).mpr hx)
  let z : C := fun _ => false
  have hz : FinSupport z := finSupport_zero
  obtain ⟨n0,hn0⟩ := tail_agrees_of_finite (hYfin z hz)
  have hc : ∀ i≥n0, i∈Y → F z i=true ∨ F z i=true :=
    fun i hi h => Or.inl (hn0 i hi h)
  obtain ⟨s0,_,_,_,_⟩ := lock_state F hF Y n0 hYfin z z hz hz hc 0 n0
  let next (s : State F Y n0) := (advance_state F hF Y n0 hYfin s).choose
  have hnxt (s : State F Y n0) :=
    (advance_state F hF Y n0 hYfin s).choose_spec
  let s : ℕ→State F Y n0 := Nat.rec s0 (fun _ t => next t)
  have hstep (j : ℕ) :
      (s j).m < (s (j+1)).m ∧ (s j).n < (s (j+1)).n ∧
      Agree (s (j+1)).x (s j).x (s j).m ∧ Agree (s (j+1)).y (s j).y (s j).m ∧
      (s (j+1)).x (s j).m=true ∧ ∃ i,(s j).m ≤ i ∧ i < (s (j+1)).m ∧ (s (j+1)).y i=true :=
    hnxt (s j)
  have hm : StrictMono (fun j => (s j).m) := strictMono_nat_of_lt_succ (fun j => (hstep j).1)
  have hn : StrictMono (fun j => (s j).n) := strictMono_nat_of_lt_succ (fun j => (hstep j).2.1)
  have hmi (i : ℕ) : i < (s (i+1)).m := (Nat.lt_succ_self i).trans_le (lock_growth hm (i+1))
  let x : C := fun i => (s (i+1)).x i
  let y : C := fun i => (s (i+1)).y i
  have hxj (j : ℕ) : Agree x (s j).x (s j).m := by
    intro i hi
    change (s (i+1)).x i=(s j).x i
    rcases le_total j (i+1) with h | h
    · exact agree_chain (X := fun k => (s k).x) hm.monotone (fun k => (hstep k).2.2.1) h i hi
    · exact (agree_chain (X := fun k => (s k).x) hm.monotone (fun k => (hstep k).2.2.1) h i (hmi i)).symm
  have hyj (j : ℕ) : Agree y (s j).y (s j).m := by
    intro i hi
    change (s (i+1)).y i=(s j).y i
    rcases le_total j (i+1) with h | h
    · exact agree_chain (X := fun k => (s k).y) hm.monotone (fun k => (hstep k).2.2.2.1) h i hi
    · exact (agree_chain (X := fun k => (s k).y) hm.monotone (fun k => (hstep k).2.2.2.1) h i (hmi i)).symm
  have hxinf : (support x).Infinite := by
    apply infinite_of_forall_exists_gt
    intro N
    let j := N+1
    refine ⟨(s j).m,?_ ,(Nat.lt_succ_self N).trans_le (lock_growth hm j)⟩
    change x (s j).m=true
    rw [hxj (j+1) _ (hstep j).1]
    exact (hstep j).2.2.2.2.1
  have hyinf : (support y).Infinite := by
    apply infinite_of_forall_exists_gt
    intro N
    let j := N+1
    obtain ⟨i,hi,hii,htrue⟩ := (hstep j).2.2.2.2.2
    refine ⟨i,?_ ,((Nat.lt_succ_self N).trans_le (lock_growth hm j)).trans_le hi⟩
    change y i=true
    rw [hyj (j+1) i hii]
    exact htrue
  have hcov : Y\Iio n0 ⊆ support (F x) ∪ support (F y) := by
    intro i hi
    have hi0 : n0 ≤ i := le_of_not_gt (show ¬i<n0 from hi.2)
    let j := i+1
    have hij : i < (s j).n := (Nat.lt_succ_self i).trans_le (lock_growth hn j)
    have hFx := (s j).lockX x (hxj j) i hij
    have hFy := (s j).lockY y (hyj j) i hij
    change F x i=true ∨ F y i=true
    rw [hFx,hFy]
    exact (s j).cover i hi0 hi.1
  have hmem := Filter.mem_of_superset (tail_mem' hU.1 hY n0) hcov
  rcases Ultrafilter.union_mem_iff.mp hmem with hx | hy
  · exact hxinf ((he x).mp hx)
  · exact hyinf ((he y).mp hy)

/-- No ambient homeomorphism carries p onto q. This is the exact implication
asked in Problem 47, without relying on an unformalized complete-Baireness
characterization. -/
theorem no_ambient_homeomorphism {U : Ultrafilter ℕ} (hU : Selective U) :
    ¬ ∃ h : (C×C) ≃ₜ Grid, h '' p U=q U := by
  rintro ⟨h,hh⟩
  let F : C→C := fun x => (h.symm (intervalCode x)).1
  have hF : Continuous F := continuous_fst.comp (h.symm.continuous.comp intervalCode_continuous)
  apply no_continuous_fin_reduction hU F hF
  intro x
  change h.symm (intervalCode x)∈p U ↔ FinSupport x
  rw [← intervalCode_mem_iff hU.1,← hh]
  constructor
  · intro hx
    exact ⟨h.symm (intervalCode x),hx,h.apply_symm_apply _⟩
  · rintro ⟨z,hz,hez⟩
    rwa [← hez,h.symm_apply_apply]

-- Put both ultrafilters and both continuous maps on the same Cantor space,
-- as required by the literal source question.
def sumCode : ℕ⊕ℕ→ℕ := Sum.elim (fun n => 2*n) (fun n => 2*n+1)

lemma sumCode_bijective : Function.Bijective sumCode := by
  constructor
  · intro a b he
    cases a <;> cases b <;> simp only [sumCode,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq] at he ⊢ <;> omega
  · intro n
    by_cases h : n%2=0
    · refine ⟨Sum.inl (n/2),?_⟩
      change 2*(n/2)=n
      omega
    · refine ⟨Sum.inr (n/2),?_⟩
      change 2*(n/2)+1=n
      omega

noncomputable def sumEquiv : ℕ⊕ℕ ≃ ℕ := Equiv.ofBijective sumCode sumCode_bijective

noncomputable def pHomeo : C ≃ₜ C×C :=
  (Homeomorph.piCongrLeft (Y:=fun _ : ℕ⊕ℕ => Bool) sumEquiv.symm).trans
    (Homeomorph.sumPiEquivProdPi ℕ ℕ (fun _ => Bool))

noncomputable def qHomeo : C ≃ₜ Grid :=
  Homeomorph.piCongrLeft (Y:=fun _ : ℕ×ℕ => Bool) Nat.pairEquiv.symm

def ultraSpace (U : Ultrafilter ℕ) : Set C := {x | support x∈U}

def pUF (U : Ultrafilter ℕ) : Ultrafilter ℕ := U.map (fun n => sumCode (Sum.inl n))

def qUF (U : Ultrafilter ℕ) : Ultrafilter ℕ :=
  U.bind (fun n => U.map (fun m => Nat.pairEquiv (n,m)))

lemma pUF_free {U : Ultrafilter ℕ} (hU : Free U) : Free (pUF U) := by
  intro A hA h
  exact hU _ (hA.preimage (sumCode_bijective.1.comp Sum.inl_injective).injOn)
    (Ultrafilter.mem_map.mp h)

lemma qUF_mem (U : Ultrafilter ℕ) (A : Set ℕ) :
    A∈qUF U ↔ {n | {m | Nat.pairEquiv (n,m)∈A}∈U}∈U := by
  change A∈Filter.bind (U : Filter ℕ) (fun n => ((U.map (fun m => Nat.pairEquiv (n,m))) : Filter ℕ)) ↔ _
  rw [Filter.mem_bind']
  simp only [Ultrafilter.mem_coe,Ultrafilter.mem_map]
  rfl

lemma qUF_free {U : Ultrafilter ℕ} (hU : Free U) : Free (qUF U) := by
  intro A hA h
  have hbad : ∀ n : ℕ, {m | Nat.pairEquiv (n,m)∈A}∉U := by
    intro n
    apply hU
    exact hA.preimage (Nat.pairEquiv.injective.comp (fun _ _ h => congrArg Prod.snd h)).injOn
  rw [qUF_mem] at h
  have he : {n | {m | Nat.pairEquiv (n,m)∈A}∈U}=∅ := by
    ext n
    change ({m | Nat.pairEquiv (n,m)∈A}∈U) ↔ False
    exact iff_false_intro (hbad n)
  exact U.empty_notMem (he ▸ h)

lemma pHomeo_mem (U : Ultrafilter ℕ) (x : C) : pHomeo x∈p U ↔ x∈ultraSpace (pUF U) := by
  change support (pHomeo x).1∈U ↔ support x∈pUF U
  rw [pUF,Ultrafilter.mem_map]
  have hset : support (pHomeo x).1 = (fun n => sumCode (Sum.inl n)) ⁻¹' support x := by
    ext n
    change ((Homeomorph.piCongrLeft (Y:=fun _ : ℕ⊕ℕ => Bool) sumEquiv.symm) x (Sum.inl n)=true) ↔
      x (sumCode (Sum.inl n))=true
    have he := Homeomorph.piCongrLeft_apply_apply (Y:=fun _ : ℕ⊕ℕ => Bool)
      sumEquiv.symm x (sumEquiv (Sum.inl n))
    rw [Equiv.symm_apply_apply] at he
    rw [he]
    rfl
  rw [hset]

lemma qHomeo_mem (U : Ultrafilter ℕ) (x : C) : qHomeo x∈q U ↔ x∈ultraSpace (qUF U) := by
  change {n | row (qHomeo x) n∈U}∈U ↔ support x∈qUF U
  rw [qUF_mem]
  have hrow (n : ℕ) : row (qHomeo x) n = {m | Nat.pairEquiv (n,m)∈support x} := by
    ext m
    change (qHomeo x (n,m)=true) ↔ x (Nat.pairEquiv (n,m))=true
    have he := Homeomorph.piCongrLeft_apply_apply (Y:=fun _ : ℕ×ℕ => Bool)
      Nat.pairEquiv.symm x (Nat.pairEquiv (n,m))
    rw [Equiv.symm_apply_apply] at he
    exact Iff.of_eq (congrArg (fun z => z=true) he)
  simp_rw [hrow]

lemma pHomeo_image (U : Ultrafilter ℕ) : pHomeo '' ultraSpace (pUF U)=p U := by
  apply subset_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (pHomeo_mem U x).mpr hx
  · intro x hx
    exact ⟨pHomeo.symm x,(pHomeo_mem U _).mp (by simpa only [Homeomorph.apply_symm_apply] using hx),pHomeo.apply_symm_apply x⟩

lemma qHomeo_image (U : Ultrafilter ℕ) : qHomeo '' ultraSpace (qUF U)=q U := by
  apply subset_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (qHomeo_mem U x).mpr hx
  · intro x hx
    exact ⟨qHomeo.symm x,(qHomeo_mem U _).mp (by simpa only [Homeomorph.apply_symm_apply] using hx),qHomeo.apply_symm_apply x⟩

lemma image_symm_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (A : Set X) : h.symm '' (h '' A)=A := by
  rw [image_image]
  simp only [Homeomorph.symm_apply_apply,image_id']

/-- The literal Problem 47 counterexample with two actual free Mathlib
ultrafilters on ℕ, conditional only on an actual selective ultrafilter. -/
theorem problem47_of_selective (U : Ultrafilter ℕ) (hU : Selective U) :
    ∃ u v : Ultrafilter ℕ, Free u ∧ Free v ∧
      (∃ f g : C→C, Continuous f ∧ Function.Surjective f ∧
        f '' ultraSpace u=ultraSpace v ∧ Continuous g ∧ Function.Surjective g ∧
        g '' ultraSpace v=ultraSpace u) ∧
      ¬ ∃ h : C ≃ₜ C, h '' ultraSpace u=ultraSpace v := by
  let f : C→C := qHomeo.symm ∘ forward ∘ pHomeo
  let g : C→C := pHomeo.symm ∘ backward ∘ qHomeo
  refine ⟨pUF U,qUF U,pUF_free hU.1,qUF_free hU.1,?_,?_⟩
  · refine ⟨f,g,qHomeo.symm.continuous.comp (forward_continuous.comp pHomeo.continuous),
      qHomeo.symm.surjective.comp (forward_surjective.comp pHomeo.surjective),?_ ,
      pHomeo.symm.continuous.comp (backward_continuous.comp qHomeo.continuous),
      pHomeo.symm.surjective.comp (backward_surjective.comp qHomeo.surjective),?_⟩
    · change (qHomeo.symm ∘ forward ∘ pHomeo) '' ultraSpace (pUF U)=_
      rw [image_comp,image_comp,pHomeo_image,forward_image hU,← qHomeo_image,image_symm_homeo]
    · change (pHomeo.symm ∘ backward ∘ qHomeo) '' ultraSpace (qUF U)=_
      rw [image_comp,image_comp,qHomeo_image,backward_image hU.1,← pHomeo_image,image_symm_homeo]
  · rintro ⟨h,hh⟩
    apply no_ambient_homeomorphism hU
    let e := (pHomeo.symm.trans h).trans qHomeo
    refine ⟨e,?_⟩
    change (qHomeo ∘ h ∘ pHomeo.symm) '' p U=q U
    rw [image_comp,image_comp,← pHomeo_image,image_symm_homeo,hh,qHomeo_image]

-- The classical CH-to-selective-ultrafilter bridge. We establish it directly,
-- rather than treating selectivity as an assumed consequence of CH.
lemma infinite_ramsey_pairs (c : ℕ→ℕ→Bool) {S : Set ℕ} (hS : S.Infinite) :
    ∃ Y⊆S, Y.Infinite ∧ ∃ r : Bool, ∀ i∈Y, ∀ j∈Y, i<j → c i j=r := by
  classical
  have step : ∀ A : Set ℕ, A.Infinite →
      ∃ a∈A, ∃ B⊆A, B.Infinite ∧ (∀ b∈B, a<b) ∧ ∃ r : Bool, ∀ b∈B, c a b=r := by
    intro A hA
    obtain ⟨a,ha⟩ := hA.nonempty
    let T := A\Iic a
    have hT : T.Infinite := hA.sdiff (finite_Iic a)
    let : Infinite T := hT.to_subtype
    obtain ⟨r,hr⟩ := Finite.exists_infinite_fiber (fun b : T => c a b.val)
    let B : Set ℕ := Subtype.val '' {b : T | c a b.val=r}
    have hB : B.Infinite := Set.Infinite.image Subtype.val_injective.injOn (infinite_coe_iff.mp hr)
    refine ⟨a,ha,B,?_,hB,?_,r,?_⟩
    · rintro _ ⟨b,_,rfl⟩
      exact b.property.1
    · rintro _ ⟨b,_,rfl⟩
      exact lt_of_not_ge b.property.2
    · rintro _ ⟨b,hb,rfl⟩
      exact hb
  let a (A : {S : Set ℕ // S.Infinite}) := (step A.val A.property).choose
  let nxt (A : {S : Set ℕ // S.Infinite}) : {S : Set ℕ // S.Infinite} :=
    ⟨(step A.val A.property).choose_spec.2.choose,(step A.val A.property).choose_spec.2.choose_spec.2.1⟩
  let col (A : {S : Set ℕ // S.Infinite}) := (step A.val A.property).choose_spec.2.choose_spec.2.2.2.choose
  have ha (A : {S : Set ℕ // S.Infinite}) : a A∈A.val := (step A.val A.property).choose_spec.1
  have hsub (A : {S : Set ℕ // S.Infinite}) : (nxt A).val⊆A.val :=
    (step A.val A.property).choose_spec.2.choose_spec.1
  have hlt (A : {S : Set ℕ // S.Infinite}) : ∀ b∈(nxt A).val,a A<b :=
    (step A.val A.property).choose_spec.2.choose_spec.2.2.1
  have hcol (A : {S : Set ℕ // S.Infinite}) : ∀ b∈(nxt A).val,c (a A) b=col A :=
    (step A.val A.property).choose_spec.2.choose_spec.2.2.2.choose_spec
  let A : ℕ→{S : Set ℕ // S.Infinite} := Nat.rec ⟨S,hS⟩ (fun _ T => nxt T)
  have hanti : Antitone (fun n => (A n).val) := antitone_nat_of_succ_le (fun n => hsub (A n))
  let b (n : ℕ) := a (A n)
  have hb : StrictMono b := strictMono_nat_of_lt_succ (fun n => hlt (A n) _ (ha (A (n+1))))
  obtain ⟨r,hr⟩ := Finite.exists_infinite_fiber (fun n => col (A n))
  let I : Set ℕ := {n | col (A n)=r}
  let Y := b '' I
  refine ⟨Y,?_,Set.Infinite.image hb.injective.injOn (infinite_coe_iff.mp hr),r,?_⟩
  · rintro _ ⟨n,_,rfl⟩
    exact hanti (Nat.zero_le n) (ha (A n))
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hij
    have h' : i+1≤j := Nat.succ_le_of_lt (hb.lt_iff_lt.mp hij)
    exact (hcol (A i) (b j) (hanti h' (ha (A j)))).trans hi

def Almost (A B : Set ℕ) : Prop := (A\B).Finite

lemma Almost.refl (A : Set ℕ) : Almost A A := by simp [Almost]

lemma Almost.trans {A B C : Set ℕ} (h : Almost A B) (h' : Almost B C) : Almost A C :=
  (h.union h').subset (by
    intro x hx
    by_cases hb : x∈B
    · exact Or.inr ⟨hb,hx.2⟩
    · exact Or.inl ⟨hx.1,hb⟩)

lemma Almost.of_subset {A B : Set ℕ} (h : A⊆B) : Almost A B :=
  finite_empty.subset (fun _x hx => False.elim (hx.2 (h hx.1)))

lemma Almost.inter {A B C : Set ℕ} (h : Almost A B) (h' : Almost A C) : Almost A (B∩C) :=
  (h.union h').subset (by
    intro x hx
    by_cases hb : x∈B
    · exact Or.inr ⟨hx.1,fun hc => hx.2 ⟨hb,hc⟩⟩
    · exact Or.inl ⟨hx.1,hb⟩)

lemma chain_pseudointersection {J : Type} [LinearOrder J] [Countable J]
    (A : J→Set ℕ) (hA : ∀ j, (A j).Infinite)
    (hdec : ∀ i j, i≤j → Almost (A j) (A i)) :
    ∃ Y : Set ℕ, Y.Infinite ∧ ∀ j, Almost Y (A j) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl hempty => exact ⟨univ,infinite_univ,fun j => isEmptyElim j⟩
  | inr hne =>
    let : Nonempty J := hne
    obtain ⟨e,he⟩ := exists_surjective_nat J
    let D (n : ℕ) := ⋂ k∈Iic n, A (e k)
    have hD (n : ℕ) : (D n).Infinite := by
      let L : Finset J := (Finset.range (n+1)).image e
      have hL : L.Nonempty := ⟨e 0,Finset.mem_image.mpr ⟨0,by simp,rfl⟩⟩
      let j := L.max' hL
      have hj (k : ℕ) (hk : k≤n) : e k≤j :=
        Finset.le_max' L _ (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩)
      let E := ⋃ k∈Iic n, (A j \ A (e k))
      have hE : E.Finite := (finite_Iic n).biUnion (fun k hk => hdec (e k) j (hj k hk))
      have hsub : A j \ E ⊆ D n := by
        intro x hx
        apply mem_iInter.mpr
        intro k
        apply mem_iInter.mpr
        intro hk
        by_contra h
        exact hx.2 (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,⟨hx.1,h⟩⟩⟩)
      exact ((hA j).sdiff hE).mono hsub
    let step (n a : ℕ) := ((hD n).exists_gt a).choose
    have hs (n a : ℕ) : step n a∈D n ∧ a<step n a := ((hD n).exists_gt a).choose_spec
    let b : ℕ→ℕ := Nat.rec 0 (fun n a => step n a)
    have hbs (n : ℕ) : b (n+1)∈D n := (hs n (b n)).1
    have hb : StrictMono b := strictMono_nat_of_lt_succ (fun n => (hs n (b n)).2)
    refine ⟨range b,infinite_range_of_injective hb.injective,fun j => ?_⟩
    obtain ⟨n,hn⟩ := he j
    apply (finite_Iic (b n)).subset
    rintro x ⟨⟨k,rfl⟩,hx⟩
    change b k≤b n
    by_contra! h
    have hnk := hb.lt_iff_lt.mp h
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have hnm : n≤m := by omega
    have hmem := mem_iInter.mp (mem_iInter.mp (hbs m) n) hnm
    rw [hn] at hmem
    exact hx hmem

structure Requirement where
  splitSet : Set ℕ
  coloring : ℕ→ℕ→Bool

def Satisfies (A : Set ℕ) (r : Requirement) : Prop :=
    (A⊆r.splitSet ∨ A⊆r.splitSetᶜ) ∧ ∃ v : Bool,
      ∀ i∈A, ∀ j∈A, i<j → r.coloring i j=v

lemma select_requirement (A : Set ℕ) (hA : A.Infinite) (r : Requirement) :
    ∃ B⊆A, B.Infinite ∧ Satisfies B r := by
  classical
  have h : (A∩r.splitSet).Infinite ∨ (A\r.splitSet).Infinite := by
    by_contra! hn
    exact hA ((hn.1.union hn.2).subset (by
      intro x hx
      by_cases hy : x∈r.splitSet
      · exact Or.inl ⟨hx,hy⟩
      · exact Or.inr ⟨hx,hy⟩))
  rcases h with h | h
  · obtain ⟨B,hB,hBi,v,hv⟩ := infinite_ramsey_pairs r.coloring h
    exact ⟨B,hB.trans inter_subset_left,hBi,Or.inl (hB.trans inter_subset_right),v,hv⟩
  · obtain ⟨B,hB,hBi,v,hv⟩ := infinite_ramsey_pairs r.coloring h
    exact ⟨B,hB.trans sdiff_subset,hBi,Or.inr (hB.trans (sdiff_subset_compl _ _)),v,hv⟩

def StageGood {I : Type} [LinearOrder I] (i : I)
    (prev : (j : I) → j < i → Set ℕ) : Prop :=
  (∀ j hj, (prev j hj).Infinite) ∧ ∀ j hj k hk, j ≤ k → Almost (prev k hk) (prev j hj)

lemma choose_stage {I : Type} [LinearOrder I] (i : I) (hcount : Countable {j : I // j < i})
    (prev : (j : I) → j < i → Set ℕ) (hp : StageGood i prev) (r : Requirement) :
    ∃ B : Set ℕ, B.Infinite ∧ (∀ j hj, Almost B (prev j hj)) ∧ Satisfies B r := by
  let : Countable {j : I // j < i} := hcount
  obtain ⟨Y,hY,hdec⟩ := chain_pseudointersection
    (fun j : {j : I // j < i} => prev j.val j.property)
    (fun j => hp.1 j.val j.property)
    (fun j k hjk => hp.2 j.val j.property k.val k.property hjk)
  obtain ⟨B,hB,hBi,hr⟩ := select_requirement Y hY r
  exact ⟨B,hBi,fun j hj => (Almost.of_subset hB).trans (hdec ⟨j,hj⟩),hr⟩

noncomputable def stageStep {I : Type} [LinearOrder I]
    (hcount : ∀ i : I, Countable {j : I // j < i}) (req : I→Requirement) (i : I)
    (prev : (j : I) → j < i → Set ℕ) : Set ℕ := by
  classical
  exact if h : StageGood i prev then (choose_stage i (hcount i) prev h (req i)).choose else univ

noncomputable def stageSeq {I : Type} [LinearOrder I] [WellFoundedLT I]
    (hcount : ∀ i : I, Countable {j : I // j < i}) (req : I→Requirement) : I→Set ℕ :=
  wellFounded_lt.fix (stageStep hcount req)

lemma stageSeq_good {I : Type} [LinearOrder I] [WellFoundedLT I]
    (hcount : ∀ i : I, Countable {j : I // j < i}) (req : I→Requirement) (i : I) :
    (stageSeq hcount req i).Infinite ∧
      (∀ j < i, Almost (stageSeq hcount req i) (stageSeq hcount req j)) ∧
        Satisfies (stageSeq hcount req i) (req i) := by
  classical
  refine (@wellFounded_lt I _ _).induction (C := fun k =>
    (stageSeq hcount req k).Infinite ∧ (∀ j < k, Almost (stageSeq hcount req k) (stageSeq hcount req j)) ∧
    Satisfies (stageSeq hcount req k) (req k)) i ?_
  intro i ih
  let A := stageSeq hcount req
  have hg : StageGood i (fun j _ => A j) := by
    refine ⟨fun j hj => (ih j hj).1,?_⟩
    intro j hj k hk hjk
    rcases eq_or_lt_of_le hjk with rfl | h
    · exact Almost.refl _
    · exact (ih k hk).2.1 j h
  have hrec : A i = stageStep hcount req i (fun j _ => A j) := by
    unfold A stageSeq
    exact WellFounded.fix_eq ..
  have he : A i = (choose_stage i (hcount i) (fun j _ => A j) hg (req i)).choose := by
    rw [hrec,stageStep,dite_eq_left hg]
  have hh := (choose_stage i (hcount i) (fun j _ => A j) hg (req i)).choose_spec
  change (A i).Infinite ∧ (∀ j < i, Almost (A i) (A j)) ∧ Satisfies (A i) (req i)
  rw [he]
  exact hh

theorem selective_of_scheduling {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (hcount : ∀ i : I, Countable {j : I // j < i})
    (req : I→Requirement) (hreq : Function.Surjective req) :
    ∃ U : Ultrafilter ℕ, Selective U := by
  classical
  let A := stageSeq hcount req
  have hgood (i : I) := stageSeq_good hcount req i
  have hdec (i j : I) (hij : i≤j) : Almost (A j) (A i) := by
    rcases eq_or_lt_of_le hij with rfl | h
    · exact Almost.refl _
    · exact (hgood j).2.1 i h
  let f : Filter ℕ :=
    { sets := {B | ∃ i, Almost (A i) B}
      univ_sets := ⟨Classical.choice ‹Nonempty I›,Almost.of_subset (subset_univ _)⟩
      sets_of_superset := fun ⟨i,hi⟩ hab => ⟨i,hi.trans (Almost.of_subset hab)⟩
      inter_sets := by
        rintro B C ⟨i,hi⟩ ⟨j,hj⟩
        rcases le_total i j with hij | hji
        · exact ⟨j,((hdec i j hij).trans hi).inter hj⟩
        · exact ⟨i,hi.inter ((hdec j i hji).trans hj)⟩ }
  have hProper : ∅∉f := by
    rintro ⟨i,hi⟩
    have hf : (A i).Finite := by simpa only [Almost,sdiff_empty] using hi
    exact (hgood i).1 hf
  have hdecide : ∀ B : Set ℕ, B∈f ∨ Bᶜ∈f := by
    intro B
    obtain ⟨i,hi⟩ := hreq ⟨B,fun _ _ => false⟩
    have hh := (hgood i).2.2.1
    rw [hi] at hh
    rcases hh with hh | hh
    · exact Or.inl ⟨i,Almost.of_subset hh⟩
    · exact Or.inr ⟨i,Almost.of_subset hh⟩
  let U := Ultrafilter.ofComplNotMemIff f (fun B => by
    constructor
    · intro h; exact (hdecide B).resolve_right h
    · intro h h'
      have hi := inter_mem h h'
      rw [inter_compl_self] at hi
      exact hProper hi)
  refine ⟨U,?_,?_⟩
  · intro B hB hmem
    obtain ⟨i,hi⟩ := hmem
    have hsub : A i ⊆ (A i\B)∪B := by
      intro x hx
      by_cases hb : x∈B
      · exact Or.inr hb
      · exact Or.inl ⟨hx,hb⟩
    exact (hgood i).1 ((hi.union hB).subset hsub)
  · intro c
    obtain ⟨i,hi⟩ := hreq ⟨univ,c⟩
    have hh := (hgood i).2.2.2
    rw [hi] at hh
    obtain ⟨r,hr⟩ := hh
    exact ⟨A i,⟨i,Almost.refl _⟩,r,hr⟩

open scoped Cardinal

abbrev OmegaOne := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType

lemma omegaOne_countable_initial (i : OmegaOne) : Countable {j : OmegaOne // j < i} := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have hlt := Ordinal.typein_lt_self (o := (Cardinal.aleph 1 : Cardinal.{0}).ord) i
  have hh := (Ordinal.isInitial_ord (Cardinal.aleph 1 : Cardinal.{0})).card_lt_card.mpr hlt
  rw [Cardinal.card_ord,Ordinal.card_typein] at hh
  exact hh

def reqEquiv : Requirement ≃ (Set ℕ × (ℕ→ℕ→Bool)) :=
  ⟨fun r => (r.splitSet,r.coloring),fun p => ⟨p.1,p.2⟩,fun _ => rfl,fun _ => rfl⟩

lemma requirement_card : Cardinal.mk Requirement = Cardinal.continuum := by
  rw [Cardinal.mk_congr reqEquiv,Cardinal.mk_prod]
  simp only [Cardinal.lift_id,Cardinal.mk_set,Cardinal.mk_nat,Cardinal.mk_arrow,Cardinal.mk_bool]
  change Cardinal.continuum * (2^Cardinal.aleph0)^Cardinal.aleph0 = Cardinal.continuum
  change Cardinal.continuum * Cardinal.continuum^Cardinal.aleph0=Cardinal.continuum
  rw [Cardinal.continuum_power_aleph0,Cardinal.continuum_mul_self]

theorem CH_selective (hCH : Cardinal.continuum = (Cardinal.aleph 1 : Cardinal.{0})) :
    ∃ U : Ultrafilter ℕ, Selective U := by
  have he : Cardinal.mk OmegaOne=Cardinal.mk Requirement := by
    rw [Cardinal.mk_ord_toType,requirement_card,hCH]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  let : Nonempty OmegaOne := ⟨e.symm ⟨univ,fun _ _ => false⟩⟩
  exact selective_of_scheduling omegaOne_countable_initial e e.surjective

/-- Full relative counterexample under precisely CH, including the classical
existence proof of the selective ultrafilter. -/
theorem problem47_under_CH (hCH : Cardinal.continuum = (Cardinal.aleph 1 : Cardinal.{0})) :
    ∃ u v : Ultrafilter ℕ, Free u ∧ Free v ∧
      (∃ f g : C→C, Continuous f ∧ Function.Surjective f ∧
        f '' ultraSpace u=ultraSpace v ∧ Continuous g ∧ Function.Surjective g ∧
        g '' ultraSpace v=ultraSpace u) ∧
      ¬ ∃ h : C ≃ₜ C, h '' ultraSpace u=ultraSpace v := by
  obtain ⟨U,hU⟩ := CH_selective hCH
  exact problem47_of_selective U hU

#print axioms problem47_under_CH
#print axioms CH_selective
#print axioms problem47_of_selective
#print axioms no_continuous_fin_reduction

end MutualContinuousImages
