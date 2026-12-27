import KYSyntacticInternalOmega

set_option Elab.async false
set_option maxHeartbeats 900000

/-! The basic transitive bound is constructed using the source's actual
internal omega and its pure Replacement schema. Finite runs may have
nonstandard length; no recursion takes place over external Nat. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalOmega
open InternalLos InternalZF
open KYGroundModel ZFSyntax
open KYGroundModel.GroundHS (pairMemAt)
open KYGroundModel.GroundDischarge (pairAt)
open KYGroundModel.GroundOrbit (relabel realize_relabel)

universe u
variable {A : Type u} (R : A → A → Prop) (Z : WModelOfZF R)

noncomputable def step (a : A) : A := union R Z a (sUnion R Z a)

def stepAt {n : ℕ} (a b : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 b.succ) (Axioms.disj (.mem 0 a.succ)
    (.ex (.and (.mem 0 a.succ.succ) (.mem 1 0)))))

theorem realize_stepAt {n : ℕ} (a b : Fin n) (ρ : Fin n → A) :
    realize R (stepAt a b) ρ ↔ ρ b=step R Z (ρ a) := by
  simp only [stepAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,realize]
  change (∀ x, R x (ρ b) ↔ R x (ρ a) ∨ ∃ z, R z (ρ a) ∧ R x z) ↔ _
  have ev (x : A) : R x (step R Z (ρ a)) ↔ R x (ρ a) ∨ ∃ z, R z (ρ a) ∧ R x z := by
    rw [step,mem_union R Z,mem_sUnion R Z]
  exact ⟨fun h => InternalZF.ext R Z _ _ (fun x => (h x).trans (ev x).symm),
    fun h x => h.symm ▸ ev x⟩

def Entry (f x y : A) : Prop := R (pair R Z x y) f

def Dom (f n : A) : Prop :=
  (∀ i a, Entry R Z f i a → R i (succ R Z n)) ∧
    (∀ i, R i (succ R Z n) → ∃ a, Entry R Z f i a)

def Uniq (f : A) : Prop :=
  ∀ i a b, Entry R Z f i a → Entry R Z f i b → a=b

def RecLaw (f n : A) : Prop :=
  ∀ i, R i n → ∀ a b, Entry R Z f i a → Entry R Z f (succ R Z i) b → b=step R Z a

def Run (f n seed : A) : Prop :=
  Entry R Z f (zero R Z) seed ∧ Dom R Z f n ∧ Uniq R Z f ∧ RecLaw R Z f n

def Output (n seed out : A) : Prop :=
  ∃ f, Run R Z f n seed ∧ Entry R Z f n out

def isBelowAt {n : ℕ} (i j : Fin n) : Formula n := Axioms.disj (.eq i j) (.mem i j)

theorem realize_isBelowAt {n : ℕ} (i j : Fin n) (ρ : Fin n → A) :
    realize R (isBelowAt i j) ρ ↔ R (ρ i) (succ R Z (ρ j)) := by
  simp only [isBelowAt,Axioms.realize_disj,realize,mem_succ]

def domAt {n : ℕ} (f i : Fin n) : Formula n :=
  (Axioms.all (Axioms.all (Axioms.imp (pairMemAt f.succ.succ 1 0)
    (isBelowAt 1 i.succ.succ)))).and
  (Axioms.all (Axioms.imp (isBelowAt 0 i.succ) (.ex (pairMemAt f.succ.succ 1 0))))

def uniqAt {n : ℕ} (f : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.all (Axioms.imp
    ((pairMemAt f.succ.succ.succ 2 1).and (pairMemAt f.succ.succ.succ 2 0)) (.eq 1 0))))

def recAt {n : ℕ} (f i : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 i.succ)
    (Axioms.all (Axioms.all (Axioms.all (Axioms.imp
      ((successorAt 3 0).and ((pairMemAt f.succ.succ.succ.succ 3 2).and
        (pairMemAt f.succ.succ.succ.succ 0 1))) (stepAt 2 1))))))

def runAt {n : ℕ} (f i seed zero : Fin n) : Formula n :=
  (pairMemAt f zero seed).and ((domAt f i).and ((uniqAt f).and (recAt f i)))

theorem realize_domAt {n : ℕ} (f i : Fin n) (ρ : Fin n → A) :
    realize R (domAt f i) ρ ↔ Dom R Z (ρ f) (ρ i) := by
  simp only [domAt,realize,Axioms.realize_all,Axioms.realize_imp,
    realize_pairMemAt_any R Z,realize_isBelowAt R Z,Dom,Entry]
  rfl

theorem realize_uniqAt {n : ℕ} (f : Fin n) (ρ : Fin n → A) :
    realize R (uniqAt f) ρ ↔ Uniq R Z (ρ f) := by
  simp only [uniqAt,Axioms.realize_all,Axioms.realize_imp,
    realize,realize_pairMemAt_any R Z,Uniq,Entry,and_imp]
  rfl

theorem realize_recAt {n : ℕ} (f i : Fin n) (ρ : Fin n → A) :
    realize R (recAt f i) ρ ↔ RecLaw R Z (ρ f) (ρ i) := by
  simp only [recAt,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_successorAt R Z,realize_pairMemAt_any R Z,realize_stepAt R Z,RecLaw,Entry]
  change (∀ i, R i (ρ _) → ∀ a b j,
    (j=succ R Z i ∧ R (pair R Z i a) (ρ f) ∧ R (pair R Z j b) (ρ f)) → b=step R Z a)
      ↔ _
  constructor
  · intro h j hj a b ha hb
    exact h j hj a b _ ⟨rfl,ha,hb⟩
  · rintro h j hj a b s ⟨rfl,ha,hb⟩
    exact h j hj a b ha hb

theorem realize_runAt {n : ℕ} (f i seed z : Fin n) (ρ : Fin n → A)
    (hz : ρ z=zero R Z) :
    realize R (runAt f i seed z) ρ ↔ Run R Z (ρ f) (ρ i) (ρ seed) := by
  simp only [runAt,realize,realize_pairMemAt_any R Z,realize_domAt R Z,
    realize_uniqAt R Z,realize_recAt R Z,Run,Entry,hz]

def outputAt {n : ℕ} (i a out z : Fin n) : Formula n :=
  .ex ((runAt 0 i.succ a.succ z.succ).and (pairMemAt 0 i.succ out.succ))

theorem realize_outputAt {n : ℕ} (i a out z : Fin n) (ρ : Fin n → A)
    (hz : ρ z=zero R Z) :
    realize R (outputAt i a out z) ρ ↔ Output R Z (ρ i) (ρ a) (ρ out) := by
  simp only [outputAt,realize,realize_pairMemAt_any R Z,Output,Entry]
  exact exists_congr (fun f => (realize_runAt R Z 0 i.succ a.succ z.succ (extend f ρ) hz).and Iff.rfl)

private theorem entry_single {i a j b : A} :
    Entry R Z (single R Z (pair R Z i a)) j b ↔ j=i ∧ b=a := by
  rw [Entry,mem_single R Z]
  exact ⟨pair_inj R Z,fun ⟨rfl,rfl⟩ => rfl⟩

theorem output_zero (seed out : A) :
    Output R Z (zero R Z) seed out ↔ out=seed := by
  constructor
  · rintro ⟨f,hf,ho⟩
    exact hf.2.2.1 _ _ _ ho hf.1
  · intro e
    subst out
    let f := single R Z (pair R Z (zero R Z) seed)
    have e (i a : A) : Entry R Z f i a ↔ i=zero R Z ∧ a=seed := entry_single R Z
    have root := (e _ _).2 ⟨rfl,rfl⟩
    refine ⟨f,⟨root,⟨?_,?_⟩,?_,?_⟩,root⟩
    · intro i x hx
      exact (mem_succ R Z _ _).2 (.inl ((e i x).1 hx).1)
    · intro i hi
      rcases (mem_succ R Z _ _).1 hi with rfl | h
      · exact ⟨seed,root⟩
      · exact (not_mem_zero R Z _ h).elim
    · intro i a b ha hb
      exact ((e i a).1 ha).2.trans ((e i b).1 hb).2.symm
    · intro i hi
      exact (not_mem_zero R Z i hi).elim

private def restrictDef (n : A) : InternalZF.Def R
    (fun e => ∃ i a, e=pair R Z i a ∧ R i (succ R Z n)) where
  n := 1
  formula := .ex (.ex ((pairAt 2 1 0).and (isBelowAt 1 3)))
  env := fun _ => n
  exact := by
    intro e
    simp only [realize,realize_pairAt_any R Z,realize_isBelowAt R Z]
    rfl

noncomputable def restrict (f n : A) : A := InternalZF.sep R Z f (restrictDef R Z n)

theorem entry_restrict (f n i a : A) :
    Entry R Z (restrict R Z f n) i a ↔ Entry R Z f i a ∧ R i (succ R Z n) := by
  rw [Entry,restrict,mem_sep R Z]
  change (Entry R Z f i a ∧ ∃ j b, pair R Z i a=pair R Z j b ∧ R j (succ R Z n)) ↔ _
  refine Iff.rfl.and ?_
  exact ⟨fun ⟨j,b,e,h⟩ => (pair_inj R Z e).1.symm ▸ h,fun h => ⟨i,a,rfl,h⟩⟩

theorem run_restrict_succ {f n seed : A} (hn : R n (omega R Z))
    (hf : Run R Z f (succ R Z n) seed) :
    Run R Z (restrict R Z f n) n seed := by
  refine ⟨(entry_restrict R Z _ _ _ _).2 ⟨hf.1,zero_in_succ_of_omega R Z n hn⟩,
    ⟨fun i a h => ((entry_restrict R Z _ _ _ _).1 h).2,?_⟩,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha⟩ := hf.2.1.2 i ((mem_succ R Z (succ R Z n) i).2 (.inr hi))
    exact ⟨a,(entry_restrict R Z _ _ _ _).2 ⟨ha,hi⟩⟩
  · intro i a b ha hb
    exact hf.2.2.1 i a b ((entry_restrict R Z _ _ _ _).1 ha).1
      ((entry_restrict R Z _ _ _ _).1 hb).1
  · intro i hi a b ha hb
    exact hf.2.2.2 i ((mem_succ R Z _ _).2 (.inr hi)) a b
      ((entry_restrict R Z _ _ _ _).1 ha).1 ((entry_restrict R Z _ _ _ _).1 hb).1

private noncomputable def append (f i a : A) : A :=
  union R Z f (single R Z (pair R Z i a))

theorem entry_append (f i a j b : A) :
    Entry R Z (append R Z f i a) j b ↔ Entry R Z f j b ∨ (j=i ∧ b=a) := by
  rw [Entry,append,mem_union R Z,mem_single R Z]
  exact Iff.rfl.or ⟨pair_inj R Z,fun ⟨rfl,rfl⟩ => rfl⟩

theorem run_append {f n seed a : A} (hn : R n (omega R Z)) (hf : Run R Z f n seed)
    (ha : Entry R Z f n a) :
    Run R Z (append R Z f (succ R Z n) (step R Z a)) (succ R Z n) seed := by
  let j := succ R Z n
  let g := append R Z f j (step R Z a)
  have em (i b : A) : Entry R Z g i b ↔ Entry R Z f i b ∨ (i=j ∧ b=step R Z a) :=
    entry_append R Z _ _ _ _ _
  have fresh (b : A) : ¬ Entry R Z f j b := fun h => not_self R Z j (hf.2.1.1 j b h)
  have old (i b : A) (hi : R i j) (hb : Entry R Z g i b) : Entry R Z f i b :=
    ((em i b).1 hb).elim id (fun ⟨e,_⟩ => (not_self R Z j (e ▸ hi)).elim)
  have new (b : A) (h : Entry R Z g j b) : b=step R Z a :=
    ((em j b).1 h).elim (fun h => (fresh b h).elim) And.right
  refine ⟨(em _ _).2 (.inl hf.1),⟨?_,?_⟩,?_,?_⟩
  · intro i b hb
    rcases (em i b).1 hb with hb | ⟨e,_⟩
    · exact (mem_succ R Z j i).2 (.inr (hf.2.1.1 i b hb))
    · exact (mem_succ R Z j i).2 (.inl e)
  · intro i hi
    rcases (mem_succ R Z j i).1 hi with rfl | hi
    · exact ⟨_,(em _ _).2 (.inr ⟨rfl,rfl⟩)⟩
    · obtain ⟨b,hb⟩ := hf.2.1.2 i hi
      exact ⟨b,(em _ _).2 (.inl hb)⟩
  · intro i b c hb hc
    rcases (em i b).1 hb with hb | ⟨rfl,rfl⟩
    · exact hf.2.2.1 i b c hb (old i c (hf.2.1.1 i b hb) hc)
    · exact (new c hc).symm
  · intro i hi b c hb hc
    rcases (mem_succ R Z n i).1 hi with hEq | h
    · subst i
      have eq : b=a := hf.2.2.1 _ _ _ (old n b hi hb) ha
      exact (new _ hc).trans (congrArg (step R Z) eq.symm)
    · have hs : R (succ R Z i) j := succ_mem_succ_of_omega R Z i n h hn
      exact hf.2.2.2 i h b c (old i b hi hb) (old _ c hs hc)

theorem output_succ (n seed out : A) (hn : R n (omega R Z)) :
    Output R Z (succ R Z n) seed out ↔
      ∃ a, Output R Z n seed a ∧ out=step R Z a := by
  constructor
  · rintro ⟨f,hf,hout⟩
    have hi : R n (succ R Z n) := (mem_succ R Z _ _).2 (.inl rfl)
    obtain ⟨a,ha⟩ := hf.2.1.2 n ((mem_succ R Z _ _).2 (.inr hi))
    exact ⟨a,⟨_,run_restrict_succ R Z hn hf,(entry_restrict R Z _ _ _ _).2 ⟨ha,hi⟩⟩,
      hf.2.2.2 n hi a out ha hout⟩
  · rintro ⟨a,⟨f,hf,ha⟩,rfl⟩
    exact ⟨_,run_append R Z hn hf ha,(entry_append R Z _ _ _ _ _).2 (.inr ⟨rfl,rfl⟩)⟩

private def existsUniqueOutputAt {n : ℕ} (i a z : Fin n) : Formula n :=
  .ex ((outputAt i.succ a.succ 0 z.succ).and
    (Axioms.all (Axioms.imp (outputAt i.succ.succ a.succ.succ 0 z.succ.succ) (.eq 0 1))))

theorem unique_output (n seed : A) (hn : R n (omega R Z)) :
    ∃! out, Output R Z n seed out := by
  let φ := existsUniqueOutputAt (0 : Fin 3) 1 2
  let ρ : Fin 2 → A := extend seed (extend (zero R Z) Fin.elim0)
  have ex (i : A) : realize R φ (extend i ρ) ↔ ∃! out, Output R Z i seed out := by
    simp only [φ,existsUniqueOutputAt,realize,Axioms.realize_all,Axioms.realize_imp]
    apply exists_congr
    intro out
    refine (realize_outputAt R Z 1 2 0 3 (extend out (extend i ρ)) rfl).and ?_
    exact forall_congr' (fun j => imp_congr
      (realize_outputAt R Z 2 3 0 4 (extend j (extend out (extend i ρ))) rfl) Iff.rfl)
  apply (ex n).1
  apply induction_formula R Z φ ρ _ _ n hn
  · exact (ex _).2 ⟨seed,(output_zero R Z _ _).2 rfl,fun a h => (output_zero R Z _ _).1 h⟩
  · intro m hm ih
    obtain ⟨a,ha,huniq⟩ := (ex m).1 ih
    refine (ex _).2 ⟨step R Z a,(output_succ R Z _ _ _ hm).2 ⟨a,ha,rfl⟩,?_⟩
    intro b hb
    obtain ⟨c,hc,rfl⟩ := (output_succ R Z _ _ _ hm).1 hb
    exact congrArg (step R Z) (huniq c hc)

include Z in
/-- Every set has an actual source-owned transitive set containing it as
an element. No external well foundedness, standard natural numbers,
or transitive ground assumption. -/
theorem exists_transitive_bound (a : A) :
    ∃ t : A, R a t ∧ ∀ ⦃x y⦄, R x y → R y t → R x t := by
  let seed := single R Z a
  let φ := outputAt (1 : Fin 4) 2 0 3
  let ρ : Fin 2 → A := extend seed (extend (zero R Z) Fin.elim0)
  have query (i v : A) : realize R φ (extend v (extend i ρ)) ↔ Output R Z i seed v :=
    realize_outputAt R Z 1 2 0 3 (extend v (extend i ρ)) rfl
  obtain ⟨B,hB⟩ := (realize_axReplacement R φ ρ).1
    ((realize_allClose R _).1 (Z _ (.replacement φ)) ρ) (omega R Z) (by
      intro n hn
      obtain ⟨v,hv,hu⟩ := unique_output R Z n seed hn
      exact ⟨v,(query n v).2 hv,fun w hw => hu w ((query n w).1 hw)⟩)
  let t := sUnion R Z B
  have hr (i v : A) (hi : R i (omega R Z)) (hv : Output R Z i seed v) : R v B :=
    (hB v).2 ⟨i,hi,(query i v).2 hv⟩
  refine ⟨t,(mem_sUnion R Z B a).2 ⟨seed,hr _ _ (omega_inductive R Z).1
    ((output_zero R Z _ _).2 rfl),(mem_single R Z a a).2 rfl⟩,?_⟩
  intro x y hxy hyt
  obtain ⟨v,hv,hy⟩ := (mem_sUnion R Z B y).1 hyt
  obtain ⟨i,hi,hiV⟩ := (hB v).1 hv
  have next : R (step R Z v) B := hr _ _ ((omega_inductive R Z).2 i hi)
    ((output_succ R Z _ _ _ hi).2 ⟨v,(query i v).1 hiV,rfl⟩)
  exact (mem_sUnion R Z B x).2 ⟨_,next,(mem_union R Z _ _ _).2 (.inr
    ((mem_sUnion R Z v x).2 ⟨y,hy,hxy⟩))⟩

include Z in
theorem exists_common_transitive_bound (a b : A) :
    ∃ t : A, R a t ∧ R b t ∧ ∀ ⦃x y⦄, R x y → R y t → R x t := by
  obtain ⟨t,ht,tr⟩ := exists_transitive_bound R Z (upair R Z a b)
  exact ⟨t,tr ((mem_upair R Z _ _ _).2 (.inl rfl)) ht,
    tr ((mem_upair R Z _ _ _).2 (.inr rfl)) ht,tr⟩

#print axioms exists_transitive_bound
#print axioms exists_common_transitive_bound
end KaragilaYuan.SyntacticForcingModel.InternalOmega
