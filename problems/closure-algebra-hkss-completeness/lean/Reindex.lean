import Recovery

namespace HKSS

/-- Numerical rank in a decidable subset (zero-based). -/
def rank (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => rank p n + if p n then 1 else 0

theorem rank_step (p : Nat → Bool) (n : Nat) :
    rank p (n+1)=rank p n+(if p n then 1 else 0) := rfl

theorem rank_mono (p : Nat → Bool) {a b : Nat} (h : a≤b) :
    rank p a≤rank p b := by
  induction b with
  | zero =>
    have : a=0 := by omega
    subst a; omega
  | succ b ih =>
    by_cases hb : a≤b
    · have hi := ih hb
      rw [rank_step]; omega
    · have : a=b+1 := by omega
      subst a; omega

theorem rank_strict {p : Nat → Bool} {a b : Nat} (ha : p a=true) (h : a<b) :
    rank p a<rank p b := by
  have hm := rank_mono p (show a+1≤b by omega)
  rw [rank_step] at hm
  simp [ha] at hm
  omega

theorem rank_inj {p : Nat → Bool} {a b : Nat} (ha : p a=true) (hb : p b=true)
    (h : rank p a=rank p b) : a=b := by
  by_cases h₁ : a<b
  · have := rank_strict ha h₁; omega
  · by_cases h₂ : b<a
    · have := rank_strict hb h₂; omega
    · omega

/-- A decidable subset containing an injection of Nat is unbounded;
the proof is a finite-list pigeonhole argument. -/
theorem unbounded_of_inj (p : Nat → Bool) (f : Nat → Nat)
    (hf : Function.Injective f) (hp : ∀ i,p (f i)=true) :
    ∀ b, ∃ n, b≤n ∧ p n=true := by
  intro b
  by_cases h : ∃ n,b≤n ∧ p n=true
  · exact h
  · exfalso
    let ys := List.ofFn (fun i : Fin (b+1) => f i.val)
    have hn : ys.Nodup := by
      apply List.nodup_iff_eq_of_getElem_eq.mpr
      intro i j hi hj he
      simp only [ys,List.getElem_ofFn] at he
      exact hf he
    have hs : ys ⊆ List.range b := by
      intro n hn
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
      apply List.mem_range.mpr
      by_cases hi : f i.val<b
      · exact hi
      · exact False.elim (h ⟨f i.val,by omega,hp _⟩)
    have := hn.length_le_of_subset hs
    simp [ys] at this
    omega

theorem rank_unbounded (p : Nat → Bool) (hp : ∀ b, ∃ n,b≤n ∧ p n=true) :
    ∀ k, ∃ b,k≤rank p b := by
  intro k
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨n,hn,ht⟩ := hp b
    have hm := rank_mono p hn
    refine ⟨n+1,?_⟩
    rw [rank_step]; simp [ht]; omega

theorem rank_hit_of_bound (p : Nat → Bool) {k b : Nat} (h : k<rank p b) :
    ∃ n, n<b ∧ p n=true ∧ rank p n=k := by
  induction b with
  | zero => simp [rank] at h
  | succ b ih =>
    by_cases hb : k<rank p b
    · obtain ⟨n,hn,ht,hr⟩ := ih hb
      exact ⟨n,by omega,ht,hr⟩
    · rw [rank_step] at h
      by_cases ht : p b=true
      · simp [ht] at h
        exact ⟨b,by omega,ht,by omega⟩
      · simp [ht] at h; omega

def nthStage (p : Nat → Bool) (k bound : Nat) : Option Nat :=
  (List.range bound).find? fun n => p n && decide (rank p n=k)

theorem nthStage_correct {p : Nat → Bool} {k b n : Nat}
    (h : nthStage p k b=some n) : p n=true ∧ rank p n=k := by
  have hm := List.find?_some h
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using hm

theorem nthStage_total (p : Nat → Bool) (hp : ∀ b, ∃ n,b≤n ∧ p n=true) (k : Nat) :
    ∃ b n,nthStage p k b=some n := by
  obtain ⟨b,hb⟩ := rank_unbounded p hp (k+1)
  obtain ⟨n,hn,ht,hr⟩ := rank_hit_of_bound p (show k<rank p b by omega)
  generalize hh : nthStage p k b=r
  cases r with
  | some a => exact ⟨b,a,hh⟩
  | none =>
    have h := List.find?_eq_none.mp hh n (List.mem_range.mpr hn)
    simp [ht,hr] at h

/-- Logical total map computed by searching nthStage at increasing bounds.
The proof supplies termination, while the executable stage is independent
of the infinitude witness. -/
noncomputable def nth (p : Nat → Bool) (hp : ∀ b, ∃ n,b≤n ∧ p n=true) (k : Nat) :
    {n : Nat // p n=true} :=
  let n := Classical.choose (Classical.choose_spec (nthStage_total p hp k))
  ⟨n,(nthStage_correct (Classical.choose_spec (Classical.choose_spec (nthStage_total p hp k)))).1⟩

theorem rank_nth (p : Nat → Bool) (hp : ∀ b, ∃ n,b≤n ∧ p n=true) (k : Nat) :
    rank p (nth p hp k).val=k :=
  (nthStage_correct (Classical.choose_spec (Classical.choose_spec (nthStage_total p hp k)))).2

theorem nth_rank (p : Nat → Bool) (hp : ∀ b, ∃ n,b≤n ∧ p n=true)
    (x : {n : Nat // p n=true}) : nth p hp (rank p x.val)=x := by
  apply Subtype.ext
  exact rank_inj (nth p hp (rank p x.val)).property x.property (rank_nth p hp _)

theorem nthStage_agrees (p : Nat → Bool) (hp : ∀ b, ∃ n,b≤n ∧ p n=true)
    {k bound n : Nat} (h : nthStage p k bound=some n) : (nth p hp k).val=n := by
  obtain ⟨hn,hr⟩ := nthStage_correct h
  exact rank_inj (nth p hp k).property hn ((rank_nth p hp k).trans hr.symm)

namespace Heyting
variable (A : Heyting Nat) [DecidableRel A.le]

def canonicalPred (n : Nat) : Bool := decide (A.normalize (decodeTerm n)=n)

theorem canonical_unbounded : ∀ b, ∃ n,b≤n ∧ A.canonicalPred n=true := by
  apply unbounded_of_inj A.canonicalPred (fun a => (A.codeEmbed a).val)
  · intro a b h
    exact A.codeEmbed_inj (Subtype.ext h)
  · intro a
    exact decide_eq_true (A.codeEmbed a).property

noncomputable def natToCode (n : Nat) : A.CanonCode :=
  let x := nth A.canonicalPred A.canonical_unbounded n
  ⟨x.val,of_decide_eq_true x.property⟩

def codeToNat (x : A.CanonCode) : Nat := rank A.canonicalPred x.val

theorem codeToNat_natToCode (n : Nat) : A.codeToNat (A.natToCode n)=n :=
  rank_nth A.canonicalPred A.canonical_unbounded n

theorem natToCode_codeToNat (x : A.CanonCode) : A.natToCode (A.codeToNat x)=x := by
  apply Subtype.ext
  change (nth A.canonicalPred A.canonical_unbounded (rank A.canonicalPred x.val)).val=x.val
  exact congrArg Subtype.val (nth_rank A.canonicalPred A.canonical_unbounded
    ⟨x.val,decide_eq_true x.property⟩)

theorem natToCode_stage (n : Nat) : ∃ b, nthStage A.canonicalPred n b=some (A.natToCode n).val := by
  obtain ⟨b,k,hk⟩ := nthStage_total A.canonicalPred A.canonical_unbounded n
  refine ⟨b,?_⟩
  change nthStage A.canonicalPred n b=some (nth A.canonicalPred A.canonical_unbounded n).val
  rw [nthStage_agrees _ A.canonical_unbounded hk]; exact hk

/-- The concrete Nat-domain Boolean/closure presentation, using the
eventually terminating rank search at every input. -/
noncomputable def natCopy : ClosureCopy A where
  bot := A.codeToNat A.codeBot
  top := A.codeToNat A.codeTop
  neg := fun n => A.codeToNat (A.codeNeg (A.natToCode n))
  meet := fun n m => A.codeToNat (A.codeMeet (A.natToCode n) (A.natToCode m))
  join := fun n m => A.codeToNat (A.codeJoin (A.natToCode n) (A.natToCode m))
  closure := fun n => A.codeToNat (A.codeClosure (A.natToCode n))
  model := fun n => A.codeValue (A.natToCode n)
  unmodel := fun x => A.codeToNat (A.canon (A.represent x))
  left_inv := by
    intro n
    have h : A.canon (A.represent (A.codeValue (A.natToCode n)))=A.natToCode n := by
      apply A.codeValue_inj
      rw [A.canon_value,A.represent_eq]
    rw [h,A.codeToNat_natToCode]
  right_inv := by intro x; rw [A.natToCode_codeToNat,A.canon_value,A.represent_eq]
  model_bot := by rw [A.natToCode_codeToNat,A.codeBot_value]
  model_top := by rw [A.natToCode_codeToNat,A.codeTop_value]
  model_neg := by intro n; rw [A.natToCode_codeToNat,A.codeNeg_value]
  model_meet := by intro n m; rw [A.natToCode_codeToNat,A.codeMeet_value]
  model_join := by intro n m; rw [A.natToCode_codeToNat,A.codeJoin_value]
  model_closure := by intro n; rw [A.natToCode_codeToNat,A.codeClosure_value]

end Heyting

namespace ClosureCopy
variable {A : Heyting Nat} (D : ClosureCopy A)

theorem open_unbounded : ∀ b, ∃ n,b≤n ∧ D.isOpen n=true := by
  apply unbounded_of_inj D.isOpen (fun a => (D.openOf id (fun x => ⟨x,rfl⟩) a).val)
  · intro a b h
    have h' := congrArg D.openVal (Subtype.ext h :
      D.openOf id (fun x => ⟨x,rfl⟩) a=D.openOf id (fun x => ⟨x,rfl⟩) b)
    rwa [D.openVal_of,D.openVal_of] at h'
  · intro a
    exact decide_eq_true (D.openOf id (fun x => ⟨x,rfl⟩) a).property

noncomputable def natToOpen (n : Nat) : D.Open :=
  let x := nth D.isOpen D.open_unbounded n
  ⟨x.val,of_decide_eq_true x.property⟩

def openToNat (x : D.Open) : Nat := rank D.isOpen x.val

theorem openToNat_natToOpen (n : Nat) : D.openToNat (D.natToOpen n)=n :=
  rank_nth D.isOpen D.open_unbounded n

theorem natToOpen_openToNat (x : D.Open) : D.natToOpen (D.openToNat x)=x := by
  apply Subtype.ext
  change (nth D.isOpen D.open_unbounded (rank D.isOpen x.val)).val=x.val
  exact congrArg Subtype.val (nth_rank D.isOpen D.open_unbounded
    ⟨x.val,decide_eq_true x.property⟩)

theorem natToOpen_stage (n : Nat) : ∃ b, nthStage D.isOpen n b=some (D.natToOpen n).val := by
  obtain ⟨b,k,hk⟩ := nthStage_total D.isOpen D.open_unbounded n
  refine ⟨b,?_⟩
  change nthStage D.isOpen n b=some (nth D.isOpen D.open_unbounded n).val
  rw [nthStage_agrees _ D.open_unbounded hk]; exact hk

/-- Reindex the recovered open algebra to the standard natural-number
domain. Each operation uses only D and the proven terminating rank search. -/
noncomputable def natRecover : Heyting Nat where
  le := fun n m => D.openLE (D.natToOpen n) (D.natToOpen m)
  bot := D.openToNat (D.openBot id (fun x => ⟨x,rfl⟩))
  top := D.openToNat (D.openTop id (fun x => ⟨x,rfl⟩))
  meet := fun n m => D.openToNat (D.openMeet id (fun x => ⟨x,rfl⟩) (D.natToOpen n) (D.natToOpen m))
  join := fun n m => D.openToNat (D.openJoin id (fun x => ⟨x,rfl⟩) (D.natToOpen n) (D.natToOpen m))
  imp := fun n m => D.openToNat (D.openImp id (fun x => ⟨x,rfl⟩) (D.natToOpen n) (D.natToOpen m))
  refl := fun a => (D.recover id (fun x => ⟨x,rfl⟩)).refl (D.natToOpen a)
  trans := fun h k => (D.recover id (fun x => ⟨x,rfl⟩)).trans h k
  antisymm := by
    intro a b h k
    have h' := (D.recover id (fun x => ⟨x,rfl⟩)).antisymm h k
    exact (D.openToNat_natToOpen a).symm.trans ((congrArg D.openToNat h').trans (D.openToNat_natToOpen b))
  bot_le := by intro a; rw [D.natToOpen_openToNat]; exact (D.recover id (fun x => ⟨x,rfl⟩)).bot_le _
  le_top := by intro a; rw [D.natToOpen_openToNat]; exact (D.recover id (fun x => ⟨x,rfl⟩)).le_top _
  meet_le_left := by intro a b; rw [D.natToOpen_openToNat]; exact (D.recover id (fun x => ⟨x,rfl⟩)).meet_le_left _ _
  meet_le_right := by intro a b; rw [D.natToOpen_openToNat]; exact (D.recover id (fun x => ⟨x,rfl⟩)).meet_le_right _ _
  le_meet := by intro a b c h k; rw [D.natToOpen_openToNat]; exact (D.recover id (fun x => ⟨x,rfl⟩)).le_meet h k
  le_join_left := by intro a b; rw [D.natToOpen_openToNat]; exact (D.recover id (fun x => ⟨x,rfl⟩)).le_join_left _ _
  le_join_right := by intro a b; rw [D.natToOpen_openToNat]; exact (D.recover id (fun x => ⟨x,rfl⟩)).le_join_right _ _
  join_le := by intro a b c h k; rw [D.natToOpen_openToNat]; exact (D.recover id (fun x => ⟨x,rfl⟩)).join_le h k
  distribute := by
    intro a b c
    simp only [D.natToOpen_openToNat]
    exact congrArg D.openToNat ((D.recover id (fun x => ⟨x,rfl⟩)).distribute _ _ _)
  adjoint := by
    intro a b c
    simp only [D.natToOpen_openToNat]
    exact (D.recover id (fun x => ⟨x,rfl⟩)).adjoint _ _ _

#print axioms Heyting.natCopy
#print axioms ClosureCopy.natRecover
#print axioms nthStage_total
end ClosureCopy
end HKSS
