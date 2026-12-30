import CombinedClass
import Mathlib.Data.Set.Finite.Lattice

noncomputable section
open Set Function Encodable Denumerable
namespace RecursiveMAD

def Points (x : RealSeq) : Set ℕ := {k | x k=true}
def Family : Set RealSeq := {x | FullClass x ∧ Computable x}

def Z (e : ℕ) : RealSeq := (gate_exists (PTest e)).choose
theorem Z_gate (e : ℕ) : Gate (PTest e) (Z e) := (gate_exists (PTest e)).choose_spec

theorem Z_recursive {e : ℕ} (he : PTrue e) : Computable (Z e) := by
  obtain ⟨z,hz,hc,hu⟩ := gate_true_unique he ((PTest_prim.comp ((Primrec.const e).pair Primrec.id)).decide.to_comp.computablePred)
  rw [hu _ (Z_gate e)]
  exact hc

theorem Z_unique {e : ℕ} (he : PTrue e) : ∀ z,Gate (PTest e) z→z=Z e := by
  obtain ⟨z,hz,hc,hu⟩ := gate_true_unique he ((PTest_prim.comp ((Primrec.const e).pair Primrec.id)).decide.to_comp.computablePred)
  exact fun z' h=> (hu _ h).trans (hu _ (Z_gate e)).symm

def mainReal (e : ℕ) := taggedReal (tagMain e) (mainSeq e (Z e))
def compReal (e : ℕ) := taggedReal (tagComp e) (compSeq e (Z e))
def failReal (e : ℕ) (c : Cert) := taggedReal (tagFail e c) (failSeq e)

theorem main_mem {e : ℕ} (he : PTrue e) : mainReal e∈Family :=
  ⟨taggedReal_full ((tagged_main _ _).mpr (main_rule_of_gate he (Z_gate e))),
    taggedReal_computable (mainSeq_recursive he (Z_recursive he))⟩
theorem comp_mem {e : ℕ} (he : PTrue e) : compReal e∈Family :=
  ⟨taggedReal_full ((tagged_comp _ _).mpr (comp_rule_of_gate (Z_gate e))),
    taggedReal_computable (compSeq_recursive (Z_recursive he))⟩
theorem fail_mem {e : ℕ} {c : Cert} (hc : CertValid (PTest e) c) : failReal e c∈Family :=
  ⟨taggedReal_full ((tagged_fail _ _ _).mpr ⟨hc,fun _=>rfl⟩),taggedReal_computable (failSeq_recursive e)⟩

theorem even_mem : evenSet∈Family := ⟨evenSet_full,evenSet_prim.to_comp⟩

/-- Classification of recursive tagged members; failure certificates are
unique, so no unintended duplicate infinite columns occur. -/
inductive RecOdd (n : ℕ) (y : RealSeq) (e : ℕ) : Prop where
| main : n=tagMain e → PTrue e → y=mainSeq e (Z e) → RecOdd n y e
| companion : n=tagComp e → PTrue e → y=compSeq e (Z e) → RecOdd n y e
| fail (c : Cert) : n=tagFail e c → CertValid (PTest e) c → y=failSeq e → RecOdd n y e

theorem recursive_tag_cases {n : ℕ} {y : RealSeq} (h : Tagged n y) (hy : Computable y) :
    ∃ e,RecOdd n y e := by
  rcases tagged_cases h with ⟨e,hn,hm⟩|⟨e,hn,hc⟩|⟨e,c,hn,hf⟩
  · have he := main_rec_implies_true hm hy
    exact ⟨e,.main hn he (main_unique he (Z_gate e) (Z_unique he) hm)⟩
  · have he := comp_rec_implies_true hc hy
    exact ⟨e,.companion hn he (comp_unique (Z_gate e) (Z_unique he) hc)⟩
  · exact ⟨e,.fail c hn hf.1 (funext hf.2)⟩

theorem RecOdd.outside {n e : ℕ} {y : RealSeq} (h : RecOdd n y e)
    {k : ℕ} (hk : col k≠e) (hy : y k=true) : PTrue e ∧ Extra e k=true := by
  cases h with
  | main ht he h => rw [h,mainSeq,ite_eq_right hk] at hy; exact ⟨he,hy⟩
  | companion ht he h => simp [h,compSeq,half,hk] at hy
  | fail c ht hc h => simp [h,failSeq,hk] at hy

theorem RecOdd.outside_transversal {n e : ℕ} {y : RealSeq} (h : RecOdd n y e)
    {k l : ℕ} (hk : col k≠e) (hl : col l≠e) (hy : y k=true) (hz : y l=true)
    (he : col k=col l) : k=l :=
  extra_transversal (h.outside hk hy).1 _ _ (h.outside hk hy).2 (h.outside hl hz).2 he

theorem RecOdd.same_col {n m e : ℕ} {y z : RealSeq}
    (hy : RecOdd n y e) (hz : RecOdd m z e) :
    (n=m ∧ y=z) ∨ Disjoint (Points y) (Points z) := by
  cases hy with
  | main hn he hh =>
    cases hz with
    | main hm hf hh' => exact Or.inl ⟨hn.trans hm.symm,hh.trans hh'.symm⟩
    | companion hm hf hh' =>
      right
      rw [Set.disjoint_left]
      intro k hk hl
      change y k=true at hk
      change z k=true at hl
      rw [hh] at hk
      rw [hh'] at hl
      by_cases he' : col k=e
      · simp [mainSeq,compSeq,half,he'] at hk hl
        rw [hk] at hl
        exact (Bool.eq_not_self _).mp hl
      · simp [compSeq,half,he'] at hl
    | fail c hm hc hh' => exact False.elim (cert_fail hc he)
  | companion hn he hh =>
    cases hz with
    | main hm hf hh' =>
      right
      rw [Set.disjoint_left]
      intro k hk hl
      change y k=true at hk
      change z k=true at hl
      rw [hh] at hk
      rw [hh'] at hl
      by_cases he' : col k=e
      · simp [mainSeq,compSeq,half,he'] at hk hl
        rw [hl] at hk
        exact (Bool.eq_not_self _).mp hk
      · simp [compSeq,half,he'] at hk
    | companion hm hf hh' => exact Or.inl ⟨hn.trans hm.symm,hh.trans hh'.symm⟩
    | fail c hm hc hh' => exact False.elim (cert_fail hc he)
  | fail c hn hc hh =>
    cases hz with
    | main hm hf hh' => exact False.elim (cert_fail hc hf)
    | companion hm hf hh' => exact False.elim (cert_fail hc hf)
    | fail c' hm hc' hh' =>
      have he := cert_unique hc hc'
      subst c'
      exact Or.inl ⟨hn.trans hm.symm,hh.trans hh'.symm⟩

theorem RecOdd.diff_col {n m e f : ℕ} {y z : RealSeq}
    (hy : RecOdd n y e) (hz : RecOdd m z f) (hne : e≠f) :
    (Points y ∩ Points z).Finite := by
  classical
  let L := {k | col k=e ∧ y k=true ∧ z k=true}
  let R := {k | col k=f ∧ y k=true ∧ z k=true}
  have hL : L.Subsingleton := by
    intro k hk l hl
    exact hz.outside_transversal (hk.1.trans_ne hne) (hl.1.trans_ne hne)
      hk.2.2 hl.2.2 (hk.1.trans hl.1.symm)
  have hR : R.Subsingleton := by
    intro k hk l hl
    exact hy.outside_transversal (hk.1.trans_ne hne.symm) (hl.1.trans_ne hne.symm)
      hk.2.1 hl.2.1 (hk.1.trans hl.1.symm)
  have hLf : L.Finite := hL.finite
  have hRf : R.Finite := hR.finite
  apply Set.Finite.subset (Set.Finite.union hLf hRf)
  intro k hk
  by_cases he : col k=e
  · exact Or.inl ⟨he,hk.1,hk.2⟩
  by_cases hf : col k=f
  · exact Or.inr ⟨hf,hk.1,hk.2⟩
  have hx := hy.outside he hk.1
  have hz' := hz.outside hf hk.2
  rw [extra_disjoint hx.1 hz'.1 hne k hx.2] at hz'
  exact False.elim (Bool.noConfusion hz'.2)

theorem tagged_even_bound {n : ℕ} {y : RealSeq} {k : ℕ} (h : taggedReal n y k=true) (he : k%2=0) :
    k<4*n+5 := by
  have hodd : k%2≠1 := by omega
  unfold taggedReal at h
  rw [ite_eq_right hodd] at h
  split at h
  · contradiction
  next hzero =>
    split at h
    · have hh : k/4=n := by simpa using h
      omega
    · have hh : k/4-1<n := by
        by_contra! hh
        simp [sample,not_lt.mpr hh] at h
      omega

theorem oddIndex_injective : Injective oddIndex := fun _ _ h=>by unfold oddIndex at h; omega
theorem oddIndex_odd (k : ℕ) : oddIndex k%2=1 := by unfold oddIndex; omega

theorem tagged_almost_disjoint {n m : ℕ} {y z : RealSeq} (h : (Points y ∩ Points z).Finite) :
    (Points (taggedReal n y) ∩ Points (taggedReal m z)).Finite := by
  have hb : (Iio (4*n+5)).Finite := finite_Iio _
  apply Set.Finite.subset (Set.Finite.union hb (h.image oddIndex))
  intro k hk
  by_cases he : k%2=0
  · exact Or.inl (tagged_even_bound hk.1 he)
  · right
    have he' : k%2=1 := by omega
    have heq : oddIndex (k/2)=k := by unfold oddIndex; omega
    refine ⟨k/2,?_ ,heq⟩
    exact ⟨by simpa [Points,taggedReal,he'] using hk.1,by simpa [Points,taggedReal,he'] using hk.2⟩

theorem even_tag_disjoint (n : ℕ) (y : RealSeq) : (Points evenSet ∩ Points (taggedReal n y)).Finite := by
  have hb : (Iio (4*n+5)).Finite := finite_Iio _
  apply Set.Finite.subset hb
  intro k hk
  exact tagged_even_bound hk.2 (by simpa [Points,evenSet] using hk.1)

theorem family_pairwise : Family.Pairwise (fun x y => (Points x∩Points y).Finite) := by
  intro x hx y hy hne
  rcases header_classification hx.1 hx.2 with rfl|⟨n,a,ha,hn,rfl⟩
  · rcases header_classification hy.1 hy.2 with rfl|⟨m,b,hb,hm,rfl⟩
    · contradiction
    · exact even_tag_disjoint _ _
  · rcases header_classification hy.1 hy.2 with rfl|⟨m,b,hb,hm,rfl⟩
    · rw [inter_comm]
      exact even_tag_disjoint _ _
    · obtain ⟨e,he⟩ := recursive_tag_cases hn ha
      obtain ⟨f,hf⟩ := recursive_tag_cases hm hb
      by_cases hef : e=f
      · subst f
        rcases he.same_col hf with ⟨rfl,rfl⟩|h
        · contradiction
        · rw [Set.disjoint_iff_inter_eq_empty] at h
          apply tagged_almost_disjoint
          rw [h]
          exact finite_empty
      · exact tagged_almost_disjoint (he.diff_col hf hef)

theorem RecOdd.infinite {n e : ℕ} {y : RealSeq} (hy : RecOdd n y e) : (Points y).Infinite := by
  cases hy with
  | main hn he hh =>
    rw [hh]
    let f : ℕ→ℕ := fun t=>slot e t (Z e t)
    have hf : Injective f := fun t u h=>by simpa [f] using congrArg pos h
    exact infinite_of_injective_forall_mem hf (fun t=>by simp [Points,f,main_slot])
  | companion hn he hh =>
    rw [hh]
    let f : ℕ→ℕ := fun t=>slot e t (!Z e t)
    have hf : Injective f := fun t u h=>by simpa [f] using congrArg pos h
    exact infinite_of_injective_forall_mem hf (fun t=>by simp [Points,f,comp_slot])
  | fail c hn hc hh =>
    rw [hh]
    let f : ℕ→ℕ := fun t=>slot e t false
    have hf : Injective f := fun t u h=>by simpa [f] using congrArg pos h
    exact infinite_of_injective_forall_mem hf (fun t=>by simp [Points,f,failSeq])

theorem family_infinite_members {x : RealSeq} (hx : x∈Family) : (Points x).Infinite := by
  rcases header_classification hx.1 hx.2 with rfl|⟨n,y,hy,ht,rfl⟩
  · exact infinite_of_injective_forall_mem (f := fun n : ℕ=>2*n) (fun a b h=>by change 2*a=2*b at h; omega)
      (fun n=>by simp [Points,evenSet])
  · obtain ⟨e,he⟩ := recursive_tag_cases ht hy
    apply (he.infinite.image oddIndex_injective.injOn).mono
    rintro k ⟨j,hj,rfl⟩
    change odds (taggedReal n y) j=true
    change y j=true at hj
    simpa using hj

theorem tag_inj_of_real_eq {n m : ℕ} {y z : RealSeq} (he : taggedReal n y=taggedReal m z) : n=m := by
  have hn := congrArg (fun x=>flag x n) he
  simpa using hn.symm

theorem family_infinite : Family.Infinite := by
  classical
  let f : ℕ→RealSeq := fun e=>
    if h : PTrue e then mainReal e else failReal e (cert_exists h).choose
  have hf (e : ℕ) : f e∈Family := by
    unfold f
    split
    next he => exact main_mem he
    next he => exact fail_mem (cert_exists he).choose_spec
  have hinj : Injective f := by
    intro e e' h
    unfold f at h
    split at h <;> split at h
    · have hh := tag_inj_of_real_eq h
      have hh' := congrArg tagPayload hh
      simpa [tagPayload,tagMain] using hh'
    · have hh := congrArg tagKind (tag_inj_of_real_eq h)
      simp [tagKind,tagMain,tagFail] at hh
    · have hh := congrArg tagKind (tag_inj_of_real_eq h)
      simp [tagKind,tagMain,tagFail] at hh
    · have hh := congrArg (fun n=>col (tagPayload n)) (tag_inj_of_real_eq h)
      simpa [tagPayload,tagFail,col] using hh
  exact infinite_of_injective_forall_mem hinj hf

theorem column_covered (e : ℕ) :
    ∃ a∈Family, ∃ b∈Family, ∀ k,col k=e → odds a k=true ∨ odds b k=true := by
  classical
  by_cases he : PTrue e
  · refine ⟨mainReal e,main_mem he,compReal e,comp_mem he,?_⟩
    intro k hk
    simp [mainReal,compReal,mainSeq,compSeq,half,hk]
    cases side k <;> cases Z e (pos k) <;> simp_all
  · obtain ⟨c,hc⟩ := cert_exists he
    exact ⟨failReal e c,fail_mem hc,failReal e c,fail_mem hc,
      fun k hk=>Or.inl (by simp [failReal,failSeq,hk])⟩

#print axioms family_pairwise
#print axioms family_infinite_members
#print axioms family_infinite
end RecursiveMAD
