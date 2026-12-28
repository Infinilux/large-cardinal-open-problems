import RecursiveGate

noncomputable section
open Set Function Encodable Denumerable
namespace RecursiveMAD

/-- Bounded quantification over a primitive-recursive numeric bound. -/
theorem prim_all {α : Type*} [Primcodable α] {N : α→ℕ}
    {P : α×ℕ→Prop} (hN : Primrec N) (hP : PrimrecPred P) :
    PrimrecPred (fun a => ∀ k<N a,P (a,k)) :=
  ((PrimrecRel.forall_mem_list (R := fun k : ℕ => fun a : α => P (a,k))
    (hP.comp (Primrec.snd.pair Primrec.fst))).comp (Primrec.list_range.comp hN) Primrec.id).of_eq (by simp)

theorem prim_ex {α : Type*} [Primcodable α] {N : α→ℕ}
    {P : α×ℕ→Prop} (hN : Primrec N) (hP : PrimrecPred P) :
    PrimrecPred (fun a => ∃ k<N a,P (a,k)) :=
  ((PrimrecRel.exists_mem_list (R := fun k : ℕ => fun a : α => P (a,k))
    (hP.comp (Primrec.snd.pair Primrec.fst))).comp (Primrec.list_range.comp hN) Primrec.id).of_eq (by simp)

def col (k : ℕ) : ℕ := (Nat.unpair k).1

theorem col_prim : Primrec col := Primrec.fst.comp Primrec.unpair

def Transversal (x : RealSeq) : Prop :=
  ∀ k l, x k=true → x l=true → col k=col l → k=l

def W (i n s : ℕ) : Prop :=
  (∀ k<n, run i k s=some 0 ∨ run i k s=some 1) ∧
  (∀ k<n, ∀ l<n, ¬(run i k s=some 1 ∧ run i l s=some 1 ∧ col k=col l ∧ k≠l))

theorem W_prim : PrimrecPred (fun a : ℕ×ℕ×ℕ => W a.1 a.2.1 a.2.2) := by
  have hr : Primrec (fun a : (ℕ×ℕ×ℕ)×ℕ => run a.1.1 a.2 a.1.2.2) :=
    run_prim.comp ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.snd.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  apply PrimrecPred.and
  · apply prim_all (P := fun a => run a.1.1 a.2 a.1.2.2=some 0 ∨ run a.1.1 a.2 a.1.2.2=some 1) (Primrec.fst.comp Primrec.snd)
    exact (Primrec.eq.comp hr (Primrec.const (some 0))).or
      (Primrec.eq.comp hr (Primrec.const (some 1)))
  · apply prim_all (P := fun a => ∀ l<a.1.2.1, ¬(run a.1.1 a.2 a.1.2.2=some 1 ∧ run a.1.1 l a.1.2.2=some 1 ∧ col a.2=col l ∧ a.2≠l)) (Primrec.fst.comp Primrec.snd)
    apply prim_all (P := fun a => ¬(run a.1.1.1 a.1.2 a.1.1.2.2=some 1 ∧ run a.1.1.1 a.2 a.1.1.2.2=some 1 ∧ col a.1.2=col a.2 ∧ a.1.2≠a.2)) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    exact ((Primrec.eq.comp (hr.comp Primrec.fst) (Primrec.const (some 1))).and
      ((Primrec.eq.comp (hr.comp (Primrec.fst.comp Primrec.fst |>.pair Primrec.snd)) (Primrec.const (some 1))).and
        ((Primrec.eq.comp (col_prim.comp (Primrec.snd.comp Primrec.fst)) (col_prim.comp Primrec.snd)).and
          (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).not))).not

instance (i n s : ℕ) : Decidable (W i n s) := by
  unfold W
  exact inferInstance

theorem W_mono {i n s t : ℕ} (h : s≤t) (hw : W i n s) : W i n t := by
  refine ⟨fun k hk => (hw.1 k hk).elim (fun h' => Or.inl (run_mono h h'))
    (fun h' => Or.inr (run_mono h h')),?_⟩
  intro k hk l hl hh
  have hk' := hw.1 k hk
  have hl' := hw.1 l hl
  rcases hk' with hk0|hk1
  · have := run_unique hk0 hh.1
    contradiction
  rcases hl' with hl0|hl1
  · have := run_unique hl0 hh.2.1
    contradiction
  exact hw.2 k hk l hl ⟨hk1,hl1,hh.2.2⟩

def Valid (i : ℕ) : Prop := ∀ n,∃ s,W i n s

def R (i : ℕ) : RealSeq := by
  classical
  exact fun k => if ∃ s,run i k s=some 1 then true else false

theorem valid_run {i : ℕ} (hi : Valid i) (k : ℕ) :
    ∃ s, run i k s=some (bit (R i k)) := by
  classical
  obtain ⟨s,hs⟩ := hi (k+1)
  rcases hs.1 k (Nat.lt_succ_self _) with h|h
  · have h' : ¬∃ t,run i k t=some 1 := by
      rintro ⟨t,ht⟩
      have := run_unique h ht
      contradiction
    exact ⟨s,by simpa [R,h',bit] using h⟩
  · exact ⟨s,by simpa [R,show ∃t,run i k t=some 1 from ⟨s,h⟩,bit] using h⟩

theorem R_true_iff {i k : ℕ} : R i k=true ↔ ∃ s,run i k s=some 1 := by
  classical
  simp [R]

theorem valid_recursive {i : ℕ} (hi : Valid i) : Computable (R i) :=
  program_computable i (valid_run hi)

theorem valid_transversal {i : ℕ} (hi : Valid i) : Transversal (R i) := by
  intro k l hk hl he
  obtain ⟨s,hs⟩ := hi (max k l+1)
  have hks := hs.1 k (by omega)
  have hls := hs.1 l (by omega)
  obtain ⟨sk,hsk⟩ := R_true_iff.mp hk
  obtain ⟨sl,hsl⟩ := R_true_iff.mp hl
  have he₁ : run i k s=some 1 := by
    rcases hks with h|h
    · have := run_unique h hsk
      contradiction
    · exact h
  have he₂ : run i l s=some 1 := by
    rcases hls with h|h
    · have := run_unique h hsl
      contradiction
    · exact h
  by_contra hn
  exact hs.2 k (by omega) l (by omega) ⟨he₁,he₂,he,hn⟩

theorem finite_run_bound {i : ℕ} {x : RealSeq} (h : ∀ k,∃ s,run i k s=some (bit (x k))) :
    ∀ n,∃ s,∀ k<n,run i k s=some (bit (x k)) := by
  intro n
  induction n with
  | zero => exact ⟨0,fun k hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := h n
    refine ⟨max s t,fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt|rfl
    · exact run_mono (Nat.le_max_left _ _) (hs _ hlt)
    · exact run_mono (Nat.le_max_right _ _) ht

theorem transversal_program {x : RealSeq} (hx : Computable x) (ht : Transversal x) :
    ∃ i, Valid i ∧ R i=x := by
  obtain ⟨i,hi⟩ := exists_program hx
  have he : R i=x := by
    funext k
    obtain ⟨s,hs⟩ := hi k
    cases hk : x k
    · have h : ¬∃ t,run i k t=some 1 := by
        rintro ⟨t,ht⟩
        rw [hk] at hs
        have := run_unique hs ht
        contradiction
      simp [R,h]
    · have h : ∃ t,run i k t=some 1 := ⟨s,by simpa [hk,bit] using hs⟩
      simp [R,h]
  refine ⟨i,?_,he⟩
  intro n
  obtain ⟨s,hs⟩ := finite_run_bound hi n
  refine ⟨s,⟨fun k hk => ?_,?_⟩⟩
  · cases h : x k
    · exact Or.inl (by simpa [h,bit] using hs k hk)
    · exact Or.inr (by simpa [h,bit] using hs k hk)
  · intro k hk l hl h
    have hk' : x k=true := by
      cases he : x k
      · have he' := run_unique (hs k hk) h.1
        simp [he,bit] at he'
      · rfl
    have hl' : x l=true := by
      cases he : x l
      · have he' := run_unique (hs l hl) h.2.1
        simp [he,bit] at he'
      · rfl
    exact h.2.2.2 (ht k l hk' hl' h.2.2.1)

abbrev Cert := ℕ×List ℕ

def firstWitness (Q : ℕ→ℕ→Prop) (n s : ℕ) :=
  Q n s ∧ ∀ t<s,¬Q n t

def certAt (Q : ℕ→ℕ→Prop) (c : Cert) (t : ℕ) : Prop :=
  c.2.length=c.1 ∧ (∀ m<c.1, firstWitness Q m (c.2.getD m 0)) ∧ ¬Q c.1 t

def CertValid (Q : ℕ→ℕ→Prop) (c : Cert) : Prop := ∀ t,certAt Q c t

theorem cert_fail {Q : ℕ→ℕ→Prop} {c : Cert} (h : CertValid Q c) : ¬∀ n,∃ s,Q n s := by
  intro hQ
  obtain ⟨s,hs⟩ := hQ c.1
  exact (h s).2.2 hs

theorem cert_unique {Q : ℕ→ℕ→Prop} {c c' : Cert}
    (h : CertValid Q c) (h' : CertValid Q c') : c=c' := by
  classical
  have he : c.1=c'.1 := by
    rcases lt_trichotomy c.1 c'.1 with hl|he|hl
    · exact False.elim ((h (c'.2.getD c.1 0)).2.2 ((h' 0).2.1 c.1 hl).1)
    · exact he
    · exact False.elim ((h' (c.2.getD c'.1 0)).2.2 ((h 0).2.1 c'.1 hl).1)
  apply Prod.ext he
  have hl : c.2.length=c'.2.length := (h 0).1.trans (he.trans (h' 0).1.symm)
  apply List.ext_getElem hl
  intro m hm hm'
  have hlt : m<c.1 := (h 0).1 ▸ hm
  have hlt' : m<c'.1 := (h' 0).1 ▸ hm'
  have ha := (h 0).2.1 m hlt
  have hb := (h' 0).2.1 m hlt'
  have hh : c.2.getD m 0=c'.2.getD m 0 := by
    rcases lt_trichotomy (c.2.getD m 0) (c'.2.getD m 0) with hlt|he|hlt
    · exact False.elim (hb.2 _ hlt ha.1)
    · exact he
    · exact False.elim (ha.2 _ hlt hb.1)
  simpa [List.getD_getElem?,hm,hm'] using hh

theorem cert_exists {Q : ℕ→ℕ→Prop} (h : ¬∀ n,∃ s,Q n s) :
    ∃ c,CertValid Q c := by
  classical
  have h' : ∃ n,¬∃s,Q n s := not_forall.mp h
  let n := Nat.find h'
  have hn (m : Fin n) : ∃ s,Q m s := by
    by_contra hh
    exact Nat.find_min h' m.isLt hh
  let l : List ℕ := List.ofFn (fun m : Fin n => Nat.find (hn m))
  refine ⟨(n,l),fun t => ⟨by simp [l],?_,?_⟩⟩
  · intro m hm
    have he : l.getD m 0=Nat.find (hn ⟨m,hm⟩) := by
      simp [l,hm]
    rw [he]
    exact ⟨Nat.find_spec _,fun _ => Nat.find_min _⟩
  · exact fun ht => Nat.find_spec h' ⟨t,ht⟩

/-- Uniform primitive recursiveness of finite certificate validity checks. -/
theorem certAt_prim {Q : ℕ→ℕ→ℕ→Prop}
    (hQ : PrimrecPred (fun a : ℕ×ℕ×ℕ => Q a.1 a.2.1 a.2.2)) :
    PrimrecPred (fun a : ℕ×Cert×ℕ => certAt (Q a.1) a.2.1 a.2.2) := by
  have hfirst : PrimrecPred (fun a : ℕ×ℕ×ℕ => firstWitness (Q a.1) a.2.1 a.2.2) := by
    apply PrimrecPred.and hQ
    apply prim_all (P := fun a => ¬Q a.1.1 a.1.2.1 a.2) (Primrec.snd.comp Primrec.snd)
    exact (hQ.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))).not
  let n : ℕ×Cert×ℕ → ℕ := fun a => a.2.1.1
  let l : ℕ×Cert×ℕ → List ℕ := fun a => a.2.1.2
  have hn : Primrec n := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hl : Primrec l := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  apply PrimrecPred.and (Primrec.eq.comp (Primrec.list_length.comp hl) hn)
  apply PrimrecPred.and
  · apply prim_all (P := fun a => firstWitness (Q a.1.1) a.2 (a.1.2.1.2.getD a.2 0)) hn
    exact hfirst.comp ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.snd.pair ((Primrec.list_getD 0).comp (hl.comp Primrec.fst) Primrec.snd)))
  · exact (hQ.comp (Primrec.fst.pair (hn.pair (Primrec.snd.comp Primrec.snd)))).not

#print axioms transversal_program
#print axioms cert_exists
#print axioms certAt_prim

end RecursiveMAD
