import Cores.Realize
namespace Modal
open Form Classical
variable {r : Prop} (A : Input) (M : Model r)

/-- Truth of every original subformula, with no need to realize
negative marker bits. -/
theorem truth (a) (h : a ∈ A.S) (p : Node A M) :
    holds (expansion A M) a p ↔ p.val.2.val.t a := by
  induction a generalizing p with
  | bot => exact ⟨False.elim,fun bad => p.val.2.property.2.2.1 bad⟩
  | atom i =>
    change (if Sig A.goal i then p.val.2.val.t (atom i) else M.val p.val.1 i) ↔ _
    rw [ite_eq_left (show Sig A.goal i from (A.exactS _).mp h)]
  | neg a ih =>
    have ha := A.down (a := a) (by simp [parts,self_part]) h
    exact (not_congr (ih ha p)).trans (p.val.2.property.2.2.2.1 a h).symm
  | conj a b iha ihb =>
    have ha := A.down (a := a) (by simp [parts,self_part]) h
    have hb := A.down (a := b) (by simp [parts,self_part]) h
    exact (and_congr (iha ha p) (ihb hb p)).trans (p.val.2.property.2.2.2.2.1 a b h).symm
  | box a ih =>
    have hb := (A.exactB a).mpr h
    have ha := A.operand hb
    refine ⟨fun hall => ?_,fun ht q hq => (ih ha q).mpr (hq.2.1.2 _ ht)⟩
    apply Classical.byContradiction
    intro miss
    have hn : need p.val.2 a := ⟨miss,fun hr =>
      (ih ha p).mp (hall _ ((arrow_self A M p).mpr hr))⟩
    obtain ⟨n,hp⟩ := p.property
    rw [stage,holds] at hp
    obtain ⟨y,t,hy,hw,hs⟩ := ((loc_iff ..).mp hp.1).2 a hb hn
    let q : Node A M := ⟨(y,t),live_stage A M hs⟩
    have edge : Arrow A M p q := ⟨hy,hw.1,fun _ e => False.elim (hw.2.1.2 e)⟩
    exact hw.2.2.1 ((ih ha q).mp (hall q edge))

theorem pull (ψ : Form) (scope : ∀ i, Sig ψ i → Sig A.goal i → i ∈ A.keep)
    (p : Node A M) : holds (expansion A M) ψ p ↔ holds M ψ p.val.1 := by
  induction ψ generalizing p with
  | bot => exact Iff.rfl
  | atom i =>
    change (if Sig A.goal i then p.val.2.val.t (atom i) else M.val p.val.1 i) ↔ _
    split
    · rename_i h
      obtain ⟨n,hp⟩ := p.property
      rw [stage,holds] at hp
      exact (((loc_iff ..).mp hp.1).1 i (scope i (self_part _) h)).symm
    · exact Iff.rfl
  | neg a ih =>
    exact not_congr (ih (fun i hi => scope i (List.mem_cons_of_mem _ hi)) p)
  | conj a b ih ig =>
    exact and_congr (ih (fun i hi => scope i (List.mem_cons_of_mem _ (List.mem_append_left _ hi))) p)
      (ig (fun i hi => scope i (List.mem_cons_of_mem _ (List.mem_append_right _ hi))) p)
  | box a ih =>
    have h := ih (fun i hi => scope i (List.mem_cons_of_mem _ hi))
    constructor
    · intro boxH y hy
      obtain ⟨q,hq,rfl⟩ := back A M p hy
      exact (h q).mp (boxH q hq)
    · intro boxH q hq
      exact (h q).mpr (boxH _ hq.1)

theorem strongest (ψ : Form) (scope : ∀ i, Sig ψ i → Sig A.goal i → i ∈ A.keep)
    (impl : Entails r A.goal ψ) : Entails r (project A r) ψ := by
  intro M x hx
  obtain ⟨t,hg,h⟩ := (proj_iff ..).mp hx
  let p : Node A M := ⟨(x,t),live_stage A M h⟩
  exact (pull A M ψ scope p).mp
    (impl (expansion A M) p ((truth A M _ ((A.exactS _).mpr (self_part _)) p).mpr hg))

theorem sig_conj (a b i) : Sig (conj a b) i ↔ Sig a i ∨ Sig b i := by simp [Sig,parts]
theorem sig_neg (a i) : Sig (neg a) i ↔ Sig a i := by simp [Sig,parts]
theorem sig_box (a i) : Sig (box a) i ↔ Sig a i := by simp [Sig,parts]
theorem sig_all {α : Type} (l : List α) (f : α → Form) (i : Nat) :
    Sig (allF l f) i ↔ ∃ j, j ∈ l ∧ Sig (f j) i := by
  induction l with
  | nil => simp [Sig,allF,top,parts]
  | cons a l ih =>
    change Sig (conj (f a) (allF l f)) i ↔ _
    simp [sig_conj,ih]
theorem sig_some {α : Type} (l : List α) (f : α → Form) (i : Nat) :
    Sig (someF l f) i ↔ ∃ j, j ∈ l ∧ Sig (f j) i := by simp only [someF,sig_neg,sig_all]

theorem sig_loc {i} (prev : Ty A r → Form)
    (h : ∀ t, Sig (prev t) i → i ∈ A.keep) (s) :
    Sig (loc s prev) i → i ∈ A.keep := by
  rw [loc,sig_conj,sig_all,sig_all]
  rintro (⟨p,hp,hp'⟩ | ⟨a,_,ha⟩)
  · unfold lit at hp'
    split at hp' <;> simp [Sig,parts] at hp' <;> exact hp' ▸ hp
  · unfold request at ha
    split at ha
    · simp only [dia,sig_neg,sig_box,sig_some] at ha
      obtain ⟨t,_,ht⟩ := ha
      split at ht
      · exact h t ht
      · simp [Sig,parts] at ht
    · simp [Sig,top,parts] at ha

theorem sig_stage {i} (n) (t : Ty A r) : Sig (stage n t) i → i ∈ A.keep := by
  induction n generalizing t with
  | zero => simp [stage,Sig,parts]
  | succ n ih =>
    rw [stage,sig_conj,gate,sig_box,sig_some]
    rintro (h|⟨s,_,h⟩)
    · exact sig_loc A _ ih t h
    · unfold alternative at h
      split at h
      · split at h
        · exact ih _ h
        · exact sig_loc A _ ih s h
      · simp [Sig,parts] at h

theorem signature (r : Prop) (i) : Sig (project A r) i ↔ i ∈ A.keep := by
  rw [project,sig_conj,padding,sig_all,sig_some]
  constructor
  · rintro (⟨p,hp,h⟩|⟨t,_,h⟩)
    · simp [disj,Sig,parts] at h
      exact h ▸ hp
    · split at h
      · exact sig_stage A _ _ h
      · simp [Sig,parts] at h
  · intro hi
    exact .inl ⟨i,hi,by simp [disj,Sig,parts]⟩

theorem uniform (r : Prop) : Uniform r A.goal A.keep (project A r) :=
  ⟨signature A r,forward A r,strongest A⟩

end Modal
