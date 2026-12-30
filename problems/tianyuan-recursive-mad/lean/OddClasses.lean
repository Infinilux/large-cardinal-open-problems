import CorrectHistories
import EffectiveGate

noncomputable section
open Set Function Encodable Denumerable
namespace RecursiveMAD

def slot (e t : ℕ) (b : Bool) : ℕ := Nat.pair e (2*t+bit b)
def pos (k : ℕ) : ℕ := (Nat.unpair k).2/2
def side (k : ℕ) : Bool := decide ((Nat.unpair k).2%2=1)

theorem slot_prim : Primrec (fun a : ℕ×ℕ×Bool => slot a.1 a.2.1 a.2.2) :=
  Primrec₂.natPair.comp Primrec.fst (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)) (bit_prim.comp (Primrec.snd.comp Primrec.snd)))

theorem pos_prim : Primrec pos := Primrec.nat_div.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 2)
theorem side_prim : Primrec side :=
  (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 2)) (Primrec.const 1)).decide

@[simp] theorem col_slot (e t : ℕ) (b : Bool) : col (slot e t b)=e := by simp [col,slot]
@[simp] theorem pos_slot (e t : ℕ) (b : Bool) : pos (slot e t b)=t := by cases b <;> simp [pos,slot,bit]; omega
@[simp] theorem side_slot (e t : ℕ) (b : Bool) : side (slot e t b)=b := by cases b <;> simp [side,slot,bit]
theorem slot_split (k : ℕ) : slot (col k) (pos k) (side k)=k := by
  unfold slot col pos side
  have h : 2*((Nat.unpair k).2/2)+bit (decide ((Nat.unpair k).2%2=1))=(Nat.unpair k).2 := by
    by_cases hh : (Nat.unpair k).2%2=1 <;> simp [hh,bit] <;> omega
  rw [h,Nat.pair_unpair]

theorem active_prim : Primrec active := by
  have h : PrimrecRel (fun j e => entry e j=none) :=
    Primrec.eq.comp (entry_prim.comp Primrec.snd Primrec.fst) (Primrec.const none)
  have ht := h.listFilter.comp (Primrec.list_range.comp idx_prim) Primrec.id
  exact ht.of_eq (fun e=>by
    unfold active
    congr 1
    funext j
    simp only [id_eq]
    by_cases h : entry e j=none
    · simp [h]
    · have hh : (entry e j).isNone=false := by
        cases he : entry e j <;> simp_all
      simp [h,hh])

def done (e k s : ℕ) : Prop :=
  ∀ j∈idx e :: active e,run j k s=some 0 ∨ run j k s=some 1

def predicted (e k s : ℕ) : Bool :=
  decide (run (idx e) k s=some 1) &&
    !(active e |>.any (fun j=> decide (run j k s=some 1))) && decide (col k≠e)

theorem done_prim : PrimrecPred (fun a : ℕ×ℕ×ℕ=>done a.1 a.2.1 a.2.2) := by
  have hr : Primrec (fun a : ℕ×(ℕ×ℕ)=>run a.1 a.2.1 a.2.2) := run_prim
  have hp : PrimrecRel (fun j (p : ℕ×ℕ) => run j p.1 p.2=some 0 ∨ run j p.1 p.2=some 1) :=
    (Primrec.eq.comp hr (Primrec.const (some 0))).or (Primrec.eq.comp hr (Primrec.const (some 1)))
  exact hp.forall_mem_list.comp (Primrec.list_cons.comp (idx_prim.comp Primrec.fst) (active_prim.comp Primrec.fst)) Primrec.snd

theorem predicted_prim : Primrec (fun a : ℕ×ℕ×ℕ=>predicted a.1 a.2.1 a.2.2) := by
  have hi := idx_prim.comp (Primrec.fst : Primrec (@Prod.fst ℕ (ℕ×ℕ)))
  have hk := Primrec.fst.comp (Primrec.snd : Primrec (@Prod.snd ℕ (ℕ×ℕ)))
  have hs := Primrec.snd.comp (Primrec.snd : Primrec (@Prod.snd ℕ (ℕ×ℕ)))
  have hr := run_prim.comp (hi.pair (hk.pair hs))
  have h₁ := (Primrec.eq.comp hr (Primrec.const (some 1))).decide
  have h₂ : Primrec (fun a : ℕ×ℕ×ℕ => (active a.1).any (fun j=>decide (run j a.2.1 a.2.2=some 1))) :=
    Primrec.list_any (active_prim.comp Primrec.fst)
      ((Primrec.eq.comp (run_prim.comp (Primrec.snd.pair
        ((hk.comp Primrec.fst).pair (hs.comp Primrec.fst)))) (Primrec.const (some 1))).decide.to₂)
  have h₃ := ((Primrec.eq.comp (col_prim.comp hk) Primrec.fst).not).decide
  exact Primrec.and.comp (Primrec.and.comp h₁ (Primrec.not.comp h₂)) h₃

theorem done_exists {e : ℕ} (he : PTrue e) (k : ℕ) : ∃ s,done e k s := by
  have hvalid (j : ℕ) (hj : j∈idx e :: active e) : Valid j := by
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ptrue_idx he
    · exact (ptrue_entry he (active_mem.mp hj).1.le).mp (active_mem.mp hj).2
  have hfinite (l : List ℕ) (hv : ∀ j∈l,Valid j) :
      ∃ s,∀ j∈l,run j k s=some 0 ∨ run j k s=some 1 := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons j l ih =>
      obtain ⟨s,hs⟩ := ih (fun j hj=>hv j (List.mem_cons_of_mem _ hj))
      obtain ⟨t,ht⟩ := hv j (List.mem_cons_self ..) (k+1)
      have hh := ht.1 k (Nat.lt_succ_self _)
      refine ⟨max s t,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact hh.elim (fun h=>Or.inl (run_mono (le_max_right _ _) h)) (fun h=>Or.inr (run_mono (le_max_right _ _) h))
      · exact (hs i hi).elim (fun h=>Or.inl (run_mono (le_max_left _ _) h)) (fun h=>Or.inr (run_mono (le_max_left _ _) h))
  exact hfinite _ hvalid

theorem run_of_valid {i k s : ℕ} (hi : Valid i)
    (h : run i k s=some 0 ∨ run i k s=some 1) :
    decide (run i k s=some 1)=R i k := by
  obtain ⟨t,ht⟩ := valid_run hi k
  rcases h with h|h
  · have he := run_unique h ht
    cases hr : R i k
    · simp [h]
    · simp [hr,bit] at he
  · have he := run_unique h ht
    cases hr : R i k
    · simp [hr,bit] at he
    · simp [h]

theorem predicted_eq {e k s : ℕ} (he : PTrue e) (hd : done e k s) :
    predicted e k s=Extra e k := by
  have h₁ := run_of_valid (ptrue_idx he) (hd _ (List.mem_cons_self ..))
  have h₂ : (active e).any (fun j=>decide (run j k s=some 1))=(active e).any (fun j=>R j k) := by
    have haux (l : List ℕ) (hl : ∀ j∈l,decide (run j k s=some 1)=R j k) :
        l.any (fun j=>decide (run j k s=some 1))=l.any (fun j=>R j k) := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        simp only [List.any_cons]
        rw [hl j (List.mem_cons_self ..),ih (fun j hj=>hl j (List.mem_cons_of_mem _ hj))]
    exact haux _ (fun j hj=>run_of_valid ((ptrue_entry he (active_mem.mp hj).1.le).mp (active_mem.mp hj).2)
      (hd j (List.mem_cons_of_mem _ hj)))
  simp [predicted,Extra,h₁,h₂]

def PairRule (e : ℕ) (y : RealSeq) : Prop :=
  ∀ t,y (slot e t false)=!y (slot e t true)

def MainRule (e : ℕ) (y : RealSeq) : Prop :=
  PairRule e y ∧ Gate (PTest e) (fun t=>y (slot e t true)) ∧
  ∀ k s,col k≠e→done e k s→y k=predicted e k s

def CompRule (e : ℕ) (y : RealSeq) : Prop :=
  PairRule e y ∧ Gate (PTest e) (fun t=>y (slot e t false)) ∧ ∀ k,col k≠e→y k=false

def FailRule (e : ℕ) (c : Cert) (y : RealSeq) : Prop :=
  CertValid (PTest e) c ∧ ∀ k,y k=decide (col k=e)

theorem main_outside {e : ℕ} {y : RealSeq} (he : PTrue e) (hy : MainRule e y)
    {k : ℕ} (hk : col k≠e) : y k=Extra e k := by
  obtain ⟨s,hs⟩ := done_exists he k
  exact (hy.2.2 k s hk hs).trans (predicted_eq he hs)

def half (e : ℕ) (z : RealSeq) (k : ℕ) : Bool :=
  decide (col k=e) && decide (side k=z (pos k))

def mainSeq (e : ℕ) (z : RealSeq) (k : ℕ) : Bool :=
  if col k=e then half e z k else Extra e k

def compSeq (e : ℕ) (z : RealSeq) (k : ℕ) : Bool := half e (fun t=>!z t) k

def failSeq (e : ℕ) (k : ℕ) : Bool := decide (col k=e)

theorem main_slot (e : ℕ) (z : RealSeq) (t : ℕ) (b : Bool) :
    mainSeq e z (slot e t b)=decide (b=z t) := by simp [mainSeq,half]

theorem comp_slot (e : ℕ) (z : RealSeq) (t : ℕ) (b : Bool) :
    compSeq e z (slot e t b)=decide (b= !z t) := by simp [compSeq,half]

theorem main_rule_of_gate {e : ℕ} (he : PTrue e) {z : RealSeq} (hz : Gate (PTest e) z) :
    MainRule e (mainSeq e z) := by
  refine ⟨?_,?_,?_⟩
  · intro t
    rw [main_slot,main_slot]
    cases z t <;> rfl
  · have heq : (fun t=>mainSeq e z (slot e t true))=z := by funext t; rw [main_slot]; cases z t <;> rfl
    rw [heq]
    exact hz
  · intro k s hk hdone
    rw [mainSeq,ite_eq_right hk,predicted_eq he hdone]

theorem comp_rule_of_gate {e : ℕ} {z : RealSeq} (hz : Gate (PTest e) z) :
    CompRule e (compSeq e z) := by
  refine ⟨?_,?_,?_⟩
  · intro t
    rw [comp_slot,comp_slot]
    cases z t <;> rfl
  · have heq : (fun t=>compSeq e z (slot e t false))=z := by funext t; rw [comp_slot]; cases z t <;> rfl
    rw [heq]
    exact hz
  · intro k hk
    simp [compSeq,half,hk]

theorem mainSeq_recursive {e : ℕ} (he : PTrue e) {z : RealSeq} (hz : Computable z) : Computable (mainSeq e z) := by
  have hcol := (Primrec.eq.comp col_prim (Primrec.const e)).decide.to_comp
  have hhalf : Computable (half e z) := Primrec.and.to_comp.comp hcol
    (Primrec.eq.decide.to_comp.comp side_prim.to_comp (hz.comp pos_prim.to_comp))
  exact (Computable.cond hcol hhalf (extra_recursive he)).of_eq (fun k=>by simp [mainSeq])

theorem compSeq_recursive {e : ℕ} {z : RealSeq} (hz : Computable z) : Computable (compSeq e z) := by
  exact Primrec.and.to_comp.comp ((Primrec.eq.comp col_prim (Primrec.const e)).decide.to_comp)
    (Primrec.eq.decide.to_comp.comp side_prim.to_comp
      (Primrec.not.to_comp.comp (hz.comp pos_prim.to_comp)))

theorem failSeq_recursive (e : ℕ) : Computable (failSeq e) :=
  (Primrec.eq.comp col_prim (Primrec.const e)).decide.to_comp

theorem main_unique {e : ℕ} (he : PTrue e) {z : RealSeq} (_hz : Gate (PTest e) z)
    (hu : ∀ z',Gate (PTest e) z'→z'=z) {y : RealSeq} (hy : MainRule e y) :
    y=mainSeq e z := by
  have heq := hu _ hy.2.1
  funext k
  by_cases hk : col k=e
  · have hs : slot e (pos k) (side k)=k := by rw [← hk,slot_split]
    rw [← hs,main_slot]
    cases hb : side k
    · rw [hy.1,congrFun heq]
      cases z (pos k) <;> rfl
    · rw [congrFun heq]
      cases z (pos k) <;> rfl
  · rw [mainSeq,ite_eq_right hk,main_outside he hy hk]

theorem comp_unique {e : ℕ} {z : RealSeq} (_hz : Gate (PTest e) z)
    (hu : ∀ z',Gate (PTest e) z'→z'=z) {y : RealSeq} (hy : CompRule e y) :
    y=compSeq e z := by
  have heq := hu _ hy.2.1
  funext k
  by_cases hk : col k=e
  · have hs : slot e (pos k) (side k)=k := by rw [←hk,slot_split]
    rw [←hs,comp_slot]
    cases hb : side k
    · rw [congrFun heq]
      cases z (pos k) <;> rfl
    · have h := hy.1 (pos k)
      rw [congrFun heq] at h
      cases hz' : z (pos k) <;> cases hy' : y (slot e (pos k) true) <;> simp_all
  · simp [compSeq,half,hk,hy.2.2 _ hk]

theorem main_rec_implies_true {e : ℕ} {y : RealSeq} (hy : MainRule e y) (h : Computable y) : PTrue e := by
  by_contra hfalse
  apply gate_false_nonrecursive hfalse hy.2.1
  exact h.comp ((slot_prim.comp ((Primrec.const e).pair (Primrec.id.pair (Primrec.const true)))).to_comp)

theorem comp_rec_implies_true {e : ℕ} {y : RealSeq} (hy : CompRule e y) (h : Computable y) : PTrue e := by
  by_contra hfalse
  apply gate_false_nonrecursive hfalse hy.2.1
  exact h.comp ((slot_prim.comp ((Primrec.const e).pair (Primrec.id.pair (Primrec.const false)))).to_comp)

theorem eff_pairRule : Eff PairRule := by
  let Test := ℕ×(ℕ×Bool)
  let L : Test→Pattern := fun a=>[(slot a.1 a.2.1 true,a.2.2)]
  have hL : Primrec L := Primrec.list_cons.comp
    ((slot_prim.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.const true)))).pair (Primrec.snd.comp Primrec.snd))
    (Primrec.const [])
  have hp : Primrec (fun a : Test=>slot a.1 a.2.1 false) :=
    slot_prim.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.const false)))
  have hb : Primrec (fun a : Test=>!a.2.2) := Primrec.not.comp (Primrec.snd.comp Primrec.snd)
  apply (Eff.forall ((eff_atom hp hb).guardPattern hL)).congr
  intro e y
  constructor
  · intro h t
    apply h (t,y (slot e t true))
    simp [Fits,L]
  · rintro h ⟨t,b⟩ hh
    have he : y (slot e t true)=b := by simpa [Fits,L] using hh
    rw [←he]
    exact h t

theorem eff_main : Eff MainRule := by
  have hg := (eff_gate PTest_prim).pull
    (slot_prim.comp (Primrec.fst.pair (Primrec.snd.pair (Primrec.const true))))
  let Test := ℕ×(ℕ×ℕ)
  let P : Test→Prop := fun a=>col a.2.1≠a.1 ∧ done a.1 a.2.1 a.2.2
  have hp : PrimrecPred P := ((Primrec.eq.comp (col_prim.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst).not).and done_prim
  have : DecidablePred P := fun a=>by dsimp [P,done]; infer_instance
  have h₃ := Eff.forall ((eff_atom (Primrec.fst.comp Primrec.snd) predicted_prim).guard hp)
  apply (eff_pairRule.and (hg.and h₃)).congr
  intro e y
  simp only [MainRule]
  exact and_congr_right (fun _=>and_congr_right (fun _=>⟨fun h k s h₁ h₂=>h (k,s) ⟨h₁,h₂⟩,fun h p hp=>h p.1 p.2 hp.1 hp.2⟩))

theorem eff_comp : Eff CompRule := by
  have hg := (eff_gate PTest_prim).pull
    (slot_prim.comp (Primrec.fst.pair (Primrec.snd.pair (Primrec.const false))))
  let P : ℕ×ℕ→Prop := fun a=>col a.2≠a.1
  have hp : PrimrecPred P := (Primrec.eq.comp (col_prim.comp Primrec.snd) Primrec.fst).not
  have : DecidablePred P := fun a=>by dsimp [P]; infer_instance
  exact eff_pairRule.and (hg.and (Eff.forall ((eff_atom Primrec.snd (Primrec.const false)).guard hp)))

theorem eff_fail : Eff (fun (a : ℕ×Cert) y=>FailRule a.1 a.2 y) :=
  (eff_cert PTest_prim).and (Eff.forall (eff_atom Primrec.snd
    (Primrec.eq.comp (col_prim.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).decide))

#print axioms eff_main
#print axioms main_rule_of_gate
#print axioms comp_unique
end RecursiveMAD
