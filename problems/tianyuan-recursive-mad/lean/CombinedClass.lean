import OddClasses

noncomputable section
open Set Function Encodable Denumerable
namespace RecursiveMAD

def tagKind (n : ℕ) : ℕ := (Nat.unpair n).1
def tagPayload (n : ℕ) : ℕ := (Nat.unpair n).2
def tagMain (e : ℕ) : ℕ := Nat.pair 0 e
def tagComp (e : ℕ) : ℕ := Nat.pair 1 e
def tagFail (e : ℕ) (c : Cert) : ℕ := Nat.pair 2 (Nat.pair e (encode c))

def Tagged (n : ℕ) (y : RealSeq) : Prop :=
  tagKind n≤2 ∧
  (tagKind n=0→MainRule (tagPayload n) y) ∧
  (tagKind n=1→CompRule (tagPayload n) y) ∧
  (tagKind n=2→FailRule (Nat.unpair (tagPayload n)).1 (ofNat Cert (Nat.unpair (tagPayload n)).2) y)

theorem kind_prim : Primrec tagKind := Primrec.fst.comp Primrec.unpair
theorem payload_prim : Primrec tagPayload := Primrec.snd.comp Primrec.unpair

theorem eff_tagged : Eff Tagged := by
  have hshape := eff_pure (Primrec.nat_le.comp kind_prim (Primrec.const 2))
  have hm := (eff_main.reparam payload_prim).guard (Primrec.eq.comp kind_prim (Primrec.const 0))
  have hc := (eff_comp.reparam payload_prim).guard (Primrec.eq.comp kind_prim (Primrec.const 1))
  have hf := (eff_fail.reparam ((Primrec.fst.comp (Primrec.unpair.comp payload_prim)).pair
    ((Primrec.ofNat Cert).comp (Primrec.snd.comp (Primrec.unpair.comp payload_prim))))).guard
    (Primrec.eq.comp kind_prim (Primrec.const 2))
  exact hshape.and (hm.and (hc.and hf))

@[simp] theorem tagged_main (e : ℕ) (y : RealSeq) :
    Tagged (tagMain e) y ↔ MainRule e y := by simp [Tagged,tagMain,tagKind,tagPayload]
@[simp] theorem tagged_comp (e : ℕ) (y : RealSeq) :
    Tagged (tagComp e) y ↔ CompRule e y := by simp [Tagged,tagComp,tagKind,tagPayload]
@[simp] theorem tagged_fail (e : ℕ) (c : Cert) (y : RealSeq) :
    Tagged (tagFail e c) y ↔ FailRule e c y := by
      simp only [Tagged,tagFail,tagKind,tagPayload,Nat.unpair_pair,ofNat_encode]
      norm_num

theorem tagged_cases {n : ℕ} {y : RealSeq} (h : Tagged n y) :
    (∃ e,n=tagMain e ∧ MainRule e y) ∨ (∃ e,n=tagComp e ∧ CompRule e y) ∨
      (∃ e c,n=tagFail e c ∧ FailRule e c y) := by
  have hh := h.1
  have hr : n=Nat.pair (tagKind n) (tagPayload n) := (Nat.pair_unpair n).symm
  have he : tagKind n=0 ∨ tagKind n=1 ∨ tagKind n=2 := by omega
  rcases he with he|he|he
  · exact Or.inl ⟨tagPayload n,by calc
      n=Nat.pair (tagKind n) (tagPayload n) := hr
      _=tagMain (tagPayload n) := by rw [he,tagMain],h.2.1 he⟩
  · exact Or.inr (Or.inl ⟨tagPayload n,by calc
      n=Nat.pair (tagKind n) (tagPayload n) := hr
      _=tagComp (tagPayload n) := by rw [he,tagComp],h.2.2.1 he⟩)
  · refine Or.inr (Or.inr ⟨(Nat.unpair (tagPayload n)).1,
        ofNat Cert (Nat.unpair (tagPayload n)).2,?_,h.2.2.2 he⟩)
    calc
      n=Nat.pair (tagKind n) (tagPayload n) := hr
      _=_ := by rw [he,tagFail,encode_ofNat,Nat.pair_unpair]

def flagIndex (n : ℕ) : ℕ := 4*n+2
def witnessIndex (p : ℕ) : ℕ := 4*p+4
def oddIndex (k : ℕ) : ℕ := 2*k+1
def flag (x : RealSeq) (n : ℕ) := x (flagIndex n)
def witness (x : RealSeq) (p : ℕ) := x (witnessIndex p)
def odds (x : RealSeq) (k : ℕ) := x (oddIndex k)

theorem flagIndex_prim : Primrec flagIndex := Primrec.nat_add.comp
  (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 2)
theorem witnessIndex_prim : Primrec witnessIndex := Primrec.nat_add.comp
  (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 4)
theorem oddIndex_prim : Primrec oddIndex := Primrec.nat_add.comp
  (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)

def firstPattern (n : ℕ) : Pattern :=
  [(0,false),(flagIndex n,true)] ++ (List.range n).map (fun k=>(flagIndex k,false))

def waitingPattern (t : ℕ) : Pattern :=
  [(0,false)] ++ (List.range (t+1)).map (fun k=>(flagIndex k,false))

theorem firstPattern_prim : Primrec firstPattern := Primrec.list_append.comp
  (Primrec.list_cons.comp (Primrec.const (0,false))
    (Primrec.list_cons.comp (flagIndex_prim.pair (Primrec.const true)) (Primrec.const [])))
  (Primrec.list_map Primrec.list_range ((flagIndex_prim.comp Primrec.snd).pair (Primrec.const false)).to₂)

theorem waitingPattern_prim : Primrec waitingPattern := Primrec.list_append.comp
  (Primrec.const [(0,false)])
  (Primrec.list_map (Primrec.list_range.comp Primrec.succ) ((flagIndex_prim.comp Primrec.snd).pair (Primrec.const false)).to₂)

theorem firstPattern_iff (x : RealSeq) (n : ℕ) :
    Fits x (firstPattern n) ↔ x 0=false ∧ flag x n=true ∧ ∀ j<n,flag x j=false := by
  simp [Fits,firstPattern,flag,or_imp,forall_and,List.mem_map]

theorem waitingPattern_iff (x : RealSeq) (t : ℕ) :
    Fits x (waitingPattern t) ↔ x 0=false ∧ ∀ j≤t,flag x j=false := by
  simp [Fits,waitingPattern,flag,or_imp,forall_and,List.mem_map]

def evenSet : RealSeq := fun k=>decide (k%2=0)
theorem evenSet_prim : Primrec evenSet :=
  (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)).decide

/-- A single effective closed class. Unlike an ordinary isolated-tag union,
unassigned flags are forced to carry a genuinely nonrecursive diagonal row. -/
def FullClass (x : RealSeq) : Prop :=
  (x 0=true→∀ k,x k=evenSet k) ∧
  (∀ t p b,Fits x (waitingPattern t) → p<t → run p p t=some (bit b) → witness x p≠b) ∧
  ∀ n,Fits x (firstPattern n) →
    (∀ j,n<j→flag x j=false) ∧ (∀ p,witness x p=sample n p) ∧ Tagged n (odds x)

theorem fullClass_eff : Eff (fun (_ : Unit) x=>FullClass x) := by
  have h₁a := eff_atom (α := Unit×ℕ) Primrec.snd (evenSet_prim.comp Primrec.snd)
  have h₁ := (Eff.forall h₁a).guardPattern (Primrec.const [(0,true)])
  let E := Unit×(ℕ×ℕ×Bool)
  have ht : Primrec (fun a : E=>a.2.1) := Primrec.fst.comp Primrec.snd
  have hp : Primrec (fun a : E=>a.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec (fun a : E=>a.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  let J : E→Prop := fun a=>a.2.2.1<a.2.1 ∧ run a.2.2.1 a.2.2.1 a.2.1=some (bit a.2.2.2)
  have hJ : PrimrecPred J := (Primrec.nat_lt.comp hp ht).and
    (Primrec.eq.comp (run_prim.comp (hp.pair (hp.pair ht))) (Primrec.option_some.comp (bit_prim.comp hb)))
  have : DecidablePred J := fun a=>by dsimp [J]; infer_instance
  have h₂ := Eff.forall (((eff_atom (witnessIndex_prim.comp hp) (Primrec.not.comp hb)).guard hJ).guardPattern
    (waitingPattern_prim.comp ht))
  have hflag : Eff (fun (a : Unit×ℕ) x=>∀ j,a.2<j→flag x j=false) := Eff.forall ((eff_atom (flagIndex_prim.comp Primrec.snd) (Primrec.const false)).guard
    (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hwit : Eff (fun (a : Unit×ℕ) x=>∀ p,witness x p=sample a.2 p) := Eff.forall (eff_atom (witnessIndex_prim.comp Primrec.snd)
    (sample_prim.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  have htag := ((eff_tagged.reparam (Primrec.snd : Primrec (@Prod.snd Unit ℕ))).pull
    (oddIndex_prim.comp Primrec.snd))
  have h₃ := Eff.forall ((hflag.and (hwit.and htag)).guardPattern (firstPattern_prim.comp Primrec.snd))
  apply (h₁.and (h₂.and h₃)).congr
  intro _ x
  unfold FullClass
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨fun hx=>h₁ (by simpa [Fits] using hx),?_,?_⟩
    · intro t p b hwait hpt hr
      have h := h₂ (t,p,b) hwait ⟨hpt,hr⟩
      change witness x p= !b at h
      cases b <;> simp_all
    · intro n h
      exact h₃ n h
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨fun h=>h₁ (by simpa [Fits] using h),?_,h₃⟩
    rintro ⟨t,p,b⟩ hwait ⟨hpt,hr⟩
    have h := h₂ t p b hwait hpt hr
    change witness x p= !b
    cases b <;> simp_all

def taggedReal (n : ℕ) (y : RealSeq) (k : ℕ) : Bool :=
  if k%2=1 then y (k/2) else if k=0 then false else
    if k%4=2 then decide (k/4=n) else sample n (k/4-1)

@[simp] theorem taggedReal_zero (n : ℕ) (y : RealSeq) : taggedReal n y 0=false := by simp [taggedReal]
@[simp] theorem taggedReal_flag (n : ℕ) (y : RealSeq) (j : ℕ) :
    flag (taggedReal n y) j=decide (j=n) := by
  have h1 : (4*j+2)%2≠1 := by omega
  have h2 : 4*j+2≠0 := by omega
  have h3 : (4*j+2)%4=2 := by omega
  have h4 : (4*j+2)/4=j := by omega
  change taggedReal n y (4*j+2)=decide (j=n)
  unfold taggedReal
  rw [ite_eq_right h1,ite_eq_right h2,ite_eq_left h3,h4]
@[simp] theorem taggedReal_witness (n : ℕ) (y : RealSeq) (j : ℕ) :
    witness (taggedReal n y) j=sample n j := by
  have h1 : (4*j+4)%2≠1 := by omega
  have h2 : 4*j+4≠0 := by omega
  have h3 : (4*j+4)%4≠2 := by omega
  have h4 : (4*j+4)/4-1=j := by omega
  change taggedReal n y (4*j+4)=sample n j
  unfold taggedReal
  rw [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,h4]
@[simp] theorem taggedReal_odds (n : ℕ) (y : RealSeq) (j : ℕ) :
    odds (taggedReal n y) j=y j := by
  have he : (2*j+1)%2=1 := by omega
  simp [odds,oddIndex,taggedReal,he,show (2*j+1)/2=j by omega]

theorem taggedReal_computable {n : ℕ} {y : RealSeq} (hy : Computable y) :
    Computable (taggedReal n y) := by
  have hmod₂ := ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1))).decide.to_comp
  have hzero := ((Primrec.eq.comp Primrec.id (Primrec.const 0))).decide.to_comp
  have hmod₄ := ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 4)) (Primrec.const 2))).decide.to_comp
  have hd₄ := Primrec.nat_div.comp Primrec.id (Primrec.const 4)
  have hflag := ((Primrec.eq.comp hd₄ (Primrec.const n))).decide.to_comp
  have hw := (sample_prim.comp ((Primrec.const n).pair (Primrec.nat_sub.comp hd₄ (Primrec.const 1)))).to_comp
  have ho := hy.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
  exact (Computable.cond hmod₂ ho (Computable.cond hzero (Computable.const false) (Computable.cond hmod₄ hflag hw))).of_eq
    (fun k=>by simp [taggedReal])

theorem taggedReal_full {n : ℕ} {y : RealSeq} (hy : Tagged n y) :
    FullClass (taggedReal n y) := by
  refine ⟨by simp,?_,?_⟩
  · intro t p b hw hp hr
    have hwait := (waitingPattern_iff _ _).mp hw
    have ht : t<n := by
      by_contra! h
      have hh := hwait.2 n h
      simp at hh
    rw [taggedReal_witness]
    exact sample_dnr ht.le hp b hr
  · intro m hm
    have he := (firstPattern_iff _ _).mp hm
    have hmn : m=n := by simpa using he.2.1
    subst m
    refine ⟨fun j hj=>by simp [ne_of_gt hj],fun p=>taggedReal_witness _ _ _,?_⟩
    have heq : odds (taggedReal n y)=y := funext (taggedReal_odds n y)
    rwa [heq]

theorem evenSet_full : FullClass evenSet := by
  refine ⟨fun _ _=>rfl,?_,?_⟩
  · intro t p b h
    have hh := (waitingPattern_iff _ _).mp h |>.1
    simp [evenSet] at hh
  · intro n h
    have hh := (firstPattern_iff _ _).mp h |>.1
    simp [evenSet] at hh

theorem firstPattern_unique {x : RealSeq} {n m : ℕ}
    (hn : Fits x (firstPattern n)) (hm : Fits x (firstPattern m)) : n=m := by
  have hn' := (firstPattern_iff _ _).mp hn
  have hm' := (firstPattern_iff _ _).mp hm
  rcases lt_trichotomy n m with h|h|h
  · have hh := hm'.2.2 n h
    rw [hn'.2.1] at hh
    contradiction
  · exact h
  · have hh := hn'.2.2 m h
    rw [hm'.2.1] at hh
    contradiction

theorem header_classification {x : RealSeq} (hx : FullClass x) (hr : Computable x) :
    x=evenSet ∨ ∃ n y, Computable y ∧ Tagged n y ∧ x=taggedReal n y := by
  classical
  cases h0 : x 0 with
  | true => exact Or.inl (funext (hx.1 h0))
  | false =>
    right
    have he : ∃ n,flag x n=true := by
      by_contra! h
      have hd : DNR (witness x) := by
        intro p s b hs
        let t := max s (p+1)
        have ht : p<t := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
        have hh : Fits x (waitingPattern t) := (waitingPattern_iff _ _).mpr
          ⟨h0,fun j _=>Bool.eq_false_of_not_eq_true (h j)⟩
        exact hx.2.1 t p b hh ht (run_mono (le_max_left _ _) hs)
      exact dnr_nonrecursive hd (hr.comp witnessIndex_prim.to_comp)
    let n := Nat.find he
    have hfit : Fits x (firstPattern n) := (firstPattern_iff _ _).mpr
      ⟨h0,Nat.find_spec he,fun j hj=>Bool.eq_false_of_not_eq_true (Nat.find_min he hj)⟩
    have ht := hx.2.2 n hfit
    refine ⟨n,odds x,hr.comp oddIndex_prim.to_comp,ht.2.2,?_⟩
    funext k
    by_cases hodd : k%2=1
    · have heq : oddIndex (k/2)=k := by unfold oddIndex; omega
      simp [taggedReal,hodd,odds,heq]
    by_cases hzero : k=0
    · subst k; simp [h0]
    by_cases hflag : k%4=2
    · have heq : flagIndex (k/4)=k := by unfold flagIndex; omega
      have he' : flag x (k/4)=decide (k/4=n) := by
        rcases lt_trichotomy (k/4) n with h|h|h
        · rw [(firstPattern_iff _ _).mp hfit |>.2.2 _ h]
          simp [ne_of_lt h]
        · rw [h]
          simp [(firstPattern_iff _ _).mp hfit |>.2.1]
        · simp [ht.1 _ h,ne_of_gt h]
      simpa [taggedReal,hodd,hzero,hflag,flag,heq] using he'
    · have heq : witnessIndex (k/4-1)=k := by unfold witnessIndex; omega
      simpa [taggedReal,hodd,hzero,hflag,witness,heq] using ht.2.1 (k/4-1)

#print axioms fullClass_eff
#print axioms header_classification
end RecursiveMAD
