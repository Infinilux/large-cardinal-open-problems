import History
import Mathlib.Data.List.GetD

noncomputable section
open Set Function Encodable Denumerable

namespace RecursiveMAD

abbrev Pattern := List (ℕ×Bool)
def Fits (x : RealSeq) (L : Pattern) : Prop := ∀ p∈L,x p.1=p.2

/-- A uniformly effectively closed family, by a primitive-recursive
enumeration of forbidden finite partial assignments. -/
def Eff {α : Type*} [Primcodable α] (C : α→RealSeq→Prop) : Prop :=
  ∃ f : α×ℕ→Option Pattern, Primrec f ∧
    ∀ a x,C a x ↔ ∀ n L,f (a,n)=some L → ¬Fits x L

theorem Eff.congr {α : Type*} [Primcodable α] {C D : α→RealSeq→Prop}
    (h : Eff C) (he : ∀ a x,C a x↔D a x) : Eff D := by
  obtain ⟨f,hf,hh⟩ := h
  exact ⟨f,hf,fun a x => (he a x).symm.trans (hh a x)⟩

theorem eff_atom {α : Type*} [Primcodable α] {p : α→ℕ} {b : α→Bool}
    (hp : Primrec p) (hb : Primrec b) :
    Eff (fun a x => x (p a)=b a) := by
  let f : α×ℕ→Option Pattern := fun a => some [(p a.1,!(b a.1))]
  refine ⟨f,Primrec.option_some.comp ((Primrec.list_cons.comp
    ((hp.comp Primrec.fst).pair (Primrec.not.comp (hb.comp Primrec.fst))) (Primrec.const []))),?_⟩
  intro a x
  constructor
  · intro h n L he hL
    have hL' : L=[(p a,!(b a))] := (Option.some.inj he).symm
    have hh := hL (p a,!(b a)) (by simp [hL'])
    rw [h] at hh
    exact (Bool.eq_not_self _).mp hh
  · intro h
    have he := h 0 [(p a,!(b a))] rfl
    cases hb' : b a <;> cases hx : x (p a) <;> simp_all [Fits]

theorem eff_pure {α : Type*} [Primcodable α] {P : α→Prop} [DecidablePred P] (hP : PrimrecPred P) :
    Eff (fun a (_ : RealSeq) => P a) := by
  let f : α×ℕ→Option Pattern := fun a=>if P a.1 then none else some []
  refine ⟨f,Primrec.ite (hP.comp Primrec.fst) (Primrec.const none) (Primrec.const (some [])),?_⟩
  intro a x
  by_cases h : P a
  · simp [f,h]
  · simp [f,h,Fits]

theorem Eff.reparam {α β : Type*} [Primcodable α] [Primcodable β] {C : α→RealSeq→Prop}
    (hC : Eff C) {p : β→α} (hp : Primrec p) : Eff (fun b x=>C (p b) x) := by
  obtain ⟨f,hf,h⟩ := hC
  exact ⟨fun a=>f (p a.1,a.2),hf.comp ((hp.comp Primrec.fst).pair Primrec.snd),fun a x=>h (p a) x⟩

theorem Eff.and {α : Type*} [Primcodable α] {C D : α→RealSeq→Prop}
    (hC : Eff C) (hD : Eff D) : Eff (fun a x => C a x ∧ D a x) := by
  obtain ⟨f,hf,h⟩ := hC
  obtain ⟨g,hg,h'⟩ := hD
  let F : α×ℕ→Option Pattern := fun a =>
    if (Nat.unpair a.2).1=0 then f (a.1,(Nat.unpair a.2).2) else g (a.1,(Nat.unpair a.2).2)
  have hu := Primrec.unpair.comp (Primrec.snd : Primrec (@Prod.snd α ℕ))
  have hF : Primrec F := Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hu) (Primrec.const 0))
    (hf.comp (Primrec.fst.pair (Primrec.snd.comp hu))) (hg.comp (Primrec.fst.pair (Primrec.snd.comp hu)))
  refine ⟨F,hF,?_⟩
  intro a x
  change (C a x ∧ D a x) ↔ _
  rw [h a x,h' a x]
  constructor
  · rintro ⟨h₁,h₂⟩ n L hh
    unfold F at hh
    split at hh
    · exact h₁ _ _ hh
    · exact h₂ _ _ hh
  · intro hh
    refine ⟨fun n L hn=>hh (Nat.pair 0 n) L (by simpa [F] using hn),
      fun n L hn=>hh (Nat.pair 1 n) L (by simpa [F] using hn)⟩

theorem Eff.forall {α β : Type*} [Primcodable α] [Primcodable β] {C : α×β→RealSeq→Prop}
    (hC : Eff C) : Eff (fun a x=>∀ b,C (a,b) x) := by
  obtain ⟨f,hf,h⟩ := hC
  let F : α×ℕ→Option Pattern := fun a =>
    (decode (α := β) (Nat.unpair a.2).1).bind (fun b=>f ((a.1,b),(Nat.unpair a.2).2))
  have hu := Primrec.unpair.comp (Primrec.snd : Primrec (@Prod.snd α ℕ))
  have hF : Primrec F :=
    Primrec.option_bind ((Primrec.decode (α := β)).comp (Primrec.fst.comp hu))
      (hf.comp (((Primrec.fst.comp Primrec.fst).pair Primrec.snd).pair
        ((Primrec.snd.comp hu).comp Primrec.fst))).to₂
  refine ⟨F,hF,?_⟩
  intro a x
  constructor
  · intro hh n L he
    cases hd : decode (α := β) (Nat.unpair n).1 with
    | none => simp [F,hd] at he
    | some b =>
      have he' : f ((a,b),(Nat.unpair n).2)=some L := by simpa [F,hd] using he
      exact (h _ x).mp (hh b) _ _ he'
  · intro hh b
    apply (h _ x).mpr
    intro n L he
    exact hh (Nat.pair (encode b) n) L (by simpa [F] using he)

theorem Eff.guard {α : Type*} [Primcodable α] {C : α→RealSeq→Prop} (hC : Eff C)
    {P : α→Prop} [DecidablePred P] (hP : PrimrecPred P) :
    Eff (fun a x=>P a→C a x) := by
  obtain ⟨f,hf,h⟩ := hC
  let F : α×ℕ→Option Pattern := fun a=>if P a.1 then f a else none
  refine ⟨F,Primrec.ite (hP.comp Primrec.fst) hf (Primrec.const none),?_⟩
  intro a x
  by_cases hp : P a
  · simpa [F,hp] using h a x
  · simp [F,hp]

theorem Eff.guardPattern {α : Type*} [Primcodable α] {C : α→RealSeq→Prop} (hC : Eff C)
    {L : α→Pattern} (hL : Primrec L) :
    Eff (fun a x=>Fits x (L a)→C a x) := by
  obtain ⟨f,hf,h⟩ := hC
  let F : α×ℕ→Option Pattern := fun a=>(f a).map (fun p=>L a.1++p)
  refine ⟨F,Primrec.option_map hf ((Primrec.list_append.comp
    (hL.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂),?_⟩
  intro a x
  have happ (P : Pattern) : Fits x (L a++P) ↔ Fits x (L a) ∧ Fits x P := by
    unfold Fits
    simp only [List.mem_append]
    exact ⟨fun h=>⟨fun p hp=>h p (Or.inl hp),fun p hp=>h p (Or.inr hp)⟩,
      fun h p hp=>hp.elim (h.1 p) (h.2 p)⟩
  constructor
  · intro hc n P he hp
    cases hf' : f (a,n) with
    | none => simp [F,hf'] at he
    | some Q =>
      have hP : L a++Q=P := by simpa [F,hf'] using he
      rw [←hP,happ] at hp
      exact (h a x).mp (hc hp.1) n Q hf' hp.2
  · intro hh hfit
    apply (h a x).mpr
    intro n P he hp
    exact hh n (L a++P) (by simp [F,he]) ((happ P).mpr ⟨hfit,hp⟩)

theorem Eff.pull {α : Type*} [Primcodable α] {C : α→RealSeq→Prop} (hC : Eff C)
    {q : α×ℕ→ℕ} (hq : Primrec q) : Eff (fun a x=>C a (fun i=>x (q (a,i)))) := by
  obtain ⟨f,hf,h⟩ := hC
  let F : α×ℕ→Option Pattern := fun a=>(f a).map
    (List.map (fun p => (q (a.1,p.1),p.2)))
  have hm : Primrec₂ (fun (a : α×ℕ) (L : Pattern) =>
      L.map (fun p => (q (a.1,p.1),p.2))) := by
    exact Primrec.list_map Primrec.snd ((hq.comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd))).pair
      (Primrec.snd.comp Primrec.snd)).to₂
  refine ⟨F,Primrec.option_map hf hm,?_⟩
  intro a x
  have heq (L : Pattern) : Fits (fun i=>x (q (a,i))) L ↔
      Fits x (L.map (fun p => (q (a,p.1),p.2))) := by
    unfold Fits
    simp only [List.mem_map]
    exact ⟨fun h p hp=>by obtain ⟨p',hp',rfl⟩ := hp; exact h p' hp',
      fun h p hp=>h _ ⟨p,hp,rfl⟩⟩
  change C a (fun i=>x (q (a,i))) ↔ _
  rw [h a]
  constructor
  · intro hh n L hL hfit
    cases hf' : f (a,n) with
    | none => simp [F,hf'] at hL
    | some Q =>
      have hL' : Q.map (fun p=>(q (a,p.1),p.2))=L := by simpa [F,hf'] using hL
      exact hh n Q hf' ((heq Q).mpr (hL'.symm ▸ hfit))
  · intro hh n L he hfit
    exact hh n _ (by simp [F,he]) ((heq L).mp hfit)

def pref (x : RealSeq) (n : ℕ) : List Bool := (List.range n).map x

theorem prefix_length (x : RealSeq) (n : ℕ) : (pref x n).length=n := by simp [pref]

theorem prefix_getD (x : RealSeq) {n k : ℕ} (hk : k<n) : (pref x n).getD k false=x k := by
  simp [pref,hk]

def WordFits (w : List Bool) (L : Pattern) : Prop :=
  ∀ p∈L,p.1<w.length ∧ w.getD p.1 false=p.2

theorem wordFits_prim : PrimrecRel WordFits := by
  have h : PrimrecRel (fun (p : ℕ×Bool) (w : List Bool) =>
      p.1<w.length ∧ w.getD p.1 false=p.2) :=
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)).and
      (Primrec.eq.comp ((Primrec.list_getD false).comp Primrec.snd (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))
  exact h.forall_mem_list.swap

/-- The standard effective-closed definition by an actual decidable
binary pref tree. The test is even primitive recursive. -/
def Pi01 (C : Set RealSeq) : Prop :=
  ∃ T : List Bool→Prop, PrimrecPred T ∧
    (∀ w v, w<+:v → T v → T w) ∧ ∀ x,x∈C ↔ ∀ n,T (pref x n)

theorem Eff.pi01 {C : RealSeq→Prop} (h : Eff (fun (_ : Unit) x=>C x)) :
    Pi01 {x | C x} := by
  obtain ⟨f,hf,hC⟩ := h
  let T : List Bool→Prop := fun w => ∀ n<w.length,
    ¬((f ((),n)).isSome ∧ WordFits w ((f ((),n)).getD []))
  have hf' : Primrec (fun a : List Bool×ℕ => f ((),a.2)) :=
    hf.comp ((Primrec.const ()).pair Primrec.snd)
  have ht : PrimrecPred T := prim_all
    (P := fun a => ¬((f ((),a.2)).isSome ∧ WordFits a.1 ((f ((),a.2)).getD [])))
    Primrec.list_length (((Primrec.eq.comp (Primrec.option_isSome.comp hf') (Primrec.const true)).and
      (wordFits_prim.comp Primrec.fst (Primrec.option_getD.comp hf' (Primrec.const [])))).not)
  refine ⟨T,ht,?_,?_⟩
  · intro w v hp hv n hn hbad
    apply hv n (hn.trans_le hp.length_le)
    refine ⟨hbad.1,?_⟩
    intro p hp'
    have hh := hbad.2 p hp'
    refine ⟨hh.1.trans_le hp.length_le,?_⟩
    rw [← hh.2]
    rcases hp with ⟨l,rfl⟩
    rw [List.getD_eq_getElem (w++l) false (show p.1<(w++l).length by simp; omega),List.getD_eq_getElem w false hh.1]
    exact List.getElem_append_left hh.1
  · intro x
    change C x ↔ _
    have hc := hC () x
    change C x ↔ _ at hc
    rw [hc]
    constructor
    · intro hh n m hm hbad
      cases hf' : f ((),m) with
      | none => simp [hf'] at hbad
      | some L =>
        apply hh m L hf'
        intro p hp
        rw [hf'] at hbad
        have hp' := hbad.2 p hp
        have hlt : p.1<n := by simpa only [prefix_length] using hp'.1
        exact (prefix_getD x hlt).symm.trans hp'.2
    · intro hh n L hfL hfit
      let m := max n ((L.map Prod.fst).toFinset.sup id) + 1
      have hn : n<m := by dsimp[m]; omega
      have hbound (p : ℕ×Bool) (hp : p∈L) : p.1<m := by
        have hp' : p.1∈L.map Prod.fst := List.mem_map.mpr ⟨p,hp,rfl⟩
        have hb : p.1≤(L.map Prod.fst).toFinset.sup id :=
          Finset.le_sup (f := id) (List.mem_toFinset.mpr hp')
        dsimp[m]; omega
      apply hh m n (by simpa [prefix_length] using hn)
      refine ⟨by simp [hfL],?_⟩
      simp only [hfL,Option.getD_some]
      intro p hp
      exact ⟨by simpa [prefix_length] using hbound p hp, (prefix_getD x (hbound p hp)).trans (hfit p hp)⟩

#print axioms Eff.pi01

end RecursiveMAD
