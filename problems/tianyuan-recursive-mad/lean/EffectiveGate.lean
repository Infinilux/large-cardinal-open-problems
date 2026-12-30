import EffectiveClasses

noncomputable section
open Set Function Encodable Denumerable
namespace RecursiveMAD

theorem firstWitness_prim {Q : ℕ→ℕ→ℕ→Prop}
    (hQ : PrimrecPred (fun a : ℕ×ℕ×ℕ => Q a.1 a.2.1 a.2.2)) :
    PrimrecPred (fun a : ℕ×ℕ×ℕ => firstWitness (Q a.1) a.2.1 a.2.2) := by
  apply PrimrecPred.and hQ
  apply prim_all (P := fun a : (ℕ×ℕ×ℕ)×ℕ => ¬Q a.1.1 a.1.2.1 a.2) (Primrec.snd.comp Primrec.snd)
  exact (hQ.comp ((Primrec.fst.comp Primrec.fst).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))).not

theorem failBound_prim {Q : ℕ→ℕ→ℕ→Prop}
    (hQ : PrimrecPred (fun a : ℕ×ℕ×ℕ => Q a.1 a.2.1 a.2.2)) :
    PrimrecPred (fun a : ℕ×ℕ×ℕ => ∀ s≤a.2.2,¬Q a.1 a.2.1 s) := by
  have h := prim_all (P := fun a : (ℕ×ℕ×ℕ)×ℕ => ¬Q a.1.1 a.1.2.1 a.2)
    (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
    ((hQ.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))).not)
  exact h.of_eq (fun _=>by simp)

/-- The Gate family is uniformly effectively closed for primitive-recursive
numeric conditions; no oracle or decision of Π₂ validity is used. -/
theorem eff_gate {Q : ℕ→ℕ→ℕ→Prop} [∀ e n s,Decidable (Q e n s)]
    (hQ : PrimrecPred (fun a : ℕ×ℕ×ℕ => Q a.1 a.2.1 a.2.2)) :
    Eff (fun e z=>Gate (Q e) z) := by
  let Test₁ := ℕ×(ℕ×ℕ×ℕ×Bool)
  let cond₁ : Test₁→Prop := fun a=>
    (∀ s≤a.2.2.1,¬Q a.1 a.2.1 s) ∧ a.2.2.2.1<a.2.2.1 ∧
      run a.2.2.2.1 a.2.2.2.1 a.2.2.1=some (bit a.2.2.2.2)
  let c₁ : Test₁→ℕ := fun a=>Nat.pair a.2.1 a.2.2.2.1
  let b₁ : Test₁→Bool := fun a=>!a.2.2.2.2
  have he : Primrec (fun a : Test₁=>a.1) := Primrec.fst
  have hn : Primrec (fun a : Test₁=>a.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun a : Test₁=>a.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec (fun a : Test₁=>a.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec (fun a : Test₁=>a.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hcond₁ : PrimrecPred cond₁ := ((failBound_prim hQ).comp (he.pair (hn.pair ht))).and
    ((Primrec.nat_lt.comp hp ht).and (Primrec.eq.comp (run_prim.comp (hp.pair (hp.pair ht)))
      (Primrec.option_some.comp (bit_prim.comp hb))))
  have hc₁ : Primrec c₁ := Primrec₂.natPair.comp hn hp
  have hb₁ : Primrec b₁ := Primrec.not.comp hb
  have : DecidablePred cond₁ := fun a=>by dsimp [cond₁]; infer_instance
  have h₁ := Eff.forall ((eff_atom hc₁ hb₁).guard hcond₁)
  let Test₂ := ℕ×(ℕ×ℕ×ℕ)
  let cond₂ : Test₂→Prop := fun a=>firstWitness (Q a.1) a.2.1 a.2.2.1
  let c₂ : Test₂→ℕ := fun a=>Nat.pair a.2.1 a.2.2.2
  let b₂ : Test₂→Bool := fun a=>sample a.2.2.1 a.2.2.2
  have he₂ : Primrec (fun a : Test₂=>a.1) := Primrec.fst
  have hn₂ : Primrec (fun a : Test₂=>a.2.1) := Primrec.fst.comp Primrec.snd
  have hs₂ : Primrec (fun a : Test₂=>a.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp₂ : Primrec (fun a : Test₂=>a.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hcond₂ : PrimrecPred cond₂ := (firstWitness_prim hQ).comp (he₂.pair (hn₂.pair hs₂))
  have hc₂ : Primrec c₂ := Primrec₂.natPair.comp hn₂ hp₂
  have hb₂ : Primrec b₂ := sample_prim.comp (hs₂.pair hp₂)
  have : DecidablePred cond₂ := fun a=>by dsimp [cond₂,firstWitness]; infer_instance
  have h₂ := Eff.forall ((eff_atom hc₂ hb₂).guard hcond₂)
  apply (h₁.and h₂).congr
  intro e z
  unfold Gate
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨fun n t p b ht hp hb=>?_,fun n s p hs hm=>h₂ (n,s,p) ⟨hs,hm⟩⟩
    have heq := h₁ (n,t,p,b) ⟨ht,hp,hb⟩
    change z (Nat.pair n p)=!b at heq
    cases b <;> simp_all
  · rintro ⟨h₁,h₂⟩
    refine ⟨?_,?_⟩
    · rintro ⟨n,t,p,b⟩ ⟨ht,hp,hb⟩
      have hh := h₁ n t p b ht hp hb
      change z (Nat.pair n p)=!b
      cases b <;> simp_all
    · rintro ⟨n,s,p⟩ ⟨hs,hm⟩
      exact h₂ n s p hs hm

theorem eff_cert {Q : ℕ→ℕ→ℕ→Prop} [∀ e n s,Decidable (Q e n s)]
    (hQ : PrimrecPred (fun a : ℕ×ℕ×ℕ => Q a.1 a.2.1 a.2.2)) :
    Eff (fun (a : ℕ×Cert) (_ : RealSeq)=>CertValid (Q a.1) a.2) := by
  let P : (ℕ×Cert)×ℕ→Prop := fun a=>certAt (Q a.1.1) a.1.2 a.2
  have hp : PrimrecPred P := (certAt_prim hQ).comp
    ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have : DecidablePred P := fun a=>by dsimp [P,certAt,firstWitness]; infer_instance
  exact Eff.forall (eff_pure hp)

#print axioms eff_gate
#print axioms eff_cert
end RecursiveMAD
