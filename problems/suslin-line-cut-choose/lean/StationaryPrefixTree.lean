import StationarySplitting

namespace BaireGames
open Set Function Cardinal Order
open scoped Cardinal
noncomputable section

abbrev Prefix (A : Type) := Σ n : ℕ, Fin n→A

def Matches {A : Type} (p : Prefix A) (x : ℕ→A) : Prop :=
  ∀ i : Fin p.1,x i=p.2 i

def Extends {A : Type} (p q : Prefix A) : Prop :=
  ∃ h : p.1≤q.1, ∀ i : Fin p.1, q.2 (Fin.castLE h i)=p.2 i

lemma extends_refl {A : Type} (p : Prefix A) : Extends p p :=
  ⟨le_rfl,fun _=>rfl⟩

lemma extends_trans {A : Type} {p q r : Prefix A} (hpq : Extends p q) (hqr : Extends q r) :
    Extends p r := by
  obtain ⟨h₁,h₁'⟩ := hpq
  obtain ⟨h₂,h₂'⟩ := hqr
  exact ⟨h₁.trans h₂,fun i => (h₂' (Fin.castLE h₁ i)).trans (h₁' i)⟩

lemma matches_of_extends {A : Type} {p q : Prefix A} {x : ℕ→A}
    (h : Extends p q) (hq : Matches q x) : Matches p x := by
  obtain ⟨hle,he⟩ := h
  intro i
  exact (hq (Fin.castLE hle i)).trans (he i)

lemma extends_of_matches {A : Type} {p q : Prefix A} {x : ℕ→A}
    (hp : Matches p x) (hq : Matches q x) (hle : p.1≤q.1) : Extends p q :=
  ⟨hle,fun i => (hq (Fin.castLE hle i)).symm.trans (hp i)⟩

variable {A : Type} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]

/-- Successive finite applications of the actual Fodor lemma. -/
lemma stationary_fin_prefix (hA : ℵ₀<#A) {S : Set A} (hS : IsStationary S)
    {f : A→ℕ→A} (hf : ∀ a∈S,∀ n,f a n<a) (m : ℕ) :
    ∃ p : Fin m→A, IsStationary {a∈S | Matches ⟨m,p⟩ (f a)} := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0,hS.mono ?_⟩
    exact fun a ha => ⟨ha,fun i=> Fin.elim0 i⟩
  | succ n IH =>
    obtain ⟨p,hp⟩ := IH
    obtain ⟨b,hb⟩ := exists_isStationary_preimage_singleton
      (f:=fun a=>f a n) (ne_of_gt (cof_uncountable hA)) hp (fun a ha => hf a ha.1 n)
    let q : Fin (n+1)→A := Fin.snoc p b
    refine ⟨q,hb.mono ?_⟩
    intro a ha
    refine ⟨ha.1.1,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [q,Fin.snoc_last] using ha.2
    · simpa [q,Fin.snoc_castSucc] using ha.1.2 j

def GoodPrefix (S : Set A) (f : A→ℕ→A) (p : Prefix A) : Prop :=
  IsStationary {a∈S | Matches p (f a)}

/-- A stationary prefix always has a strictly longer stationary prefix
ending above any prescribed bound. -/
lemma stationarity_extension [Nonempty A] (hA : ℵ₀<#A)
    {S : Set A} {f : A→ℕ→A} (hf : ∀ a∈S, SeqSup (f a) a)
    {p : Prefix A} (hp : GoodPrefix S f p) (γ : A) :
    ∃ q : Prefix A, GoodPrefix S f q ∧ Extends p q ∧
      p.1<q.1 ∧ ∃ i : Fin q.1, γ<q.2 i := by
  let T : Set A := {a∈S | Matches p (f a)}∩Ioi γ
  have hT : IsStationary T := stationary_tail hA hp γ
  let Tn : ℕ→Set A := fun n => {a∈T | γ < f a (max n p.1)}
  have hcover : T⊆⋃ n,Tn n := by
    intro a ha
    obtain ⟨_,⟨n,rfl⟩,hg,_⟩ := (hf a ha.1.1).2.exists_between ha.2
    exact mem_iUnion.2 ⟨n,ha,hg.trans_le ((hf a ha.1.1).1.monotone (le_max_left _ _))⟩
  obtain ⟨n,hn⟩ := (isStationary_iUnion_iff_of_countable
    (f:=Tn) (ne_of_gt (cof_uncountable hA))).1 (hT.mono hcover)
  let m := max n p.1+1
  obtain ⟨q,hq⟩ := stationary_fin_prefix hA hn
    (f:=f) (fun a ha i => seqSup_lt (hf a ha.1.1.1) i) m
  let q' : Prefix A := ⟨m,q⟩
  obtain ⟨a,ha⟩ := hq.nonempty
  have hlen : p.1 < m := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _)
  refine ⟨q',hq.mono (fun a ha=>⟨ha.1.1.1.1,ha.2⟩),
    extends_of_matches ha.1.1.1.2 ha.2 hlen.le,hlen,?_⟩
  let i : Fin m := ⟨max n p.1,Nat.lt_succ_self _⟩
  exact ⟨i,(ha.2 i) ▸ ha.1.2⟩

/-- A prefix tree step selected once for each finite prefix and bound. -/
def extendPrefix (S : Set A) (f : A→ℕ→A)
    (p : Prefix A) (γ : A) : Prefix A := by
  classical
  exact if h : ∃ q : Prefix A, GoodPrefix S f q ∧ Extends p q ∧ p.1<q.1 ∧
        ∃ i : Fin q.1,γ<q.2 i then h.choose else p

lemma extendPrefix_good [Nonempty A] (hA : ℵ₀<#A)
    {S : Set A} {f : A→ℕ→A} (hf : ∀ a∈S,SeqSup (f a) a)
    {p : Prefix A} (hp : GoodPrefix S f p) (γ : A) :
    GoodPrefix S f (extendPrefix S f p γ) ∧
      Extends p (extendPrefix S f p γ) ∧ p.1<(extendPrefix S f p γ).1 ∧
      ∃ i : Fin (extendPrefix S f p γ).1,γ<(extendPrefix S f p γ).2 i := by
  classical
  unfold extendPrefix
  have h := stationarity_extension hA hf hp γ
  rw [dite_eq_left h]
  exact h.choose_spec

end
end BaireGames
