import KYTarskiElementarity

/-! Closed pure-membership target sentences assembled from the genuine
normal-ultrapower witnesses, actual internally coded Tarski elementarity,
and the two different closure conditions. -/

namespace KYGroundModel.CriticalTargetSentence

open GroundDischarge GroundHS CriticalSentenceParts UltrapowerSentence
  TarskiAssignment TarskiElementarity CriticalClosedBound KaragilaYuan.InternalLos
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def positiveAt {n} (κ d N g Ω : Fin n) : Formula n :=
  .and (positiveKernelAt κ d N g Ω) (elementaryAt Ω d N g)

def unwantedAt {n} (κ d N g Ω : Fin n) : Formula n :=
  .and (rankCriticalClosedKernel κ d N g Ω) (elementaryAt Ω d N g)

def closedBySuccessorAt {n} (κ Ω N : Fin n) : Formula n :=
  .ex (.and (hartogsAt κ.succ 0) (.and (.mem Ω.succ 0) (closedBelowAt 0 N.succ)))

def closedUltrapowerAt {n} (κ d N g Ω : Fin n) : Formula n :=
  .and (positiveAt κ d N g Ω) (closedBySuccessorAt κ Ω N)

/-- Same positive rank witness in the two sentences. Strong mode
rules out every countably closed rank-critical target. In weak mode
only the normal-ultrapower rank witnesses with closure below κ⁺
are ruled out. -/
def rankTarget (strong : Bool) : Formula 0 :=
  .ex (.ex (.and (omegaAt 0)
    (.and (.ex (.ex (.ex (positiveAt 4 2 1 0 3))))
      (.not (.ex (.ex (.ex
        (if strong then unwantedAt 4 2 1 0 3 else closedUltrapowerAt 4 2 1 0 3))))))))

def IsRankDomain (κ d : GroundType C) : Prop :=
  ∀ x : GroundType C, x.val∈d.val ↔ x.val.rank≤κ.val.rank

def MovesExactly (κ g : GroundType C) : Prop :=
  (∀ x∈κ.val, ZFSet.pair x x∈g.val) ∧
    ∃ η : GroundType C, η.val.IsOrdinal ∧ κ.val∈η.val ∧ ZFSet.pair κ.val η.val∈g.val

def RankUltrapower (κ d N g : GroundType C) : Prop :=
  κ.val.IsOrdinal ∧ Ordinal.omega0.{u}.toZFSet∈κ.val ∧
    IsRankDomain C κ d ∧ N.val.IsTransitive ∧ MovesExactly C κ g ∧
      (∃ U t B Q S F T : GroundType C, NormalOn C κ U ∧
        BoundedUltrapower C κ U t B Q S F T d N g) ∧ IsElementaryGraph C d N g

def CountablyClosedCritical (κ d N g : GroundType C) : Prop :=
  κ.val.IsOrdinal ∧ IsRankDomain C κ d ∧ N.val.IsTransitive ∧
      MovesExactly C κ g ∧ IsElementaryGraph C d N g ∧
      ∀ f : GroundType C, GraphFunction f.val Ordinal.omega0.{u}.toZFSet N.val → f.val∈N.val

def SuccessorClosed (κ N : GroundType C) : Prop :=
  ∃ θ : GroundType C, (θ.val.IsOrdinal ∧ ¬AdmittedInjection C θ κ ∧
    (∀ β : GroundType C, β.val∈θ.val → AdmittedInjection C β κ)) ∧
    Ordinal.omega0.{u}.toZFSet∈θ.val ∧
    ∀ β : GroundType C, β.val∈θ.val → ∀ g : GroundType C,
      GraphFunction g.val β.val N.val → g.val∈N.val

include M in
theorem realize_positiveAt {n} (κ d N g Ω : Fin n) (ρ : Fin n → GroundType C)
    (hΩ : (ρ Ω).val=Ordinal.omega0.{u}.toZFSet) :
    realize GroundMem (positiveAt κ d N g Ω) ρ ↔ RankUltrapower C (ρ κ) (ρ d) (ρ N) (ρ g) := by
  simp only [positiveAt,realize,realize_positiveKernelAt C M,RankUltrapower,IsRankDomain,MovesExactly,hΩ]
  constructor
  · rintro ⟨⟨_,a,b,c,hD,e,f⟩,h⟩
    exact ⟨a,b,c,hD,e,f,(realize_elementaryAt C M Ω d N g ρ hΩ ⟨ρ κ,(c _).mpr le_rfl⟩).mp h⟩
  · rintro ⟨a,b,c,e,f,t,h⟩
    exact ⟨⟨True.intro,a,b,c,e,f,t⟩,
      (realize_elementaryAt C M Ω d N g ρ hΩ ⟨ρ κ,(c _).mpr le_rfl⟩).mpr h⟩

include M in
theorem realize_unwantedAt {n} (κ d N g Ω : Fin n) (ρ : Fin n → GroundType C)
    (hΩ : (ρ Ω).val=Ordinal.omega0.{u}.toZFSet) :
    realize GroundMem (unwantedAt κ d N g Ω) ρ ↔ CountablyClosedCritical C (ρ κ) (ρ d) (ρ N) (ρ g) := by
  simp only [unwantedAt,realize,realize_rankCriticalClosedKernel C M,
    CountablyClosedCritical,IsRankDomain,MovesExactly,hΩ]
  constructor
  · rintro ⟨⟨a,b,c,_,hm,e,f⟩,h⟩
    exact ⟨a,b,c,⟨hm,e⟩,(realize_elementaryAt C M Ω d N g ρ hΩ ⟨ρ κ,(b _).mpr le_rfl⟩).mp h,f⟩
  · rintro ⟨a,b,c,⟨e,f⟩,h,i⟩
    exact ⟨⟨a,b,c,h.1,e,f,i⟩,
      (realize_elementaryAt C M Ω d N g ρ hΩ ⟨ρ κ,(b _).mpr le_rfl⟩).mpr h⟩

include M in
theorem realize_closedBySuccessorAt {n} (κ Ω N : Fin n) (ρ : Fin n → GroundType C)
    (hΩ : (ρ Ω).val=Ordinal.omega0.{u}.toZFSet) :
    realize GroundMem (closedBySuccessorAt κ Ω N) ρ ↔ SuccessorClosed C (ρ κ) (ρ N) := by
  simp only [closedBySuccessorAt,SuccessorClosed,realize,realize_hartogsAt C M,realize_closedBelowAt C M]
  change (∃ θ : GroundType C, _ ∧ (ρ Ω).val∈θ.val ∧ _) ↔ _
  rw [hΩ]
  rfl

include M in
theorem realize_closedUltrapowerAt {n} (κ d N g Ω : Fin n) (ρ : Fin n → GroundType C)
    (hΩ : (ρ Ω).val=Ordinal.omega0.{u}.toZFSet) :
    realize GroundMem (closedUltrapowerAt κ d N g Ω) ρ ↔
      RankUltrapower C (ρ κ) (ρ d) (ρ N) (ρ g) ∧ SuccessorClosed C (ρ κ) (ρ N) := by
  simp only [closedUltrapowerAt,realize,realize_positiveAt C M κ d N g Ω ρ hΩ,
    realize_closedBySuccessorAt C M κ Ω N ρ hΩ]

def StrongRankTarget : Prop :=
  ∃ κ : GroundType C, (∃ d N g : GroundType C, RankUltrapower C κ d N g) ∧
    ¬ ∃ d N g : GroundType C, CountablyClosedCritical C κ d N g

def WeakRankTarget : Prop :=
  ∃ κ : GroundType C, (∃ d N g : GroundType C, RankUltrapower C κ d N g) ∧
    ¬ ∃ d N g : GroundType C, RankUltrapower C κ d N g ∧ SuccessorClosed C κ N

include M in
theorem strong_implies_weak (h : StrongRankTarget C) : WeakRankTarget C := by
  obtain ⟨κ,hp,hn⟩ := h
  refine ⟨κ,hp,?_⟩
  rintro ⟨d,N,g,⟨hκ,_,hr,ht,hm,_,he⟩,θ,_,hω,hcl⟩
  apply hn
  refine ⟨d,N,g,hκ,hr,ht,hm,he,fun f hf => ?_⟩
  exact hcl ⟨_,actual_omega_ground C M⟩ hω f hf


def rankTuple (κ Ω d N g : GroundType C) : Fin 5 → GroundType C :=
  extend g (extend N (extend d (extend Ω (extend κ Axioms.emptyEnv))))

include M in
theorem realize_rankTarget (strong : Bool) :
    realize (GroundMem (C:=C)) (rankTarget strong) Axioms.emptyEnv ↔
      if strong then StrongRankTarget C else WeakRankTarget C := by
  simp only [rankTarget,realize,realize_omegaAt C M]
  change (∃ κ Ω : GroundType C, Ω.val=Ordinal.omega0.{u}.toZFSet ∧
    (∃ d N g : GroundType C, realize GroundMem (positiveAt 4 2 1 0 3)
      (rankTuple C κ Ω d N g)) ∧
    ¬ (∃ d N g : GroundType C, realize GroundMem
      (if strong then unwantedAt 4 2 1 0 3 else closedUltrapowerAt 4 2 1 0 3)
      (rankTuple C κ Ω d N g))) ↔ _
  constructor
  · rintro ⟨κ,Ω,hΩ,⟨d,N,g,hpos⟩,hneg⟩
    have hp : RankUltrapower C κ d N g :=
      (realize_positiveAt C M 4 2 1 0 3 (rankTuple C κ Ω d N g) hΩ).mp hpos
    cases strong with
    | false =>
      refine ⟨κ,⟨d,N,g,hp⟩,?_⟩
      rintro ⟨d',N',g',hk⟩
      exact hneg ⟨d',N',g',(realize_closedUltrapowerAt C M 4 2 1 0 3
        (rankTuple C κ Ω d' N' g') hΩ).mpr hk⟩
    | true =>
      refine ⟨κ,⟨d,N,g,hp⟩,?_⟩
      rintro ⟨d',N',g',hk⟩
      exact hneg ⟨d',N',g',(realize_unwantedAt C M 4 2 1 0 3
        (rankTuple C κ Ω d' N' g') hΩ).mpr hk⟩
  · intro h
    let Ω : GroundType C := ⟨_,actual_omega_ground C M⟩
    have hΩ : Ω.val=Ordinal.omega0.{u}.toZFSet := rfl
    cases strong with
    | false =>
      obtain ⟨κ,⟨d,N,g,hp⟩,hn⟩ := h
      refine ⟨κ,Ω,hΩ,⟨d,N,g,(realize_positiveAt C M 4 2 1 0 3
        (rankTuple C κ Ω d N g) hΩ).mpr hp⟩,?_⟩
      rintro ⟨d',N',g',hk⟩
      exact hn ⟨d',N',g',(realize_closedUltrapowerAt C M 4 2 1 0 3
        (rankTuple C κ Ω d' N' g') hΩ).mp hk⟩
    | true =>
      obtain ⟨κ,⟨d,N,g,hp⟩,hn⟩ := h
      refine ⟨κ,Ω,hΩ,⟨d,N,g,(realize_positiveAt C M 4 2 1 0 3
        (rankTuple C κ Ω d N g) hΩ).mpr hp⟩,?_⟩
      rintro ⟨d',N',g',hk⟩
      exact hn ⟨d',N',g',(realize_unwantedAt C M 4 2 1 0 3
        (rankTuple C κ Ω d' N' g') hΩ).mp hk⟩

include M in
theorem realize_strong_implies_weak (h : realize (GroundMem (C:=C)) (rankTarget true) Axioms.emptyEnv) :
    realize (GroundMem (C:=C)) (rankTarget false) Axioms.emptyEnv :=
  (realize_rankTarget C M false).mpr (strong_implies_weak C M ((realize_rankTarget C M true).mp h))

#print axioms KYGroundModel.CriticalTargetSentence.realize_rankTarget
#print axioms KYGroundModel.CriticalTargetSentence.realize_strong_implies_weak
end KYGroundModel.CriticalTargetSentence
