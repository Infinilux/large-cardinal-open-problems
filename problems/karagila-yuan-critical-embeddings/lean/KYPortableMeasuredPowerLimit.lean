import KYPortableMeasuredRegular
import KYSyntacticCollapseReady
import KYSyntacticLeastOwnedOrdinal

/-! Completeness prevents injecting the measured cardinal into an
internal powerset of a smaller ordinal. A U-large trace for each
bit is selected by a single pure-membership formula, so the bit
sequence used in completeness is itself present internally. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF
open KYGroundModel.PortableMeasure
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open UltrapowerSentence (traceAt boundedEx)
open PriorEastonStages (inaccessibleAt strongLimitAt cardAt bijAt internalPowerAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2200000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def bit (f j i : A) : Prop := ∃ y, edge R M f i y ∧ R j y

def bitAt {n} (f j i : Fin n) : Formula n :=
  .ex ((pairMemAt f.succ i.succ 0).and (.mem j.succ 0))

theorem realize_bit {n} (f j i : Fin n) (ρ : Fin n → A) :
    realize R (bitAt f j i) ρ ↔ bit R M (ρ f) (ρ j) (ρ i) := by
  simp only [bitAt,bit,realize,realize_pairMemAt_any R M,edge]
  rfl

def positiveBitAt {n} (K U f j : Fin n) : Formula n :=
  boundedEx U (traceAt K.succ 0 (bitAt f.succ.succ j.succ.succ 0))

theorem realize_positiveBit {n} (K U f j : Fin n) (ρ : Fin n → A) :
    realize R (positiveBitAt K U f j) ρ ↔ Large R (ρ K) (ρ U) (bit R M (ρ f) (ρ j)) := by
  simp only [positiveBitAt,Large,realize_bEx R,realize_trace R,realize_bit R M]
  rfl

def bestBitAt {n} (K U f j s : Fin n) : Formula n :=
  traceAt K s (Axioms.equiv (bitAt f.succ j.succ 0) (positiveBitAt K.succ U.succ f.succ j.succ))

theorem realize_bestBit {n} (K U f j s : Fin n) (ρ : Fin n → A) :
    realize R (bestBitAt K U f j s) ρ ↔ IsTrace R (ρ K) (ρ s) (fun i =>
      bit R M (ρ f) (ρ j) i ↔ Large R (ρ K) (ρ U) (bit R M (ρ f) (ρ j))) := by
  simp only [bestBitAt,realize_trace R,Axioms.realize_equiv,realize_bit R M,realize_positiveBit R M]
  rfl

theorem no_injection_measured_to_short_power {K U α f : A}
    (m : CompleteMeasure R M K U) (hα : R α K)
    (g : CodedInjection R M K (power R M α) f) : False := by
  let test := fun j s => IsTrace R K s (fun i => bit R M f j i ↔ Large R K U (bit R M f j))
  let d : Def R (fun p => ∃ j s, p=pair R M j s ∧ test j s) := by
    refine ⟨3,.ex (.ex ((pairAt 2 1 0).and (bestBitAt 3 4 5 1 0))),![K,U,f],?_⟩
    intro p
    simp only [test,realize,realize_pairAt_any R M,realize_bestBit R M]
    rfl
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M α U test d
  have hGraph : Graph R M F α U := by
    refine ⟨?_,hEnt,?_⟩
    · intro j hj
      by_cases hpos : Large R K U (bit R M f j)
      · obtain ⟨s,hs,hs'⟩ := hpos
        have hpos : Large R K U (bit R M f j) := ⟨s,hs,hs'⟩
        exact ⟨s,hs,(hF j s).2 ⟨hj,hs,fun i => (hs' i).trans
          (and_congr_right' ⟨fun hp => ⟨fun _ => hpos,fun _ => hp⟩,fun hp => hp.2 hpos⟩)⟩⟩
      · let p := sep R M K (f:=bit R M f j)
          ⟨2,bitAt 1 2 0,![f,j],fun _ => realize_bit R M _ _ _ _⟩
        have hp : IsTrace R K p (bit R M f j) := mem_sep R M _ _
        rcases m.ultra p (fun i hi => ((hp i).1 hi).1) with hP|⟨s,hs,hs'⟩
        · exact (hpos ⟨p,hP,hp⟩).elim
        · refine ⟨s,hs,(hF j s).2 ⟨hj,hs,fun i => (hs' i).trans ?_⟩⟩
          constructor
          · rintro ⟨hi,inP⟩
            exact ⟨hi,fun hbit => (inP ((hp i).2 ⟨hi,hbit⟩)).elim,fun no => (hpos no).elim⟩
          · rintro ⟨hi,hiff⟩
            exact ⟨hi,fun hiP => hpos (hiff.1 ((hp i).1 hiP).2)⟩
    · intro j s t hs ht
      exact ext R M s t (fun i => (((hF j s).1 hs).2.2 i).trans ((((hF j t).1 ht).2.2 i).symm))
  obtain ⟨S,hS,hTrace⟩ := m.complete α hα F hGraph
  obtain ⟨i,hi⟩ := (m.proper.2 S hS).2
  obtain ⟨hiK,hiHits⟩ := (hTrace i).1 hi
  obtain ⟨B,hB,hB'⟩ := m.nonprincipal i hiK
  obtain ⟨C,hC,hC'⟩ := m.inter S hS B hB
  obtain ⟨i',hi'⟩ := (m.proper.2 C hC).2
  obtain ⟨hi'K,hi'S,hi'B⟩ := (hC' i').1 hi'
  have hi'Hits := ((hTrace i').1 hi'S).2
  obtain ⟨y,hy,hyf⟩ := g.total i hiK
  obtain ⟨z,hz,hzf⟩ := g.total i' hi'K
  have subsY := (mem_power R M α y).1 hy
  have subsZ := (mem_power R M α z).1 hz
  have hbits (j : A) (hj : R j α) : bit R M f j i ↔ bit R M f j i' := by
    obtain ⟨s,_,hs⟩ := hGraph.total j hj
    have st := ((hF j s).1 hs).2.2
    exact (((st i).1 (hiHits j hj s hs)).2).trans (((st i').1 (hi'Hits j hj s hs)).2).symm
  have same : y=z := by
    apply ext R M y z
    intro j
    constructor
    · intro hj
      obtain ⟨z',hz',hj'⟩ := (hbits _ (subsY _ hj)).1 ⟨y,hyf,hj⟩
      exact g.single _ _ _ hz' hzf ▸ hj'
    · intro hj
      obtain ⟨y',hy',hj'⟩ := (hbits _ (subsZ _ hj)).2 ⟨z,hzf,hj⟩
      exact g.single _ _ _ hy' hyf ▸ hj'
  exact ((hB' i').1 hi'B).2 (g.one i' i y (same.symm ▸ hzf) hyf)

#print axioms no_injection_measured_to_short_power
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
