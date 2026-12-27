import KYPriorTargetTraces

set_option maxHeartbeats 1500000
set_option Elab.async false

/-! Evaluation of the lifted literal function graph at the literal
seed is exactly the transitive collapse of its reduced-power class.
This uses source-relative Łoś on prior-admitted functions only. -/
namespace KYGroundModel.ActualPriorGroundCollapse

open GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open KYGroundModel.PriorGroundUltrapower
open KYGroundModel.PriorEastonTransport
open UltrapowerSentence (NormalOn)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
    (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU
local notation "c" => collapse (M:=M) AC hΩ hΩK hU

theorem prior_seed_reads_function_graph (hK : K.val.IsOrdinal)
    (F : GroundType C) (f : FunCode K M)
    (hF : ∀ i : Index C K, ZFSet.pair i.val (f.val i).val ∈ F.val) :
    ZFSet.pair K.val ((c) (cls hU f)) ∈ ((J) F).val := by
  let m := measure M hU
  let σ : Formula 3 := pairMemAt 0 1 2
  let ρ : Fin 3 → FunCode K M := vec3 (IFun.constant (data C M K) F) indexIdentity f
  have hall : evSet GroundMem σ ρ = (fun _ => True) := by
    funext i
    apply propext
    constructor
    · intro _
      trivial
    · intro _
      change realize GroundMem (pairMemAt (0 : Fin 3) 1 2)
        (vec3 F (idx C K i) (f.val i))
      exact (realize_pairMemAt C M 0 1 2 _).mpr (hF i)
  have htrue : realize (reducedMem m) σ (fun i => cls hU (ρ i)) := by
    apply (source_relative_los AC m σ ρ).mpr
    rw [hall,trace_whole]
    exact m.whole
  let iso := collapseIso (M:=M) AC hΩ hΩK hU
  have htarget : realize (GroundMem (C:=V₁)) σ (fun i => iso (cls hU (ρ i))) :=
    (realize_iso (reducedMem m) (GroundMem (C:=V₁)) iso
      (collapse_mem AC hΩ hΩK hU) σ _).mpr htrue
  have hread := (realize_pairMemAt V₁ Z₁ 0 1 2 (fun i => iso (cls hU (ρ i)))).mp htarget
  change ZFSet.pair ((c) (ordinalIdentitySeed hU)) ((c) (cls hU f)) ∈ ((J) F).val at hread
  rw [collapse_ordinalIdentitySeed AC hΩ hΩK hU hK] at hread
  exact hread

#print axioms prior_seed_reads_function_graph
end KYGroundModel.ActualPriorGroundCollapse
