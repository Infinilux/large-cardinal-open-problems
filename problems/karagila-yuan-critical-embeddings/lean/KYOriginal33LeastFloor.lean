import KYOriginal33FloorClosure

/-! The unique least active floor above a prospective small domain, the
order factor at that floor, and a ground-owned small head palette. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M z₀
local notation "ω₀" => InternalOmega.omega R M

include M in
theorem least_active_above {D κ β α : A} (hκ : CodedOrdinal R κ) (hD : sub R D κ)
    (hα : R α D) (hβα : R β α) :
    ∃ floor, R floor D ∧ R β floor ∧ (floor=α ∨ R floor α) ∧
      ∀ a, R a D → R a floor → a=β ∨ R a β := by
  let ψ : Def R (fun a => R β a) := ⟨1,.mem 1 0,![β],fun _ => Iff.rfl⟩
  obtain ⟨T,hT⟩ := sepExists R M D ψ
  obtain ⟨floor,hfloor,hLeast⟩ := named_least_of_ordinal R M (D:=κ) hκ.2
    (fun a ha => hD a ((hT a).1 ha).1) ⟨α,(hT α).2 ⟨hα,hβα⟩⟩
  obtain ⟨hf,hβ⟩ := (hT floor).1 hfloor
  refine ⟨floor,hf,hβ,(hLeast α ((hT α).2 ⟨hα,hβα⟩)).imp Eq.symm id,?_⟩
  have hβκ := hκ.1 β floor hβ (hD floor hf)
  intro a ha haf
  rcases hκ.2 a β (hD a ha) hβκ with e|e|e
  · exact .inl e
  · exact .inr e
  · have e' := hLeast a ((hT a).2 ⟨ha,e⟩)
    rcases e' with h|h
    · exact (InternalOmega.not_self R M floor (h ▸ haf)).elim
    · exact (InternalOmega.not_self R M floor
        ((CodedOrdinal.member R M hκ (hD floor hf)).1 _ _ h haf)).elim

/-- The low factor's whole condition pool, not only each condition, injects
into a specific ordinal strictly below the least active floor. -/
theorem original_add_low_small {Q L D Cuts floor β : A}
    (pool : ∀ p, R p Q ↔ AddEastonCondition R M p D Cuts)
    (head : SidePool R M true floor Q L)
    (hfI : CodedInitial R M floor) (hfω : R ω₀ floor)
    (hfSL : CodedStrongLimit R M floor) (hβ : R β floor)
    (low : ∀ a, R a D → R a floor → a=β ∨ R a β) :
    ∃ bound J, R bound floor ∧ CodedInjection R M L bound J := by
  let bNext := InternalOmega.succ R M β
  have hbNext : R bNext floor :=
    PortableCohen.internal_initial_succ_closed R M hfI hfω hβ
  obtain ⟨b,hb,hs,hω⟩ : ∃ b, R b floor ∧ sub R bNext b ∧ sub R ω₀ b := by
    rcases CodedOrdinal.sub_or_sub R M (CodedOrdinal.member R M hfI.1 hbNext)
      (CodedOrdinal.member R M hfI.1 hfω) with h|h
    · exact ⟨ω₀,hfω,h,fun _ e => e⟩
    · exact ⟨bNext,hbNext,fun _ e => e,h⟩
  have hNat := InternalOmega.omega_inductive R M
  have hz : R z₀ b := hω _ hNat.1
  have hz' : R z₁ b := hω _ (hNat.2 z₀ hNat.1)
  let Z₂ := product R M b b
  let Z₃ := product R M b Z₂
  let Z₄ := product R M b Z₃
  let Z₅ := product R M b Z₄
  have hBox : sub R L (power R M Z₅) := by
    intro p hp
    obtain ⟨hpQ,hpL⟩ := (head p).1 hp
    apply (mem_power R M Z₅ p).2
    intro x hx
    obtain ⟨a,i,d,c,eq,hD,hi,hd,hBit⟩ := ((pool p).1 hpQ).1 x hx
    have haf := tuple_side R M hpL (eq ▸ hx)
    have hab : R a b := hs a ((InternalOmega.mem_succ R M β a).2 (low a hD haf))
    have hbOrd := CodedOrdinal.member R M hfI.1 hb
    have hib := hbOrd.1 i a hi hab
    have hdb := hbOrd.1 d a hd hab
    have hcb := ((mem_upair R M z₀ z₁ c).1 hBit).elim
      (fun e => e.symm ▸ hz) (fun e => e.symm ▸ hz')
    subst x
    apply (pair_mem_product R M b Z₄ _ _).2
    exact ⟨hab,(pair_mem_product R M b Z₃ _ _).2 ⟨hz,
      (pair_mem_product R M b Z₂ _ _).2 ⟨hib,(pair_mem_product R M b b _ _).2 ⟨hdb,hcb⟩⟩⟩⟩
  obtain ⟨c₂,I₂,hc₂,hI₂⟩ := product_below_strong_limit R M hfI.1 hb hb hfSL
  obtain ⟨B,hB⟩ := coded_inclusion R M (fun x (hx : R x b) => hx)
  have step {X c : A} (hc : R c floor) {I : A} (hI : CodedInjection R M X c I) :
      ∃ d J, R d floor ∧ CodedInjection R M (product R M b X) d J := by
    obtain ⟨U,hU⟩ := coded_product R M hB hI
    obtain ⟨d,V,hd,hV⟩ := product_below_strong_limit R M hfI.1 hb hc hfSL
    obtain ⟨J,hJ⟩ := coded_compose R M hU hV
    exact ⟨d,J,hd,hJ⟩
  obtain ⟨c₃,I₃,hc₃,hI₃⟩ := step hc₂ hI₂
  obtain ⟨c₄,I₄,hc₄,hI₄⟩ := step hc₃ hI₃
  obtain ⟨c₅,I₅,hc₅,hI₅⟩ := step hc₄ hI₄
  obtain ⟨B₁,hB₁⟩ := coded_inclusion R M hBox
  obtain ⟨B₂,hB₂⟩ := power_injection_of_coded R M hI₅
  obtain ⟨c₆,I₆,hc₆,hI₆⟩ := hfSL c₅ hc₅
  obtain ⟨B₃,hB₃⟩ := coded_compose R M hB₁ hB₂
  obtain ⟨J,hJ⟩ := coded_compose R M hB₃ hI₆
  exact ⟨c₆,J,hc₆,hJ⟩

theorem original_add_least_floor_factor
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    {κ β α Q D L Cuts : A}
    (hκ : CodedOrdinal R κ) (hD : sub R D κ) (hα : R α D) (hβα : R β α)
    (pool : ∀ p, R p Q ↔ AddEastonCondition R M p D Cuts)
    (width : WidthIdentity R D L) (hL : FiniteRowTransfer.GraphOn R D L)
    (cuts : ∀ δ, R δ Cuts → R z₀ δ ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ))
    (stage : ∀ a, R a D → R ω₀ a ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => a) ∧ CodedStrongLimit R M a) :
    ∃ floor H T bound J, R floor D ∧ R β floor ∧ (floor=α ∨ R floor α) ∧
      R bound floor ∧ CodedInjection R M H bound J ∧ CodedPrefixClosure R M floor T ∧
      SidePool R M true floor Q H ∧ SidePool R M false floor Q T ∧
      ∃ F : ({h : A // R h H} × {t : A // R t T}) ≃ {q : A // R q Q},
        (∀ h t, (F (h,t)).val=union R M h.val t.val) ∧
        ∀ p t p' t', sub R (F (p,t)).val (F (p',t')).val ↔
          sub R p.val p'.val ∧ sub R t.val t'.val := by
  obtain ⟨floor,hfloor,hβ,hfloora,hLow⟩ := least_active_above R M hκ hD hα hβα
  have act (a : A) (ha : R a D) : R ω₀ a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a := by
    obtain ⟨hω,hReg,hSL⟩ := stage a ha
    exact ⟨hω,(realize_cardAt_internal R M 0 (fun _ : Fin 1 => a)).1 hReg.1,hSL⟩
  have hCut (d : A) (hd : R d Cuts) : CodedOrdinal R d :=
    ((realize_cardAt_internal R M 0 (fun _ : Fin 1 => d)).1 (cuts d hd).2.1).1
  have hStage (a : A) (ha : R a D) : R z₀ a ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => a) ∧ CodedStrongLimit R M a :=
    ⟨(act a ha).2.1.1.1 _ _ (InternalOmega.omega_inductive R M).1 (act a ha).1,(stage a ha).2⟩
  have merge := original_add_compatible_merge R M width hL pool act hCut
  have P : Pool R M Q D (single R M z₀) L (upair R M z₀ z₁) Cuts :=
    fun p => (pool p).trans (condition_iff_add R M p D L Cuts width).symm
  obtain ⟨H,T,hH,hT,F,hEq,hOrd,_⟩ := exists_actual_lowHigh R M floor P merge
  obtain ⟨bound,J,hb,hJ⟩ :=
    original_add_low_small R M pool hH (act floor hfloor).2.1
      (act floor hfloor).1 (act floor hfloor).2.2 hβ hLow
  have hClosed := original_add_floor_prefix_closed R M AC (act floor hfloor).2.1.1
    pool hT width cuts hStage
  exact ⟨floor,H,T,bound,J,hfloor,hβ,hfloora,hb,hJ,hClosed,hH,hT,F,hEq,hOrd⟩

#print axioms original_add_least_floor_factor
#print axioms least_active_above
#print axioms original_add_low_small
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
