import KYPriorInternalInjection

set_option maxHeartbeats 1400000
set_option Elab.async false

/-! Exact internal graph composition and initial-ordinal reduction:
if b is the native successor cardinal of a, every ordinal below b
has a prior-owned injection into a. No regularity of b is presumed. -/
namespace KYGroundModel.PriorInternalInjection
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorEastonStages
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

include M in
theorem injection_of_bounded_formula {n : ℕ} (A B : T)
    (φ : Formula (n+1)) (env : Fin n → T) (R : T → T → Prop)
    (eval : ∀ z x y : T, z.val = ZFSet.pair x.val y.val →
      (realize GroundMem φ (extend z env) ↔ R x y))
    (tot : ∀ x : T, x.val ∈ A.val → ∃ y : T, y.val ∈ B.val ∧ R x y)
    (single : ∀ x : T, x.val ∈ A.val → ∀ y z : T, y.val ∈ B.val → z.val ∈ B.val →
      R x y → R x z → y=z)
    (inj : ∀ x y : T, x.val ∈ A.val → y.val ∈ A.val → ∀ z : T, z.val ∈ B.val →
      R x z → R y z → x=y) :
    ∃ F : T, Injection C F A B ∧ ∀ x y : T, ZFSet.pair x.val y.val ∈ F.val ↔
      x.val ∈ A.val ∧ y.val ∈ B.val ∧ R x y := by
  let U : T := ⟨ZFSet.prod A.val B.val,prod_ground C M A.property B.property⟩
  obtain ⟨F,hF⟩ := modelSep C M φ env U
  have sub : F.val ⊆ U.val := fun z hz => ((hF ⟨z,C.transitive hz F.property⟩).1 hz).1
  have read (x y : T) : ZFSet.pair x.val y.val ∈ F.val ↔
      x.val ∈ A.val ∧ y.val ∈ B.val ∧ R x y := by
    constructor
    · intro h
      obtain ⟨hx,hy⟩ := ZFSet.pair_mem_prod.1 (sub h)
      let z : T := ⟨_,C.transitive h F.property⟩
      exact ⟨hx,hy,(eval z x y rfl).1 ((hF z).1 h).2⟩
    · rintro ⟨hx,hy,h⟩
      have hp : ZFSet.pair x.val y.val ∈ U.val := ZFSet.pair_mem_prod.2 ⟨hx,hy⟩
      let z : T := ⟨_,C.transitive hp U.property⟩
      exact (hF z).2 ⟨hp,(eval z x y rfl).2 h⟩
  refine ⟨F,⟨⟨?_,fun _ hz => ZFSet.mem_prod.1 (sub hz),?_⟩,?_⟩,read⟩
  · intro a ha
    let x : T := ⟨a,C.transitive ha A.property⟩
    obtain ⟨y,hy,h⟩ := tot x ha
    exact ⟨y.val,hy,(read x y).2 ⟨ha,hy,h⟩⟩
  · intro a b c hb hc
    obtain ⟨ha,hb'⟩ := ZFSet.pair_mem_prod.1 (sub hb)
    have hc' := (ZFSet.pair_mem_prod.1 (sub hc)).2
    let x : T := ⟨a,C.transitive ha A.property⟩
    let y : T := ⟨b,C.transitive hb' B.property⟩
    let z : T := ⟨c,C.transitive hc' B.property⟩
    exact congrArg Subtype.val (single x ha y z hb' hc' ((read x y).1 hb).2.2 ((read x z).1 hc).2.2)
  · intro x hx y hy z hz ⟨h₁,h₂⟩
    exact inj x y hx hy z hz ((read x z).1 h₁).2.2 ((read y z).1 h₂).2.2

private def identityF : Formula 1 := .ex (pairAt 1 0 0)

include M in
theorem identity_injection (A : T) : ∃ F : T, Injection C F A A := by
  obtain ⟨F,hF,_⟩ := injection_of_bounded_formula C M A A identityF emptyEnv
    (fun x y => x=y) (by
      intro z x y hz
      simp only [identityF,realize,ground_realize_pairAt C M]
      change (∃ a : T, z.val = ZFSet.pair a.val a.val) ↔ x=y
      constructor
      · rintro ⟨a,he⟩
        obtain ⟨hx,hy⟩ := ZFSet.pair_inj.1 (hz.symm.trans he)
        exact Subtype.ext (hx.trans hy.symm)
      · rintro rfl
        exact ⟨x,hz⟩)
    (fun x hx => ⟨x,hx,rfl⟩) (fun _ _ _ _ _ _ h₁ h₂ => h₁.symm.trans h₂)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂.symm)
  exact ⟨F,hF⟩

private def inverseF : Formula 2 := .ex (.ex ((pairAt 2 1 0).and (pairMemAt 3 0 1)))

include M in
theorem bij_inverse_injection {F A B : T} (hF : Bij C F A B) :
    ∃ J : T, Injection C J B A := by
  obtain ⟨J,hJ,_⟩ := injection_of_bounded_formula C M B A inverseF (extend F emptyEnv)
    (fun x y => ZFSet.pair y.val x.val ∈ F.val) (by
      intro p x y hp
      simp only [inverseF,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
      change (∃ a b : T, p.val = ZFSet.pair a.val b.val ∧ ZFSet.pair b.val a.val ∈ F.val) ↔ _
      constructor
      · rintro ⟨a,b,he,h⟩
        obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
        rwa [ha,hb] at h
      · exact fun h => ⟨x,y,hp,h⟩)
    (fun x hx => hF.onto x hx)
    (fun x hx y z hy hz h₁ h₂ => hF.one y hy z hz x hx ⟨h₁,h₂⟩)
    (fun x y _ _ z _ h₁ h₂ => Subtype.ext (hF.fn.single z.val x.val y.val h₁ h₂))
  exact ⟨J,hJ⟩

private def composeF : Formula 4 :=
  .ex (.ex ((pairAt 2 1 0).and (boundedEx 5
    ((pairMemAt 4 2 0).and (pairMemAt 5 0 1)))))

include M in
theorem injection_compose {F G A B D : T}
    (hF : Injection C F A B) (hG : Injection C G B D) :
    ∃ H : T, Injection C H A D := by
  let R (x z : T) := ∃ y : T, y.val ∈ B.val ∧
    ZFSet.pair x.val y.val ∈ F.val ∧ ZFSet.pair y.val z.val ∈ G.val
  obtain ⟨H,hH,_⟩ := injection_of_bounded_formula C M A D composeF ![F,G,B] R (by
    intro p x z hp
    simp only [composeF,realize,ground_realize_pairAt C M,realize_boundedEx C,realize_pairMemAt C M]
    change (∃ a b : T, p.val = ZFSet.pair a.val b.val ∧ R a b) ↔ R x z
    constructor
    · rintro ⟨a,b,he,h⟩
      obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
      rwa [show a=x from Subtype.ext ha,show b=z from Subtype.ext hb] at h
    · exact fun h => ⟨x,z,hp,h⟩) (by
    intro x hx
    obtain ⟨y,hy,he⟩ := hF.1.total x.val hx
    obtain ⟨z,hz,he'⟩ := hG.1.total y hy
    exact ⟨⟨z,C.transitive hz D.property⟩,hz,⟨⟨y,C.transitive hy B.property⟩,hy,he,he'⟩⟩)
    (by
      rintro x _ y z _ _ ⟨w,_,h₁,h₂⟩ ⟨v,_,h₃,h₄⟩
      have e : w=v := Subtype.ext (hF.1.single _ _ _ h₁ h₃)
      exact Subtype.ext (hG.1.single w.val y.val z.val h₂ (e.symm ▸ h₄)))
    (by
      rintro x y hx hy z hz ⟨w,hw,h₁,h₂⟩ ⟨v,hv,h₃,h₄⟩
      have e := hG.2 w hw v hv z hz ⟨h₂,h₄⟩
      exact hF.2 x hx y hy w hw ⟨h₁,e.symm ▸ h₃⟩)
  exact ⟨H,hH⟩

theorem injection_enlarge_codomain {F A B D : T}
    (h : Injection C F A B) (hBD : B.val ⊆ D.val) : Injection C F A D := by
  refine ⟨⟨?_,?_,h.1.single⟩,?_⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := h.1.total x hx
    exact ⟨y,hBD hy,he⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,he⟩ := h.1.entries z hz
    exact ⟨x,hx,y,hBD hy,he⟩
  · intro x hx y hy z _ ⟨h₁,h₂⟩
    obtain ⟨i,_,j,hj,he⟩ := h.1.entries _ h₁
    have e : z.val = j := (ZFSet.pair_inj.1 he).2
    exact h.2 x hx y hy z (e.symm ▸ hj) ⟨h₁,h₂⟩

include M in
/-- Least ordinal carrying an actual injection is internally initial.
The construction chooses only among the actual prior ordinals at or
below the supplied ordinal bound. -/
theorem least_admitted_initial {A B : T} (hB : B.val.IsOrdinal)
    (hi : ∃ F : T, Injection C F A B) :
    ∃ γ F : T, Cardinal C γ ∧ γ.val ⊆ B.val ∧ Injection C F A γ := by
  let S : Set T := {γ | γ.val.IsOrdinal ∧ γ.val ⊆ B.val ∧ ∃ F : T, Injection C F A γ}
  have nonempty : S.Nonempty := ⟨B,hB,fun _ hz => hz,hi⟩
  obtain ⟨γ,hγ,hLeast⟩ := (InvImage.wf (fun z : T => z.val) ZFSet.mem_wf).has_min S nonempty
  obtain ⟨hγo,hγB,F,hF⟩ := hγ
  have hC : Cardinal C γ := by
    refine ⟨hγo,?_⟩
    rintro d hd ⟨J,hJ⟩
    obtain ⟨H,hH⟩ := bij_inverse_injection C M hJ
    obtain ⟨L,hL⟩ := injection_compose C M hF hH
    have hn : d ∈ S := ⟨hγo.mem hd,fun _ hz => hγB (hγo.isTransitive.mem_trans hz hd),L,hL⟩
    exact hLeast d hn hd
  exact ⟨γ,F,hC,hγB,hF⟩

include M in
/-- Same-model successor reduction, without successor cofinality:
every object actually injected into an ordinal β<b=a⁺ injects into a. -/
theorem shrink_small_of_successor {K a b β D : T}
    (ha : a.val.IsOrdinal) (hs : SuccCard C K a b) (hβ : β.val ∈ b.val)
    (hi : ∃ F : T, Injection C F D β) :
    ∃ F : T, Injection C F D a := by
  have hbo := hs.2.1.1
  have hβo := hbo.mem hβ
  obtain ⟨γ,F,hC,hγβ,hF⟩ := least_admitted_initial C M hβo hi
  have hγb : γ.val ∈ b.val := hC.1.mem_of_subset_of_mem hbo hγβ hβ
  have hga : γ.val ⊆ a.val := by
    rcases ZFSet.IsOrdinal.mem_trichotomous hC.1 ha with h|h|h
    · exact ha.subset_of_mem h
    · exact fun _ hz => h ▸ hz
    · exact (hs.2.2.2 γ hγb ⟨hC,h⟩).elim
  exact ⟨F,injection_enlarge_codomain C hF hga⟩

include M in
theorem inject_ordinal_below_successor {K a b β : T}
    (ha : a.val.IsOrdinal) (hs : SuccCard C K a b) (hβ : β.val ∈ b.val) :
    ∃ F : T, Injection C F β a :=
  shrink_small_of_successor C M ha hs hβ (identity_injection C M β)

#print axioms injection_compose
#print axioms inject_ordinal_below_successor
end KYGroundModel.PriorInternalInjection
