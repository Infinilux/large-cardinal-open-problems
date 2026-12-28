import KYOriginalSpector

/-! The choice implication and actual quotient factor along a
Rudin–Keisler map. Graph-coding operations are separated from the
ultrafilter argument. -/
namespace KaragilaYuan.InternalLos.Spector
universe u v
variable {I : Type u} {M : Type v} {W : InternalData I M} {base : M → M → Prop}

structure RKCodec (W : InternalData I M) (r : I → I) : Prop where
  pullSet : ∀ A : I → Prop, W.SetOK A → W.SetOK (A ∘ r)
  pullRel : ∀ F : I → M → Prop, W.GraphOK F → W.GraphOK (fun i x => F (r i) x)
  imageSet : ∀ A : I → Prop, W.SetOK A → W.SetOK (fun i => ∃ j, A j ∧ r j = i)
  chooseFiber : ∀ A : I → Prop, W.SetOK A →
    ∃ s : I → I,
      (∀ i, (∃ j, A j ∧ r j = i) → A (s i) ∧ r (s i) = i) ∧
      ∀ G : I → M → Prop, W.GraphOK G →
        W.GraphOK (fun i x => (∃ j, A j ∧ r j=i) ∧ G (s i) x)

variable {r : I → I} (U₀ U₁ : InternalU W)
abbrev RKLaw := ∀ P : I → Prop, W.SetOK P → (U₀.Large P ↔ U₁.Large (P ∘ r))

theorem choice_of_rk (codec : RKCodec W r) (h : RKLaw (r:=r) U₀ U₁)
    (uc : UChoice U₁) : UChoice U₀ := by
  intro F hF total
  obtain ⟨B,G,hB,hLarge,hG,hUniq,hRead⟩ :=
    uc (fun i x => F (r i) x) (codec.pullRel F hF) (fun i => total (r i))
  let A := fun i => ∃ j, B j ∧ r j=i
  have hA : W.SetOK A := codec.imageSet B hB
  have hPull : W.SetOK (A ∘ r) := codec.pullSet A hA
  have big : U₀.Large A := (h A hA).2
    (U₁.upwards hB hPull (fun i hi => ⟨i,hi,rfl⟩) hLarge)
  obtain ⟨s,hs,hCode⟩ := codec.chooseFiber B hB
  refine ⟨A,fun i x => A i ∧ G (s i) x,hA,big,hCode G hG,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,uniq⟩ := hUniq (s i) (hs i hi).1
    exact ⟨x,⟨hi,hx⟩,fun y hy => uniq y hy.2⟩
  · intro i x hx
    exact ⟨hx.1,(hs i hx.1).2 ▸ (hRead _ _ hx.2).2⟩

variable (C : BaseClosure W base)

def precompose (codec : RKCodec W r) (f : IFun W) : IFun W :=
  ⟨f.val ∘ r,codec.pullRel _ f.property⟩

def quotientFactor (codec : RKCodec W r) (h : RKLaw (r:=r) U₀ U₁) :
    InternalUltrapower C U₀ → InternalUltrapower C U₁ :=
  Quotient.lift (fun f => classOf C U₁ (precompose codec f))
    (fun f g hg => Quotient.sound ((h (agree f g) (C.agreeOK f g)).1 hg))

theorem factor_constants (codec : RKCodec W r) (h : RKLaw (r:=r) U₀ U₁) (a : M) :
    quotientFactor U₀ U₁ C codec h (classOf C U₀ (IFun.constant W a)) =
      classOf C U₁ (IFun.constant W a) := rfl

theorem factor_elementary (codec : RKCodec W r) (h : RKLaw (r:=r) U₀ U₁)
    (uc : UChoice U₁) (z : M) {n : Nat} (φ : Formula n)
    (env : Fin n → IFun W) :
    realize (ultraMem C U₁) φ (fun i => quotientFactor U₀ U₁ C codec h (classOf C U₀ (env i))) ↔
      realize (ultraMem C U₀) φ (fun i => classOf C U₀ (env i)) := by
  change realize (ultraMem C U₁) φ (fun i => classOf C U₁ (precompose codec (env i))) ↔ _
  rw [los C U₁ uc z,los C U₀ (choice_of_rk U₀ U₁ codec h uc) z]
  exact (h _ (C.separation φ env)).symm

#print axioms choice_of_rk
#print axioms factor_elementary
end KaragilaYuan.InternalLos.Spector
