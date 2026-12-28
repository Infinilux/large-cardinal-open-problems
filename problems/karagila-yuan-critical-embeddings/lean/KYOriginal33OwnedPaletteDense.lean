import KYOriginal33DensePalette

/-! The palette is enforced at each ground input by an actual owned dense
set of conditions.  Incompatibility handles conditions outside the cone. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.Palette
open InternalLos KYGroundModel ZFSyntax GroundHS GroundDischarge
open KYGroundModel.UltrapowerSentence (boundedEx)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "E" => InternalSeed.Edge R M

def Compatible (Q p q : A) : Prop := ∃ w, R w Q ∧ sub R p w ∧ sub R q w

def compatibleAt {n} (Q p q : Fin n) : Formula n :=
  boundedEx Q ((subAt p.succ 0).and (subAt q.succ 0))

theorem realize_compatibleAt {n} (Q p q : Fin n) (ρ : Fin n → A) :
    realize R (compatibleAt Q p q) ρ ↔ Compatible R (ρ Q) (ρ p) (ρ q) := by
  simp only [compatibleAt,Compatible,realize_model_boundedEx R,realize,realize_subAt R]
  rfl

def InPalette (G P p i : A) : Prop :=
  ∃ k y, E G (pair R M p i) y ∧ E P k y

def inPaletteAt {n} (G P p i : Fin n) : Formula n :=
  .ex (.ex ((requestAt G.succ.succ p.succ.succ i.succ.succ 0).and
    (pairMemAt P.succ.succ 1 0)))

theorem realize_inPaletteAt {n} (G P p i : Fin n) (ρ : Fin n → A) :
    realize R (inPaletteAt G P p i) ρ ↔ InPalette R M (ρ G) (ρ P) (ρ p) (ρ i) := by
  simp only [inPaletteAt,InPalette,realize,realize_requestAt R M,realize_pairMemAt_any R M,
    InternalSeed.Edge]
  rfl

theorem exists_owned_palette_dense {H T Q G P h₀ s₀ i : A}
    (h₀H : R h₀ H) (hs₀ : R s₀ T)
    (f : ({h : A // R h H} × {s : A // R s T}) ≃ {q : A // R q Q})
    (literal : ∀ h s, (f (h,s)).val=union R M h.val s.val)
    (orders : ∀ p t p' t', sub R (f (p,t)).val (f (p',t')).val ↔
      sub R p.val p'.val ∧ sub R t.val t'.val)
    (mono : ∀ p q y, R p Q → R q Q → sub R p q →
      E G (pair R M p i) y → E G (pair R M q i) y)
    (respond : ∀ h, R h H → sub R h₀ h →
      ∃ r s y k, R r H ∧ R s T ∧ sub R h r ∧ sub R s s₀ ∧
        E G (pair R M (union R M r s) i) y ∧ E P k y) :
    ∃ D, CodedDenseSubset R Q D ∧
      ∀ p, R p D → Compatible R Q p (f (⟨h₀,h₀H⟩,⟨s₀,hs₀⟩)).val →
        InPalette R M G P p i := by
  let h' : {h : A // R h H} := ⟨h₀,h₀H⟩
  let s' : {s : A // R s T} := ⟨s₀,hs₀⟩
  let root := f (h',s')
  let ψ : Def R (fun p => ¬ Compatible R Q p root.val ∨ InPalette R M G P p i) :=
    ⟨5,Axioms.disj (.not (compatibleAt 1 0 2)) (inPaletteAt 3 4 0 5),
      ![Q,root.val,G,P,i],fun p => by
      simp only [Axioms.realize_disj,realize,realize_compatibleAt R,realize_inPaletteAt R M]
      rfl⟩
  obtain ⟨D,hD⟩ := sepExists R M Q ψ
  refine ⟨D,⟨fun p hp => ((hD _).1 hp).1,?_⟩,
    fun p hp h => (((hD _).1 hp).2).resolve_left (fun h' => h' h)⟩
  intro p hp
  by_cases h : Compatible R Q p root.val
  · obtain ⟨u,hu,hpu,hRu⟩ := h
    let uu : {q : A // R q Q} := ⟨u,hu⟩
    let hU := (f.symm uu).1
    let sU := (f.symm uu).2
    have eU : (f (hU,sU)).val=u := congrArg Subtype.val (f.apply_symm_apply uu)
    have subs : sub R h₀ hU.val ∧ sub R s₀ sU.val := (orders h' s' hU sU).1 (eU.symm ▸ hRu)
    obtain ⟨r,s,y,k,hr,hs,hhr,hsT,hDec,hP⟩ := respond hU.val hU.property subs.1
    let rr : {h : A // R h H} := ⟨r,hr⟩
    let ss : {s : A // R s T} := ⟨s,hs⟩
    let v := f (rr,sU)
    let w := f (rr,ss)
    have hUv : sub R u v.val := eU ▸ (orders hU sU rr sU).2 ⟨hhr,fun _ h => h⟩
    have hWv : sub R w.val v.val :=
      (orders rr ss rr sU).2 ⟨(fun _ h => h),fun x hx => subs.2 x (hsT x hx)⟩
    have hvP : InPalette R M G P v.val i :=
      ⟨k,y,mono _ _ y w.property v.property hWv ((literal rr ss).symm ▸ hDec),hP⟩
    exact ⟨v.val,v.property,(hD _).2 ⟨v.property,.inr hvP⟩,fun x hx => hUv x (hpu x hx)⟩
  · exact ⟨p,hp,(hD _).2 ⟨hp,.inl h⟩,fun _ hp => hp⟩

#print axioms exists_owned_palette_dense
end KaragilaYuan.SyntacticForcingModel.InternalZF.Palette
