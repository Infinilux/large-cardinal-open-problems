import KYPortableLiteralFactorSlices

/-! The actual union/split order factor of the internally coded Easton
pool, with exact low and high pieces. No initial rank or external
well-foundedness of the source relation is used. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge
open PortableCohen
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem tuple_side {low : Bool} {κ p a n i δ b : A}
    (hP : SideOnly R M low κ p) (hx : R (tuple R M a n i δ b) p) :
    Side R low κ a := by
  obtain ⟨s,y,ex,hs⟩ := hP _ hx
  have es : a=s := (pair_inj R M ex).1
  exact es.symm ▸ hs

theorem side_agrees {κ p q : A} (hP : SideOnly R M true κ p) (hQ : SideOnly R M false κ q) :
    Agrees R M p q :=
  fun _ _ _ _ _ _ h h' => ((tuple_side R M hQ h') (tuple_side R M hP h)).elim

theorem side_union_order_iff {κ p q u v : A}
    (hp : SideOnly R M true κ p) (hq : SideOnly R M false κ q)
    (hu : SideOnly R M true κ u) (hv : SideOnly R M false κ v) :
    sub R (union R M p q) (union R M u v) ↔ sub R p u ∧ sub R q v := by
  constructor
  · intro h
    constructor
    · intro x hx
      rcases (mem_union R M u v x).1 (h x ((mem_union R M p q x).2 (.inl hx))) with e|e
      · exact e
      · exact (side_disjoint R M hp hv hx e).elim
    · intro x hx
      rcases (mem_union R M u v x).1 (h x ((mem_union R M p q x).2 (.inr hx))) with e|e
      · exact (side_disjoint R M hu hq e hx).elim
      · exact e
  · rintro ⟨h₁,h₂⟩ x hx
    exact (mem_union R M u v x).2 (((mem_union R M p q x).1 hx).imp (h₁ x) (h₂ x))

theorem exists_literal_union_factor {κ Q D Ω C Bit Cuts L H : A}
    (P : Pool R M Q D Ω C Bit Cuts) (merge : CompatibleMerge R M Q)
    (hL : SidePool R M true κ Q L) (hH : SidePool R M false κ Q H) :
    ∃ F : ({p : A // R p L} × {t : A // R t H}) ≃ {q : A // R q Q},
      (∀ p t, (F (p,t)).val=union R M p.val t.val) ∧
      ∀ p t p' t', sub R (F (p,t)).val (F (p',t')).val ↔
        sub R p.val p'.val ∧ sub R t.val t'.val := by
  let f : ({p : A // R p L} × {t : A // R t H}) → {q : A // R q Q} := fun s =>
    let hP := (hL s.1.val).1 s.1.property
    let hQ := (hH s.2.val).1 s.2.property
    ⟨union R M s.1.val s.2.val,merge _ _ hP.1 hQ.1 (side_agrees R M hP.2 hQ.2)⟩
  have ord (s t : {p : A // R p L} × {r : A // R r H}) :
      sub R (f s).val (f t).val ↔ sub R s.1.val t.1.val ∧ sub R s.2.val t.2.val :=
    side_union_order_iff R M ((hL _).1 s.1.property).2 ((hH _).1 s.2.property).2
      ((hL _).1 t.1.property).2 ((hH _).1 t.2.property).2
  have hInj : Function.Injective f := by
    intro s t eq
    have h₁ : sub R (f s).val (f t).val := by rw [eq]; exact fun _ hx => hx
    have h₂ : sub R (f t).val (f s).val := by rw [eq]; exact fun _ hx => hx
    obtain ⟨l₁,r₁⟩ := (ord s t).1 h₁
    obtain ⟨l₂,r₂⟩ := (ord t s).1 h₂
    exact Prod.ext (Subtype.ext (ext R M _ _ (fun x => ⟨l₁ x,l₂ x⟩)))
      (Subtype.ext (ext R M _ _ (fun x => ⟨r₁ x,r₂ x⟩)))
  have hSur : Function.Surjective f := by
    intro p
    obtain ⟨l,h,hl,hh,eq⟩ := split_pool_condition R M P hL hH p.property
    exact ⟨(⟨l,hl⟩,⟨h,hh⟩),Subtype.ext eq.symm⟩
  exact ⟨Equiv.ofBijective f ⟨hInj,hSur⟩,fun _ _ => rfl,fun a b c d => ord (a,b) (c,d)⟩

theorem exists_actual_lowHigh {Q D Ω C Bit Cuts : A} (κ : A)
    (P : Pool R M Q D Ω C Bit Cuts) (merge : CompatibleMerge R M Q) :
    ∃ L H, SidePool R M true κ Q L ∧ SidePool R M false κ Q H ∧
      ∃ F : ({p : A // R p L} × {t : A // R t H}) ≃ {q : A // R q Q},
        (∀ p t, (F (p,t)).val=union R M p.val t.val) ∧
        (∀ p t p' t', sub R (F (p,t)).val (F (p',t')).val ↔
          sub R p.val p'.val ∧ sub R t.val t'.val) ∧
        ∀ t, R t H → ∀ x, R x t → ∃ a n i δ b, x=tuple R M a n i δ b ∧ ¬R a κ := by
  obtain ⟨L,hL⟩ := exists_sidePool R M true κ Q
  obtain ⟨H,hH⟩ := exists_sidePool R M false κ Q
  obtain ⟨F,eq,ord⟩ := exists_literal_union_factor R M P merge hL hH
  refine ⟨L,H,hL,hH,F,eq,ord,fun t ht x hx => ?_⟩
  obtain ⟨ht',hs⟩ := (hH t).1 ht
  obtain ⟨a,n,i,δ,b,ex,_⟩ := ((P t).1 ht').valid x hx
  exact ⟨a,n,i,δ,b,ex,tuple_side R M hs (ex ▸ hx)⟩

#print axioms exists_literal_union_factor
#print axioms exists_actual_lowHigh
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
