import KYPortableTailProjection
import KYPortableCheckFaithful

/-! Literal tail slicing sends every target check code to the own source
check code once the actual target maximum projects to the source maximum.
The proof covers all model objects, not just external finite checks. -/

set_option Elab.async false
set_option maxHeartbeats 1600000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundHS
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def CheckTrace (Q L tP tQ a : A) : Prop :=
  ∀ p s, PortableCheck.Check R tQ a p → Slice R M Q L p s → PortableCheck.Check R tP a s

private def traceAt {n : ℕ} (Q L tP tQ a : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ.succ
  Axioms.all (Axioms.all (Axioms.imp
    ((PortableCheck.checkAt (i tQ) (i a) 1).and (sliceAt (i Q) (i L) 1 0))
    (PortableCheck.checkAt (i tP) (i a) 0)))

private theorem realize_traceAt {n : ℕ} (Q L tP tQ a : Fin n) (ρ : Fin n → A) :
    realize R (traceAt Q L tP tQ a) ρ ↔ CheckTrace R M (ρ Q) (ρ L) (ρ tP) (ρ tQ) (ρ a) := by
  simp only [traceAt,CheckTrace,Axioms.realize_all,Axioms.realize_imp,realize,PortableCheck.realize_checkAt R,
    realize_sliceAt R M,and_imp]
  rfl

theorem slice_check (Q L tP tQ a : A)
    (htQ : R tQ Q) (htop : ∀ p, R (pair R M tQ p) L ↔ p=tP) :
    CheckTrace R M Q L tP tQ a := by
  obtain ⟨D,ha,hD⟩ := InternalOmega.exists_transitive_bound R M a
  have hWF : SetWF R D R := by
    intro bad _ hne
    obtain ⟨x,hx,hmin⟩ := (Axioms.realize_axFoundation R).mp (M _ .foundation) bad hne
    exact ⟨x,hx,fun y hy h => hmin y h hy⟩
  apply inductionOn_def R M hWF
    (show InternalZF.Def R (fun x => ¬ CheckTrace R M Q L tP tQ x) from
      ⟨4,.not (traceAt 1 2 3 4 0),![Q,L,tP,tQ],fun x => not_congr (realize_traceAt R M 1 2 3 4 0 _)⟩)
    _ a ha
  intro x hx ih p s hp hs
  obtain ⟨t,ht⟩ := PortableCheck.exists_check R M tP x
  have eq : s=t := by
    apply ext R M
    intro e
    rw [slice_row_exact R M hs,PortableCheck.check_entries R M ht]
    constructor
    · rintro ⟨q,c,l,v,_,hqc,hql,hcv,he⟩
      obtain ⟨rfl,b,hb,hB⟩ := (PortableCheck.check_entry_pair R M hp q c).mp hqc
      obtain rfl := (htop l).mp hql
      exact ⟨b,v,hb,ih b (hD hb hx) hb c v hB hcv,he⟩
    · rintro ⟨b,v,hb,hV,he⟩
      obtain ⟨c,hC⟩ := PortableCheck.exists_check R M tQ b
      obtain ⟨w,hw⟩ := exists_slice R M Q L c
      have eq := PortableCheck.check_unique R M hV (ih b (hD hb hx) hb c w hC hw)
      exact ⟨tQ,c,tP,v,htQ,(PortableCheck.check_entry_pair R M hp tQ c).mpr ⟨rfl,b,hb,hC⟩,
        (htop tP).mpr rfl,eq.symm ▸ hw,he⟩
  exact eq.symm ▸ ht

theorem check_slice_unique (Q L tP tQ a p t : A)
    (htQ : R tQ Q) (htop : ∀ r, R (pair R M tQ r) L ↔ r=tP)
    (hp : PortableCheck.Check R tQ a p) (ht : PortableCheck.Check R tP a t) :
    ∀ s, Slice R M Q L p s ↔ s=t := by
  intro s
  constructor
  · intro h
    exact PortableCheck.check_unique R M (slice_check R M Q L tP tQ a htQ htop p s hp h) ht
  · intro h
    obtain ⟨w,hw⟩ := exists_slice R M Q L p
    have ew := PortableCheck.check_unique R M (slice_check R M Q L tP tQ a htQ htop p w hp hw) ht
    exact h.symm ▸ ew ▸ hw

#print axioms slice_check
#print axioms check_slice_unique

end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

