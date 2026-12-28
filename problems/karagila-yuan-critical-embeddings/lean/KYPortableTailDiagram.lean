import KYPortableCheckFormation

/-! A literal internal tail projection for arbitrary membership models.
A tail projection is supplied as a model-owned relation on condition
codes. The graph of recursively sliced name codes is not supplied. -/

set_option Elab.async false
set_option maxHeartbeats 1700000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Entry (Q L G a e : A) : Prop :=
  ∃ q b p s, R q Q ∧ R (pair R M q b) a ∧ R (pair R M q p) L ∧
    R (pair R M b s) G ∧ e=pair R M p s

def entryAt {n : ℕ} (Q L G a e : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ.succ.succ.succ
  .ex (.ex (.ex (.ex ((Formula.mem 3 (i Q)).and
    ((pairMemAt (i a) 3 2).and ((pairMemAt (i L) 3 1).and
      ((pairMemAt (i G) 2 0).and (pairAt (i e) 1 0))))))))

theorem realize_entryAt {n : ℕ} (Q L G a e : Fin n) (ρ : Fin n → A) :
    realize R (entryAt Q L G a e) ρ ↔ Entry R M (ρ Q) (ρ L) (ρ G) (ρ a) (ρ e) := by
  simp only [entryAt,Entry,realize,realize_pairMemAt_any R M,realize_pairAt_any R M]
  rfl

def Output (Q L G a s : A) : Prop := ∀ e, R e s ↔ Entry R M Q L G a e

def outputAt {n : ℕ} (Q L G a s : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 s.succ) (entryAt Q.succ L.succ G.succ a.succ 0))

theorem realize_outputAt {n : ℕ} (Q L G a s : Fin n) (ρ : Fin n → A) :
    realize R (outputAt Q L G a s) ρ ↔ Output R M (ρ Q) (ρ L) (ρ G) (ρ a) (ρ s) := by
  simp only [outputAt,Output,Axioms.realize_all,Axioms.realize_equiv,realize,realize_entryAt R M]
  rfl

structure Chart (Q L D G : A) : Prop where
  closed : ChildClosed R M Q D
  total : ∀ a, R a D → ∃ s, R (pair R M a s) G
  shape : ∀ e, R e G → ∃ a s, R a D ∧ e=pair R M a s
  rows : ∀ a s, R (pair R M a s) G → Output R M Q L G a s

def chartAt {n : ℕ} (Q L D G : Fin n) : Formula n :=
  (childClosedAt D Q).and
  ((Axioms.all (Axioms.imp (.mem 0 D.succ) (.ex (pairMemAt G.succ.succ 1 0)))).and
  ((Axioms.all (Axioms.imp (.mem 0 G.succ)
    (.ex (.ex ((Formula.mem 1 D.succ.succ.succ).and (pairAt 2 1 0)))))).and
  (Axioms.all (Axioms.all (Axioms.imp (pairMemAt G.succ.succ 1 0)
    (outputAt Q.succ.succ L.succ.succ G.succ.succ 1 0))))))

theorem realize_chartAt {n : ℕ} (Q L D G : Fin n) (ρ : Fin n → A) :
    realize R (chartAt Q L D G) ρ ↔ Chart R M (ρ Q) (ρ L) (ρ D) (ρ G) := by
  simp only [chartAt,Axioms.realize_all,Axioms.realize_imp,realize_childClosedAt_any R M,
    realize,realize_pairMemAt_any R M,realize_pairAt_any R M,realize_outputAt R M]
  constructor
  · rintro ⟨hc,ht,hs,hr⟩
    exact ⟨hc,ht,hs,hr⟩
  · rintro ⟨hc,ht,hs,hr⟩
    exact ⟨hc,ht,hs,hr⟩

def Slice (Q L a s : A) : Prop :=
  ∃ D G, Chart R M Q L D G ∧ R a D ∧ R (pair R M a s) G

def sliceAt {n : ℕ} (Q L a s : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ.succ
  .ex (.ex ((chartAt (i Q) (i L) 1 0).and ((Formula.mem (i a) 1).and (pairMemAt 0 (i a) (i s)))))

theorem realize_sliceAt {n : ℕ} (Q L a s : Fin n) (ρ : Fin n → A) :
    realize R (sliceAt Q L a s) ρ ↔ Slice R M (ρ Q) (ρ L) (ρ a) (ρ s) := by
  simp only [sliceAt,Slice,realize,realize_chartAt R M,realize_pairMemAt_any R M]
  rfl

theorem chart_domain {Q L D G a s : A} (C : Chart R M Q L D G)
    (h : R (pair R M a s) G) : R a D := by
  obtain ⟨b,t,hb,e⟩ := C.shape _ h
  exact (pair_inj R M e).1.symm ▸ hb

private def agreeAt {n : ℕ} (a G J : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ.succ
  Axioms.all (Axioms.all (Axioms.imp
    ((pairMemAt (i G) (i a) 1).and (pairMemAt (i J) (i a) 0)) (.eq 1 0)))

private theorem realize_agree {n : ℕ} (a G J : Fin n) (ρ : Fin n → A) :
    realize R (agreeAt a G J) ρ ↔ ∀ s t, R (pair R M (ρ a) s) (ρ G) →
      R (pair R M (ρ a) t) (ρ J) → s=t := by
  simp only [agreeAt,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairMemAt_any R M,and_imp]
  rfl

/-- All local charts agree at any common argument. Foundation is applied
only to a definable subset of an actual ground set. -/
theorem charts_agree {Q L D E G J : A} (C : Chart R M Q L D G) (C' : Chart R M Q L E J) :
    ∀ a s t, R (pair R M a s) G → R (pair R M a t) J → s=t := by
  have h : ∀ a, R a D → ∀ s t, R (pair R M a s) G → R (pair R M a t) J → s=t := by
    apply inductionOn_def R M (child_setWF R M Q D)
      (show InternalZF.Def R (fun a => ¬ ∀ s t, R (pair R M a s) G → R (pair R M a t) J → s=t) from
        ⟨2,.not (agreeAt 0 1 2),![G,J],fun a => not_congr (realize_agree R M 0 1 2 _)⟩)
    intro a ha ih s t hs ht
    have haE := chart_domain R M C' ht
    apply ext R M
    intro e
    rw [C.rows a s hs e,C'.rows a t ht e]
    constructor
    · rintro ⟨q,b,p,v,hq,hqa,hqp,hbv,he⟩
      have hc : child R M Q b a := ⟨q,hq,hqa⟩
      obtain ⟨w,hw⟩ := C'.total b (C'.closed a haE b hc)
      have eq := ih b (C.closed a ha b hc) hc v w hbv hw
      exact ⟨q,b,p,w,hq,hqa,hqp,hw,eq ▸ he⟩
    · rintro ⟨q,b,p,w,hq,hqa,hqp,hbw,he⟩
      have hc : child R M Q b a := ⟨q,hq,hqa⟩
      have hd := C.closed a ha b hc
      obtain ⟨v,hv⟩ := C.total b hd
      have eq := ih b hd hc v w hv hbw
      exact ⟨q,b,p,v,hq,hqa,hqp,hv,eq.symm ▸ he⟩
  exact fun a s t hs ht => h a (chart_domain R M C hs) s t hs ht

theorem slice_unique {Q L a s t : A} (hs : Slice R M Q L a s) (ht : Slice R M Q L a t) : s=t := by
  obtain ⟨D,G,C,_,h⟩ := hs
  obtain ⟨E,J,C',_,h'⟩ := ht
  exact charts_agree R M C C' a s t h h'

theorem slice_child {Q L a s b : A} (hs : Slice R M Q L a s) (hc : child R M Q b a) :
    ∃ v, Slice R M Q L b v := by
  obtain ⟨D,G,C,ha,_⟩ := hs
  have hb := C.closed a ha b hc
  obtain ⟨v,hv⟩ := C.total b hb
  exact ⟨v,D,G,C,hb,hv⟩

theorem second_mem_doubleUnion {x y T : A} (h : R (pair R M x y) T) :
    R y (sUnion R M (sUnion R M T)) :=
  (mem_sUnion R M _ _).mpr ⟨upair R M x y,
    (mem_sUnion R M _ _).mpr ⟨pair R M x y,h,(mem_upair R M _ _ _).mpr (.inr rfl)⟩,
    (mem_upair R M _ _ _).mpr (.inr rfl)⟩

/-- A single recursive row exists by Separation inside the product of
two actual coordinate bounds. No functionality of the label projection
is needed even for this construction. -/
theorem exists_output (Q L G a : A) : ∃ s, Output R M Q L G a s := by
  let W := product R M (sUnion R M (sUnion R M L)) (sUnion R M (sUnion R M G))
  let test : InternalZF.Def R (Entry R M Q L G a) :=
    ⟨4,entryAt 1 2 3 4 0,![Q,L,G,a],fun x => realize_entryAt R M 1 2 3 4 0 _⟩
  let s := InternalZF.sep R M W test
  refine ⟨s,fun e => (mem_sep R M W test e).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨q,b,p,v,_,_,hl,hg,rfl⟩ := h
  exact (pair_mem_product R M _ _ _ _).mpr
    ⟨second_mem_doubleUnion R M hl,second_mem_doubleUnion R M hg⟩

#print axioms charts_agree
#print axioms exists_output

end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

