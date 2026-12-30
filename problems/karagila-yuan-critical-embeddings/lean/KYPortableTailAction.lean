import KYPortableTailCompose

/-! Commutation between arbitrary-model tail slicing and actual moves
of names. Only the literal condition-level diagonal compatibility
is a premise. Name-level equivariance and output well-labelledness
are derived by internal Foundation. -/

set_option Elab.async false
set_option maxHeartbeats 1850000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundHS GroundNameAction CanonicalDecoder
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def TypedProjection (Q P L : A) : Prop :=
  ∀ q p, R q Q → R (pair R M q p) L → R p P

def DiagonalProjection (Q _P L ActT ActS h g : A) : Prop :=
  ∀ q q', R q Q → R q' Q → PortableMove.CondMove R M ActT h q q' →
    (∀ p, R (pair R M q p) L → ∃ p', R (pair R M q' p') L ∧ PortableMove.CondMove R M ActS g p p') ∧
    (∀ p', R (pair R M q' p') L → ∃ p, R (pair R M q p) L ∧ PortableMove.CondMove R M ActS g p p')

def CommutesAt (Q P L ActT ActS h g z a : A) : Prop :=
  ∀ b s t, PortableMove.Moves R M Q ActT h z a b →
    Slice R M Q L a s → Slice R M Q L b t → PortableMove.Moves R M P ActS g z s t

private def commuteAt {n : ℕ} (Q P L ActT ActS h g z a : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ.succ.succ
  Axioms.all (Axioms.all (Axioms.all (Axioms.imp
    ((moveQueryAt (i a) 2 (i Q) (i ActT) (i h) (i z)).and
      ((sliceAt (i Q) (i L) (i a) 1).and (sliceAt (i Q) (i L) 2 0)))
    (moveQueryAt 1 0 (i P) (i ActS) (i g) (i z)))))

private theorem realize_commuteAt {n : ℕ} (Q P L ActT ActS h g z a : Fin n) (ρ : Fin n → A) :
    realize R (commuteAt Q P L ActT ActS h g z a) ρ ↔
      CommutesAt R M (ρ Q) (ρ P) (ρ L) (ρ ActT) (ρ ActS) (ρ h) (ρ g) (ρ z) (ρ a) := by
  simp only [commuteAt,CommutesAt,Axioms.realize_all,Axioms.realize_imp,realize,
    PortableMove.realize_moveQuery R M,realize_sliceAt R M,and_imp]
  rfl

theorem slice_move_commutes (Q P L ActT ActS h g z a : A)
    (typed : TypedProjection R M Q P L) (diag : DiagonalProjection R M Q P L ActT ActS h g) :
    CommutesAt R M Q P L ActT ActS h g z a := by
  obtain ⟨D,hD,ha,_⟩ := childCover_of_ZF R M Q a a
  apply inductionOn_def R M (child_setWF R M Q D)
    (show InternalZF.Def R (fun x => ¬ CommutesAt R M Q P L ActT ActS h g z x) from
      ⟨8,.not (commuteAt 1 2 3 4 5 6 7 8 0),![Q,P,L,ActT,ActS,h,g,z],
        fun x => not_congr (realize_commuteAt R M 1 2 3 4 5 6 7 8 0 _)⟩) _ a ha
  intro x hx ih b s t hm hs ht
  have steps := (PortableMove.moves_iff_steps R M Q ActT h z x b).mp hm
  apply (PortableMove.moves_iff_steps R M P ActS g z s t).mpr
  constructor
  · intro p v _ hv
    obtain ⟨q,c,p',u,hq,hqc,hLp,hS,he⟩ := (slice_row_exact R M hs _).mp hv
    obtain ⟨ep,ev⟩ := pair_inj R M he
    subst p'
    subst u
    obtain ⟨q',c',hq',hqc',hMove,hMoves⟩ := steps.1 q c hq hqc
    obtain ⟨r,hr,hHead⟩ := (diag q q' hq hq' hMove).1 p hLp
    obtain ⟨w,hw⟩ := exists_slice R M Q L c'
    have hC : child R M Q c x := ⟨q,hq,hqc⟩
    exact ⟨r,w,typed q' r hq' hr,(slice_row_exact R M ht _).mpr ⟨q',c',r,w,hq',hqc',hr,hw,rfl⟩,
      hHead,ih c (hD x hx c hC) hC c' v w hMoves hS hw⟩
  · intro r w _ hw
    obtain ⟨q',c',r',w',hq',hqc',hLr,hT,he⟩ := (slice_row_exact R M ht _).mp hw
    obtain ⟨ep,ew⟩ := pair_inj R M he
    subst r'
    subst w'
    obtain ⟨q,c,hq,hqc,hMove,hMoves⟩ := steps.2 q' c' hq' hqc'
    obtain ⟨p,hp,hHead⟩ := (diag q q' hq hq' hMove).2 r hLr
    obtain ⟨v,hv⟩ := exists_slice R M Q L c
    have hC : child R M Q c x := ⟨q,hq,hqc⟩
    exact ⟨p,v,typed q p hq hp,(slice_row_exact R M hs _).mpr ⟨q,c,p,v,hq,hqc,hp,hv,rfl⟩,
      hHead,ih c (hD x hx c hC) hC c' v w hMoves hv hT⟩

private def properSliceAt {n : ℕ} (Q P L a : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (sliceAt Q.succ L.succ a.succ 0) (decodesAt 0 P.succ))

private theorem realize_properSliceAt {n : ℕ} (Q P L a : Fin n) (ρ : Fin n → A) :
    realize R (properSliceAt Q P L a) ρ ↔
      ∀ s, Slice R M (ρ Q) (ρ L) (ρ a) s → PortableMove.Proper R M (ρ P) s := by
  simp only [properSliceAt,Axioms.realize_all,Axioms.realize_imp,realize_sliceAt R M,
    PortableMove.realize_proper R M]
  rfl

theorem slice_proper (Q P L a : A) (typed : TypedProjection R M Q P L) :
    ∀ s, Slice R M Q L a s → PortableMove.Proper R M P s := by
  obtain ⟨D,hD,ha,_⟩ := childCover_of_ZF R M Q a a
  apply inductionOn_def R M (child_setWF R M Q D)
    (show InternalZF.Def R (fun x => ¬ ∀ s, Slice R M Q L x s → PortableMove.Proper R M P s) from
      ⟨3,.not (properSliceAt 1 2 3 0),![Q,P,L],
        fun x => not_congr (realize_properSliceAt R M 1 2 3 0 _)⟩) _ a ha
  intro x hx ih s hs
  apply PortableMove.proper_of_children R M
  · intro e he
    obtain ⟨q,b,p,v,hq,_,hp,_,he'⟩ := (slice_row_exact R M hs _).mp he
    exact ⟨p,v,typed q p hq hp,he'⟩
  · rintro b ⟨p,_,hpb⟩
    obtain ⟨q,c,r,v,hq,hqc,_,hV,hE⟩ := (slice_row_exact R M hs _).mp hpb
    have hChild : child R M Q c x := ⟨q,hq,hqc⟩
    exact (pair_inj R M hE).2.symm ▸ ih c (hD x hx c hChild) hChild v hV

/-- Every target support has a source support whose acting conditions
lift diagonally on the surviving product conditions. -/
def SupportProjection (Q P L GT IT CT ActT GS IS CS ActS : A) : Prop :=
  ∀ i, R i IT → ∃ k, R k IS ∧ ∀ g, R g GS → R (pair R M k g) CS →
    ∃ h, R h GT ∧ R (pair R M i h) CT ∧ DiagonalProjection R M Q P L ActT ActS h g

private def hsSliceAt {n : ℕ} (Q P L GT IT CT ActT GS IS CS ActS z a : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ
  Axioms.imp (admittedHSAt a Q GT IT CT ActT z)
    (Axioms.all (Axioms.imp (sliceAt (i Q) (i L) (i a) 0)
      (admittedHSAt 0 (i P) (i GS) (i IS) (i CS) (i ActS) (i z))))

private theorem realize_hsSliceAt {n : ℕ} (Q P L GT IT CT ActT GS IS CS ActS z a : Fin n) (ρ : Fin n → A) :
    realize R (hsSliceAt Q P L GT IT CT ActT GS IS CS ActS z a) ρ ↔
      (ClosedHS R M (ρ a) (ρ Q) (ρ GT) (ρ IT) (ρ CT) (ρ ActT) (ρ z) →
        ∀ s, Slice R M (ρ Q) (ρ L) (ρ a) s →
          ClosedHS R M s (ρ P) (ρ GS) (ρ IS) (ρ CS) (ρ ActS) (ρ z)) := by
  simp only [hsSliceAt,Axioms.realize_all,Axioms.realize_imp,realize_admittedHSAt_any R M,realize_sliceAt R M]
  rfl

theorem slice_closedHS (Q P L GT IT CT ActT GS IS CS ActS z a : A)
    (typed : TypedProjection R M Q P L)
    (sup : SupportProjection R M Q P L GT IT CT ActT GS IS CS ActS) :
    ClosedHS R M a Q GT IT CT ActT z → ∀ s, Slice R M Q L a s →
      ClosedHS R M s P GS IS CS ActS z := by
  obtain ⟨D,hD,ha,_⟩ := childCover_of_ZF R M Q a a
  apply inductionOn_def R M (child_setWF R M Q D)
    (show InternalZF.Def R (fun x => ¬ (ClosedHS R M x Q GT IT CT ActT z →
      ∀ s, Slice R M Q L x s → ClosedHS R M s P GS IS CS ActS z)) from
      ⟨12,.not (hsSliceAt 1 2 3 4 5 6 7 8 9 10 11 12 0),![Q,P,L,GT,IT,CT,ActT,GS,IS,CS,ActS,z],
        fun x => not_congr (realize_hsSliceAt R M 1 2 3 4 5 6 7 8 9 10 11 12 0 _)⟩) _ a ha
  intro x hx ih hX s hs
  have hXlocal := ((closedHS_iff_every_internal_descendant R M x Q GT IT CT ActT z).mp hX x (fun _ h _ => h)).2
  obtain ⟨i,hi,hXsym⟩ := (PortableMove.uniformSym_exact R M x Q GT IT CT ActT z).mp hXlocal
  obtain ⟨k,hk,hKS⟩ := sup i hi
  have localRows (e : A) (he : R e s) : ∃ p, R p P ∧ ∃ b, e=pair R M p b := by
    obtain ⟨p,b,hp,hea⟩ := PortableMove.proper_label R M (slice_proper R M Q P L x typed s hs) e he
    exact ⟨p,hp,b,hea⟩
  apply PortableSlice.closedHS_of_local_children R M
  · refine PortableSlice.localOK_of_rows R M localRows ⟨k,hk,fun g hg hCG => ?_⟩
    obtain ⟨h,hg',hCI,hDiag⟩ := hKS g hg hCG
    exact slice_move_commutes R M Q P L ActT ActS h g z x typed hDiag
      x s s (hXsym h hg' hCI) hs hs
  · rintro b ⟨p,_,hpb⟩
    obtain ⟨q,c,r,v,hq,hqc,_,hV,he⟩ := (slice_row_exact R M hs _).mp hpb
    have hChild : child R M Q c x := ⟨q,hq,hqc⟩
    exact (pair_inj R M he).2.symm ▸
      ih c (hD x hx c hChild) hChild (closedHS_child R M hX hChild) v hV

#print axioms slice_closedHS
#print axioms slice_move_commutes
#print axioms slice_proper

end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

