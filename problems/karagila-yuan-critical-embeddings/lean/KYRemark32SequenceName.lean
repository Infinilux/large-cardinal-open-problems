import KYPortableBucketSequence

/-! A model-owned table of names yields a genuine symmetric graph name
once its entries have a common support. Neither the domain nor its
enumeration is required to be externally standard. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableMove PortableCheck PortableSlice
open PortableCohen (existsUnique_graph_root)
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def SequenceItem (top L n w : A) : Prop :=
  ∃ c b, Check R top n c ∧ R (pair R M n b) L ∧ w=pair R M top (pairName R M top c b)

def sequenceItemAt {m} (top L n w : Fin m) : Formula m :=
  let u (i : Fin m) := i.succ.succ.succ
  .ex (.ex (.ex ((checkAt (u top) (u n) 2).and
    ((pairMemAt (u L) (u n) 1).and
      ((pairNameAt (u top) 2 1 0).and (pairAt (u w) (u top) 0))))))

theorem realize_sequenceItemAt {m} (top L n w : Fin m) (ρ : Fin m → A) :
    realize R (sequenceItemAt top L n w) ρ ↔ SequenceItem R M (ρ top) (ρ L) (ρ n) (ρ w) := by
  simp only [sequenceItemAt,SequenceItem,realize_checkAt R,realize_pairMemAt_any R M,
    realize_pairNameAt R M,realize_pairAt_any R M,realize]
  exact ⟨fun ⟨c,b,p,hc,hb,ep,ew⟩ => ⟨c,b,hc,hb,ew.trans (congrArg (pair R M (ρ top)) ep)⟩,
    fun ⟨c,b,hc,hb,ew⟩ => ⟨c,b,_,hc,hb,rfl,ew⟩⟩

def SequenceRoot (top L μ s : A) : Prop :=
  ∀ w, R w s ↔ ∃ n, R n μ ∧ SequenceItem R M top L n w

theorem exists_sequenceRoot {top L μ : A}
    (hL : ∀ n, R n μ → ∃! b, R (pair R M n b) L) :
    ∃! s, SequenceRoot R M top L μ s := by
  let φ : Formula 4 := sequenceItemAt 2 3 1 0
  let ρ : Fin 2 → A := ![top,L]
  have read (n w : A) : realize R φ (extend w (extend n ρ)) ↔ SequenceItem R M top L n w :=
    realize_sequenceItemAt R M 2 3 1 0 (extend w (extend n ρ))
  have unique (n : A) (hn : R n μ) : ∃! w, realize R φ (extend w (extend n ρ)) := by
    obtain ⟨c,hc,hcu⟩ := existsUnique_check R M top n
    obtain ⟨b,hb,hbu⟩ := hL n hn
    refine ⟨_,(read n _).2 ⟨c,b,hc,hb,rfl⟩,?_⟩
    intro w hw
    obtain ⟨c',b',hc',hb',he⟩ := (read n w).1 hw
    exact he.trans (congrArg (pair R M top) (congrArg₂ (pairName R M top) (hcu c' hc') (hbu b' hb')))
  obtain ⟨s,hs,_⟩ := existsUnique_graph_root R M φ ρ μ unique
  have hex (w : A) : R w s ↔ ∃ n, R n μ ∧ SequenceItem R M top L n w :=
    (hs w).trans (exists_congr (fun n => Iff.rfl.and (read n w)))
  exact ⟨s,hex,fun s' hs' => ext R M s' s (fun w => (hs' w).trans (hex w).symm)⟩

theorem sequenceRoot_entry {top L μ s : A} (h : SequenceRoot R M top L μ s) (p y : A) :
    R (pair R M p y) s ↔ p=top ∧
      ∃ n c b, R n μ ∧ Check R top n c ∧ R (pair R M n b) L ∧ y=pairName R M top c b := by
  rw [h]
  constructor
  · rintro ⟨n,hn,c,b,hc,hb,he⟩
    obtain ⟨ep,ey⟩ := pair_inj R M he
    exact ⟨ep,n,c,b,hn,hc,hb,ey⟩
  · rintro ⟨rfl,n,c,b,hn,hc,hb,ey⟩
    exact ⟨n,hn,c,b,hc,hb,congrArg (pair R M p) ey⟩

theorem sequenceRoot_closedHS {Q G I Inc Act z top L μ s i : A}
    (ht : R top Q) (hf : ∀ g, R g G → CondMove R M Act g top top)
    (hm : MeetSupports R M G I Inc) (hi : R i I)
    (h : SequenceRoot R M top L μ s)
    (hHS : ∀ n b, R n μ → R (pair R M n b) L → ClosedHS R M b Q G I Inc Act z)
    (hFix : ∀ g, R g G → R (pair R M i g) Inc →
      ∀ n b, R n μ → R (pair R M n b) L → Moves R M Q Act g z b b) :
    ClosedHS R M s Q G I Inc Act z := by
  have fixed (g : A) (hg : R g G) (hig : R (pair R M i g) Inc) :
      Moves R M Q Act g z s s := by
    apply (moves_iff_steps R M Q Act g z s s).2
    have one (p y : A) (he : R (pair R M p y) s) :
        CondMove R M Act g p p ∧ Moves R M Q Act g z y y := by
      obtain ⟨ep,n,c,b,hn,hc,hb,ey⟩ := (sequenceRoot_entry R M h p y).1 he
      subst p
      subst y
      exact ⟨hf g hg,pairName_move R M ht (hf g hg)
        (check_moves R M (z:=z) hc ht (hf g hg)) (hFix g hg hig n b hn hb)⟩
    constructor
    · intro p y hp he
      exact ⟨p,y,hp,he,(one p y he).1,(one p y he).2⟩
    · intro p y hp he
      exact ⟨p,y,hp,he,(one p y he).1,(one p y he).2⟩
  apply closedHS_of_local_children R M
  · apply localOK_of_rows R M
    · intro w hw
      obtain ⟨n,_,c,b,_,_,e⟩ := (h w).1 hw
      exact ⟨top,ht,pairName R M top c b,e⟩
    · exact ⟨i,hi,fixed⟩
  · rintro y ⟨p,_,hy⟩
    obtain ⟨_,n,c,b,hn,hc,hb,rfl⟩ := (sequenceRoot_entry R M h p y).1 hy
    have hC : ClosedHS R M c Q G I Inc Act z := check_closedHS R M hc ht hi hf
    have hB := hHS n b hn hb
    have op {x y : A} (hx : ClosedHS R M x Q G I Inc Act z) (hy : ClosedHS R M y Q G I Inc Act z) :
        ClosedHS R M (doubleName R M top x y) Q G I Inc Act z :=
      doubleName_closedHS R M ht hf hm hx hy
    exact op (op hC hC) (op hC hB)

#print axioms exists_sequenceRoot
#print axioms sequenceRoot_closedHS
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
