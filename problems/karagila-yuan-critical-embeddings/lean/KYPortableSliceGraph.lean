import KYPortableSlicePairs

/-! The image graph of a root name from an owned bounded slice table.
No unnamed family of objects is treated as an internal set: the only
formation of the image root uses one actual Replacement instance. -/

set_option Elab.async false
set_option maxHeartbeats 1700000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableSlice

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundHS GroundDischarge
open KYForcingNames.Atomic (GenericOver)

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Row (t L entry out : A) : Prop :=
  ∃ p a b, entry=pair R M p a ∧ R (pair R M a b) L ∧ out=pair R M p (pairName R M t a b)

def rowFormula : Formula 4 :=
  .ex (.ex (.ex (.ex ((pairAt 5 3 2).and ((pairMemAt 7 2 1).and
    ((pairNameAt 6 2 1 0).and (pairAt 4 3 0)))))))

theorem realize_rowFormula (t L e x : A) :
    realize R rowFormula (![x,e,t,L] : Fin 4 → A) ↔ Row R M t L e x := by
  simp only [rowFormula,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,realize_pairNameAt R M]
  change (∃ p a b c, e=pair R M p a ∧ R (pair R M a b) L ∧
    c=pairName R M t a b ∧ x=pair R M p c) ↔ Row R M t L e x
  constructor
  · rintro ⟨p,a,b,_,he,hb,rfl,hx⟩
    exact ⟨p,a,b,he,hb,hx⟩
  · rintro ⟨p,a,b,he,hb,hx⟩
    exact ⟨p,a,b,pairName R M t a b,he,hb,rfl,hx⟩

/-- The owned code table gives one actual sliced code for each immediate
child of the domain root. The entries of the table are ordinary model
objects; no W-coded restriction graph is among these inputs. -/
structure OwnedTable (Q d L : A) : Prop where
  labelled : ∀ e, R e d → ∃ p, R p Q ∧ ∃ a, e=pair R M p a
  total : ∀ p a, R (pair R M p a) d → ∃! b, R (pair R M a b) L

def Rows (t d L w : A) : Prop :=
  ∀ x, R x w ↔ ∃ p a b, R (pair R M p a) d ∧ R (pair R M a b) L ∧
    x=pair R M p (pairName R M t a b)

theorem exists_slice_root (Q t d L : A) (tab : OwnedTable R M Q d L) :
    ∃ w, Rows R M t d L w := by
  let ρ : Fin 2 → A := ![t,L]
  have hRep := (ZFSyntax.realize_axReplacement R rowFormula ρ).mp
    ((ZFSyntax.realize_allClose R (ZFSyntax.axReplacement rowFormula)).mp
      (M _ (.replacement rowFormula)) ρ)
  obtain ⟨w,hw⟩ := hRep d (fun e he => by
    obtain ⟨p,_,a,hea⟩ := tab.labelled e he
    obtain ⟨b,hb,huni⟩ := tab.total p a (hea ▸ he)
    let x := pair R M p (pairName R M t a b)
    refine ⟨x,(realize_rowFormula R M t L e x).mpr ⟨p,a,b,hea,hb,rfl⟩,?_⟩
    intro y hy
    obtain ⟨p',a',b',he',hb',hY⟩ := (realize_rowFormula R M t L e y).mp hy
    obtain ⟨rfl,rfl⟩ := pair_inj R M (he'.symm.trans hea)
    obtain rfl := huni b' hb'
    exact hY)
  refine ⟨w,fun x => (hw x).trans ?_⟩
  constructor
  · rintro ⟨e,he,hx⟩
    obtain ⟨p,a,b,rfl,hb,hx⟩ := (realize_rowFormula R M t L e x).mp hx
    exact ⟨p,a,b,he,hb,hx⟩
  · rintro ⟨p,a,b,he,hb,hx⟩
    exact ⟨pair R M p a,he,(realize_rowFormula R M t L _ x).mpr ⟨p,a,b,rfl,hb,hx⟩⟩

theorem edge_rows {t d L w : A} (rows : Rows R M t d L w) (p y : A) :
    R (pair R M p y) w ↔ ∃ a b, R (pair R M p a) d ∧ R (pair R M a b) L ∧ y=pairName R M t a b := by
  rw [rows]
  constructor
  · rintro ⟨p',a,b,ha,hb,he⟩
    obtain ⟨rfl,he'⟩ := pair_inj R M he
    exact ⟨a,b,ha,hb,he'⟩
  · rintro ⟨a,b,ha,hb,he⟩
    exact ⟨p,a,b,ha,hb,congrArg (pair R M p) he⟩

theorem labelled_entry {Q d L : A} (tab : OwnedTable R M Q d L) {p a : A}
    (ha : R (pair R M p a) d) : R p Q := by
  obtain ⟨q,hq,b,e⟩ := tab.labelled _ ha
  exact (pair_inj R M e).1.symm ▸ hq

def EquivariantRows (Q Act z d L g : A) : Prop :=
  ∀ p p' a a' b b', R (pair R M p a) d → R (pair R M p' a') d →
    R (pair R M a b) L → R (pair R M a' b') L →
    PortableMove.Moves R M Q Act g z a a' → PortableMove.Moves R M Q Act g z b b'

theorem slice_root_moves {Q t Act z d L w g : A}
    (ht : R t Q) (htop : PortableMove.CondMove R M Act g t t)
    (tab : OwnedTable R M Q d L) (rows : Rows R M t d L w)
    (hm : PortableMove.Moves R M Q Act g z d d) (hEq : EquivariantRows R M Q Act z d L g) :
    PortableMove.Moves R M Q Act g z w w := by
  have root := (PortableMove.moves_iff_steps R M Q Act g z d d).mp hm
  apply (PortableMove.moves_iff_steps R M Q Act g z w w).mpr
  constructor
  · intro p y hp hy
    obtain ⟨a,b,ha,hb,rfl⟩ := (edge_rows R M rows p y).mp hy
    obtain ⟨q,a',hq,ha',hmP,hmA⟩ := root.1 p a hp ha
    obtain ⟨b',hb',_⟩ := tab.total q a' ha'
    exact ⟨q,pairName R M t a' b',hq,(edge_rows R M rows _ _).mpr ⟨a',b',ha',hb',rfl⟩,
      hmP,pairName_move R M ht htop hmA (hEq p q a a' b b' ha ha' hb hb' hmA)⟩
  · intro q y hq hy
    obtain ⟨a',b',ha',hb',rfl⟩ := (edge_rows R M rows q y).mp hy
    obtain ⟨p,a,hp,ha,hmP,hmA⟩ := root.2 q a' hq ha'
    obtain ⟨b,hb,_⟩ := tab.total p a ha
    exact ⟨p,pairName R M t a b,hp,(edge_rows R M rows _ _).mpr ⟨a,b,ha,hb,rfl⟩,
      hmP,pairName_move R M ht htop hmA (hEq p q a a' b b' ha ha' hb hb' hmA)⟩

theorem slice_root_closedHS {Q G I C Act z t d L w : A}
    (ht : R t Q) (hf : ∀ g, R g G → PortableMove.CondMove R M Act g t t)
    (hs : MeetSupports R M G I C)
    (tab : OwnedTable R M Q d L) (rows : Rows R M t d L w)
    (hd : ClosedHS R M d Q G I C Act z)
    (hSlice : ∀ p a b, R (pair R M p a) d → R (pair R M a b) L → ClosedHS R M b Q G I C Act z)
    (hEq : ∀ g, R g G → EquivariantRows R M Q Act z d L g) :
    ClosedHS R M w Q G I C Act z := by
  have dOK := ((closedHS_iff_every_internal_descendant R M d Q G I C Act z).mp hd d (fun _ h _ => h)).2
  obtain ⟨i,hi,hi'⟩ := (PortableMove.uniformSym_exact R M d Q G I C Act z).mp dOK
  apply closedHS_of_local_children R M
  · refine localOK_of_rows R M (fun x hx => ?_) ⟨i,hi,fun g hg hgi => ?_⟩
    · obtain ⟨p,a,b,ha,_,he⟩ := (rows x).mp hx
      exact ⟨p,labelled_entry R M tab ha,pairName R M t a b,he⟩
    · exact slice_root_moves R M ht (hf g hg) tab rows (hi' g hg hgi) (hEq g hg)
  · rintro y ⟨p,hp,hY⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := (edge_rows R M rows p y).mp hY
    have ha' := closedHS_child R M hd ⟨p,hp,ha⟩
    have hb' := hSlice p a b ha hb
    exact doubleName_closedHS R M ht hf hs
      (doubleName_closedHS R M ht hf hs ha' ha') (doubleName_closedHS R M ht hf hs ha' hb')

#print axioms exists_slice_root
#print axioms slice_root_closedHS

end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableSlice

