import KYPortableCohenSelector

set_option Elab.async false
set_option maxHeartbeats 2600000

/-! Actual two-indexed Cohen family from §4, using the source's whole
internal ω and its own stage-to-cutoff graph. The witness uses actual
Replacement twice, before the symmetric model is formed. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableCheck
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

include M in
theorem existsUnique_graph_root {k : ℕ} (φ : Formula (k+2)) (ρ : Fin k → A) (D : A)
    (total : ∀ key, R key D → ∃! val, realize R φ (extend val (extend key ρ))) :
    ∃! t, ∀ z, R z t ↔ ∃ key, R key D ∧ realize R φ (extend z (extend key ρ)) := by
  obtain ⟨t,ht⟩ := (ZFSyntax.realize_axReplacement R φ ρ).mp
    ((ZFSyntax.realize_allClose R _).mp (M _ (.replacement φ)) ρ) D total
  exact ⟨t,ht,fun u hu => ext R M u t (fun z => (hu z).trans (ht z).symm)⟩

def LocalFamilyItem (Q L top a one n w : A) : Prop :=
  ∃ b c, Check R top n b ∧ BlockName R M Q L top a n one c ∧
    w=pair R M top (PortableSlice.pairName R M top b c)

def localFamilyItemAt {k} (Q L top a one n w : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ.succ
  let body : Formula (k+3) := (checkAt (up top) (up n) 2).and
    ((blockNameAt (up Q) (up L) (up top) (up a) (up n) (up one) 1).and
      ((PortableSlice.pairNameAt (up top) 2 1 0).and (pairAt (up w) (up top) 0)))
  .ex (.ex (.ex body))

theorem realize_localFamilyItemAt {k} (Q L top a one n w : Fin k) (ρ : Fin k → A) :
    realize R (localFamilyItemAt Q L top a one n w) ρ ↔
      LocalFamilyItem R M (ρ Q) (ρ L) (ρ top) (ρ a) (ρ one) (ρ n) (ρ w) := by
  simp only [localFamilyItemAt,LocalFamilyItem,realize,realize_checkAt R,realize_blockNameAt R M,
    PortableSlice.realize_pairNameAt R M,realize_pairAt_any R M]
  constructor
  · rintro ⟨b,c,x,hb,hc,ex,ew⟩
    exact ⟨b,c,hb,hc,ew.trans (congrArg (pair R M (ρ top)) ex)⟩
  · rintro ⟨b,c,hb,hc,e⟩
    exact ⟨b,c,_,hb,hc,rfl,e⟩

def LocalFamilyName (Q L top a one Ω t : A) : Prop :=
  ∀ w, R w t ↔ ∃ n, R n Ω ∧ LocalFamilyItem R M Q L top a one n w

def localFamilyNameAt {k} (Q L top a one Ω t : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ
  Axioms.all (Axioms.equiv (Formula.mem 0 t.succ)
    (.ex ((Formula.mem 0 (up Ω)).and
      (localFamilyItemAt (up Q) (up L) (up top) (up a) (up one) 0 1))))

theorem realize_localFamilyNameAt {k} (Q L top a one Ω t : Fin k) (ρ : Fin k → A) :
    realize R (localFamilyNameAt Q L top a one Ω t) ρ ↔
      LocalFamilyName R M (ρ Q) (ρ L) (ρ top) (ρ a) (ρ one) (ρ Ω) (ρ t) := by
  simp only [localFamilyNameAt,LocalFamilyName,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_localFamilyItemAt R M]
  rfl

theorem existsUnique_localFamilyName (Q L top a one Ω : A) :
    ∃! t, LocalFamilyName R M Q L top a one Ω t := by
  let φ : Formula 7 := localFamilyItemAt 2 3 4 5 6 1 0
  let σ : Fin 5 → A := ![Q,L,top,a,one]
  have read (n w : A) : realize R φ (extend w (extend n σ)) ↔
      LocalFamilyItem R M Q L top a one n w :=
    realize_localFamilyItemAt R M 2 3 4 5 6 1 0 _
  obtain ⟨t,ht,_⟩ := existsUnique_graph_root R M φ σ Ω (by
    intro n _
    obtain ⟨b,hb,hbU⟩ := existsUnique_check R M top n
    obtain ⟨c,hc,hcU⟩ := existsUnique_blockName R M Q L top a n one
    refine ⟨_,(read n _).mpr ⟨b,c,hb,hc,rfl⟩,?_⟩
    intro w hw
    obtain ⟨b',c',hb',hc',he⟩ := (read n w).mp hw
    exact he.trans (congrArg (pair R M top)
      (congrArg₂ (PortableSlice.pairName R M top) (hbU _ hb') (hcU _ hc'))))
  have h (w : A) : R w t ↔ ∃ n, R n Ω ∧ LocalFamilyItem R M Q L top a one n w :=
    (ht w).trans (exists_congr (fun n => Iff.rfl.and (read n w)))
  exact ⟨t,h,fun u hu => ext R M u t (fun w => (hu w).trans (h w).symm)⟩

theorem localFamily_entry {Q L top a one Ω t : A} (h : LocalFamilyName R M Q L top a one Ω t)
    (p y : A) :
    R (pair R M p y) t ↔ p=top ∧ ∃ n b c, R n Ω ∧ Check R top n b ∧
      BlockName R M Q L top a n one c ∧ y=PortableSlice.pairName R M top b c := by
  rw [h]
  constructor
  · rintro ⟨n,hn,b,c,hb,hc,e⟩
    obtain ⟨ep,ey⟩ := pair_inj R M e
    exact ⟨ep,n,b,c,hn,hb,hc,ey⟩
  · rintro ⟨ep,n,b,c,hn,hb,hc,ey⟩
    subst p
    exact ⟨n,hn,b,c,hb,hc,congrArg (pair R M top) ey⟩

def GlobalFamilyItem (Q C top one Ω a w : A) : Prop :=
  ∃ L b c, Edge R C a L ∧ Check R top a b ∧ LocalFamilyName R M Q L top a one Ω c ∧
    w=pair R M top (PortableSlice.pairName R M top b c)

def globalFamilyItemAt {k} (Q C top one Ω a w : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ.succ.succ
  let body : Formula (k+4) := (pairMemAt (up C) (up a) 3).and
    ((checkAt (up top) (up a) 2).and
      ((localFamilyNameAt (up Q) 3 (up top) (up a) (up one) (up Ω) 1).and
        ((PortableSlice.pairNameAt (up top) 2 1 0).and (pairAt (up w) (up top) 0))))
  .ex (.ex (.ex (.ex body)))

theorem realize_globalFamilyItemAt {k} (Q C top one Ω a w : Fin k) (ρ : Fin k → A) :
    realize R (globalFamilyItemAt Q C top one Ω a w) ρ ↔
      GlobalFamilyItem R M (ρ Q) (ρ C) (ρ top) (ρ one) (ρ Ω) (ρ a) (ρ w) := by
  simp only [globalFamilyItemAt,GlobalFamilyItem,realize,realize_edge,realize_checkAt R,realize_localFamilyNameAt R M,
    PortableSlice.realize_pairNameAt R M,realize_pairAt_any R M]
  constructor
  · rintro ⟨L,b,c,p,hL,hb,hc,ep,ew⟩
    exact ⟨L,b,c,hL,hb,hc,ew.trans (congrArg (pair R M (ρ top)) ep)⟩
  · rintro ⟨L,b,c,hL,hb,hc,e⟩
    exact ⟨L,b,c,_,hL,hb,hc,rfl,e⟩

def GlobalFamilyName (Q C D top one Ω t : A) : Prop :=
  ∀ w, R w t ↔ ∃ a, R a D ∧ GlobalFamilyItem R M Q C top one Ω a w

def globalFamilyNameAt {k} (Q C D top one Ω t : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ
  Axioms.all (Axioms.equiv (Formula.mem 0 t.succ)
    (.ex ((Formula.mem 0 (up D)).and
      (globalFamilyItemAt (up Q) (up C) (up top) (up one) (up Ω) 0 1))))

theorem realize_globalFamilyNameAt {k} (Q C D top one Ω t : Fin k) (ρ : Fin k → A) :
    realize R (globalFamilyNameAt Q C D top one Ω t) ρ ↔
      GlobalFamilyName R M (ρ Q) (ρ C) (ρ D) (ρ top) (ρ one) (ρ Ω) (ρ t) := by
  simp only [globalFamilyNameAt,GlobalFamilyName,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_globalFamilyItemAt R M]
  rfl

theorem existsUnique_globalFamilyName (Q C D top one Ω : A) (cutoff : GraphOn R D C) :
    ∃! t, GlobalFamilyName R M Q C D top one Ω t := by
  let φ : Formula 7 := globalFamilyItemAt 2 3 4 5 6 1 0
  let σ : Fin 5 → A := ![Q,C,top,one,Ω]
  have read (a w : A) : realize R φ (extend w (extend a σ)) ↔
      GlobalFamilyItem R M Q C top one Ω a w :=
    realize_globalFamilyItemAt R M 2 3 4 5 6 1 0 _
  obtain ⟨t,ht,_⟩ := existsUnique_graph_root R M φ σ D (by
    intro a ha
    obtain ⟨L,hL⟩ := cutoff.total a ha
    obtain ⟨b,hb,hbU⟩ := existsUnique_check R M top a
    obtain ⟨c,hc,hcU⟩ := existsUnique_localFamilyName R M Q L top a one Ω
    refine ⟨_,(read a _).mpr ⟨L,b,c,hL,hb,hc,rfl⟩,?_⟩
    intro w hw
    obtain ⟨L',b',c',hL',hb',hc',he⟩ := (read a w).mp hw
    have hEq := cutoff.functional a L' L hL' hL
    exact he.trans (congrArg (pair R M top)
      (congrArg₂ (PortableSlice.pairName R M top) (hbU _ hb') (hcU _ (hEq ▸ hc')))))
  have h (w : A) : R w t ↔ ∃ a, R a D ∧ GlobalFamilyItem R M Q C top one Ω a w :=
    (ht w).trans (exists_congr (fun a => Iff.rfl.and (read a w)))
  exact ⟨t,h,fun u hu => ext R M u t (fun w => (hu w).trans (h w).symm)⟩

theorem globalFamily_entry {Q C D top one Ω t : A} (h : GlobalFamilyName R M Q C D top one Ω t)
    (p y : A) :
    R (pair R M p y) t ↔ p=top ∧ ∃ a L b c, R a D ∧ Edge R C a L ∧ Check R top a b ∧
      LocalFamilyName R M Q L top a one Ω c ∧ y=PortableSlice.pairName R M top b c := by
  rw [h]
  constructor
  · rintro ⟨a,ha,L,b,c,hL,hb,hc,e⟩
    obtain ⟨ep,ey⟩ := pair_inj R M e
    exact ⟨ep,a,L,b,c,ha,hL,hb,hc,ey⟩
  · rintro ⟨ep,a,L,b,c,ha,hL,hb,hc,ey⟩
    subst p
    exact ⟨a,ha,L,b,c,hL,hb,hc,congrArg (pair R M top) ey⟩

#print axioms existsUnique_globalFamilyName
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
