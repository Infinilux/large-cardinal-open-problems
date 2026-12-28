import KYSyntacticLiteralEastonInverse

set_option Elab.async false
set_option maxHeartbeats 4200000

/-! Raw sparse composition of the actual row codes. Replacement
composes along the union of their literal moved rows, and Separation
drops the rows where the composition is the identity. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "entry" => PortableCohen.tuple R M
local notation "entry_inj" => PortableCohen.tuple_inj R M

def ComposeEntry (g h z₀ x y : A) : Prop :=
  ∃ a n i u j k, x=entry a n i u z₀ ∧ y=entry a n i k z₀ ∧
    RowValue R M g z₀ a n i j ∧ RowValue R M h z₀ a n j k

def composeEntryAt {k} (g h z₀ x y : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ.succ.succ.succ.succ
  let F : Formula (k+6) := (PriorEastonConditions.tupleAt (up x) 5 4 3 2 (up z₀)).and
    ((PriorEastonConditions.tupleAt (up y) 5 4 3 0 (up z₀)).and
      ((PriorEastonRows.rowValueAt (up g) (up z₀) 5 4 3 1).and
        (PriorEastonRows.rowValueAt (up h) (up z₀) 5 4 1 0)))
  .ex (.ex (.ex (.ex (.ex (.ex F)))))

theorem realize_composeEntryAt {k} (g h z₀ x y : Fin k) (ρ : Fin k → A) :
    realize R (composeEntryAt g h z₀ x y) ρ ↔ ComposeEntry R M (ρ g) (ρ h) (ρ z₀) (ρ x) (ρ y) := by
  simp only [composeEntryAt,ComposeEntry,realize,PortableCohen.realize_tupleAt R M,realize_rowValue R M]
  rfl

def MovedEntry (z₀ y : A) : Prop := ∃ a n i j, y=entry a n i j z₀ ∧ i≠j

def movedEntryAt {k} (z₀ y : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ.succ.succ
  .ex (.ex (.ex (.ex ((PriorEastonConditions.tupleAt (up y) 3 2 1 0 (up z₀)).and (.not (.eq 1 0))))))

theorem realize_movedEntryAt {k} (z₀ y : Fin k) (ρ : Fin k → A) :
    realize R (movedEntryAt z₀ y) ρ ↔ MovedEntry R M (ρ z₀) (ρ y) := by
  simp only [movedEntryAt,MovedEntry,realize,PortableCohen.realize_tupleAt R M]
  rfl

def ComposeSet (g h z₀ k : A) : Prop :=
  ∀ y, R y k ↔ MovedEntry R M z₀ y ∧
    ∃ x, R x (union R M g h) ∧ ComposeEntry R M g h z₀ x y

theorem compose_of_entry {g h z₀ a n i u y : A} :
    ComposeEntry R M g h z₀ (entry a n i u z₀) y ↔
      ∃ j k, y=entry a n i k z₀ ∧ RowValue R M g z₀ a n i j ∧ RowValue R M h z₀ a n j k := by
  constructor
  · rintro ⟨a',n',i',u',j,k,e,ey,hG,hH⟩
    obtain ⟨ea,en,ei,eu,_⟩ := entry_inj e
    subst a'; subst n'; subst i'; subst u'
    exact ⟨j,k,ey,hG,hH⟩
  · rintro ⟨j,k,ey,hG,hH⟩
    exact ⟨a,n,i,u,j,k,rfl,ey,hG,hH⟩

theorem compose_to_entry {g h z₀ a n i k x : A} :
    ComposeEntry R M g h z₀ x (entry a n i k z₀) ↔
      ∃ u j, x=entry a n i u z₀ ∧ RowValue R M g z₀ a n i j ∧ RowValue R M h z₀ a n j k := by
  constructor
  · rintro ⟨a',n',i',u,j,k',ex,e,hG,hH⟩
    obtain ⟨ea,en,ei,ek,_⟩ := entry_inj e
    subst a'; subst n'; subst i'; subst k'
    exact ⟨u,j,ex,hG,hH⟩
  · rintro ⟨u,j,ex,hG,hH⟩
    exact ⟨a,n,i,u,j,k,ex,rfl,hG,hH⟩

theorem composed_entry_unique {D Ω C Bit g h z₀ a n i u L : A} (cut : GraphOn R D C)
    (gV : Valid R M g D Ω C Bit) (hV : Valid R M h D Ω C Bit)
    (gRows : RowPerm R M g z₀ a n L) (hRows : RowPerm R M h z₀ a n L)
    (hi : R i L) (hL : Edge R C a L) (y y' : A)
    (hy : ComposeEntry R M g h z₀ (entry a n i u z₀) y)
    (hy' : ComposeEntry R M g h z₀ (entry a n i u z₀) y') : y=y' := by
  obtain ⟨j,k,ey,hj,hk⟩ := (compose_of_entry R M).mp hy
  obtain ⟨j',k',ey',hj',hk'⟩ := (compose_of_entry R M).mp hy'
  have hJ := value_in_cutoff R M gV cut hL hi hj
  have hJ' := value_in_cutoff R M gV cut hL hi hj'
  have e := gRows.single i hi j hJ j' hJ' ⟨hj,hj'⟩
  subst j'
  have eq := hRows.single j hJ k (value_in_cutoff R M hV cut hL hJ hk)
    k' (value_in_cutoff R M hV cut hL hJ hk') ⟨hk,hk'⟩
  exact ey.trans ((congrArg (fun x => entry a n i x z₀) eq).trans ey'.symm)

theorem exists_composeSet {D Ω C Bit g h z₀ : A} (cut : GraphOn R D C)
    (gV : Valid R M g D Ω C Bit) (hV : Valid R M h D Ω C Bit)
    (gR : Rows R M g D Ω C z₀) (hR : Rows R M h D Ω C z₀) :
    ∃ k, ComposeSet R M g h z₀ k := by
  let U := union R M g h
  let φ : Formula 5 := composeEntryAt 2 3 4 1 0
  let ρ : Fin 3 → A := ![g,h,z₀]
  have read (x y : A) := realize_composeEntryAt R M 2 3 4 1 0 (extend y (extend x ρ))
  have bothV (x : A) (hx : R x U) :
      ∃ a n i u, x=entry a n i u z₀ ∧ Key R D Ω C Bit a n i u z₀ := by
    rcases (mem_union R M g h x).mp hx with hx|hx
    · obtain ⟨a,n,i,u,e,_⟩ := gR.moved x hx
      exact ⟨a,n,i,u,e,entry_key R M gV (e ▸ hx)⟩
    · obtain ⟨a,n,i,u,e,_⟩ := hR.moved x hx
      exact ⟨a,n,i,u,e,entry_key R M hV (e ▸ hx)⟩
  obtain ⟨T,hT,_⟩ := PortableCohen.existsUnique_graph_root R M φ ρ U (by
    intro x hx
    obtain ⟨a,n,i,u,rfl,ha,hn,_,L,hL,hi,_⟩ := bothV x hx
    have sg := gR.permutes a ha n hn L hL
    have sh := hR.permutes a ha n hn L hL
    obtain ⟨j,hj,eg⟩ := sg.total i hi
    obtain ⟨k,hk,eh⟩ := sh.total j hj
    have e : ComposeEntry R M g h z₀ (entry a n i u z₀) (entry a n i k z₀) :=
      ⟨a,n,i,u,j,k,rfl,rfl,eg,eh⟩
    exact ⟨_,(read _ _).mpr e,fun y hy => composed_entry_unique R M cut gV hV sg sh hi hL
      y _ ((read _ y).mp hy) e⟩)
  let Df : Def R (MovedEntry R M z₀) :=
    ⟨1,movedEntryAt 1 0,fun _ => z₀,fun y => realize_movedEntryAt R M 1 0 _⟩
  let K := InternalZF.sep R M T Df
  refine ⟨K,fun y => (mem_sep R M T Df y).trans ?_⟩
  exact ((hT y).and Iff.rfl).trans (and_comm.trans (Iff.rfl.and (exists_congr (fun x => Iff.rfl.and (read x y)))))

theorem compose_moved {g h z₀ k a n i j : A} (S : ComposeSet R M g h z₀ k) :
    R (entry a n i j z₀) k ↔ i≠j ∧
      ∃ u t, R (entry a n i u z₀) (union R M g h) ∧
        RowValue R M g z₀ a n i t ∧ RowValue R M h z₀ a n t j := by
  rw [S]
  constructor
  · rintro ⟨⟨a',n',i',j',e,hNe⟩,x,hx,hX⟩
    obtain ⟨ea,en,ei,ej,_⟩ := entry_inj e
    subst a'; subst n'; subst i'; subst j'
    obtain ⟨u,t,ex,hg,hh⟩ := (compose_to_entry R M).mp hX
    exact ⟨hNe,u,t,ex ▸ hx,hg,hh⟩
  · rintro ⟨hNe,u,t,hx,hg,hh⟩
    exact ⟨⟨a,n,i,j,rfl,hNe⟩,_,hx,(compose_to_entry R M).mpr ⟨u,t,rfl,hg,hh⟩⟩

theorem composed_moves_if_nonfixed {g h z₀ k a n i j l : A} (S : ComposeSet R M g h z₀ k)
    (hg : RowValue R M g z₀ a n i j) (hh : RowValue R M h z₀ a n j l) (hNe : i≠l) :
    R (entry a n i l z₀) k := by
  rcases hg with s|⟨e,hn⟩
  · exact (compose_moved R M S).mpr ⟨hNe,j,j,(mem_union R M g h _).mpr (.inl s),.inl s,hh⟩
  · rcases hh with t|⟨e',hn'⟩
    · exact (compose_moved R M S).mpr ⟨hNe,l,j,
        (mem_union R M g h _).mpr (.inr (e.symm ▸ t)),.inr ⟨e,hn⟩,.inl t⟩
    · exact (hNe (e.trans e')).elim

theorem compose_rowValue {D Ω C Bit g h z₀ k a n L i l : A} (S : ComposeSet R M g h z₀ k)
    (cut : GraphOn R D C) (gV : Valid R M g D Ω C Bit) (hV : Valid R M h D Ω C Bit)
    (gRow : RowPerm R M g z₀ a n L) (hRow : RowPerm R M h z₀ a n L)
    (hL : Edge R C a L) (hi : R i L) (hl : R l L) :
    RowValue R M k z₀ a n i l ↔
      ∃ j, R j L ∧ RowValue R M g z₀ a n i j ∧ RowValue R M h z₀ a n j l := by
  constructor
  · rintro (h|⟨e,h⟩)
    · obtain ⟨_,_,j,_,hg,hh⟩ := (compose_moved R M S).mp h
      exact ⟨j,value_in_cutoff R M gV cut hL hi hg,hg,hh⟩
    · subst l
      obtain ⟨j,hj,hg⟩ := gRow.total i hi
      obtain ⟨l,hl,hh⟩ := hRow.total j hj
      have e : i=l := by
        by_contra hn
        exact h ⟨l,composed_moves_if_nonfixed R M S hg hh hn⟩
      exact ⟨j,hj,hg,e.symm ▸ hh⟩
  · rintro ⟨j,hj,hg,hh⟩
    by_cases e : i=l
    · subst l
      refine .inr ⟨rfl,fun ⟨d,hd⟩ => ?_⟩
      obtain ⟨hNe,_,j',_,hg',hh'⟩ := (compose_moved R M S).mp hd
      have hj' := value_in_cutoff R M gV cut hL hi hg'
      have e := gRow.single i hi j hj j' hj' ⟨hg,hg'⟩
      have e₂ : RowValue R M h z₀ a n j d := e.symm ▸ hh'
      have hdL := value_in_cutoff R M hV cut hL hj e₂
      exact hNe (hRow.single j hj i hi d hdL ⟨hh,e₂⟩)
    · exact .inl (composed_moves_if_nonfixed R M S hg hh e)

#print axioms exists_composeSet
#print axioms compose_rowValue
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
