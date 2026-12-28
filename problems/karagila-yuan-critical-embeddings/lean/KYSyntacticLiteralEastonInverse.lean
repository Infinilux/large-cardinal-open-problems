import KYSyntacticLiteralEastonActionTable

set_option Elab.async false
set_option maxHeartbeats 4600000

/-! The literal inverse permutation is the internally owned graph
obtained by swapping the row and destination coordinates. It still
belongs to the actual Easton pool and reverses condition action. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableMove
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "entry" => PortableCohen.tuple R M
local notation "entry_inj" => PortableCohen.tuple_inj R M

def Flip (x y : A) : Prop := ∃ a n i j b, x=entry a n i j b ∧ y=entry a n j i b

def flipAt {k} (x y : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ.succ.succ.succ
  .ex (.ex (.ex (.ex (.ex ((PriorEastonConditions.tupleAt (up x) 4 3 2 1 0).and
    (PriorEastonConditions.tupleAt (up y) 4 3 1 2 0))))))

theorem realize_flipAt {k} (x y : Fin k) (ρ : Fin k → A) :
    realize R (flipAt x y) ρ ↔ Flip R M (ρ x) (ρ y) := by
  simp only [flipAt,Flip,realize,PortableCohen.realize_tupleAt R M]
  rfl

theorem flip_symm {x y : A} (h : Flip R M x y) : Flip R M y x := by
  obtain ⟨a,n,i,j,b,hx,hy⟩ := h
  exact ⟨a,n,j,i,b,hy,hx⟩

theorem flip_unique {x y z : A} (hy : Flip R M x y) (hz : Flip R M x z) : y=z := by
  obtain ⟨a,n,i,j,b,ex,ey⟩ := hy
  obtain ⟨a',n',i',j',b',ex',ez⟩ := hz
  obtain ⟨ea,en,ei,ej,eb⟩ := entry_inj (ex.symm.trans ex')
  subst a'; subst n'; subst i'; subst j'; subst b'
  exact ey.trans ez.symm

def FlipSet (g h : A) : Prop := ∀ y, R y h ↔ ∃ x, R x g ∧ Flip R M x y

theorem exists_flipSet {g z₀ : A} (hg : MovedOnly R M g z₀) :
    ∃ h, FlipSet R M g h := by
  obtain ⟨h,hh,_⟩ := PortableCohen.existsUnique_graph_root R M (flipAt 1 0) Fin.elim0 g (by
    intro x hx
    obtain ⟨a,n,i,j,b,hn⟩ := hg x hx
    have hF : Flip R M x (entry a n j i z₀) := ⟨a,n,i,j,z₀,b,rfl⟩
    have read := fun y => realize_flipAt R M 1 0 (extend y (extend x Fin.elim0))
    exact ⟨_,(read _).mpr hF,fun y hy => flip_unique R M ((read y).mp hy) hF⟩)
  exact ⟨h,fun y => (hh y).trans (exists_congr (fun x =>
    Iff.rfl.and (realize_flipAt R M 1 0 (extend y (extend x Fin.elim0)))))⟩

theorem flipped_entry {g h : A} (hG : FlipSet R M g h) (a n i j b : A) :
    R (entry a n i j b) h ↔ R (entry a n j i b) g := by
  rw [hG]
  constructor
  · rintro ⟨x,hx,a',n',j',i',b',ex,ey⟩
    obtain ⟨ea,en,ei,ej,eb⟩ := entry_inj ey
    subst a'; subst n'; subst i'; subst j'; subst b'
    exact ex ▸ hx
  · intro h
    exact ⟨_,h,a,n,j,i,b,rfl,rfl⟩

theorem flipSet_symmetric {g h z₀ : A} (hG : FlipSet R M g h) (hg : MovedOnly R M g z₀) :
    FlipSet R M h g := by
  intro x
  constructor
  · intro hx
    obtain ⟨a,n,i,j,e,_⟩ := hg x hx
    exact ⟨entry a n j i z₀,(flipped_entry R M hG a n j i z₀).mpr (e ▸ hx),a,n,j,i,z₀,rfl,e⟩
  · rintro ⟨y,hy,f⟩
    obtain ⟨x',hx',f'⟩ := (hG y).mp hy
    exact flip_unique R M (flip_symm R M f') f ▸ hx'

theorem flipSet_condition {D Ω C Bit Cuts g h z₀ : A} (hG : Condition R M g D Ω C Bit Cuts)
    (hg : MovedOnly R M g z₀) (F : FlipSet R M g h) : Condition R M h D Ω C Bit Cuts := by
  have fixedBit (a n i j b : A) (hb : R (entry a n i j b) h) : b=z₀ := by
    obtain ⟨a',n',j',i',e,_⟩ := hg _ ((flipped_entry R M F a n i j b).mp hb)
    exact (entry_inj e).2.2.2.2
  refine ⟨?_,fun a n i j b b' e e' => (fixedBit a n i j b e).trans (fixedBit a n i j b' e').symm,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,a,n,i,j,b,ex,ey⟩ := (F y).mp hy
    obtain ⟨ha,hn,hb,L,hL,hi,hj⟩ := entry_key R M hG.valid (ex ▸ hx)
    exact ⟨a,n,j,i,b,ey,ha,hn,hb,L,hL,hj,hi⟩
  · intro δ hδ
    obtain ⟨β,hβ,hB⟩ := hG.support δ hδ
    refine ⟨β,hβ,fun a ha hA hAct => hB a ha hA ?_⟩
    obtain ⟨u,hu⟩ := hAct
    obtain ⟨x,hx,a',n,i,j,b,ex,ey⟩ := (F _).mp hu
    exact ⟨_,(pair_inj R M ey).1.symm ▸ (ex ▸ hx)⟩
  · intro a ha
    obtain ⟨L,E,J,β,hβ,hL,hE,hJ⟩ := hG.small a ha
    obtain ⟨E',hE'⟩ := exists_coordinateSlice R M h a
    let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and (flipAt 0 1)))
    have hφ : Def R (fun t => ∃ y x, t=pair R M y x ∧ Flip R M x y) :=
      ⟨0,φ,Fin.elim0,fun t => by simp only [φ,realize,realize_pairAt_any R M,realize_flipAt R M];rfl⟩
    obtain ⟨H,hH,hEnt⟩ := owned_graph_trace R M E' E (fun y x => Flip R M x y) hφ
    have hI : CodedInjection R M E' E H := by
      refine CodedInjection.of_trace R M hH hEnt ?_
        (fun y x x' _ _ _ hy hy' => flip_unique R M (flip_symm R M hy) (flip_symm R M hy'))
        (fun y y' x _ _ _ hy hy' => flip_unique R M hy hy')
      intro y hy
      obtain ⟨hyH,t,ey⟩ := (hE' y).mp hy
      obtain ⟨x,hx,hF⟩ := (F y).mp hyH
      obtain ⟨s,n,i,j,b,ex,ey'⟩ := hF
      have e : a=s := (pair_inj R M (ey.symm.trans ey')).1
      exact ⟨x,(hE x).mpr ⟨hx,pair R M n (pair R M i (pair R M j b)),ex.trans (congrArg (fun s => entry s n i j b) e.symm)⟩,s,n,i,j,b,ex,ey'⟩
    obtain ⟨J',hJ'⟩ := coded_compose R M hI hJ
    exact ⟨L,E',J',β,hβ,hL,hE',hJ'⟩

theorem flipped_rowValue {D Ω C Bit g h z₀ a n L i j : A} (hC : GraphOn R D C)
    (hGV : Valid R M g D Ω C Bit) (S : RowPerm R M g z₀ a n L) (hL : Edge R C a L)
    (hi : R i L) (hj : R j L) (F : FlipSet R M g h) :
    RowValue R M h z₀ a n i j ↔ RowValue R M g z₀ a n j i := by
  constructor
  · rintro (h|⟨e,h⟩)
    · exact .inl ((flipped_entry R M F a n i j z₀).mp h)
    · subst j
      obtain ⟨u,_,hU⟩ := S.onto i hi
      rcases hU with hU|⟨eU,hn⟩
      · exact (h ⟨u,(flipped_entry R M F a n i u z₀).mpr hU⟩).elim
      · exact .inr ⟨rfl,fun nx => hn (eU.symm ▸ nx)⟩
  · rintro (h|⟨e,h⟩)
    · exact .inl ((flipped_entry R M F a n i j z₀).mpr h)
    · subst j
      refine .inr ⟨rfl,fun ⟨u,hu⟩ => ?_⟩
      have huG := (flipped_entry R M F a n i u z₀).mp hu
      obtain ⟨_,_,_,L',hL',huL,_⟩ := entry_key R M hGV huG
      have huL : R u L := hC.functional a L' L hL' hL ▸ huL
      have eu := S.one i hi u huL i hi ⟨.inl huG,.inr ⟨rfl,h⟩⟩
      exact h ⟨i,eu ▸ huG⟩

theorem flipped_rows {D Ω C Bit g h z₀ : A} (hC : GraphOn R D C)
    (hGV : Valid R M g D Ω C Bit) (G : Rows R M g D Ω C z₀) (F : FlipSet R M g h) :
    Rows R M h D Ω C z₀ := by
  refine ⟨?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,a,n,i,j,b,ex,ey⟩ := (F y).mp hy
    obtain ⟨s,k,i',j',ef,hNe⟩ := G.moved x hx
    obtain ⟨es,ek,ei,ej,eb⟩ := entry_inj (ex.symm.trans ef)
    subst s; subst k; subst i'; subst j'; subst b
    exact ⟨a,n,j,i,ey,hNe.symm⟩
  · intro a ha n hn L hL
    let S := G.permutes a ha n hn L hL
    have read (i j : A) (hi : R i L) (hj : R j L) := flipped_rowValue R M hC hGV S hL hi hj F
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      obtain ⟨j,hj,e⟩ := S.onto i hi
      exact ⟨j,hj,(read i j hi hj).mpr e⟩
    · intro j hj
      obtain ⟨i,hi,e⟩ := S.total j hj
      exact ⟨i,hi,(read i j hi hj).mpr e⟩
    · intro i hi j hj d hd h
      exact S.one i hi j hj d hd ⟨(read i j hi hj).mp h.1,(read i d hi hd).mp h.2⟩
    · intro j hj i hi d hd h
      exact S.single j hj i hi d hd ⟨(read i j hi hj).mp h.1,(read d j hd hj).mp h.2⟩

theorem flip_reverses_image {D Ω C Bit g h z₀ p q : A} (hC : GraphOn R D C)
    (gV : Valid R M g D Ω C Bit) (hV : Valid R M h D Ω C Bit)
    (gRows : Rows R M g D Ω C z₀) (hRows : Rows R M h D Ω C z₀)
    (hP : Valid R M p D Ω C Bit) (hQ : Valid R M q D Ω C Bit)
    (F : FlipSet R M g h) (I : ConditionImage R M g z₀ p q) :
    ConditionImage R M h z₀ q p := by
  have reverse (x y : A) (hx : R x p) (hM : Move R M g z₀ x y) : Move R M h z₀ y x := by
    obtain ⟨a,n,i,δ,b,rfl,ha,hn,_,L,hL,hi,_⟩ := hP x hx
    obtain ⟨j,rfl,hRow⟩ := (move_entry R M).mp hM
    have hj := value_in_cutoff R M gV hC hL hi hRow
    exact (move_entry R M).mpr ⟨i,rfl,(flipped_rowValue R M hC gV
      (gRows.permutes a ha n hn L hL) hL hj hi F).mpr hRow⟩
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := move_total R M gRows hP x hx
    exact ⟨y,(I y).mpr ⟨x,hx,hy⟩,reverse x y hx hy⟩
  · rintro ⟨y,hy,hM⟩
    obtain ⟨x',hx',hM'⟩ := (I y).mp hy
    have eq := move_unique R M hC hRows hV hQ y x' x hy (reverse x' y hx' hM') hM
    exact eq ▸ hx'

theorem literal_exists_action_inverse_exact {Q D Ω C Bit Cuts G Act z₀ : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (T : ActionTable R M Act G Q z₀) (hC : GraphOn R D C) (g : A) (hg : R g G) :
    ∃ h, R h G ∧ FlipSet R M g h ∧ ConditionInverse R M Q Act g h := by
  obtain ⟨hp,hRows⟩ := (S g).mp hg
  have gCond := (P g).mp hp
  obtain ⟨h,fh⟩ := exists_flipSet R M hRows.moved
  have hCond := flipSet_condition R M gCond hRows.moved fh
  have hRows' := flipped_rows R M hC gCond.valid hRows fh
  have hh := (S _).mpr ⟨(P _).mpr hCond,hRows'⟩
  refine ⟨h,hh,fh,fun p q hp hq => ?_⟩
  constructor
  · intro H
    exact (T h q p).mpr ⟨hh,hq,hp,flip_reverses_image R M hC gCond.valid hCond.valid hRows hRows'
      ((P p).mp hp).valid ((P q).mp hq).valid fh ((T g p q).mp H).2.2.2⟩
  · intro H
    exact (T g p q).mpr ⟨hg,hp,hq,flip_reverses_image R M hC hCond.valid gCond.valid hRows' hRows
      ((P q).mp hq).valid ((P p).mp hp).valid (flipSet_symmetric R M fh hRows.moved) ((T h q p).mp H).2.2.2⟩

theorem literal_exists_action_inverse {Q D Ω C Bit Cuts G Act z₀ : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (T : ActionTable R M Act G Q z₀) (hC : GraphOn R D C) (g : A) (hg : R g G) :
    ∃ h, R h G ∧ ConditionInverse R M Q Act g h := by
  obtain ⟨h,hh,_,hi⟩ := literal_exists_action_inverse_exact R M P S T hC g hg
  exact ⟨h,hh,hi⟩

#print axioms literal_exists_action_inverse_exact
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
