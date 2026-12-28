import KYSyntacticLiteralEastonCompose

set_option Elab.async false
set_option maxHeartbeats 4900000

/-! The sparse composite is a legal source condition. Its local-size
map chooses the first code's moved entry when nontrivial, and the
second's otherwise. The graph is obtained by Separation in the model. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "entry" => PortableCohen.tuple R M
local notation "entry_inj" => PortableCohen.tuple_inj R M

def FirstMoves (g z₀ x : A) : Prop :=
  ∃ a n i u j, x=entry a n i u z₀ ∧ R (entry a n i j z₀) g

def firstMovesAt {k} (g z₀ x : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ.succ.succ.succ
  .ex (.ex (.ex (.ex (.ex ((PriorEastonConditions.tupleAt (up x) 4 3 2 1 (up z₀)).and
    (PriorEastonConditions.hasTupleAt (up g) 4 3 2 0 (up z₀)))))))

theorem realize_firstMovesAt {k} (g z₀ x : Fin k) (ρ : Fin k → A) :
    realize R (firstMovesAt g z₀ x) ρ ↔ FirstMoves R M (ρ g) (ρ z₀) (ρ x) := by
  simp only [firstMovesAt,FirstMoves,realize,PortableCohen.realize_tupleAt R M,PortableCohen.realize_hasTupleAt R M]
  rfl

def ChosenOrigin (g h z₀ y x : A) : Prop :=
  ComposeEntry R M g h z₀ x y ∧ (R x g ∨ ¬ FirstMoves R M g z₀ x)

def chosenOriginAt {k} (g h z₀ y x : Fin k) : Formula k :=
  (composeEntryAt g h z₀ x y).and (Axioms.disj (Formula.mem x g) (.not (firstMovesAt g z₀ x)))

theorem realize_chosenOriginAt {k} (g h z₀ y x : Fin k) (ρ : Fin k → A) :
    realize R (chosenOriginAt g h z₀ y x) ρ ↔
      ChosenOrigin R M (ρ g) (ρ h) (ρ z₀) (ρ y) (ρ x) := by
  simp only [chosenOriginAt,ChosenOrigin,realize,Axioms.realize_disj,
    realize_composeEntryAt R M,realize_firstMovesAt R M]

theorem choose_origin {g h z₀ y : A}
    (hex : ∃ x, R x (union R M g h) ∧ ComposeEntry R M g h z₀ x y) :
    ∃ x, R x (union R M g h) ∧ ChosenOrigin R M g h z₀ y x := by
  obtain ⟨x,hx,a,n,i,u,j,k,ex,ey,hg,hh⟩ := hex
  by_cases E : ∃ t, R (entry a n i t z₀) g
  · obtain ⟨t,ht⟩ := E
    exact ⟨_,(mem_union R M g h _).mpr (.inl ht),⟨a,n,i,t,j,k,rfl,ey,hg,hh⟩,.inl ht⟩
  · refine ⟨x,hx,⟨a,n,i,u,j,k,ex,ey,hg,hh⟩,.inr ?_⟩
    rintro ⟨a',n',i',u',j',ex',hj'⟩
    obtain ⟨ea,en,ei,eu,_⟩ := entry_inj (ex.symm.trans ex')
    exact E ⟨j',ea.symm ▸ en.symm ▸ ei.symm ▸ hj'⟩

theorem sourceStage_of_chosen {g h z₀ y x a : A}
    (hy : ∃ t, y=pair R M a t) (hx : ChosenOrigin R M g h z₀ y x) :
    ∃ t, x=pair R M a t := by
  obtain ⟨t,et⟩ := hy
  obtain ⟨s,n,i,u,j,k,ex,ey,_,_⟩ := hx.1
  have e := (pair_inj R M (et.symm.trans ey)).1
  exact ⟨pair R M n (pair R M i (pair R M u z₀)),ex.trans (congrArg (fun s => entry s n i u z₀) e.symm)⟩

theorem chosen_origin_unique {D Ω C Bit g h z₀ y x x' : A} (cut : GraphOn R D C)
    (gV : Valid R M g D Ω C Bit) (hV : Valid R M h D Ω C Bit)
    (gR : Rows R M g D Ω C z₀) (hR : Rows R M h D Ω C z₀)
    (hx : R x (union R M g h)) (hx' : R x' (union R M g h))
    (ex : ChosenOrigin R M g h z₀ y x) (ex' : ChosenOrigin R M g h z₀ y x') : x=x' := by
  obtain ⟨a,n,i,u,j,k,ex₀,ey,hg,hh⟩ := ex.1
  obtain ⟨u',j',ex₀',hg',hh'⟩ := (compose_to_entry R M).mp (ey ▸ ex'.1)
  have gExists (p : A) (hp : R (entry a n i p z₀) g) : ∀ v, FirstMoves R M g z₀ (entry a n i v z₀) :=
    fun v => ⟨a,n,i,v,p,rfl,hp⟩
  subst x; subst x'
  have both (s : A) (V : Valid R M s D Ω C Bit) (S : Rows R M s D Ω C z₀)
      (hu : R (entry a n i u z₀) s) (hu' : R (entry a n i u' z₀) s) :
      entry a n i u z₀=entry a n i u' z₀ := by
    obtain ⟨ha,hn,_,L,hL,hi,hU⟩ := entry_key R M V hu
    obtain ⟨_,_,_,L',hL',_,hU'⟩ := entry_key R M V hu'
    have he := cut.functional a L' L hL' hL
    have eq := (S.permutes a ha n hn L hL).single i hi u hU u' (he ▸ hU') ⟨.inl hu,.inl hu'⟩
    exact congrArg (fun t => entry a n i t z₀) eq
  rcases ex.2 with hX|hX <;> rcases ex'.2 with hX'|hX'
  · exact both g gV gR hX hX'
  · exact (hX' (gExists u hX u')).elim
  · exact (hX (gExists u' hX' u)).elim
  · refine both h hV hR ?_ ?_
    · exact ((mem_union R M g h _).mp hx).resolve_left (fun r => hX (gExists u r u))
    · exact ((mem_union R M g h _).mp hx').resolve_left (fun r => hX' (gExists u' r u'))

theorem composed_rows {D Ω C Bit g h z₀ k : A} (cut : GraphOn R D C)
    (gV : Valid R M g D Ω C Bit) (hV : Valid R M h D Ω C Bit)
    (gR : Rows R M g D Ω C z₀) (hR : Rows R M h D Ω C z₀) (K : ComposeSet R M g h z₀ k) :
    Rows R M k D Ω C z₀ := by
  refine ⟨fun y hy => ((K y).mp hy).1,?_⟩
  intro a ha n hn L hL
  let G₀ := gR.permutes a ha n hn L hL
  let H₀ := hR.permutes a ha n hn L hL
  have read (i j : A) (hi : R i L) (hj : R j L) := compose_rowValue R M K cut gV hV G₀ H₀ hL hi hj
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,gij⟩ := G₀.total i hi
    obtain ⟨l,hl,hjl⟩ := H₀.total j hj
    exact ⟨l,hl,(read i l hi hl).mpr ⟨j,hj,gij,hjl⟩⟩
  · intro l hl
    obtain ⟨j,hj,hjl⟩ := H₀.onto l hl
    obtain ⟨i,hi,gij⟩ := G₀.onto j hj
    exact ⟨i,hi,(read i l hi hl).mpr ⟨j,hj,gij,hjl⟩⟩
  · intro i hi x hx y hy H
    obtain ⟨j,hj,gij,hjx⟩ := (read i x hi hx).mp H.1
    obtain ⟨j',hj',gij',hjy⟩ := (read i y hi hy).mp H.2
    have e := G₀.single i hi j hj j' hj' ⟨gij,gij'⟩
    exact H₀.single j hj x hx y hy ⟨hjx,e.symm ▸ hjy⟩
  · intro l hl x hx y hy H
    obtain ⟨j,hj,gxj,hjl⟩ := (read x l hx hl).mp H.1
    obtain ⟨j',hj',gyj',hjl'⟩ := (read y l hy hl).mp H.2
    have e := H₀.one l hl j hj j' hj' ⟨hjl,hjl'⟩
    exact G₀.one j hj x hx y hy ⟨gxj,e.symm ▸ gyj'⟩

theorem compatible_group_codes {g h D Ω C z₀ : A}
    (gR : Rows R M g D Ω C z₀) (hR : Rows R M h D Ω C z₀) : PortableCohen.Agrees R M g h := by
  intro a n i j b c hb hc
  obtain ⟨s,k,i',j',e,_⟩ := gR.moved _ hb
  obtain ⟨s',k',i'',j'',e',_⟩ := hR.moved _ hc
  exact (entry_inj e).2.2.2.2.trans (entry_inj e').2.2.2.2.symm

theorem composed_condition {D Ω C Bit Cuts g h z₀ k : A}
    (cut : GraphOn R D C) (gV : Valid R M g D Ω C Bit) (hV : Valid R M h D Ω C Bit)
    (gR : Rows R M g D Ω C z₀) (hR : Rows R M h D Ω C z₀)
    (U : Condition R M (union R M g h) D Ω C Bit Cuts) (K : ComposeSet R M g h z₀ k) :
    Condition R M k D Ω C Bit Cuts := by
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨_,x,hx,a,n,i,u,j,l,ex,ey,hg,hh⟩ := (K y).mp hy
    obtain ⟨ha,hn,hz,L,hL,hi,_⟩ := entry_key R M U.valid (ex ▸ hx)
    have hj := value_in_cutoff R M gV cut hL hi hg
    have hl := value_in_cutoff R M hV cut hL hj hh
    exact ⟨a,n,i,l,z₀,ey,ha,hn,hz,L,hL,hi,hl⟩
  · intro a n i j b b' hb hb'
    obtain ⟨s,u,x,y,e,_⟩ := ((K _).mp hb).1
    obtain ⟨s',u',x',y',e',_⟩ := ((K _).mp hb').1
    exact (entry_inj e).2.2.2.2.trans (entry_inj e').2.2.2.2.symm
  · intro δ hδ
    obtain ⟨β,hβ,hU⟩ := U.support δ hδ
    refine ⟨β,hβ,fun a ha hA hAct => hU a ha hA ?_⟩
    obtain ⟨t,ht⟩ := hAct
    obtain ⟨_,x,hx,s,n,i,u,j,l,ex,ey,hh,hg⟩ := (K _).mp ht
    exact ⟨_,(pair_inj R M ey).1.symm ▸ (ex ▸ hx)⟩
  · intro a ha
    obtain ⟨L,E,J,β,hβ,hL,hE,hJ⟩ := U.small a ha
    obtain ⟨E',hE'⟩ := exists_coordinateSlice R M k a
    let φ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and (chosenOriginAt 3 4 5 1 0)))
    have hφ : Def R (fun t => ∃ y x, t=pair R M y x ∧ ChosenOrigin R M g h z₀ y x) :=
      ⟨3,φ,![g,h,z₀],fun t => by simp only [φ,realize,realize_pairAt_any R M,realize_chosenOriginAt R M];rfl⟩
    obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M E' E (ChosenOrigin R M g h z₀) hφ
    have hI : CodedInjection R M E' E F := by
      refine CodedInjection.of_trace R M hF hEnt ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyK,hyStage⟩ := (hE' y).mp hy
        obtain ⟨x,hx,hPick⟩ := choose_origin R M ((K y).mp hyK).2
        exact ⟨x,(hE x).mpr ⟨hx,sourceStage_of_chosen R M hyStage hPick⟩,hPick⟩
      · intro y x x' _ hx hx' h h'
        exact chosen_origin_unique R M cut gV hV gR hR ((hE x).mp hx).1 ((hE x').mp hx').1 h h'
      · intro y y' x _ _ hx hY hY'
        obtain ⟨s,n,i,u,j,l,ex,ey,hg,hh⟩ := hY.1
        have hxU := (hE x).mp hx
        obtain ⟨hs,hn,_,L',hL',hi,_⟩ := entry_key R M U.valid (ex ▸ hxU.1)
        subst x
        exact composed_entry_unique R M cut gV hV (gR.permutes s hs n hn L' hL')
          (hR.permutes s hs n hn L' hL') hi hL' y y' ⟨s,n,i,u,j,l,rfl,ey,hg,hh⟩ hY'.1
    obtain ⟨J',hJ'⟩ := coded_compose R M hI hJ
    exact ⟨L,E',J',β,hβ,hL,hE',hJ'⟩

theorem actual_composite {Q D Ω C Bit Cuts G z₀ : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (cut : GraphOn R D C) (merge : PortableCohen.CompatibleMerge R M Q)
    {g h : A} (hg : R g G) (hh : R h G) :
    ∃ k, R k G ∧ ComposeSet R M g h z₀ k := by
  obtain ⟨hgP,gRows⟩ := (S g).mp hg
  obtain ⟨hhP,hRows⟩ := (S h).mp hh
  have gV := ((P g).mp hgP).valid
  have hV := ((P h).mp hhP).valid
  have hU := (P _).mp (merge g h hgP hhP (compatible_group_codes R M gRows hRows))
  obtain ⟨k,hK⟩ := exists_composeSet R M cut gV hV gRows hRows
  exact ⟨k,(S k).mpr ⟨(P k).mpr (composed_condition R M cut gV hV gRows hRows hU hK),
    composed_rows R M cut gV hV gRows hRows hK⟩,hK⟩

#print axioms actual_composite
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
