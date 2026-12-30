import KYSyntacticLiteralEastonRows
import KYPriorEastonAction

set_option Elab.async false
set_option maxHeartbeats 4200000

/-! Actual arbitrary-model Easton action on bit conditions. It keeps
the stage, block, column and bit, moves only the row, and transports
the actual local injection via an internally owned inverse graph. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "entry" => PortableCohen.tuple R M
local notation "entry_inj" => PortableCohen.tuple_inj R M

def Move (g z₀ x y : A) : Prop :=
  ∃ a n i j δ b, x=entry a n i δ b ∧ y=entry a n j δ b ∧ RowValue R M g z₀ a n i j

theorem realize_move {k} (g z₀ x y : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonAction.moveAt g z₀ x y) ρ ↔ Move R M (ρ g) (ρ z₀) (ρ x) (ρ y) := by
  simp only [PriorEastonAction.moveAt,Move,realize,PortableCohen.realize_tupleAt R M,
    realize_rowValue R M,PriorEastonConditions.up6]
  rfl

def ConditionImage (g z₀ p q : A) : Prop :=
  ∀ y, R y q ↔ ∃ x, R x p ∧ Move R M g z₀ x y

theorem realize_conditionImage {k} (g z₀ p q : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonAction.imageAt g z₀ p q) ρ ↔ ConditionImage R M (ρ g) (ρ z₀) (ρ p) (ρ q) := by
  simp only [PriorEastonAction.imageAt,PriorEastonAction.imagePredicateAt,ConditionImage,
    Axioms.realize_all,Axioms.realize_equiv,realize,realize_model_boundedEx R,realize_move R M]
  rfl

theorem entry_key {p D Ω C Bit a n i δ b : A} (hP : Valid R M p D Ω C Bit)
    (hp : R (entry a n i δ b) p) : Key R D Ω C Bit a n i δ b := by
  obtain ⟨a',n',i',δ',b',e,h⟩ := hP _ hp
  obtain ⟨ea,en,ei,ed,eb⟩ := entry_inj e
  subst a'; subst n'; subst i'; subst δ'; subst b'
  exact h

theorem value_in_cutoff {g D Ω C Bit z₀ a n i j L : A}
    (hG : Valid R M g D Ω C Bit) (hC : GraphOn R D C)
    (hL : Edge R C a L) (hi : R i L) (h : RowValue R M g z₀ a n i j) :
    R j L := by
  rcases h with h|⟨e,_⟩
  · obtain ⟨_,_,_,L',hL',_,hj⟩ := entry_key R M hG h
    exact hC.functional a L' L hL' hL ▸ hj
  · exact e ▸ hi

theorem move_entry {g z₀ a n i δ b y : A} :
    Move R M g z₀ (entry a n i δ b) y ↔
      ∃ j, y=entry a n j δ b ∧ RowValue R M g z₀ a n i j := by
  constructor
  · rintro ⟨a',n',i',j,δ',b',e,ey,he⟩
    obtain ⟨ea,en,ei,ed,eb⟩ := entry_inj e
    subst a'; subst n'; subst i'; subst δ'; subst b'
    exact ⟨j,ey,he⟩
  · rintro ⟨j,ey,he⟩
    exact ⟨a,n,i,j,δ,b,rfl,ey,he⟩

theorem move_to_entry {g z₀ a n j δ b x : A} :
    Move R M g z₀ x (entry a n j δ b) ↔
      ∃ i, x=entry a n i δ b ∧ RowValue R M g z₀ a n i j := by
  constructor
  · rintro ⟨a',n',i,j',δ',b',ex,e,he⟩
    obtain ⟨ea,en,ej,ed,eb⟩ := entry_inj e
    subst a'; subst n'; subst j'; subst δ'; subst b'
    exact ⟨i,ex,he⟩
  · rintro ⟨i,ex,he⟩
    exact ⟨a,n,i,j,δ,b,ex,rfl,he⟩

theorem move_total {D Ω C Bit g z₀ p : A} (hG : Rows R M g D Ω C z₀)
    (hP : Valid R M p D Ω C Bit) : ∀ x, R x p → ∃ y, Move R M g z₀ x y := by
  intro x hx
  obtain ⟨a,n,i,δ,b,rfl,ha,hn,_,L,hL,hi,_⟩ := hP x hx
  obtain ⟨j,_,hj⟩ := (hG.permutes a ha n hn L hL).total i hi
  exact ⟨_,(move_entry R M).mpr ⟨j,rfl,hj⟩⟩

theorem move_unique {D Ω C Bit g z₀ p : A} (hC : GraphOn R D C)
    (hG : Rows R M g D Ω C z₀) (hGV : Valid R M g D Ω C Bit) (hP : Valid R M p D Ω C Bit) :
    ∀ x y y', R x p → Move R M g z₀ x y → Move R M g z₀ x y' → y=y' := by
  intro x y y' hx hY hY'
  obtain ⟨a,n,i,δ,b,rfl,ha,hn,_,L,hL,hi,_⟩ := hP x hx
  obtain ⟨j,e,h⟩ := (move_entry R M).mp hY
  obtain ⟨j',e',h'⟩ := (move_entry R M).mp hY'
  have hEq := (hG.permutes a ha n hn L hL).single i hi j (value_in_cutoff R M hGV hC hL hi h)
    j' (value_in_cutoff R M hGV hC hL hi h') ⟨h,h'⟩
  exact e.trans ((congrArg (fun x => entry a n x δ b) hEq).trans e'.symm)

theorem move_injective {D Ω C Bit g z₀ p p' : A} (hC : GraphOn R D C)
    (hG : Rows R M g D Ω C z₀) (hGV : Valid R M g D Ω C Bit)
    (hP : Valid R M p D Ω C Bit) (hP' : Valid R M p' D Ω C Bit) :
    ∀ x x' y, R x p → R x' p' → Move R M g z₀ x y → Move R M g z₀ x' y → x=x' := by
  intro x x' y hx hx' hY hY'
  obtain ⟨a,n,i,δ,b,rfl,ha,hn,_,L,hL,hi,_⟩ := hP x hx
  obtain ⟨j,rfl,h⟩ := (move_entry R M).mp hY
  obtain ⟨i',e',h'⟩ := (move_to_entry R M).mp hY'
  subst x'
  obtain ⟨_,_,_,L',hL',hi',_⟩ := entry_key R M hP' hx'
  have hz := hC.functional a L' L hL' hL
  have eq := (hG.permutes a ha n hn L hL).one j (value_in_cutoff R M hGV hC hL hi h)
    i hi i' (hz ▸ hi') ⟨h,h'⟩
  exact congrArg (fun r => entry a n r δ b) eq

theorem exists_image {D Ω C Bit g z₀ p : A} (hC : GraphOn R D C)
    (hG : Rows R M g D Ω C z₀) (hGV : Valid R M g D Ω C Bit) (hP : Valid R M p D Ω C Bit) :
    ∃! q, ConditionImage R M g z₀ p q := by
  let φ : Formula 4 := PriorEastonAction.moveAt 2 3 1 0
  let ρ : Fin 2 → A := ![g,z₀]
  have read (x y : A) : realize R φ (extend y (extend x ρ)) ↔ Move R M g z₀ x y :=
    realize_move R M 2 3 1 0 _
  obtain ⟨q,hq,_⟩ := PortableCohen.existsUnique_graph_root R M φ ρ p (by
    intro x hx
    obtain ⟨y,hy⟩ := move_total R M hG hP x hx
    exact ⟨y,(read x y).mpr hy,fun z hz => move_unique R M hC hG hGV hP x z y hx ((read x z).mp hz) hy⟩)
  have hImg (y : A) : R y q ↔ ∃ x, R x p ∧ Move R M g z₀ x y :=
    (hq y).trans (exists_congr (fun x => Iff.rfl.and (read x y)))
  exact ⟨q,hImg,fun u hu => ext R M u q (fun y => (hu y).trans (hImg y).symm)⟩

theorem image_active {D Ω C Bit g z₀ p q : A} (hG : Rows R M g D Ω C z₀)
    (hP : Valid R M p D Ω C Bit) (h : ConditionImage R M g z₀ p q) (s : A) :
    Active R M q s ↔ Active R M p s := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨x,hx,a,n,i,j,δ,b,ex,ey,_⟩ := (h _).mp ht
    exact ⟨_,(pair_inj R M ey).1.symm ▸ (ex ▸ hx)⟩
  · rintro ⟨t,ht⟩
    obtain ⟨y,hy⟩ := move_total R M hG hP _ ht
    obtain ⟨a,n,i,j,δ,b,ex,ey,hR⟩ := hy
    have hin := (h y).mpr ⟨_,ht,a,n,i,j,δ,b,ex,ey,hR⟩
    exact ⟨_,(pair_inj R M ex).1.symm ▸ (ey ▸ hin)⟩

theorem image_of_condition {D Ω C Bit Cuts g z₀ p q : A} (hC : GraphOn R D C)
    (hG : Rows R M g D Ω C z₀) (hGV : Valid R M g D Ω C Bit)
    (hP : Condition R M p D Ω C Bit Cuts) (h : ConditionImage R M g z₀ p q) :
    Condition R M q D Ω C Bit Cuts := by
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,a,n,i,j,δ,b,ex,ey,hR⟩ := (h y).mp hy
    obtain ⟨ha,hn,hb,L,hL,hi,hδ⟩ := entry_key R M hP.valid (ex ▸ hx)
    exact ⟨a,n,j,δ,b,ey,ha,hn,hb,L,hL,value_in_cutoff R M hGV hC hL hi hR,hδ⟩
  · intro a n j δ b b' hb hb'
    obtain ⟨x,hx,hX⟩ := (h _).mp hb
    obtain ⟨x',hx',hX'⟩ := (h _).mp hb'
    obtain ⟨i,ex,hi⟩ := (move_to_entry R M).mp hX
    obtain ⟨i',ex',hi'⟩ := (move_to_entry R M).mp hX'
    obtain ⟨ha,hn,_,L,hL,hiL,_⟩ := entry_key R M hP.valid (ex ▸ hx)
    obtain ⟨_,_,_,L',hL',hiL',_⟩ := entry_key R M hP.valid (ex' ▸ hx')
    have hEqL := hC.functional a L' L hL' hL
    have e := (hG.permutes a ha n hn L hL).one j (value_in_cutoff R M hGV hC hL hiL hi)
      i hiL i' (hEqL ▸ hiL') ⟨hi,hi'⟩
    exact hP.single a n i δ b b' (ex ▸ hx) (e.symm ▸ (ex' ▸ hx'))
  · intro δ hδ
    obtain ⟨β,hβ,hBound⟩ := hP.support δ hδ
    exact ⟨β,hβ,fun a ha hd ha' => hBound a ha hd ((image_active R M hG hP.valid h a).mp ha')⟩
  · intro a ha
    obtain ⟨L,E,J,β,hβ,hL,hE,hJ⟩ := hP.small a ha
    obtain ⟨E',hE'⟩ := exists_coordinateSlice R M q a
    let φ : Formula 3 := .ex (.ex ((pairAt 2 1 0).and (PriorEastonAction.moveAt 3 4 0 1)))
    have hφ : Def R (fun t => ∃ y x, t=pair R M y x ∧ Move R M g z₀ x y) :=
      ⟨2,φ,![g,z₀],fun t => by simp only [φ,realize,realize_pairAt_any R M,realize_move R M];rfl⟩
    obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M E' E (fun y x => Move R M g z₀ x y) hφ
    have hI : CodedInjection R M E' E F := by
      refine CodedInjection.of_trace R M hF hEnt ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyQ,t,ey⟩ := (hE' y).mp hy
        obtain ⟨x,hx,hM⟩ := (h y).mp hyQ
        obtain ⟨s,n,i,j,δ,b,ex,ey',hR⟩ := hM
        have es : a=s := (pair_inj R M (ey.symm.trans ey')).1
        refine ⟨x,(hE x).mpr ⟨hx,pair R M n (pair R M i (pair R M δ b)),?_⟩,s,n,i,j,δ,b,ex,ey',hR⟩
        exact ex.trans (congrArg (fun s => entry s n i δ b) es.symm)
      · intro y x x' _ hx hx' hY hY'
        exact move_injective R M hC hG hGV hP.valid hP.valid x x' y
          ((hE x).mp hx).1 ((hE x').mp hx').1 hY hY'
      · intro y y' x _ _ hx hY hY'
        exact move_unique R M hC hG hGV hP.valid x y y' ((hE x).mp hx).1 hY hY'
    obtain ⟨G,hG⟩ := coded_compose R M hI hJ
    exact ⟨L,E',G,β,hβ,hL,hE',hG⟩

theorem image_order_iff {D Ω C Bit g z₀ p p' q q' : A} (hC : GraphOn R D C)
    (hG : Rows R M g D Ω C z₀) (hGV : Valid R M g D Ω C Bit)
    (hP : Valid R M p D Ω C Bit) (hP' : Valid R M p' D Ω C Bit)
    (h : ConditionImage R M g z₀ p q) (h' : ConditionImage R M g z₀ p' q') :
    sub R p p' ↔ sub R q q' := by
  constructor
  · intro hp y hy
    obtain ⟨x,hx,hm⟩ := (h y).mp hy
    exact (h' y).mpr ⟨x,hp x hx,hm⟩
  · intro hq x hx
    obtain ⟨y,hm⟩ := move_total R M hG hP x hx
    obtain ⟨x',hx',hm'⟩ := (h' y).mp (hq y ((h y).mpr ⟨x,hx,hm⟩))
    exact (move_injective R M hC hG hGV hP hP' x x' y hx hx' hm hm').symm ▸ hx'

#print axioms image_of_condition
#print axioms image_order_iff
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
