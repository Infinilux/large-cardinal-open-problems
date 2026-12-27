import KY.Basis
import KY.Easton

/-! A ground set of possible Easton bits. Coordinates, block numbers,
row indices and bit indices are elements of the ground structure. The
two truth labels are the empty set and omega. -/
namespace KY.Product
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel Guarded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Layout (M : Structure.{u}) where
  κ : M.Domain
  ω : M.Domain
  O : M.Domain
  A : M.Domain
  W : M.Domain
  D : M.Domain
  width : M.Domain → M.Domain
  empty : ∀ x, ¬ M.mem x O
  omega : M.IsOmega ω
  limω : M.IsLimitOrdinal ω
  small : M.mem ω κ
  stages : M.MemberSubset A κ
  graph : ∀ a w, Entry_d M a w W ↔ M.mem a A ∧ w = width a
  limit : ∀ a, M.mem a A → M.IsLimitOrdinal (width a)
  bound : ∀ a, M.mem a A → M.MemberSubset (width a) κ
  cut : ∀ d, M.mem d D → M.IsLimitOrdinal d
  last : M.mem κ D

set_predicate Cell / cellCode (v a n x y b) in M :=
  ⟪∃ i j k, kpair_sat_l(i,a,n) ∧ kpair_sat_l(j,x,y) ∧
    kpair_sat_l(k,i,j) ∧ kpair_sat_l(v,k,b)⟫

set_predicate Bit / bitCode (p a n x y b) in M :=
  ⟪∃ v ∈ p, Cell(v,a,n,x,y,b)⟫

set_predicate Valid / validCode (A W ω O a n x y b) in M :=
  ⟪a ∈ A ∧ n ∈ ω ∧ (b = O ∨ b = ω) ∧ ∃ w, entry_sat_l(a,w,W) ∧ x ∈ w ∧ y ∈ w⟫

set_predicate Token / tokenCode (A W ω O v) in M :=
  ⟪∃ a n x y b, Cell(v,a,n,x,y,b) ∧ Valid(A,W,ω,O,a,n,x,y,b)⟫

variable {v v' a a' n n' x x' y y' b b' p q : M.Domain}

theorem Cell.inj (h : Cell (M := M) v a n x y b) (k : Cell v a' n' x' y' b') :
    a = a' ∧ n = n' ∧ x = x' ∧ y = y' ∧ b = b' := by
  obtain ⟨i,j,t,hi,hj,ht,hv⟩ := h
  obtain ⟨i',j',t',hi',hj',ht',hv'⟩ := k
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hv hv'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ht ht'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hi hi'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hj hj'
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

include Z
theorem Cell.unique (h : Cell (M := M) v a n x y b) (k : Cell v' a n x y b) :
    v = v' := by
  obtain ⟨i,j,t,hi,hj,ht,hv⟩ := h
  obtain ⟨i',j',t',hi',hj',ht',hv'⟩ := k
  obtain rfl := kpair_unique_l M Z.1 hi hi'
  obtain rfl := kpair_unique_l M Z.1 hj hj'
  obtain rfl := kpair_unique_l M Z.1 ht ht'
  exact kpair_unique_l M Z.1 hv hv'

theorem makeCell (a n x y b : M.Domain) : ∃ v, Cell v a n x y b := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨i,h⟩ := I.total a n
  obtain ⟨j,k⟩ := I.total x y
  obtain ⟨t,m⟩ := I.total i j
  obtain ⟨v,s⟩ := I.total t b
  exact ⟨v,i,j,t,h,k,m,s⟩

omit Z
namespace Layout
variable (s : Layout M)

def Fits (a n x y b : M.Domain) : Prop :=
  M.mem a s.A ∧ M.mem n s.ω ∧ (b = s.O ∨ b = s.ω) ∧
    M.mem x (s.width a) ∧ M.mem y (s.width a)

include Z in
theorem valid : Valid s.A s.W s.ω s.O a n x y b ↔ s.Fits a n x y b := by
  constructor
  · rintro ⟨ha,hn,hb,w,hw,hx,hy⟩
    obtain rfl := ((s.graph _ _).mp hw).2
    exact ⟨ha,hn,hb.imp (Z.1.eq_of_same_members _ _) (Z.1.eq_of_same_members _ _),hx,hy⟩
  · rintro ⟨ha,hn,hb,hx,hy⟩
    exact ⟨ha,hn,hb.imp (fun e u => by rw [e]) (fun e u => by rw [e]),_,(s.graph _ _).mpr ⟨ha,rfl⟩,hx,hy⟩

def Board (T : M.Domain) : Prop := ∀ v, M.mem v T ↔
  ∃ a n x y b, Cell v a n x y b ∧ s.Fits a n x y b

include Z in
theorem zeroMem : M.mem s.O s.ω := by
  obtain ⟨t,k,h⟩ := s.omega.1.1
  exact (Z.1.eq_of_same_members t s.O (fun u => iff_of_false (k u) (s.empty u))) ▸ h

include Z in
theorem board : ∃ T, s.Board T := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let κ := s.κ
  obtainₛ J,hJ := ⟪κ × κ⟫ using I
  obtainₛ K,hK := ⟪J × J⟫ using I
  obtainₛ L,hL := ⟪K × κ⟫ using I
  let A := s.A
  let W := s.W
  let ω := s.ω
  let O := s.O
  obtainₛ T,hT := ⟪v ∈ L | Token(A,W,ω,O,v)⟫
  have sub := (s.cut _ s.last).1.transitive _ s.small
  refine ⟨T,fun v => (hT v).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,a,n,x,y,b,c,h⟩
    exact ⟨a,n,x,y,b,c,(s.valid Z).mp h⟩
  · rintro ⟨a,n,x,y,b,c,h⟩
    refine ⟨?_,a,n,x,y,b,c,(s.valid Z).mpr h⟩
    obtain ⟨ha,hn,hb,hx,hy⟩ := h
    obtain ⟨i,j,k,hi,hj,hk,hv⟩ := c
    have bk : M.mem b κ := hb.elim (fun e => e ▸ sub _ (s.zeroMem Z)) (fun e => e ▸ s.small)
    exact (hL v).mpr ⟨k,(hK k).mpr ⟨i,(hJ i).mpr ⟨a,s.stages _ ha,n,sub n hn,hi⟩,
      j,(hJ j).mpr ⟨x,s.bound a ha x hx,y,s.bound a ha y hy,hj⟩,hk⟩,b,bk,hv⟩
end Layout
end KY.Product
