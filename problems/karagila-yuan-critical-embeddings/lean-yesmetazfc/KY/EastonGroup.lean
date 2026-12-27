import KY.EastonOrder

/-! Ground automorphisms specified by their action on rows. The tests
are first-order, including both the local and Easton support bounds. -/
namespace KY.Product
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel Guarded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {s : Layout M} {a n x y b p q r t d F J L : M.Domain}


set_predicate Moves / movesCode (F a n x t) in M :=
  ⟪∀ p q, entry_sat_l(p,q,F) → ∀ y b, Bit(p,a,n,x,y,b) ↔ Bit(q,a,n,t,y,b)⟫

set_predicate OnBlock / onBlockCode (F a n w) in M :=
  ⟪∀ x ∈ w, (∃ t ∈ w, Moves(F,a,n,x,t)) ∧ (∃ t ∈ w, Moves(F,a,n,t,x))⟫

set_predicate Rows / rowsCode (F W ω) in M :=
  ⟪∀ a w, entry_sat_l(a,w,W) → ∀ n ∈ ω, OnBlock(F,a,n,w)⟫

set_predicate Small / smallCode (F W ω) in M :=
  ⟪∀ a w, entry_sat_l(a,w,W) → ∃ t ∈ w, ∀ n ∈ ω, ∀ x ∈ w,
    (¬ x ∈ t) → Moves(F,a,n,x,x)⟫

set_predicate Quiet / quietCode (F a ω) in M :=
  ⟪∀ n ∈ ω, ∀ x, Moves(F,a,n,x,x)⟫

set_predicate Bounded / boundedCode (F D ω) in M :=
  ⟪∀ d ∈ D, ∃ t ∈ d, ∀ a ∈ d, (¬ a ∈ t) → Quiet(F,a,ω)⟫

set_predicate Sym / symCode (F W D ω) in M :=
  ⟪Rows(F,W,ω) ∧ Small(F,W,ω) ∧ Bounded(F,D,ω)⟫

set_predicate Level / levelCode (F W d) in M :=
  ⟪∀ a w, entry_sat_l(a,w,W) → ∀ n ∈ d, ∀ x ∈ w, Moves(F,a,n,x,x)⟫

def Back (M : Structure.{u}) (F J : M.Domain) : Prop :=
  ∀ p q, Entry_d M p q J ↔ Entry_d M q p F

variable {w z : M.Domain}

theorem Moves.rev (h : Moves (M := M) F a n x y) (ij : Back M F J) :
    Moves J a n y x :=
  fun p q pq u b => (h q p ((ij _ _).mp pq) u b).symm

theorem Moves.mul (h : Moves (M := M) F a n x y) (k : Moves J a n y z)
    (comp : ProductGraph M F J L) : Moves L a n x z := by
  intro p r pr u b
  obtain ⟨q,pq,qr⟩ := (comp _ _).mp pr
  exact (h p q pq u b).trans (k q r qr u b)

theorem symId (s : Layout M) {B : M.Domain}
    (e : ∀ p q, Entry_d M p q F ↔ M.mem p B ∧ q = p) :
    Sym F s.W s.D s.ω := by
  have m a n x : Moves F a n x x := by
    intro p q pq y b
    rw [((e p q).mp pq).2]
  refine ⟨fun a w _ n _ x h => ⟨⟨x,h,m a n x⟩,⟨x,h,m a n x⟩⟩,?_,?_⟩
  · intro a w aw
    obtain ⟨ha,rfl⟩ := (s.graph _ _).mp aw
    obtain ⟨t,h⟩ := (s.limit a ha).2.1
    exact ⟨t,h,fun n _ x _ _ => m a n x⟩
  · intro d hd
    obtain ⟨t,h⟩ := (s.cut d hd).2.1
    exact ⟨t,h,fun a _ _ n _ x => m a n x⟩

theorem symInv (s : Layout M) (h : Sym F s.W s.D s.ω) (ij : Back M F J) :
    Sym J s.W s.D s.ω := by
  refine ⟨?_,?_,?_⟩
  · intro a w aw n hn x hx
    obtain ⟨⟨y,hy,xy⟩,z,hz,zx⟩ := h.1 a w aw n hn x hx
    exact ⟨⟨z,hz,zx.rev ij⟩,y,hy,xy.rev ij⟩
  · intro a w aw
    obtain ⟨t,ht,f⟩ := h.2.1 a w aw
    exact ⟨t,ht,fun n hn x hx nt => (f n hn x hx nt).rev ij⟩
  · intro d hd
    obtain ⟨t,ht,f⟩ := h.2.2 d hd
    exact ⟨t,ht,fun a ha nt n hn x => (f a ha nt n hn x).rev ij⟩

include Z in
theorem symComp (s : Layout M) (h : Sym F s.W s.D s.ω) (k : Sym J s.W s.D s.ω)
    (comp : ProductGraph M F J L) : Sym L s.W s.D s.ω := by
  refine ⟨?_,?_,?_⟩
  · intro a w aw n hn x hx
    obtain ⟨⟨y,hy,xy⟩,z,hz,zx⟩ := h.1 a w aw n hn x hx
    obtain ⟨v,hv,yv⟩ := (k.1 a w aw n hn y hy).1
    obtain ⟨u,hu,ux⟩ := (k.1 a w aw n hn x hx).2
    obtain ⟨r,hr,ru⟩ := (h.1 a w aw n hn u hu).2
    exact ⟨⟨v,hv,xy.mul yv comp⟩,r,hr,ru.mul ux comp⟩
  · intro a w aw
    obtain ⟨ha,rfl⟩ := (s.graph _ _).mp aw
    obtain ⟨u,hu,fu⟩ := h.2.1 _ _ aw
    obtain ⟨v,hv,fv⟩ := k.2.1 _ _ aw
    obtain ⟨t,ht,ut,vt⟩ := Easton.maxBound Z (s.limit a ha).1 hu hv
    exact ⟨t,ht,fun n hn x hx nt =>
      (fu n hn x hx (fun e => nt (ut x e))).mul (fv n hn x hx (fun e => nt (vt x e))) comp⟩
  · intro d hd
    obtain ⟨u,hu,fu⟩ := h.2.2 d hd
    obtain ⟨v,hv,fv⟩ := k.2.2 d hd
    obtain ⟨t,ht,ut,vt⟩ := Easton.maxBound Z (s.cut d hd).1 hu hv
    exact ⟨t,ht,fun a ha nt n hn x =>
      (fu a ha (fun e => nt (ut a e)) n hn x).mul (fv a ha (fun e => nt (vt a e)) n hn x) comp⟩

variable {P : Order M} {H : M.Domain}

def Group (s : Layout M) (P : Order M) (H : M.Domain) : Prop :=
  ∀ F, M.mem F H ↔ Aut_d M P.B P.R P.z F ∧ Sym F s.W s.D s.ω

include Z in
theorem group (s : Layout M) (P : Order M) : ∃ H, Group s P H := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let B := P.B
  let R := P.R
  let z := P.z
  let W := s.W
  let D := s.D
  let ω := s.ω
  obtainₛ T,hT := ⟪B × B⟫ using I
  obtainₛ U,hU := ⟪𝒫(T)⟫
  obtainₛ H,hH := ⟪F ∈ U | aut_sat_l(B,R,z,F) ∧ Sym(F,W,D,ω)⟫
  refine ⟨H,fun F => (hH F).trans ⟨And.right,fun h => ⟨(hU F).mpr ?_,h⟩⟩⟩
  intro v hv
  obtain ⟨p,q,pair⟩ := h.1.graph v hv
  obtain ⟨hp,hq⟩ := h.1.domain p q ⟨v,pair,hv⟩
  exact (hT v).mpr ⟨p,hp,q,hq,pair⟩

end KY.Product
