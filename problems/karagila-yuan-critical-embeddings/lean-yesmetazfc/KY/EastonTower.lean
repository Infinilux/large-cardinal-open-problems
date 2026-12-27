import KY.EastonGroup

/-! The descending uniform stabilizers. The forbidden label carries
the tower as a relation. Its additional empty member is never an
ordered pair and prevents it from being a positive condition. -/
namespace KY.Product
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel Guarded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {s : Layout M} {a n x y b p q r t d F J L : M.Domain}

variable {P : Order M} {H : M.Domain}
variable (g : Group s P H)

include g Z
theorem Group.ident :
    ∃ F, M.mem F H ∧ ∀ p q, Entry_d M p q F ↔ M.mem p P.B ∧ q = p := by
  obtain ⟨F,h,e⟩ := aut_id_l Z P.B P.R P.z
  exact ⟨F,(g F).mpr ⟨h,symId s e⟩,e⟩

theorem Group.inverse (hf : M.mem F H) : ∃ I, M.mem I H ∧ Back M F I := by
  obtain ⟨f,h⟩ := (g F).mp hf
  obtain ⟨I,i,v⟩ := aut_inverse_l Z f
  exact ⟨I,(g I).mpr ⟨i,symInv s h v⟩,v⟩

theorem Group.compose (hf : M.mem F H) (hj : M.mem J H) :
    ∃ L, M.mem L H ∧ ProductGraph M F J L := by
  obtain ⟨f,h⟩ := (g F).mp hf
  obtain ⟨j,k⟩ := (g J).mp hj
  obtain ⟨L,l,c⟩ := aut_comp_l Z f j
  exact ⟨L,(g L).mpr ⟨l,symComp Z s h k c⟩,c⟩

theorem Group.conjugate (hf : M.mem F H) (hd : M.mem d s.ω)
    (hj : M.mem J H) (level : Level J s.W d) :
    ∃ G L, M.mem G H ∧ Level G s.W d ∧ ProductGraph M G F L ∧ ProductGraph M F J L := by
  obtain ⟨f,h⟩ := (g F).mp hf
  obtain ⟨I,hi,inv⟩ := g.inverse Z hf
  obtain ⟨L,hl,fj⟩ := g.compose Z hf hj
  obtain ⟨G,hg,li⟩ := g.compose Z hl hi
  refine ⟨G,L,hg,?_,?_,fj⟩
  · intro a w aw n hn x hx
    obtain ⟨y,hy,xy⟩ := (h.1 a w aw n (s.limω.1.transitive _ hd _ hn) x hx).1
    exact (xy.mul (level a w aw n hn y hy) fj).mul (xy.rev inv) li
  · intro p q
    constructor
    · intro pq
      obtain ⟨r,rq⟩ := f.onto q ((((g L).mp hl).1.domain _ _ pq).2)
      exact ⟨r,(li _ _).mpr ⟨q,pq,(inv _ _).mpr rq⟩,rq⟩
    · rintro ⟨r,pr,rq⟩
      obtain ⟨v,pv,vr⟩ := (li _ _).mp pr
      exact (f.functional r v q ((inv _ _).mp vr) rq) ▸ pv

omit g Z
include Z in
theorem topFixed (o : Ordered s P) (h : Aut_d M P.B P.R P.z F) :
    Entry_d M s.O s.O F := by
  have b := (o.member _).mpr s.top
  obtain ⟨q,oq⟩ := h.total _ b
  obtain ⟨p,po⟩ := h.onto _ b
  have rel := (o.order p _).mpr ⟨(h.domain _ _ po).1,b,fun v hv => (s.empty v hv).elim⟩
  have sub := ((o.order _ _).mp ((h.order _ _ _ _ po oq).mp rel)).2.2
  have eq := Z.1.eq_of_same_members q s.O (fun v =>
    ⟨sub v,fun h' => (s.empty v h').elim⟩)
  exact eq ▸ oq

def Tower (s : Layout M) (P : Order M) (H : M.Domain) : Prop :=
  ∀ d F, Entry_d M d F P.z ↔ M.mem d s.ω ∧ M.mem F H ∧ Level F s.W d

structure System (s : Layout M) (P : Order M) (H : M.Domain) : Prop where
  poset : Ordered s P
  group : Group s P H
  tower : Tower s P H

include Z in
theorem system (s : Layout M) : ∃ P H, System s P H := by
  obtain ⟨P,o⟩ := makeOrder Z s
  obtain ⟨H,g⟩ := group Z s P
  let I := kp_pair_l (ZF.modelsKP Z)
  let ω := s.ω
  let W := s.W
  let O := s.O
  obtainₛ S,hS := ⟪ω ∪ H⟫
  obtainₛ T,hT,rel := ⟪d, F ∈ S | d ∈ ω ∧ F ∈ H ∧ Level(F,W,d)⟫ using I
  obtainₛ z,hz := ⟪T ∪ {O}⟫
  have tower d F : Entry_d M d F z ↔ M.mem d ω ∧ M.mem F H ∧ Level F W d := by
    have r : Entry_d M d F T ↔ M.mem d ω ∧ M.mem F H ∧ Level F W d :=
      (rel d F).trans ⟨fun h => h.2.2,fun h =>
        ⟨(hS _).mpr (.inl h.1),(hS _).mpr (.inr h.2.1),h⟩⟩
    refine Iff.trans ?_ r
    constructor
    · rintro ⟨v,pair,hv⟩
      refine ⟨v,pair,((hz _).mp hv).resolve_right ?_⟩
      rintro rfl
      obtain ⟨u,_,_,_,k⟩ := pair
      exact s.empty u ((k u).mpr (.inl rfl))
    · rintro ⟨v,pair,hv⟩
      exact ⟨v,pair,(hz _).mpr (.inl hv)⟩
  have out : ¬ M.mem z P.B := fun h => ((o.member _).mp h).noEmpty ((hz _).mpr (.inr rfl))
  let Q : Order M := ⟨P.B,P.R,z,⟨P.laws.refl,P.laws.trans,
    fun _ _ h => (out ((o.order _ _).mp h).2.1).elim⟩⟩
  have retag {F u v} (non : ¬ M.mem v P.B) (h : Aut_d M P.B P.R u F) :
      Aut_d M P.B P.R v F :=
    { h with zero := fun p q pq => iff_of_false (fun e => non (e ▸ (h.domain _ _ pq).1)) (fun e => non (e ▸ (h.domain _ _ pq).2)) }
  refine ⟨Q,H,⟨o.member,o.order,out⟩,fun F => (g F).trans ?_,tower⟩
  exact and_congr ⟨retag out,retag o.outside⟩ Iff.rfl
end KY.Product
