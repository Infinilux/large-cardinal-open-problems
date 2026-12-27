import KY.EastonCells

/-! Separation in the ground produces the condition set and reverse
inclusion relation. A condition is a partial binary assignment with
a common rectangle bound per stage and a bound below each cut. -/
namespace KY.Product
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel Guarded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {s : Layout M} {a n x y b p q r t d F J L : M.Domain}


set_predicate ConsistentBits / consistentBitsCode (p) in M :=
  ⟪∀ a n x y b c, Bit(p,a,n,x,y,b) → Bit(p,a,n,x,y,c) → b = c⟫
set_predicate Rect / rectCode (p a t) in M :=
  ⟪∀ n x y b, Bit(p,a,n,x,y,b) → x ∈ t ∧ y ∈ t⟫
set_predicate Under / underCode (p d t) in M :=
  ⟪∀ a ∈ d, ∀ n x y b, Bit(p,a,n,x,y,b) → a ∈ t⟫
set_predicate Bounds / boundsCode (p W D) in M :=
  ⟪(∀ a w, entry_sat_l(a,w,W) → ∃ t ∈ w, Rect(p,a,t)) ∧
    ∀ d ∈ D, ∃ t ∈ d, Under(p,d,t)⟫

def Coherent (p : M.Domain) : Prop :=
  ∀ a n x y b c, Bit p a n x y b → Bit p a n x y c → b = c

structure Legal (s : Layout M) (p : M.Domain) : Prop where
  raw : ∀ v, M.mem v p → ∃ a n x y b, Cell v a n x y b ∧ s.Fits a n x y b
  consistent : Coherent p
  size : ∀ a, M.mem a s.A → ∃ t, M.mem t (s.width a) ∧ Rect p a t
  support : ∀ d, M.mem d s.D → ∃ t, M.mem t d ∧ Under p d t

theorem Legal.fits (h : Legal s p) (bit : Bit p a n x y b) : s.Fits a n x y b := by
  obtain ⟨v,hv,c⟩ := bit
  obtain ⟨_,_,_,_,_,k,f⟩ := h.raw _ hv
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := c.inj k
  exact f

theorem Layout.top (s : Layout M) : Legal s s.O := by
  have no (a n x y b) : ¬ Bit s.O a n x y b := fun ⟨v,h,_⟩ => s.empty v h
  refine ⟨fun v h => (s.empty v h).elim,fun _ _ _ _ _ _ h => (no _ _ _ _ _ h).elim,?_,?_⟩
  · intro a ha
    obtain ⟨t,ht⟩ := (s.limit a ha).2.1
    exact ⟨t,ht,fun _ _ _ _ h => (no _ _ _ _ _ h).elim⟩
  · intro d hd
    obtain ⟨t,ht⟩ := (s.cut d hd).2.1
    exact ⟨t,ht,fun _ _ _ _ _ _ h => (no _ _ _ _ _ h).elim⟩

theorem Legal.noEmpty (h : Legal s p) : ¬ M.mem s.O p := by
  intro e
  obtain ⟨_,_,_,_,_,⟨_,_,_,_,_,_,⟨u,_,_,_,pair⟩⟩,_⟩ := h.raw _ e
  exact s.empty u ((pair u).mpr (.inl rfl))

include Z
theorem bitsSub (hq : Legal s q) :
    M.MemberSubset q p ↔ ∀ a n x y b, Bit q a n x y b → Bit p a n x y b := by
  constructor
  · exact fun h _ _ _ _ _ ⟨v,hv,c⟩ => ⟨v,h v hv,c⟩
  · intro h v hv
    obtain ⟨a,n,x,y,b,c,_⟩ := hq.raw v hv
    obtain ⟨u,hu,k⟩ := h a n x y b ⟨v,hv,c⟩
    exact (c.unique Z k).symm ▸ hu

theorem bitsExt (hp : Legal s p) (hq : Legal s q)
    (h : ∀ a n x y b, Bit p a n x y b ↔ Bit q a n x y b) : p = q :=
  Z.1.eq_of_same_members _ _ (fun v =>
    ⟨(bitsSub Z hp).mpr (fun _ _ _ _ _ => (h ..).mp) v,
      (bitsSub Z hq).mpr (fun _ _ _ _ _ => (h ..).mpr) v⟩)

theorem conditions (s : Layout M) : ∃ B, ∀ p, M.mem p B ↔ Legal s p := by
  obtain ⟨T,board⟩ := s.board Z
  obtainₛ U,pow := ⟪𝒫(T)⟫
  let W := s.W
  let D := s.D
  obtainₛ B,read := ⟪p ∈ U | ConsistentBits(p) ∧ Bounds(p,W,D)⟫
  refine ⟨B,fun p => (read p).trans ⟨?_,?_⟩⟩
  · rintro ⟨hp,c,r,h⟩
    exact ⟨fun v hv => (board v).mp ((pow p).mp hp v hv),
      fun a n x y b b' u v => Z.1.eq_of_same_members _ _ (c a n x y b b' u v),
      fun a ha => r a _ ((s.graph _ _).mpr ⟨ha,rfl⟩),h⟩
  · intro hp
    refine ⟨(pow p).mpr (fun v h => (board v).mpr (hp.raw v h)),?_,?_,hp.support⟩
    · intro a n x y b c u v w
      rw [hp.consistent a n x y b c u v]
    · intro a w h
      obtain ⟨ha,rfl⟩ := (s.graph a w).mp h
      exact hp.size a ha

structure Ordered (s : Layout M) (P : Order M) : Prop where
  member : ∀ p, M.mem p P.B ↔ Legal s p
  order : ∀ p q, Entry_d M p q P.R ↔ M.mem p P.B ∧ M.mem q P.B ∧ M.MemberSubset q p
  outside : ¬ M.mem P.z P.B

theorem makeOrder (s : Layout M) : ∃ P, Ordered s P := by
  obtain ⟨B,mem⟩ := conditions Z s
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ R,hR,rel := ⟪p, q ∈ B | ∀ v ∈ q, v ∈ p⟫ using I
  have read p q : Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p := rel p q
  obtain ⟨z,hz⟩ := KP.exists_pair (ZF.modelsKP Z) s.O s.O
  have out : ¬ M.mem z B := fun h => ((mem _).mp h).noEmpty ((hz _).mpr (.inl rfl))
  have laws : Cond_order_d M B R z := by
    refine ⟨fun p hp => (read p p).mpr ⟨hp,hp,fun _ => id⟩,?_,
      fun _ _ h => (out ((read _ _).mp h).2.1).elim⟩
    intro p q r hp _ hr pq qr
    exact (read p r).mpr ⟨hp,hr,fun v h =>
      ((read _ _).mp pq).2.2 v (((read _ _).mp qr).2.2 v h)⟩
  exact ⟨⟨B,R,z,laws⟩,mem,read,out⟩
end KY.Product
