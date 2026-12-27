import KY.Fresh
import KY.Diagonal

/-! Concrete partial bit functions. The head and tail may use the same
ambient ordinal domain. At a regular uncountable λ, bounding both row and
bit below λ is the rectangular form of the local size restriction.
The interpretation of these external functions as *ground* sets is separate. -/
namespace KY
open YesMetaZFC.SetTheory
open YesMetaZFC.Model.Forcing
universe u v w
variable {M : Structure.{u}}

structure Easton (M : Structure.{u}) where
  A : M.Domain → Prop
  block : M.Domain → Prop
  width : M.Domain → M.Domain
  limit : ∀ a, M.IsLimitOrdinal (width a)
  cut : M.Domain → Prop
  cutLimit : ∀ d, cut d → M.IsLimitOrdinal d

namespace Easton
variable (p : Easton M)

def Active (q : Bits M.Domain) (a : M.Domain) : Prop :=
  ∃ n x y b, q a n x y = some b

def AtRow (q : Bits M.Domain) (a t : M.Domain) : Prop :=
  ∀ n x y b, q a n x y = some b → M.mem x t ∧ M.mem y t

def BelowCut (q : Bits M.Domain) (d t : M.Domain) : Prop :=
  ∀ a, M.mem a d → Active q a → M.mem a t

structure Legal (q : Bits M.Domain) : Prop where
  location : ∀ a n x y b, q a n x y = some b → p.A a ∧ p.block n
  size : ∀ a, ∃ t, M.mem t (p.width a) ∧ AtRow q a t
  support : ∀ d, p.cut d → ∃ t, M.mem t d ∧ BelowCut q d t

theorem top : p.Legal (fun _ _ _ _ => none) := by
  refine ⟨fun _ _ _ _ _ h => by contradiction,?_,?_⟩
  · intro a
    obtain ⟨x,hx⟩ := (p.limit a).2.1
    exact ⟨x,hx,fun _ _ _ _ h => by contradiction⟩
  · intro d hd
    obtain ⟨x,hx⟩ := (p.cutLimit d hd).2.1
    exact ⟨x,hx,by rintro _ _ ⟨_,_,_,_,h⟩; contradiction⟩

variable {p : Easton M}
theorem maxBound (Z : M.Models ZF) {d t s} (o : M.IsOrdinal d)
    (ht : M.mem t d) (hs : M.mem s d) :
    ∃ b, M.mem b d ∧ M.MemberSubset t b ∧ M.MemberSubset s b := by
  rcases o.compare_eq_l Z.1 ht hs with h | h | h
  · subst s
    exact ⟨t,ht,fun _ a => a,fun _ a => a⟩
  · exact ⟨s,hs,(o.mem hs).transitive t h,fun _ a => a⟩
  · exact ⟨t,ht,fun _ a => a,(o.mem ht).transitive s h⟩

theorem Legal.fresh {q} (h : Legal (M := M) p q) (a n x) :
    ∃ z, M.mem z (p.width a) ∧ x ≠ z ∧ Bits.Blank q a n z := by
  obtain ⟨t,ht,bound⟩ := h.size a
  obtain ⟨s,hs,ts⟩ := (p.limit a).2.2 t ht
  have blank z (notin : ¬ M.mem z t) : Bits.Blank q a n z := by
    intro y
    cases bit : q a n z y with
    | none => rfl
    | some b => exact (notin (bound n z y b bit).1).elim
  have o := (p.limit a).1
  by_cases xt : x = t
  · refine ⟨s,hs,fun eq => o.wellOrder.linear.irrefl t ht ((xt.symm.trans eq).symm ▸ ts),blank s ?_⟩
    exact fun st => o.wellOrder.linear.irrefl s hs ((o.mem hs).transitive t ts s st)
  · exact ⟨t,ht,xt,blank t (o.wellOrder.linear.irrefl t ht)⟩

theorem Legal.join (Z : M.Models ZF) {q r} (hq : Legal (M := M) p q) (hr : p.Legal r) :
    p.Legal (Bits.join q r) := by
  have either a n x y b (h : Bits.join q r a n x y = some b) :
      q a n x y = some b ∨ r a n x y = some b := by
    unfold Bits.join at h
    cases e : q a n x y with
    | none => rw [e] at h; exact .inr h
    | some v => rw [e] at h; exact .inl h
  constructor
  · intro a n x y b h
    exact (either a n x y b h).elim (hq.location _ _ _ _ _) (hr.location _ _ _ _ _)
  · intro a
    obtain ⟨t,ht,qt⟩ := hq.size a
    obtain ⟨s,hs,rs⟩ := hr.size a
    obtain ⟨d,hd,td,sd⟩ := maxBound Z (p.limit a).1 ht hs
    refine ⟨d,hd,fun n x y b h => ?_⟩
    rcases either a n x y b h with g | g
    · exact (qt n x y b g).imp (td x) (td y)
    · exact (rs n x y b g).imp (sd x) (sd y)
  · intro d hd
    obtain ⟨t,ht,qt⟩ := hq.support d hd
    obtain ⟨s,hs,rs⟩ := hr.support d hd
    obtain ⟨w,hw,tw,sw⟩ := maxBound Z (p.cutLimit d hd).1 ht hs
    refine ⟨w,hw,?_⟩
    rintro a ha ⟨n,x,y,b,h⟩
    rcases either a n x y b h with g | g
    · exact tw a (qt a ha ⟨n,x,y,b,g⟩)
    · exact sw a (rs a ha ⟨n,x,y,b,g⟩)

theorem Legal.swap (Z : M.Models ZF) {q} (hq : Legal (M := M) p q)
    {a n x z} (hx : M.mem x (p.width a)) (hz : M.mem z (p.width a)) :
    p.Legal (Bits.swap q a n x z) := by
  have old i m u y b (h : Bits.swap q a n x z i m u y = some b) :
      ∃ t, q i m t y = some b ∧ (u = t ∨ (i = a ∧ (u = x ∨ u = z))) := by
    unfold Bits.swap at h
    split at h
    · rename_i eq
      split at h
      · exact ⟨_,h,.inr ⟨eq.1,.inl (by assumption)⟩⟩
      · split at h
        · exact ⟨_,h,.inr ⟨eq.1,.inr (by assumption)⟩⟩
        · exact ⟨_,h,.inl rfl⟩
    · exact ⟨_,h,.inl rfl⟩
  constructor
  · intro i m u y b h
    obtain ⟨t,bit,_⟩ := old i m u y b h
    exact hq.location i m t y b bit
  · intro i
    obtain ⟨w,hw,rows⟩ := hq.size i
    by_cases ia : i = a
    · subst i
      obtain ⟨t,ht,xt⟩ := (p.limit a).2.2 x hx
      obtain ⟨v,hv,zv⟩ := (p.limit a).2.2 z hz
      obtain ⟨d,hd,td,vd⟩ := maxBound Z (p.limit a).1 ht hv
      obtain ⟨e,he,de,we⟩ := maxBound Z (p.limit a).1 hd hw
      refine ⟨e,he,fun m u y b h => ?_⟩
      obtain ⟨r,bit,choice⟩ := old a m u y b h
      refine ⟨?_,we y (rows m r y b bit).2⟩
      rcases choice with rfl | ⟨_,rfl | rfl⟩
      · exact we _ (rows m _ y b bit).1
      · exact de _ (td _ xt)
      · exact de _ (vd _ zv)
    · refine ⟨w,hw,fun m u y b h => ?_⟩
      obtain ⟨t,bit,choice⟩ := old i m u y b h
      obtain rfl := choice.resolve_right (fun h => ia h.1)
      exact rows m _ y b bit
  · intro d hd
    obtain ⟨t,ht,sub⟩ := hq.support d hd
    refine ⟨t,ht,?_⟩
    rintro i hi ⟨m,u,y,b,h⟩
    obtain ⟨t,bit,_⟩ := old i m u y b h
    exact sub i hi ⟨m,t,y,b,bit⟩

end Easton
end KY
