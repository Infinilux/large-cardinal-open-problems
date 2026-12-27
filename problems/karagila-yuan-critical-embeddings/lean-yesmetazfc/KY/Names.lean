import KY.Layers
import KY.Orbit

/-! Algebra of the symmetry argument. Names, ground-coded families and
interpretation are external. Membership, graphs, and ω are internal.
The ground-coding predicates avoid a false closure principle for arbitrary
external sequences. No action on the *values* of names is postulated. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u v w
variable {M : Structure.{u}} {ω κ A : M.Domain}

structure Action (M : Structure.{u}) (ω κ A : M.Domain) where
  G : Type v
  Name : Type w
  one : G
  mul : G → G → G
  inv : G → G
  perm : G → M.Domain → M.Domain → M.Domain → M.Domain
  act : G → Name → Name
  val : Name → M.Domain
  ident : ∀ t, act one t = t
  comp : ∀ g h t, act (mul g h) t = act g (act h t)
  undo : ∀ g t, act (inv g) (act g t) = t
  cancel : ∀ g t, act g (act (inv g) t) = t
  permMul : ∀ g h a n x, perm (mul g h) a n x = perm g a n (perm h a n x)
  permInv : ∀ g a n x, perm (inv g) a n (perm g a n x) = x
  bounded : ∀ g, ∃ γ, M.mem γ κ ∧ ∀ a, M.mem a A → M.mem γ a →
    ∀ n x, perm g a n x = x

namespace Action
variable (s : Action M ω κ A)

def H (m : M.Domain) (g : s.G) : Prop :=
  ∀ a, M.mem a A → ∀ n, M.mem n m → ∀ x, s.perm g a n x = x

def Fixed (m : M.Domain) (t : s.Name) : Prop :=
  ∀ g, s.H m g → s.act g t = t

def Orbit (base : M.Domain → s.Name) (n : M.Domain) (t : s.Name) : Prop :=
  ∃ g, s.act g (base n) = t

theorem decreasing {m n : M.Domain} (sub : M.MemberSubset m n) {g} (hg : s.H n g) : s.H m g :=
  fun a ha b hb => hg a ha b (sub b hb)

theorem normal {m g} (hg : s.H m g) (p : s.G) : s.H m (s.mul (s.inv p) (s.mul g p)) := by
  intro a ha n hn x
  rw [s.permMul,s.permMul,hg a ha n hn,s.permInv]

theorem fixedTranslate {m t} (ht : s.Fixed m t) (p : s.G) : s.Fixed m (s.act p t) := by
  intro g hg
  have h := congrArg (s.act p) (ht _ (s.normal hg p))
  rw [s.comp,s.comp,s.cancel] at h
  exact h

theorem orbitInvariant {b n t} (h : s.Orbit b n t) (p : s.G) : s.Orbit b n (s.act p t) := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨s.mul p g,s.comp p g _⟩

/-- A restricted interface to the symmetric-name interpretation theorem.
Only ground-coded arrays can be interpreted. A ground enumeration does not
yield a function in M unless its entries have one common support. -/
structure Interpretation where
  ground : (M.Domain → s.Name → Prop) → Prop
  groundMap : M.Domain → (M.Domain → s.Name) → Prop
  realize : ∀ D, ground D →
    (∀ i, M.mem i ω → ∀ t, D i t → ∀ p, D i (s.act p t)) →
    ∃ L T, Fn0_d ω T L ∧ ∀ i, M.mem i ω → ∀ B, Rd_entry_d i B L →
      ∀ y, M.mem y B ↔ ∃ t, D i t ∧ s.val t = y
  enumerate : ∀ D, ground D → ∀ i, M.mem i ω →
    ∃ δ f, M.IsOrdinal δ ∧ groundMap δ f ∧
      (∀ j, M.mem j δ → D i (f j)) ∧ ∀ t, D i t → ∃ j, M.mem j δ ∧ f j = t
  evaluate : ∀ δ f, groundMap δ f → ∀ m, M.mem m ω → (∀ j, M.mem j δ → s.Fixed m (f j)) →
    ∃ e T, Fn0_d δ T e ∧ ∀ j, M.mem j δ → Rd_entry_d j (s.val (f j)) e
  pool : ∀ Y : M.Domain, ∃ S : s.Name → Prop,
    (∀ y, M.mem y Y → ∃ t, S t ∧ s.val t = y) ∧
    (∀ t, S t → ∃ m, M.mem m ω ∧ s.Fixed m t) ∧
    (∀ t, S t → ∀ p, S (s.act p t)) ∧
    ground (fun m t => S t ∧ s.Fixed m t)

theorem layers (r : s.Interpretation) : Layers ω := by
  intro Y
  obtain ⟨S,cov,support,stable,ground⟩ := r.pool Y
  let D := fun m t => S t ∧ s.Fixed m t
  obtain ⟨L,T,func,read⟩ := r.realize D ground fun _ _ t ht p =>
    ⟨stable t ht.1 p,s.fixedTranslate ht.2 p⟩
  refine ⟨L,T,func,?_,?_⟩
  · intro y hy
    obtain ⟨t,st,yt⟩ := cov y hy
    obtain ⟨m,hm,fix⟩ := support t st
    obtain ⟨B,_,mb⟩ := func.2.1 m hm
    exact ⟨m,hm,B,mb,(read m hm B mb y).mpr ⟨t,⟨st,fix⟩,yt⟩⟩
  · intro m B mb
    have hm := (func.bound_l mb).1
    obtain ⟨δ,f,ord,gf,into,onto⟩ := r.enumerate D ground m hm
    obtain ⟨e,U,fe,graph⟩ := r.evaluate δ f gf m hm (fun j hj => (into j hj).2)
    refine ⟨δ,e,ord,fe.retarget_l ?_,?_⟩
    · intro j y jy
      have jδ := (fe.bound_l jy).1
      have h := graph j jδ
      exact (read m hm B mb y).mpr ⟨f j,into j jδ,
        fe.2.2 j jδ _ (fe.bound_l h).2 y (fe.bound_l jy).2 h jy⟩
    · intro y hy
      obtain ⟨t,dt,rfl⟩ := (read m hm B mb y).mp hy
      obtain ⟨j,hj,rfl⟩ := onto t dt
      exact ⟨j,hj,graph j hj⟩

theorem orbitSequence (r : s.Interpretation) {b} (ground : r.ground (s.Orbit b)) :
    ∃ O, ∀ n, M.mem n ω → ∀ f, InOrbit O n f ↔ ∃ p, s.val (s.act p (b n)) = f := by
  obtain ⟨O,T,fn,read⟩ := r.realize _ ground (fun _ _ _ ht p => s.orbitInvariant ht p)
  refine ⟨O,fun n hn f => ?_⟩
  constructor
  · rintro ⟨B,nb,fb⟩
    obtain ⟨t,⟨p,rfl⟩,eq⟩ := (read n hn B nb f).mp fb
    exact ⟨p,eq⟩
  · rintro ⟨p,rfl⟩
    obtain ⟨B,_,nb⟩ := fn.2.1 n hn
    exact ⟨B,nb,(read n hn B nb _).mpr ⟨_,⟨p,rfl⟩,rfl⟩⟩
end Action
end KY
