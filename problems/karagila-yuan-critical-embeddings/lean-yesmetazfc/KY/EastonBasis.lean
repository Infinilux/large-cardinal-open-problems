import KY.EastonTower
import KY.SymmetricTransfer

/-! The guard reads the entire uniform tower from one ground parameter.
In particular the support bound is a ground natural, even when the
ground model is externally ill-founded. -/
namespace KY.Product
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel Guarded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {s : Layout M} {a n x y b p q r t d F J L : M.Domain}

variable {P : Order M} {H : M.Domain}

set_predicate Supported / supportedCode (z t) in M :=
  ⟪∃ d F, entry_sat_l(d,F,z) ∧ ∀ J, entry_sat_l(d,J,z) → nmap_sat_l(J,t,t)⟫

noncomputable def uniform : Guard where
  body := supportedCode (.bound 1) (.bound 0)
  closed := by simp -implicitDefEqProofs

abbrev Index (s : Layout M) := {n // M.mem n s.ω}

variable (S : System s P H)
include Z S
theorem System.read (t : M.Domain) (nt : Name_d M P.B t) :
    Allowed uniform P t ↔ ∃ d : Index s, ∀ F, M.mem F H →
      Level F s.W d.val → Nmap_d M F t t := by
  have rd : Allowed uniform P t ↔ Supported P.z t := by
    unfold Allowed Admit
    simp only [uniform,supportedCode_sat_l Z.1]
    exact and_iff_right nt
  rw [rd]
  constructor
  · rintro ⟨d,F,e,h⟩
    have hd := ((S.tower d F).mp e).1
    exact ⟨⟨d,hd⟩,fun J hj l => h J ((S.tower d J).mpr ⟨hd,hj,l⟩)⟩
  · rintro ⟨⟨d,hd⟩,h⟩
    obtain ⟨F,hf,e⟩ := S.group.ident Z
    refine ⟨d,F,(S.tower _ _).mpr ⟨hd,hf,?_⟩,fun J j =>
      h J ((S.tower _ _).mp j).2.1 ((S.tower _ _).mp j).2.2⟩
    intro a w _ n _ x _ p q pq y b
    rw [((e _ _).mp pq).2]

noncomputable def System.basis (Z : M.Models ZF) (S : System s P H) : Basis uniform P H (Index s) where
  act F h := ((S.group F).mp h).1
  ident := S.group.ident Z
  inverse _ h := S.group.inverse Z h
  compose _ h _ k := S.group.compose Z h k
  top := by
    have b := (S.poset.member _).mpr s.top
    refine ⟨⟨_,b,fun e => S.poset.outside (e ▸ b)⟩,fun p =>
      (S.poset.order _ _).mpr ⟨p.property.1,b,fun v hv => (s.empty v hv).elim⟩,?_⟩
    exact fun F h => topFixed Z S.poset (((S.group F).mp h).1)
  level d F := Level F s.W d.val
  inhabited := ⟨s.O,s.zeroMem Z⟩
  refines := by
    intro d e
    obtain ⟨t,ht,dt,et⟩ := Easton.maxBound Z s.limω.1 d.property e.property
    exact ⟨⟨t,ht⟩,fun _ _ f => ⟨fun a w h n hn => f a w h n (dt n hn),
      fun a w h n hn => f a w h n (et n hn)⟩⟩
  conjugate _ h d := ⟨d,fun _ j l => S.group.conjugate Z h d.property j l⟩
  read := S.read Z

theorem System.extension (e : Nat → M.Domain) (he : Function.Surjective e) (p : P.Pos) :
    ∃ G, Generic_d M P.B P.R P.z G ∧ G p.val ∧
      (model ((S.basis Z).pool Z) G).Models ZF := by
  obtain ⟨G,g,h⟩ := P.through e he p
  exact ⟨G,g,h,(S.basis Z).zf Z g⟩

theorem System.support {t} (h : Allowed (hsGuard uniform) P t) :
    ∃ d : Index s, ∀ F, M.mem F H → Level F s.W d.val → Nmap_d M F t t :=
  (S.read Z t (hsRoot Z h).1).mp (hsRoot Z h)
end KY.Product
