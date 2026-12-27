import Mathlib.Tactic.FinCases
import KYSyntacticClosedHS

set_option Elab.async false
set_option maxHeartbeats 1000000

/-! The original ranked reachability certificate, interpreted entirely in an
arbitrary source model, agrees with membership in every actual owned
child-closed set through the root. No external well foundedness or standard
rank tags are required. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction CanonicalDecoder GroundHS
open KYGroundModel.GroundOrbit (relabel realize_relabel)

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def ReachEdge (T x t : A) : Prop :=
  R (pair R M x t) T

def RankCertificate (Q root T : A) : Prop :=
  ∀ x t, ReachEdge R M T x t →
    x=root ∨ ∃ y s, R s t ∧ ReachEdge R M T y s ∧ child R M Q x y

def RankedReach (Q root x : A) : Prop :=
  ∃ T t, ReachEdge R M T x t ∧ RankCertificate R M Q root T

theorem realize_reachAt_any {n : ℕ} (a b Q : Fin n) (ρ : Fin n → A) :
    realize R (reachAt a b Q) ρ ↔ RankedReach R M (ρ Q) (ρ a) (ρ b) := by
  simp only [reachAt,realize,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_disj,
    realize_pairMemAt_any R M,realize_childAt_any R M,RankedReach,RankCertificate,ReachEdge]
  rfl

def badTagDef (T d : A) : InternalZF.Def R
    (fun t => ∃ x, ReachEdge R M T x t ∧ ¬ R x d) where
  n := 2
  formula := .ex ((pairMemAt 2 0 1).and (.not (.mem 0 3)))
  env := ![T,d]
  exact := fun t => by
    simp only [realize,realize_pairMemAt_any R M,ReachEdge]
    rfl

theorem tag_in_bound {T x t : A} (h : ReachEdge R M T x t) :
    R t (sUnion R M (sUnion R M T)) :=
  (mem_sUnion R M _ _).2 ⟨upair R M x t,
    (mem_sUnion R M _ _).2 ⟨pair R M x t,h,(mem_upair R M _ _ _).2 (.inr rfl)⟩,
    (mem_upair R M _ _ _).2 (.inr rfl)⟩

theorem rankedReach_mem_closed {Q a x d : A} (h : RankedReach R M Q a x)
    (ha : R a d) (hd : ChildClosed R M Q d) : R x d := by
  obtain ⟨T,t,ht,cert⟩ := h
  by_contra hx
  let D := badTagDef R M T d
  let bad := InternalZF.sep R M (sUnion R M (sUnion R M T)) D
  have bad_at (z : A) : R z bad ↔ ∃ b, ReachEdge R M T b z ∧ ¬ R b d := by
    refine (mem_sep R M _ D z).trans ⟨And.right,?_⟩
    rintro ⟨b,hb,hn⟩
    exact ⟨tag_in_bound R M hb,b,hb,hn⟩
  obtain ⟨z,hz,hmin⟩ := (Axioms.realize_axFoundation _).1 (M _ .foundation)
    bad ⟨t,(bad_at t).2 ⟨x,ht,hx⟩⟩
  obtain ⟨b,hb,hn⟩ := (bad_at z).1 hz
  rcases cert b z hb with he | ⟨c,w,hw,ht',hc⟩
  · exact hn (he.symm ▸ ha)
  · have hN : ¬ R c d := fun h => hn (hd c h b hc)
    exact hmin w hw ((bad_at w).2 ⟨c,ht',hN⟩)

theorem rankedReach_self (Q a : A) : RankedReach R M Q a a := by
  let z := InternalOmega.zero R M
  let T := single R M (pair R M a z)
  refine ⟨T,z,(mem_single R M _ _).2 rfl,?_⟩
  intro x t h
  exact .inl (pair_inj R M ((mem_single R M _ _).1 h)).1

theorem rankedReach_child {Q a x b : A} (h : RankedReach R M Q a x)
    (hb : child R M Q b x) : RankedReach R M Q a b := by
  obtain ⟨T,t,ht,cert⟩ := h
  let s := InternalOmega.succ R M t
  let U := union R M T (single R M (pair R M b s))
  have mem (c z : A) : ReachEdge R M U c z ↔
      ReachEdge R M T c z ∨ (c=b ∧ z=s) := by
    refine (mem_union R M _ _ _).trans (Iff.rfl.or ((mem_single R M _ _).trans ?_))
    exact ⟨pair_inj R M,fun ⟨rfl,rfl⟩ => rfl⟩
  refine ⟨U,s,(mem _ _).2 (.inr ⟨rfl,rfl⟩),?_⟩
  intro c z hz
  rcases (mem c z).1 hz with hz | ⟨rfl,rfl⟩
  · rcases cert c z hz with h | ⟨y,w,hw,he,hy⟩
    · exact .inl h
    · exact .inr ⟨y,w,hw,(mem _ _).2 (.inl he),hy⟩
  · exact .inr ⟨x,t,(InternalOmega.mem_succ R M _ _).2 (.inl rfl),
      (mem _ _).2 (.inl ht),hb⟩

def reachDef (Q a : A) : InternalZF.Def R (RankedReach R M Q a) :=
  ⟨2,reachAt 2 0 1,![Q,a],fun x => realize_reachAt_any R M 2 0 1 (extend x ![Q,a])⟩

theorem rankedReach_iff_every_owned_closed (Q a b : A) :
    RankedReach R M Q a b ↔ ∀ d, R a d → ChildClosed R M Q d → R b d := by
  constructor
  · exact fun h d ha hd => rankedReach_mem_closed R M h ha hd
  · intro h
    obtain ⟨B,hB,ha,_⟩ := childCover_of_ZF R M Q a b
    let D := reachDef R M Q a
    let d := InternalZF.sep R M B D
    have hd0 : R a d := (mem_sep R M B D a).2 ⟨ha,rankedReach_self R M Q a⟩
    have hd : ChildClosed R M Q d := by
      intro x hx y hy
      obtain ⟨hxB,hReach⟩ := (mem_sep R M B D x).1 hx
      exact (mem_sep R M B D y).2 ⟨hB x hxB y hy,rankedReach_child R M hReach hy⟩
    exact ((mem_sep R M B D b).1 (h d hd0 hd)).2

theorem realize_admittedHSAt_any {n : ℕ} (a Q groups indices incidence actions zero : Fin n)
    (ρ : Fin n → A) :
    realize R (admittedHSAt a Q groups indices incidence actions zero) ρ ↔
      ClosedHS R M (ρ a) (ρ Q) (ρ groups) (ρ indices) (ρ incidence) (ρ actions) (ρ zero) := by
  rw [closedHS_iff_every_internal_descendant]
  simp only [admittedHSAt,decodesAt,uniformHSAt,realize,Axioms.realize_all,Axioms.realize_imp,
    realize_reachAt_any R M,← rankedReach_iff_every_owned_closed R M]
  have e (b : A) : LocalNameOK R b (ρ Q) (ρ groups) (ρ indices) (ρ incidence) (ρ actions) (ρ zero) ↔
      realize R (rootLabelledAt 0 Q.succ) (extend b ρ) ∧
      realize R (uniformSymAt 0 Q.succ groups.succ indices.succ incidence.succ actions.succ zero.succ)
        (extend b ρ) := by
    let g : Fin 7 → Fin (n+1) := ![0,Q.succ,groups.succ,indices.succ,incidence.succ,actions.succ,zero.succ]
    have ev : extend b ρ ∘ g =
        (![b,ρ Q,ρ groups,ρ indices,ρ incidence,ρ actions,ρ zero] : Fin 7 → A) := by
      funext i
      fin_cases i <;> rfl
    unfold LocalNameOK
    rw [realize]
    change _ ↔ (realize R (relabel g (rootLabelledAt 0 1)) (extend b ρ) ∧
      realize R (relabel g (uniformSymAt 0 1 2 3 4 5 6)) (extend b ρ))
    rw [realize_relabel,realize_relabel,ev]
  constructor
  · rintro ⟨label,sym⟩ b hb
    exact (e b).2 ⟨label b hb,sym b hb⟩
  · intro h
    exact ⟨fun b hb => ((e b).1 (h b hb)).1,fun b hb => ((e b).1 (h b hb)).2⟩

/-- The old guard in the exact native compiler is truly closed under
actual name children in any source model, via internal Foundation. -/
theorem native_HSCode_child (Q groups indices incidence actions : A)
    (a : HSCode R nativeLanguage (nativeValues R M Q groups indices incidence actions))
    (b : A) (h : child R M Q b a.val) :
    realize R nativeLanguage.hs (extend b (nativeValues R M Q groups indices incidence actions)) :=
  (realize_admittedHSAt_any R M 0 1 5 6 7 8 9
    (extend b (nativeValues R M Q groups indices incidence actions))).2
    (closedHS_child R M
      ((realize_admittedHSAt_any R M 0 1 5 6 7 8 9
        (extend a.val (nativeValues R M Q groups indices incidence actions))).1 a.property) h)

#print axioms rankedReach_iff_every_owned_closed
#print axioms native_HSCode_child
end KaragilaYuan.SyntacticForcingModel.InternalAtomic
