import KYSyntacticForceEquivariance
import KYPortableNameMoveSupport

/-! Both directions of membership in the exact native HS guard are
produced from actual inverse condition actions and support conjugation. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 850000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def ConditionInverse (Q Act g h : A) : Prop :=
  ∀ p q, R p Q → R q Q → (CondMove R M Act g p q ↔ CondMove R M Act h q p)

private def reverseAt {n : ℕ} (Q Act g h z a : Fin n) : Formula n :=
  Axioms.all (Axioms.imp
    (moveQueryAt a.succ 0 Q.succ Act.succ g.succ z.succ)
    (moveQueryAt 0 a.succ Q.succ Act.succ h.succ z.succ))

theorem moves_inverse {Q Act g h z a b : A} (I : ConditionInverse R M Q Act g h)
    (hm : Moves R M Q Act g z a b) :
    Moves R M Q Act h z b a := by
  obtain ⟨D,hD,ha,_⟩ := childCover_of_ZF R M Q a a
  let IsRev (x : A) := ∀ y, Moves R M Q Act g z x y → Moves R M Q Act h z y x
  let DefRev : Def R (fun x => ¬ IsRev x) :=
    ⟨5,.not (reverseAt 1 2 3 4 5 0),![Q,Act,g,h,z],fun x => by
      simp only [reverseAt,IsRev,realize,Axioms.realize_all,Axioms.realize_imp,realize_moveQuery R M]
      rfl⟩
  have step : ∀ x, R x D → IsRev x := by
    apply inductionOn_def R M (child_setWF R M Q D) DefRev
    intro x hx ih y hxy
    have edge := (moves_iff_steps R M Q Act g z x y).1 hxy
    apply (moves_iff_steps R M Q Act h z y x).2
    constructor
    · intro q d hq hd
      obtain ⟨p,c,hp,hc,hpq,hcd⟩ := edge.2 q d hq hd
      have hch : child R M Q c x := ⟨p,hp,hc⟩
      exact ⟨p,c,hp,hc,(I p q hp hq).1 hpq,ih c (hD x hx c hch) hch d hcd⟩
    · intro p c hp hc
      obtain ⟨q,d,hq,hd,hpq,hcd⟩ := edge.1 p c hp hc
      have hch : child R M Q c x := ⟨p,hp,hc⟩
      exact ⟨q,d,hq,hd,(I p q hp hq).1 hpq,ih c (hD x hx c hch) hch d hcd⟩
  exact step a ha b hm

private theorem proper_of_closedHS {Q G I C Act z a : A} (ha : ClosedHS R M a Q G I C Act z) :
    Proper R M Q a := by
  intro b hb
  obtain ⟨D,hD,hcl,h⟩ := ha
  have hr := rankedReach_mem_closed R M hb hD hcl
  exact (realize_labelled R M 0 1 (![b,Q,G,I,C,Act,z] : Fin 7 → A)).1 (h b hr).1

theorem closedHS_moves_exists {Q G I C Act z g a : A} (tot : CondTotal R M Q Act g)
    (uniq : CondUnique R M Q Act g) (conj : ConjugatesSupports R M Q G I C Act g)
    (ha : ClosedHS R M a Q G I C Act z) :
    ∃ b, ClosedHS R M b Q G I C Act z ∧ Moves R M Q Act g z a b := by
  obtain ⟨b,⟨hb,hm⟩,_⟩ := exact_moved_name R M tot uniq (proper_of_closedHS R M ha)
  exact ⟨b,moves_closedHS R M conj ha hb hm,hm⟩

theorem native_acts_on_codes (Q G I C Act g h : A)
    (iso : ConditionIso R M Q Act g) (inv : ConditionInverse R M Q Act g h)
    (uniG : CondUnique R M Q Act g) (uniH : CondUnique R M Q Act h)
    (conjG : ConjugatesSupports R M Q G I C Act g)
    (conjH : ConjugatesSupports R M Q G I C Act h) :
    ActsOnCodes R M nativeHSGuard Q (canonicalTags R M)
      ![G,I,C,Act,InternalOmega.zero R M] Act g (InternalOmega.zero R M) := by
  let vals := nativeValues R M Q G I C Act
  let z := InternalOmega.zero R M
  have read (a : A) : realize R nativeLanguage.hs (extend a vals) ↔ ClosedHS R M a Q G I C Act z :=
    realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend a vals)
  have isoH : CondTotal R M Q Act h := by
    intro q hq
    obtain ⟨p,hp,hpq⟩ := iso.receive q hq
    exact ⟨p,hp,(inv p q hp hq).1 hpq⟩
  constructor
  · intro a
    obtain ⟨b,hb,hm⟩ := closedHS_moves_exists R M iso.send uniG conjG ((read a.val).1 a.property)
    exact ⟨⟨b,(read b).2 hb⟩,hm⟩
  · intro b
    obtain ⟨a,ha,hm⟩ := closedHS_moves_exists R M isoH uniH conjH ((read b.val).1 b.property)
    exact ⟨⟨a,(read a).2 ha⟩,moves_inverse R M (fun q p hq hp => (inv p q hp hq).symm) hm⟩

#print axioms moves_inverse
#print axioms native_acts_on_codes
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
