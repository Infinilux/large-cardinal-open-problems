import KYPortableCheckEval

set_option Elab.async false
set_option maxHeartbeats 2300000

/-! Atomic equality on literal check names never identifies distinct
source sets. The induction predicate is a fixed pure formula in the
source model; the generic is not a parameter of its Separation. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def checkCollisionAt {n} (a top Q e m r : Fin n) : Formula n :=
  let up (j : Fin n) := j.succ.succ.succ.succ
  let f : Formula (n+4) :=
    (Formula.mem 0 (up Q)).and ((Formula.not (Formula.eq (up a) 3)).and
      ((checkAt (up top) (up a) 2).and
        ((checkAt (up top) 3 1).and (queryAt 0 2 1 (up Q) (up e) (up m) (up r) (up e)))))
  .ex (.ex (.ex (.ex f)) )

theorem realize_checkCollisionAt {n} (a top Q e m r : Fin n) (ρ : Fin n → A)
    (Z : Tags (A:=A)) (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) :
    realize R (checkCollisionAt a top Q e m r) ρ ↔
      ∃ b x y p, R p (ρ Q) ∧ ρ a≠b ∧ Check R (ρ top) (ρ a) x ∧
        Check R (ρ top) b y ∧ Atom R M (ρ Q) Z p x y Z.eq := by
  simp only [checkCollisionAt,realize,realize_checkAt R]
  apply exists_congr; intro b
  apply exists_congr; intro x
  apply exists_congr; intro y
  apply exists_congr; intro p
  apply Iff.and Iff.rfl
  apply Iff.and Iff.rfl
  apply Iff.and Iff.rfl
  apply Iff.and Iff.rfl
  let up (i : Fin n) := i.succ.succ.succ.succ
  let η := extend p (extend y (extend x (extend b ρ)))
  have hz : η (up e)=Z.eq := he
  refine (realize_queryAt R M 0 2 1 (up Q) (up e) (up m) (up r) (up e) η
    Z hz (show η (up m)=Z.mem from hm) (show η (up r)=Z.rev from hr)).trans ?_
  change Atom R M (ρ Q) Z p x y (η (up e)) ↔ _
  rw [hz]

include M in
theorem atom_eq_check {Q top : A} (Z : Tags (A:=A))
    (ht : R top Q) (htop : ∀ q, R q Q → le R q top)
    {a b x y p : A} (ha : Check R top a x) (hb : Check R top b y)
    (hp : R p Q) (hEq : Atom R M Q Z p x y Z.eq) :
    a=b := by
  let bad (a : A) := ∃ b x y p, R p Q ∧ a≠b ∧ Check R top a x ∧
    Check R top b y ∧ Atom R M Q Z p x y Z.eq
  let φ : Def R bad := ⟨5,checkCollisionAt 0 1 2 3 4 5,![top,Q,Z.eq,Z.mem,Z.rev],
    fun a => realize_checkCollisionAt R M 0 1 2 3 4 5
      (extend a ![top,Q,Z.eq,Z.mem,Z.rev]) Z rfl rfl rfl⟩
  obtain ⟨D,haD,hD⟩ := InternalOmega.exists_transitive_bound R M a
  have hWF : SetWF R D R := by
    intro s _ hs
    obtain ⟨z,hz,hm⟩ := (Axioms.realize_axFoundation R).mp (M _ .foundation) s hs
    exact ⟨z,hz,fun w hw hW => hm w hW hw⟩
  have all : ∀ a, R a D → ¬ bad a := by
    refine inductionOn_def R M hWF
      (show Def R (fun a => ¬ ¬ bad a) from
        ⟨φ.n,φ.formula,φ.env,fun a => (φ.exact a).trans not_not.symm⟩) ?_
    intro a haD ih
    rintro ⟨b,x,y,p,hp,hne,ha,hb,E,T,hE,hx,hy,hT,hC⟩
    have eqTag := (mem_tagSet R M Z Z.eq).mpr (.inl rfl)
    have eq := (equality_unfold R M Q E Z hT hx hy hp).mp hC
    have entry {a x b : A} (ha : Check R top a x) (hb : R b a) :
        ∃ z, Check R top b z ∧ R (pair R M top z) x := by
      obtain ⟨z,hz⟩ := check_child R ha hb
      exact ⟨z,hz,(check_entry_pair R M ha top z).mpr ⟨rfl,b,hb,hz⟩⟩
    apply hne
    apply ext R M a b
    intro c
    constructor
    · intro hc
      obtain ⟨v,hv,hvX⟩ := entry ha hc
      have hvE := hE x hx v ⟨top,ht,hvX⟩
      have mem := eq.1 top ht v hvX p hp (fun _ h => h) (htop p hp)
      obtain ⟨s,hs,_,q,hq,w,hw,_,hEw⟩ :=
        (membership_unfold R M Q E Z hT hvE hy hp).mp mem p hp (fun _ h => h)
      have hwE := hE y hy w ⟨q,hq,hw⟩
      obtain ⟨_,c',hc',hw'⟩ := (check_entry_pair R M hb q w).mp hw
      have atom := (atom_read R M Q E Z hE hT hvE hwE hs eqTag).mpr hEw
      have ee : c=c' := by
        by_contra hne
        exact ih c (hD hc haD) hc ⟨c',v,w,s,hs,hne,hv,hw',atom⟩
      exact ee.symm ▸ hc'
    · intro hc
      obtain ⟨w,hw,hwY⟩ := entry hb hc
      have hwE := hE y hy w ⟨top,ht,hwY⟩
      have mem := eq.2 top ht w hwY p hp (fun _ h => h) (htop p hp)
      obtain ⟨s,hs,_,q,hq,v,hv,_,hEv⟩ :=
        (reverse_unfold R M Q E Z hT hx hwE hp).mp mem p hp (fun _ h => h)
      have hvE := hE x hx v ⟨q,hq,hv⟩
      obtain ⟨_,c',hc',hv'⟩ := (check_entry_pair R M ha q v).mp hv
      have atom := (atom_read R M Q E Z hE hT hvE hwE hs eqTag).mpr hEv
      have ee : c'=c := by
        by_contra hne
        exact ih c' (hD hc' haD) hc' ⟨c,v,w,s,hs,hne,hv',hw,atom⟩
      exact ee ▸ hc'
  by_contra hne
  exact all a haD ⟨b,x,y,p,hp,hne,ha,hb,hEq⟩

#print axioms atom_eq_check
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
