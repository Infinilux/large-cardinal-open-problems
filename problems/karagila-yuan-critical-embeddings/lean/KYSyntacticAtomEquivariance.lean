import KYSyntacticAtomSemantic
import KYPortableNameMove

/-! Equivariance of literal recursive atom forcing in arbitrary source
models. The only action input is the genuine order isomorphism on the
condition codes. The two-way movement of edges comes from the existing
internally defined name-move query. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction GroundHS GroundDischarge
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 750000
set_option linter.style.haveILetI false

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q Act g z : A) (Z : Tags (A:=A))

structure ConditionIso : Prop where
  send : ∀ p, R p Q → ∃ p', R p' Q ∧ CondMove R M Act g p p'
  receive : ∀ p', R p' Q → ∃ p, R p Q ∧ CondMove R M Act g p p'
  order : ∀ p p' q q', R p Q → R p' Q → R q Q → R q' Q →
    CondMove R M Act g p p' → CondMove R M Act g q q' → (le R p q ↔ le R p' q')

def AtomTransport (a b : A) : Prop :=
  ∀ a' b' p p', R p Q → R p' Q → CondMove R M Act g p p' →
    Moves R M Q Act g z a a' → Moves R M Q Act g z b b' →
    (Atom R M Q Z p a b Z.eq ↔ Atom R M Q Z p' a' b' Z.eq) ∧
    (Atom R M Q Z p a b Z.mem ↔ Atom R M Q Z p' a' b' Z.mem) ∧
    (Atom R M Q Z p b a Z.mem ↔ Atom R M Q Z p' b' a' Z.mem)

private def transportAt {n} (Q Act g z e m r a b : Fin n) : Formula n :=
  let s (i : Fin n) := i.succ.succ.succ.succ
  let eF (p x y tag : Fin (n+4)) := queryAt p x y (s Q) (s e) (s m) (s r) tag
  Axioms.all (Axioms.all (Axioms.all (Axioms.all
    (Axioms.imp (.mem 1 (s Q)) (Axioms.imp (.mem 0 (s Q))
      (Axioms.imp (innerPairAt (s Act) (s g) 1 0)
        (Axioms.imp (moveQueryAt (s a) 3 (s Q) (s Act) (s g) (s z))
          (Axioms.imp (moveQueryAt (s b) 2 (s Q) (s Act) (s g) (s z))
            ((Axioms.equiv (eF 1 (s a) (s b) (s e)) (eF 0 3 2 (s e))).and
              ((Axioms.equiv (eF 1 (s a) (s b) (s m)) (eF 0 3 2 (s m))).and
                (Axioms.equiv (eF 1 (s b) (s a) (s m)) (eF 0 2 3 (s m)))))))))))))

private theorem realize_transportAt {n} (q act gr zero e m r a b : Fin n) (ρ : Fin n → A)
    (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) :
    realize R (transportAt q act gr zero e m r a b) ρ ↔
      AtomTransport R M (ρ q) (ρ act) (ρ gr) (ρ zero) Z (ρ a) (ρ b) := by
  simp only [transportAt,AtomTransport,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,realize,
    realize_condMove R M,realize_moveQuery R M]
  have ee (a' b' p p' : A) (i j k t : Fin (n+4)) :=
    realize_queryAt R M i j k q.succ.succ.succ.succ e.succ.succ.succ.succ
      m.succ.succ.succ.succ r.succ.succ.succ.succ t (extend p' (extend p (extend b' (extend a' ρ))))
      Z he hm hr
  simp only [ee]
  change _ ↔ _
  simp only [show ∀ a' b' p p' : A,
    extend p' (extend p (extend b' (extend a' ρ))) e.succ.succ.succ.succ = Z.eq from
    fun _ _ _ _ => he,
    show ∀ a' b' p p' : A,
    extend p' (extend p (extend b' (extend a' ρ))) m.succ.succ.succ.succ = Z.mem from
    fun _ _ _ _ => hm]
  rfl

private def nodeAt {n} (q action g zero e m r x : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.imp (pairAt x.succ.succ 1 0)
    (transportAt q.succ.succ action.succ.succ g.succ.succ zero.succ.succ
      e.succ.succ m.succ.succ r.succ.succ 1 0)))

private def NodeTransport (x : A) : Prop :=
  ∀ a b, x=pair R M a b → AtomTransport R M Q Act g z Z a b

private def badNodeDef : Def R (fun x => ¬ NodeTransport R M Q Act g z Z x) :=
  ⟨7,.not (nodeAt 1 2 3 4 5 6 7 0),![Q,Act,g,z,Z.eq,Z.mem,Z.rev],fun x => by
    simp only [nodeAt,NodeTransport,realize,Axioms.realize_all,Axioms.realize_imp,realize_pairAt_any R M]
    exact not_congr (forall_congr' (fun a => forall_congr' (fun b => imp_congr Iff.rfl
      (realize_transportAt R M Z 3 4 5 6 7 8 9 1 0
        (extend b (extend a (extend x ![Q,Act,g,z,Z.eq,Z.mem,Z.rev]))) rfl rfl rfl))))⟩

private theorem atom_eq_flip (cov : ChildCover R M Q) {p a b : A} (hp : R p Q) :
    Atom R M Q Z p a b Z.eq ↔ Atom R M Q Z p b a Z.eq := by
  obtain ⟨D,hD,ha,hb⟩ := cov a b
  obtain ⟨T,hT⟩ := exists_atomic_table R M Q D Z hD
  have e := (mem_tagSet R M Z Z.eq).2 (.inl rfl)
  exact (atom_read R M Q D Z hD hT ha hb hp e).trans
    ((atlas_symmetry R M Q D Z T hT hD a ha b hb p hp).1.trans
      (atom_read R M Q D Z hD hT hb ha hp e).symm)

/-- Transport of the membership clause from child-equality transport,
with the direction of the move supplied by the actual condition action. -/
private theorem transfer_mem (cov : ChildCover R M Q) (I : ConditionIso R M Q Act g)
    {a b a' b' p p' : A} (hp : R p Q) (hp' : R p' Q) (hpp' : CondMove R M Act g p p')
    (hb : Moves R M Q Act g z b b')
    (ih : ∀ y y', child R M Q y b → Moves R M Q Act g z y y' →
      ∀ s s', R s Q → R s' Q → CondMove R M Act g s s' →
      (Atom R M Q Z s a y Z.eq ↔ Atom R M Q Z s' a' y' Z.eq)) :
    Atom R M Q Z p a b Z.mem ↔ Atom R M Q Z p' a' b' Z.mem := by
  have edge := (moves_iff_steps R M Q Act g z b b').1 hb
  refine (atom_membership_unfold R M Q Z cov (a:=a) (b:=b) hp).trans
    (Iff.trans ?_ (atom_membership_unfold R M Q Z cov (a:=a') (b:=b') hp').symm)
  constructor
  · intro h q' hq' hq'p'
    obtain ⟨q,hq,hqq'⟩ := I.receive q' hq'
    obtain ⟨s,hs,hsq,r,hr,y,hy,hsr,he⟩ :=
      h q hq ((I.order q q' p p' hq hq' hp hp' hqq' hpp').2 hq'p')
    obtain ⟨r',y',hr',hy',hrr',hyy'⟩ := edge.1 r y hr hy
    obtain ⟨s',hs',hss'⟩ := I.send s hs
    exact ⟨s',hs',(I.order s s' q q' hs hs' hq hq' hss' hqq').1 hsq,
      r',hr',y',hy',(I.order s s' r r' hs hs' hr hr' hss' hrr').1 hsr,
      (ih y y' ⟨r,hr,hy⟩ hyy' s s' hs hs' hss').1 he⟩
  · intro h q hq hqp
    obtain ⟨q',hq',hqq'⟩ := I.send q hq
    obtain ⟨s',hs',hsq',r',hr',y',hy',hsr',he⟩ :=
      h q' hq' ((I.order q q' p p' hq hq' hp hp' hqq' hpp').1 hqp)
    obtain ⟨r,y,hr,hy,hrr',hyy'⟩ := edge.2 r' y' hr' hy'
    obtain ⟨s,hs,hss'⟩ := I.receive s' hs'
    exact ⟨s,hs,(I.order s s' q q' hs hs' hq hq' hss' hqq').2 hsq',
      r,hr,y,hy,(I.order s s' r r' hs hs' hr hr' hss' hrr').2 hsr',
      (ih y y' ⟨r,hr,hy⟩ hyy' s s' hs hs' hss').2 he⟩

/-- A single equality-side clause of the recursion transports using the
actual movement of its root and child-membership transport. -/
private theorem transfer_side (I : ConditionIso R M Q Act g)
    {a b a' b' p p' : A} (hp : R p Q) (hp' : R p' Q) (hpp' : CondMove R M Act g p p')
    (ha : Moves R M Q Act g z a a')
    (ih : ∀ y y', child R M Q y a → Moves R M Q Act g z y y' →
      ∀ q q', R q Q → R q' Q → CondMove R M Act g q q' →
      (Atom R M Q Z q y b Z.mem ↔ Atom R M Q Z q' y' b' Z.mem)) :
    (∀ r, R r Q → ∀ y, R (pair R M r y) a → ∀ q, R q Q → le R q p → le R q r →
        Atom R M Q Z q y b Z.mem) ↔
    (∀ r', R r' Q → ∀ y', R (pair R M r' y') a' → ∀ q', R q' Q → le R q' p' → le R q' r' →
        Atom R M Q Z q' y' b' Z.mem) := by
  have edge := (moves_iff_steps R M Q Act g z a a').1 ha
  constructor
  · intro h r' hr' y' hy' q' hq' hq'p' hq'r'
    obtain ⟨r,y,hr,hy,hrr',hyy'⟩ := edge.2 r' y' hr' hy'
    obtain ⟨q,hq,hqq'⟩ := I.receive q' hq'
    exact (ih y y' ⟨r,hr,hy⟩ hyy' q q' hq hq' hqq').1
      (h r hr y hy q hq ((I.order q q' p p' hq hq' hp hp' hqq' hpp').2 hq'p')
        ((I.order q q' r r' hq hq' hr hr' hqq' hrr').2 hq'r'))
  · intro h r hr y hy q hq hqp hqr
    obtain ⟨r',y',hr',hy',hrr',hyy'⟩ := edge.1 r y hr hy
    obtain ⟨q',hq',hqq'⟩ := I.send q hq
    exact (ih y y' ⟨r,hr,hy⟩ hyy' q q' hq hq' hqq').2
      (h r' hr' y' hy' q' hq' ((I.order q q' p p' hq hq' hp hp' hqq' hpp').1 hqp)
        ((I.order q q' r r' hq hq' hr hr' hqq' hrr').1 hqr))

private theorem prove_transport (cov : ChildCover R M Q) (I : ConditionIso R M Q Act g) (a b : A)
    (left : ∀ y, child R M Q y a → AtomTransport R M Q Act g z Z y b)
    (right : ∀ y, child R M Q y b → AtomTransport R M Q Act g z Z a y) :
    AtomTransport R M Q Act g z Z a b := by
  intro a' b' p p' hp hp' hpp' ha hb
  refine ⟨?_,?_,?_⟩
  · refine (atom_equality_unfold R M Q Z cov (a:=a) (b:=b) hp).trans
      (Iff.trans ?_ (atom_equality_unfold R M Q Z cov (a:=a') (b:=b') hp').symm)
    exact (transfer_side R M Q Act g z Z I hp hp' hpp' ha
      (fun y y' hy hm q q' hq hq' hqq' => (left y hy y' b' q q' hq hq' hqq' hm hb).2.1)).and
      (transfer_side R M Q Act g z Z I hp hp' hpp' hb
        (fun y y' hy hm q q' hq hq' hqq' => (right y hy a' y' q q' hq hq' hqq' ha hm).2.2))
  · exact transfer_mem R M Q Act g z Z cov I hp hp' hpp' hb
      (fun y y' hy hm s s' hs hs' hss' => (right y hy a' y' s s' hs hs' hss' ha hm).1)
  · exact transfer_mem R M Q Act g z Z cov I hp hp' hpp' ha
      (fun y y' hy hm s s' hs hs' hss' => (atom_eq_flip R M Q Z cov hs).trans
        (((left y hy y' b' s s' hs hs' hss' hm hb).1).trans (atom_eq_flip R M Q Z cov hs')))

private theorem transport_on_owned_bound (cov : ChildCover R M Q) (I : ConditionIso R M Q Act g)
    (D : A) (hD : ChildClosed R M Q D) :
    ∀ x, R x (product R M D D) → NodeTransport R M Q Act g z Z x := by
  apply inductionOn_def R M (pair_setWF R M D D (child_setWF R M Q D) (child_setWF R M Q D))
    (badNodeDef R M Q Act g z Z)
  intro x hx ih a b h
  subst x
  obtain ⟨ha,hb⟩ := (pair_mem_product R M D D a b).1 hx
  refine prove_transport R M Q Act g z Z cov I a b ?_ ?_
  · intro y hy
    exact ih (pair R M y b) ((pair_mem_product R M D D y b).2 ⟨hD a ha y hy,hb⟩)
      ⟨y,b,a,b,rfl,rfl,.inl ⟨rfl,hy⟩⟩ y b rfl
  · intro y hy
    exact ih (pair R M a y) ((pair_mem_product R M D D a y).2 ⟨ha,hD b hb y hy⟩)
      ⟨a,y,a,b,rfl,rfl,.inr ⟨rfl,hy⟩⟩ a y rfl

theorem atom_equivariant_native (cov : ChildCover R M Q) (I : ConditionIso R M Q Act g) (a b : A) :
    AtomTransport R M Q Act g z Z a b := by
  obtain ⟨D,hD,ha,hb⟩ := cov a b
  exact transport_on_owned_bound R M Q Act g z Z cov I D hD (pair R M a b)
    ((pair_mem_product R M D D a b).2 ⟨ha,hb⟩) a b rfl

#print axioms atom_equivariant_native
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
