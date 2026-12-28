import KYSimplifiedLiftTailGeneric
import KYPortableTailNativeSyntax

/-! Definable internal induction, over a target-owned child-closed
name pool, establishes the actual product/head comparison. It does
not require a high generic over the entire source universe. -/

set_option Elab.async false
set_option maxHeartbeats 2300000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundHS GroundDischarge
open scoped Classical
attribute [local instance] memOrder

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def graphProjectedAtomAt {n : Nat} (Q T H C p a b e m r tag : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ.succ
  .ex (.ex ((Formula.mem 1 (i T)).and ((Formula.mem 1 (i H)).and
    ((factorEdgeAt (i C) (i p) 1 0).and (queryAt 0 (i a) (i b) (i Q) (i e) (i m) (i r) (i tag))))))

theorem realize_graphProjectedAtomAt {n : Nat} (Z : Tags (A:=A))
    (Q T H C p a b e m r tag : Fin n) (ρ : Fin n → A)
    (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) :
    realize R (graphProjectedAtomAt Q T H C p a b e m r tag) ρ ↔
      ∃ h s, R h (ρ T) ∧ R h (ρ H) ∧ factorEdge R M (ρ C) (ρ p) h s ∧
        Atom R M (ρ Q) Z s (ρ a) (ρ b) (ρ tag) := by
  simp only [graphProjectedAtomAt,realize,realize_factorEdgeAt R M]
  refine exists_congr fun h => exists_congr fun s => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  exact realize_queryAt R M 0 a.succ.succ b.succ.succ Q.succ.succ e.succ.succ m.succ.succ
    r.succ.succ tag.succ.succ (extend s (extend h ρ)) Z he hm hr

def graphAtomMatchAt {n : Nat} (Q P T H C a b x y e m r tag : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 P.succ)
    (Axioms.equiv
      (graphProjectedAtomAt Q.succ T.succ H.succ C.succ 0 a.succ b.succ e.succ m.succ r.succ tag.succ)
      (queryAt 0 x.succ y.succ P.succ e.succ m.succ r.succ tag.succ)))

theorem realize_graphAtomMatchAt {n : Nat} (Z : Tags (A:=A)) (Q P T H C a b x y e m r tag : Fin n)
    (ρ : Fin n → A) (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) :
    realize R (graphAtomMatchAt Q P T H C a b x y e m r tag) ρ ↔
      ∀ p, R p (ρ P) →
        ((∃ h s, R h (ρ T) ∧ R h (ρ H) ∧ factorEdge R M (ρ C) p h s ∧
          Atom R M (ρ Q) Z s (ρ a) (ρ b) (ρ tag)) ↔
          Atom R M (ρ P) Z p (ρ x) (ρ y) (ρ tag)) := by
  simp only [graphAtomMatchAt,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,realize]
  exact forall_congr' fun p => imp_congr_right fun _ =>
    iff_congr (realize_graphProjectedAtomAt R M Z Q.succ T.succ H.succ C.succ 0 a.succ b.succ e.succ
      m.succ r.succ tag.succ (extend p ρ) he hm hr)
      (realize_queryAt R M 0 x.succ y.succ P.succ e.succ m.succ r.succ tag.succ (extend p ρ) Z he hm hr)

variable (Q P T H L C : A) (Z : Tags (A:=A))
variable (fac : LiteralPresentation R Q (LiteralCond R P × LiteralCond R T))
local notation "U" => literalKernel R M Q fac Z
local notation "V" => literalKernel R M P (nativePresentation R P) Z
local notation "h₀" => highTrace R T H
local notation "f" => sliceFun R M Q L

variable (factorRead : ∀ (p : LiteralCond R P) (t : LiteralCond R T) r,
  factorEdge R M C p.val t.val r ↔ r=fac.code (p,t))

include factorRead in
theorem realize_match_graph {n : Nat} (a b x y q p t h e m r tag c : Fin n) (ρ : Fin n → A)
    (hq : ρ q=Q) (hp : ρ p=P) (ht : ρ t=T) (hh : ρ h=H)
    (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) (hc : ρ c=C) :
    realize R (graphAtomMatchAt q p t h c a b x y e m r tag) ρ ↔
      ∀ s : LiteralCond R P, Proj h₀ (fun w k => Atom R M Q Z (fac.code (w,k)) (ρ a) (ρ b) (ρ tag)) s ↔
        Atom R M P Z s.val (ρ x) (ρ y) (ρ tag) := by
  rw [realize_graphAtomMatchAt R M Z q p t h c a b x y e m r tag ρ he hm hr,hq,hp,ht,hh,hc]
  have read (s : LiteralCond R P) :
      Proj h₀ (fun w k => Atom R M Q Z (fac.code (w,k)) (ρ a) (ρ b) (ρ tag)) s ↔
      ∃ k v, R k T ∧ R k H ∧ factorEdge R M C s.val k v ∧ Atom R M Q Z v (ρ a) (ρ b) (ρ tag) := by
    constructor
    · rintro ⟨k,hk,ha⟩
      exact ⟨k.val,fac.code (s,k),k.property,hk,(factorRead s k _).2 rfl,ha⟩
    · rintro ⟨k,v,hk,hh',hv,ha⟩
      let k' : LiteralCond R T := ⟨k,hk⟩
      have hv' := (factorRead s k' v).1 hv
      subst v
      exact ⟨k',hh',ha⟩
  exact ⟨fun h s => (read s).trans (h s.val s.property),
    fun h s hs => (read ⟨s,hs⟩).symm.trans (h ⟨s,hs⟩)⟩

def goesByGraphAt {n : ℕ} (Q P T H L a b e m r c : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ.succ
  let F (u v x y tag : Fin (n+2)) := graphAtomMatchAt (i Q) (i P) (i T) (i H) (i c) u v x y (i e) (i m) (i r) tag
  .ex (.ex ((sliceAt (i Q) (i L) (i a) 1).and ((sliceAt (i Q) (i L) (i b) 0).and
    ((F (i a) (i b) 1 0 (i e)).and ((F (i a) (i b) 1 0 (i m)).and (F (i b) (i a) 0 1 (i m)))))))

include factorRead in
theorem realize_goesByGraphAt {n : ℕ} (q p t h l a b e m r c : Fin n) (ρ : Fin n → A)
    (hq : ρ q=Q) (hp : ρ p=P) (ht : ρ t=T) (hh : ρ h=H) (hl : ρ l=L)
    (he : ρ e=Z.eq) (hm : ρ m=Z.mem) (hr : ρ r=Z.rev) (hc : ρ c=C) :
    realize R (goesByGraphAt q p t h l a b e m r c) ρ ↔ Goes U V h₀ f (ρ a) (ρ b) := by
  simp only [goesByGraphAt,realize,realize_sliceAt R M]
  let i (v : Fin n) := v.succ.succ
  have eqRead (u v : A) :
      realize R (graphAtomMatchAt (i q) (i p) (i t) (i h) (i c) (i a) (i b) 1 0 (i e) (i m) (i r) (i e))
        (extend v (extend u ρ)) ↔
      ∀ s, Proj h₀ (fun q t => (U).eq (q,t) (ρ a) (ρ b)) s ↔ (V).eq s u v := by
    have hR := realize_match_graph R M Q P T H C Z fac factorRead (i a) (i b) 1 0
      (i q) (i p) (i t) (i h) (i e) (i m) (i r) (i e) (i c) (extend v (extend u ρ)) hq hp ht hh he hm hr hc
    change _ ↔ (∀ s : LiteralCond R P,
      Proj h₀ (fun w k => Atom R M Q Z (fac.code (w,k)) (ρ a) (ρ b) (ρ e)) s ↔
        Atom R M P Z s.val u v (ρ e)) at hR
    rw [he] at hR
    exact hR
  have memRead (u v : A) :
      realize R (graphAtomMatchAt (i q) (i p) (i t) (i h) (i c) (i a) (i b) 1 0 (i e) (i m) (i r) (i m))
        (extend v (extend u ρ)) ↔
      ∀ s, Proj h₀ (fun q t => (U).mem (q,t) (ρ a) (ρ b)) s ↔ (V).mem s u v := by
    have hR := realize_match_graph R M Q P T H C Z fac factorRead (i a) (i b) 1 0
      (i q) (i p) (i t) (i h) (i e) (i m) (i r) (i m) (i c) (extend v (extend u ρ)) hq hp ht hh he hm hr hc
    change _ ↔ (∀ s : LiteralCond R P,
      Proj h₀ (fun w k => Atom R M Q Z (fac.code (w,k)) (ρ a) (ρ b) (ρ m)) s ↔
        Atom R M P Z s.val u v (ρ m)) at hR
    rw [hm] at hR
    exact hR
  have revRead (u v : A) :
      realize R (graphAtomMatchAt (i q) (i p) (i t) (i h) (i c) (i b) (i a) 0 1 (i e) (i m) (i r) (i m))
        (extend v (extend u ρ)) ↔
      ∀ s, Proj h₀ (fun q t => (U).mem (q,t) (ρ b) (ρ a)) s ↔ (V).mem s v u := by
    have hR := realize_match_graph R M Q P T H C Z fac factorRead (i b) (i a) 0 1
      (i q) (i p) (i t) (i h) (i e) (i m) (i r) (i m) (i c) (extend v (extend u ρ)) hq hp ht hh he hm hr hc
    change _ ↔ (∀ s : LiteralCond R P,
      Proj h₀ (fun w k => Atom R M Q Z (fac.code (w,k)) (ρ b) (ρ a) (ρ m)) s ↔
        Atom R M P Z s.val v u (ρ m)) at hR
    rw [hm] at hR
    exact hR
  constructor
  · rintro ⟨u,v,hu,hv,hE,hM,hR⟩
    change Slice R M (ρ q) (ρ l) (ρ a) u at hu
    change Slice R M (ρ q) (ρ l) (ρ b) v at hv
    have eu := slice_unique R M (show Slice R M Q L (ρ a) u from by simpa only [hq,hl] using hu)
      (sliceFun_exact R M Q L (ρ a))
    have ev := slice_unique R M (show Slice R M Q L (ρ b) v from by simpa only [hq,hl] using hv)
      (sliceFun_exact R M Q L (ρ b))
    subst u
    subst v
    exact ⟨(eqRead _ _).mp hE,
      (memRead _ _).mp hM,(revRead _ _).mp hR⟩
  · rintro ⟨hE,hM,hR⟩
    refine ⟨f (ρ a),f (ρ b),?_,?_,
      (eqRead _ _).mpr hE,
      (memRead _ _).mpr hM,(revRead _ _).mpr hR⟩
    · change Slice R M (ρ q) (ρ l) (ρ a) (f (ρ a))
      simpa only [hq,hl] using sliceFun_exact R M Q L (ρ a)
    · change Slice R M (ρ q) (ρ l) (ρ b) (f (ρ b))
      simpa only [hq,hl] using sliceFun_exact R M Q L (ρ b)

def nodeCompareGraphAt : Formula 10 :=
  Axioms.all (Axioms.all (Axioms.imp (pairAt 2 1 0)
    (goesByGraphAt 3 4 5 6 7 1 0 8 9 10 11)))

include factorRead in
/-- The hard pair induction runs on a single, actually model-owned D.
The high trace only decides the needed formula queries on D, rather
than arbitrary name queries in the full source structure. -/
theorem graph_factor_atoms (D : A) (hD : ChildClosed R M Q D)
    (projection : ∀ (q : (LiteralCond R P) × (LiteralCond R T)) p, R (pair R M (fac.code q) p) L ↔
      R q.2.val H ∧ p=q.1.val)
    (dir : ∀ {h t : (LiteralCond R T)}, h∈h₀ → t∈h₀ → ∃ s∈h₀, s≤h ∧ s≤t)
    (up : ∀ {h t : (LiteralCond R T)}, h∈h₀ → h≤t → t∈h₀)
    (dec : TailAtomDecisions U h₀ (fun a => R a D)) :
    ∀ a b, R a D → R b D → Goes U V h₀ f a b := by
  let ρ : Fin 9 → A := ![Q,P,T,H,L,Z.eq,Z.mem,Z.rev,C]
  let Node (z : A) : Prop := ∀ a b, z=pair R M a b → Goes U V h₀ f a b
  have nread (z : A) : realize R nodeCompareGraphAt (extend z ρ) ↔ Node z := by
    simp only [nodeCompareGraphAt,Axioms.realize_all,Axioms.realize_imp,realize_pairAt_any R M]
    exact forall_congr' (fun a => forall_congr' (fun b => imp_congr_right (fun _ =>
      realize_goesByGraphAt R M Q P T H L C Z fac factorRead 3 4 5 6 7 1 0 8 9 10 11
        (extend b (extend a (extend z ρ))) rfl rfl rfl rfl rfl rfl rfl rfl rfl)))
  have pairWF := pair_setWF R M D D (child_setWF R M Q D) (child_setWF R M Q D)
  have closed (z : A) (hz : R z D) (y : A) (hy : Child U y z) : R y D :=
    hD z hz y ((product_child_exact R M Q P T Z fac z y).mp hy)
  have Hn (w : A) (hw : R w (product R M D D)) : Node w := by
    apply inductionOn_def R M pairWF
      (show InternalZF.Def R (fun z => ¬ Node z) from
        ⟨9,.not nodeCompareGraphAt,ρ,fun z => not_congr (nread z)⟩) _ w hw
    intro z hz ih a b he
    subst z
    obtain ⟨ha,hb⟩ := (pair_mem_product R M D D a b).mp hz
    apply factor_atom_step U V h₀ f dir up (native_exactRows R M Q P T H L Z fac projection)
      dec a b ha hb closed
    · intro y hy
      have hy' := (product_child_exact R M Q P T Z fac a y).mp hy
      exact ih (pair R M y b) ((pair_mem_product R M D D y b).mpr ⟨hD a ha y hy',hb⟩)
        ⟨y,b,a,b,rfl,rfl,.inl ⟨rfl,hy'⟩⟩ y b rfl
    · intro y hy
      have hy' := (product_child_exact R M Q P T Z fac b y).mp hy
      exact ih (pair R M a y) ((pair_mem_product R M D D a y).mpr ⟨ha,hD b hb y hy'⟩)
        ⟨a,y,a,b,rfl,rfl,.inr ⟨rfl,hy'⟩⟩ a y rfl
  exact fun a b ha hb => Hn (pair R M a b) ((pair_mem_product R M D D a b).mpr ⟨ha,hb⟩) a b rfl

#print axioms graph_factor_atoms

#print axioms realize_goesByGraphAt
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

