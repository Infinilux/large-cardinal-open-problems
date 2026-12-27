import KYSyntacticAtomicAlgebra

/-! The simultaneous atomic transitivity and congruence proof. It uses
one internal bad set of triples, not an external recursion on names. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open InternalZF InternalTables InternalFoundation
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1800000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q d : A) (Z : Tags (A:=A)) (T : A)
local notation "E" => fun a b p => Cell R M T a b p Z.eq
local notation "L" => fun a b p => Cell R M T a b p Z.mem
local notation "V" => fun a b p => Cell R M T a b p Z.rev
variable (hT : Good R M (atomicRule R M Q d Z) (product R M d d) T)

def rowTriple (a b c : A) :=
  ∀ p, R p Q →
    (E a b p → E b c p → E a c p) ∧
    (E a b p → L b c p → L a c p) ∧
    (L a b p → E b c p → L a c p) ∧
    (E c b p → L b a p → L c a p) ∧
    (L c b p → E b a p → L c a p)

def rowTripleAt {n} (a b c Q T e m : Fin n) : Formula n :=
  let eq (x y : Fin n) := cellAt T.succ x.succ y.succ 0 e.succ
  let mem (x y : Fin n) := cellAt T.succ x.succ y.succ 0 m.succ
  let two (a b c : Formula (n+1)) := Axioms.imp a (Axioms.imp b c)
  Axioms.all (Axioms.imp (.mem 0 Q.succ)
    ((two (eq a b) (eq b c) (eq a c)).and
    ((two (eq a b) (mem b c) (mem a c)).and
    ((two (mem a b) (eq b c) (mem a c)).and
    ((two (eq c b) (mem b a) (mem c a)).and
    (two (mem c b) (eq b a) (mem c a)))))))

theorem realize_rowTripleAt {n} (a b c q t e m : Fin n) (ρ : Fin n → A) :
    realize R (rowTripleAt a b c q t e m) ρ ↔
      ∀ p, R p (ρ q) →
        (Cell R M (ρ t) (ρ a) (ρ b) p (ρ e) → Cell R M (ρ t) (ρ b) (ρ c) p (ρ e) →
          Cell R M (ρ t) (ρ a) (ρ c) p (ρ e)) ∧
        (Cell R M (ρ t) (ρ a) (ρ b) p (ρ e) → Cell R M (ρ t) (ρ b) (ρ c) p (ρ m) →
          Cell R M (ρ t) (ρ a) (ρ c) p (ρ m)) ∧
        (Cell R M (ρ t) (ρ a) (ρ b) p (ρ m) → Cell R M (ρ t) (ρ b) (ρ c) p (ρ e) →
          Cell R M (ρ t) (ρ a) (ρ c) p (ρ m)) ∧
        (Cell R M (ρ t) (ρ c) (ρ b) p (ρ e) → Cell R M (ρ t) (ρ b) (ρ a) p (ρ m) →
          Cell R M (ρ t) (ρ c) (ρ a) p (ρ m)) ∧
        (Cell R M (ρ t) (ρ c) (ρ b) p (ρ m) → Cell R M (ρ t) (ρ b) (ρ a) p (ρ e) →
          Cell R M (ρ t) (ρ c) (ρ a) p (ρ m)) := by
  simp only [rowTripleAt,realize,Axioms.realize_all,Axioms.realize_imp,realize_cellAt_any R M]
  rfl

private def tripleAt {n} (z a b c : Fin n) : Formula n :=
  .ex ((pairAt 0 b.succ c.succ).and (pairAt z.succ a.succ 0))

private theorem realize_tripleAt {n} (z a b c : Fin n) (ρ : Fin n → A) :
    realize R (tripleAt z a b c) ρ ↔ ρ z=pair R M (ρ a) (pair R M (ρ b) (ρ c)) := by
  simp only [tripleAt,realize,realize_pairAt_any R M]
  change (∃ u, u=pair R M (ρ b) (ρ c) ∧ ρ z=pair R M (ρ a) u) ↔ _
  exact ⟨fun ⟨u,hu,hz⟩ => hu ▸ hz,fun hz => ⟨_,rfl,hz⟩⟩

include hT in
theorem atlas_congruence (hc : ChildClosed R M Q d) :
    ∀ a, R a d → ∀ b, R b d → ∀ c, R c d → rowTriple R M Q Z T a b c := by
  let root (a b c : A) := pair R M a (pair R M b c)
  let U := product R M d (product R M d d)
  let ch := child R M Q
  let pred := PairLower R M ch (PairLower R M ch ch)
  have wf : SetWF R U pred :=
    pair_setWF R M d (product R M d d) (child_setWF R M Q d)
      (pair_setWF R M d d (child_setWF R M Q d) (child_setWF R M Q d))
  let P (x : A) := ∀ a b c, x=root a b c → rowTriple R M Q Z T a b c
  let params : Fin 4 → A := ![Q,T,Z.eq,Z.mem]
  let bad : Def R (fun a => ¬ P a) :=
    ⟨4,.not (Axioms.all (Axioms.all (Axioms.all (Axioms.imp
      (tripleAt 3 2 1 0) (rowTripleAt 2 1 0 4 5 6 7))))),params,fun z => by
        simp only [Axioms.realize_all,Axioms.realize_imp,realize,realize_tripleAt R M,P]
        apply not_congr
        apply forall_congr'; intro a
        apply forall_congr'; intro b
        apply forall_congr'; intro c
        exact imp_congr_right (fun _ => realize_rowTripleAt R M 2 1 0 4 5 6 7
          (extend c (extend b (extend a (extend z params)))) )⟩
  have memRoot (a b c : A) : R (root a b c) U ↔ R a d ∧ R b d ∧ R c d :=
    (pair_mem_product R M _ _ _ _).trans (Iff.rfl.and (pair_mem_product R M _ _ _ _))
  have refl (a : A) : le R a a := fun _ h => h
  have all : ∀ x, R x U → P x := by
    apply inductionOn_def R M wf bad
    intro x hx ih a b c hroot
    subst x
    obtain ⟨ha,hb,hc'⟩ := (memRoot a b c).1 hx
    have stepL (a' : A) (h : ch a' a) : rowTriple R M Q Z T a' b c :=
      ih (root a' b c) ((memRoot a' b c).2 ⟨hc a ha a' h,hb,hc'⟩)
        ⟨a',pair R M b c,a,pair R M b c,rfl,rfl,.inl ⟨rfl,h⟩⟩ a' b c rfl
    have stepM (b' : A) (h : ch b' b) : rowTriple R M Q Z T a b' c :=
      ih (root a b' c) ((memRoot a b' c).2 ⟨ha,hc b hb b' h,hc'⟩)
        ⟨a,pair R M b' c,a,pair R M b c,rfl,rfl,.inr
          ⟨rfl,b',c,b,c,rfl,rfl,.inl ⟨rfl,h⟩⟩⟩ a b' c rfl
    have stepR (c' : A) (h : ch c' c) : rowTriple R M Q Z T a b c' :=
      ih (root a b c') ((memRoot a b c').2 ⟨ha,hb,hc c hc' c' h⟩)
        ⟨a,pair R M b c',a,pair R M b c,rfl,rfl,.inr
          ⟨rfl,b,c',b,c,rfl,rfl,.inr ⟨rfl,h⟩⟩⟩ a b c' rfl
    have sym (a b : A) (ha : R a d) (hb : R b d) := atlas_symmetry R M Q d Z T hT hc a ha b hb
    have mono (a b p q : A) (ha : R a d) (hb : R b d) (hp : R p Q) (hq : R q Q) :=
      eq_mono R M Q d Z T hT ha hb hp hq (a:=a) (b:=b) (p:=p) (q:=q)
    have readE (a b p : A) (ha : R a d) (hb : R b d) (hp : R p Q) :=
      equality_unfold R M Q d Z hT ha hb hp
    have readL (a b p : A) (ha : R a d) (hb : R b d) (hp : R p Q) :=
      membership_unfold R M Q d Z hT ha hb hp
    intro p hp
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro hab hbc
      apply (readE a c p ha hc' hp).2
      constructor
      · intro r hr y hy s hs hsp hsr
        have h := ((readE a b p ha hb hp).1 hab).1 r hr y hy s hs hsp hsr
        exact (stepL y ⟨r,hr,hy⟩ s hs).2.2.1 h (mono b c p s hb hc' hp hs hsp hbc)
      · intro r hr y hy s hs hsp hsr
        have hd := hc c hc' y ⟨r,hr,hy⟩
        have h := ((readE b c p hb hc' hp).1 hbc).2 r hr y hy s hs hsp hsr
        have hm := (sym b y hb hd s hs).2.2.1 h
        have he := (sym a b ha hb s hs).1.1 (mono a b p s ha hb hp hs hsp hab)
        exact (sym a y ha hd s hs).2.2.2 ((stepR y ⟨r,hr,hy⟩ s hs).2.2.2.2 hm he)
    · intro hab hbc
      apply (readL a c p ha hc' hp).2
      intro r hr hrp
      obtain ⟨s,hs,hsr,t,ht,y,hy,hst,he⟩ := (readL b c p hb hc' hp).1 hbc r hr hrp
      have he' := (stepR y ⟨t,ht,hy⟩ s hs).1 (mono a b p s ha hb hp hs (le_trans R hsr hrp) hab) he
      exact ⟨s,hs,hsr,t,ht,y,hy,hst,he'⟩
    · intro hab hbc
      apply (readL a c p ha hc' hp).2
      intro r hr hrp
      obtain ⟨s,hs,hsr,t,ht,y,hy,hst,he⟩ := (readL a b p ha hb hp).1 hab r hr hrp
      have hm := ((readE b c p hb hc' hp).1 hbc).1 t ht y hy s hs (le_trans R hsr hrp) hst
      have h := (stepM y ⟨t,ht,hy⟩ s hs).2.1 he hm
      obtain ⟨u,hu,hus,o,ho,z,hz,huo,heu⟩ := (readL a c s ha hc' hs).1 h s hs (refl s)
      exact ⟨u,hu,le_trans R hus hsr,o,ho,z,hz,huo,heu⟩
    · intro hcb hba
      apply (readL c a p hc' ha hp).2
      intro r hr hrp
      obtain ⟨s,hs,hsr,t,ht,y,hy,hst,he⟩ := (readL b a p hb ha hp).1 hba r hr hrp
      have hd := hc a ha y ⟨t,ht,hy⟩
      have h₁ := (sym b y hb hd s hs).1.1 he
      have h₂ := (sym c b hc' hb s hs).1.1 (mono c b p s hc' hb hp hs (le_trans R hsr hrp) hcb)
      have h := (stepL y ⟨t,ht,hy⟩ s hs).1 h₁ h₂
      exact ⟨s,hs,hsr,t,ht,y,hy,hst,(sym y c hd hc' s hs).1.1 h⟩
    · intro hcb hba
      apply (readL c a p hc' ha hp).2
      intro r hr hrp
      obtain ⟨s,hs,hsr,t,ht,y,hy,hst,he⟩ := (readL c b p hc' hb hp).1 hcb r hr hrp
      have hm := ((readE b a p hb ha hp).1 hba).1 t ht y hy s hs (le_trans R hsr hrp) hst
      have h := (stepM y ⟨t,ht,hy⟩ s hs).2.2.2.1 he hm
      obtain ⟨u,hu,hus,o,ho,z,hz,huo,heu⟩ := (readL c a s hc' ha hs).1 h s hs (refl s)
      exact ⟨u,hu,le_trans R hus hsr,o,ho,z,hz,huo,heu⟩
  exact fun a ha b hb c hc' => all _ ((memRoot a b c).2 ⟨ha,hb,hc'⟩) a b c rfl

#print axioms atlas_congruence
end KaragilaYuan.SyntacticForcingModel.InternalAtomic

