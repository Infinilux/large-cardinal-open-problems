import KYSyntacticAtomicRows

/-! Atomic algebra in the actual internally formed table. Symmetry and
reflexivity are established by internal Separation/Foundation. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open InternalZF InternalTables InternalFoundation
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1600000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q d : A) (Z : Tags (A:=A)) (T : A)
local notation "E" => fun a b p => Cell R M T a b p Z.eq
local notation "L" => fun a b p => Cell R M T a b p Z.mem
local notation "V" => fun a b p => Cell R M T a b p Z.rev
variable (hT : Good R M (atomicRule R M Q d Z) (product R M d d) T)

theorem le_trans {p q s : A} (hp : le R p q) (hq : le R q s) : le R p s := fun z hz => hp z (hq z hz)

include hT in
theorem eq_mono {a b p q : A} (ha : R a d) (hb : R b d) (hp : R p Q) (hq : R q Q)
    (hle : le R q p) (he : E a b p) : E a b q := by
  obtain ⟨hl,hr⟩ := (equality_unfold R M Q d Z hT ha hb hp).1 he
  exact (equality_unfold R M Q d Z hT ha hb hq).2
    ⟨fun r hr' c hc s hs hsq hsr => hl r hr' c hc s hs (le_trans R hsq hle) hsr,
      fun r hr' c hc s hs hsq hsr => hr r hr' c hc s hs (le_trans R hsq hle) hsr⟩

include hT in
theorem mem_mono {a b p q : A} (ha : R a d) (hb : R b d) (hp : R p Q) (hq : R q Q)
    (hle : le R q p) (hm : L a b p) : L a b q := by
  exact (membership_unfold R M Q d Z hT ha hb hq).2
    (fun r hr hrq => (membership_unfold R M Q d Z hT ha hb hp).1 hm r hr (le_trans R hrq hle))

include hT in
theorem rev_mono {a b p q : A} (ha : R a d) (hb : R b d) (hp : R p Q) (hq : R q Q)
    (hle : le R q p) (hm : V a b p) : V a b q := by
  exact (reverse_unfold R M Q d Z hT ha hb hq).2
    (fun r hr hrq => (reverse_unfold R M Q d Z hT ha hb hp).1 hm r hr (le_trans R hrq hle))

include hT in
theorem eq_refl (hc : ChildClosed R M Q d) :
    ∀ a, R a d → ∀ p, R p Q → E a a p := by
  let bad : Def R (fun a => ¬ ∀ p, R p Q → E a a p) :=
    ⟨3,.not (Axioms.all (Axioms.imp (.mem 0 2) (cellAt 3 1 1 0 4))),
      ![Q,T,Z.eq],fun a => by simp only [Axioms.realize_all,Axioms.realize_imp,realize,realize_cellAt_any R M]; rfl⟩
  apply inductionOn_def R M (child_setWF R M Q d) bad
  intro a ha ih p hp
  apply (equality_unfold R M Q d Z hT ha ha hp).2
  constructor
  · intro r hr b hb s hs _ hsr
    have hba : child R M Q b a := ⟨r,hr,hb⟩
    have hb' := hc a ha b hba
    apply (membership_unfold R M Q d Z hT hb' ha hs).2
    intro q hq hqs
    exact ⟨q,hq,(fun _ h => h),r,hr,b,hb,le_trans R hqs hsr,ih b hb' hba q hq⟩
  · intro r hr b hb s hs _ hsr
    have hba : child R M Q b a := ⟨r,hr,hb⟩
    have hb' := hc a ha b hba
    apply (reverse_unfold R M Q d Z hT ha hb' hs).2
    intro q hq hqs
    exact ⟨q,hq,(fun _ h => h),r,hr,b,hb,le_trans R hqs hsr,ih b hb' hba q hq⟩

def SymmetricRows (a b : A) : Prop :=
  ∀ p, R p Q → (E a b p ↔ E b a p) ∧ (L a b p ↔ V b a p) ∧ (V a b p ↔ L b a p)

def symmetricAt {n} (a b Q T eqTag memTag revTag : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 Q.succ)
    ((Axioms.equiv (cellAt T.succ a.succ b.succ 0 eqTag.succ) (cellAt T.succ b.succ a.succ 0 eqTag.succ)).and
    ((Axioms.equiv (cellAt T.succ a.succ b.succ 0 memTag.succ) (cellAt T.succ b.succ a.succ 0 revTag.succ)).and
    (Axioms.equiv (cellAt T.succ a.succ b.succ 0 revTag.succ) (cellAt T.succ b.succ a.succ 0 memTag.succ)))))

theorem realize_symmetricAt {n} (a b u v s l r : Fin n) (ρ : Fin n → A) :
    realize R (symmetricAt a b u v s l r) ρ ↔
      ∀ p, R p (ρ u) → (Cell R M (ρ v) (ρ a) (ρ b) p (ρ s) ↔ Cell R M (ρ v) (ρ b) (ρ a) p (ρ s)) ∧
        (Cell R M (ρ v) (ρ a) (ρ b) p (ρ l) ↔ Cell R M (ρ v) (ρ b) (ρ a) p (ρ r)) ∧
        (Cell R M (ρ v) (ρ a) (ρ b) p (ρ r) ↔ Cell R M (ρ v) (ρ b) (ρ a) p (ρ l)) := by
  simp only [symmetricAt,realize,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,realize_cellAt_any R M]
  rfl

include hT in
theorem atlas_symmetry (hc : ChildClosed R M Q d) :
    ∀ a, R a d → ∀ b, R b d → SymmetricRows R M Q Z T a b := by
  let D := product R M d d
  let B := atomicRule R M Q d Z
  let S (z : A) := ∀ a b, z=pair R M a b → SymmetricRows R M Q Z T a b
  let params : Fin 5 → A := ![T,Q,Z.eq,Z.mem,Z.rev]
  let bad : Def R (fun a => ¬ S a) :=
    ⟨5,.not (Axioms.all (Axioms.all (Axioms.imp (pairAt 2 1 0)
      (symmetricAt 1 0 4 3 5 6 7)))),params,fun z => by
        simp only [Axioms.realize_all,Axioms.realize_imp,realize,realize_pairAt_any R M,S]
        apply not_congr
        apply forall_congr'
        intro a
        apply forall_congr'
        intro b
        exact imp_congr_right (fun _ => realize_symmetricAt R M 1 0 4 3 5 6 7
          (extend b (extend a (extend z params))))⟩
  have hWF : SetWF R D (lower R B) := by
    intro s hs hne
    obtain ⟨a,ha,hmin⟩ := pair_setWF R M d d (child_setWF R M Q d) (child_setWF R M Q d) s hs hne
    exact ⟨a,ha,fun b hb hba => hmin b hb ((atomic_lower R M Q d Z b a).1 hba)⟩
  have hs : ∀ x, R x D → S x := by
    apply inductionOn_def R M hWF bad
    intro node hn ih a b hab
    subst node
    obtain ⟨ha,hb⟩ := (pair_mem_product R M _ _ _ _).1 hn
    have stepL (c : A) (hca : child R M Q c a) : SymmetricRows R M Q Z T c b :=
      ih (pair R M c b) ((pair_mem_product R M _ _ _ _).2 ⟨hc a ha c hca,hb⟩)
        ((atomic_lower R M Q d Z _ _).2 ⟨c,b,a,b,rfl,rfl,.inl ⟨rfl,hca⟩⟩) c b rfl
    have stepR (c : A) (hcb : child R M Q c b) : SymmetricRows R M Q Z T a c :=
      ih (pair R M a c) ((pair_mem_product R M _ _ _ _).2 ⟨ha,hc b hb c hcb⟩)
        ((atomic_lower R M Q d Z _ _).2 ⟨a,c,a,b,rfl,rfl,.inr ⟨rfl,hcb⟩⟩) a c rfl
    have eq_rewrite (p : A) (hp : R p Q) : E a b p ↔ E b a p := by
      change Cell R M T a b p Z.eq ↔ Cell R M T b a p Z.eq
      rw [equality_unfold R M Q d Z hT ha hb hp,equality_unfold R M Q d Z hT hb ha hp]
      have l_to_r : eqRow R M true Q T a b p Z.mem ↔ eqRow R M false Q T b a p Z.rev :=
        ⟨fun h q hq c hc s hs hsp hsq => ((stepL c ⟨q,hq,hc⟩ s hs).2.1).1 (h q hq c hc s hs hsp hsq),
         fun h q hq c hc s hs hsp hsq => ((stepL c ⟨q,hq,hc⟩ s hs).2.1).2 (h q hq c hc s hs hsp hsq)⟩
      have r_to_l : eqRow R M false Q T a b p Z.rev ↔ eqRow R M true Q T b a p Z.mem :=
        ⟨fun h q hq c hc s hs hsp hsq => ((stepR c ⟨q,hq,hc⟩ s hs).2.2).1 (h q hq c hc s hs hsp hsq),
         fun h q hq c hc s hs hsp hsq => ((stepR c ⟨q,hq,hc⟩ s hs).2.2).2 (h q hq c hc s hs hsp hsq)⟩
      exact (l_to_r.and r_to_l).trans and_comm
    have mem_rewrite (p : A) (hp : R p Q) : L a b p ↔ V b a p := by
      change Cell R M T a b p Z.mem ↔ Cell R M T b a p Z.rev
      rw [membership_unfold R M Q d Z hT ha hb hp,reverse_unfold R M Q d Z hT hb ha hp]
      constructor <;> intro h r hr hrp <;> obtain ⟨s,hs,hsr,t,ht,c,hc,hst,he⟩ := h r hr hrp
      · exact ⟨s,hs,hsr,t,ht,c,hc,hst,(stepR c ⟨t,ht,hc⟩ s hs).1.1 he⟩
      · exact ⟨s,hs,hsr,t,ht,c,hc,hst,(stepR c ⟨t,ht,hc⟩ s hs).1.2 he⟩
    have rev_rewrite (p : A) (hp : R p Q) : V a b p ↔ L b a p := by
      change Cell R M T a b p Z.rev ↔ Cell R M T b a p Z.mem
      rw [reverse_unfold R M Q d Z hT ha hb hp,membership_unfold R M Q d Z hT hb ha hp]
      constructor <;> intro h r hr hrp <;> obtain ⟨s,hs,hsr,t,ht,c,hc,hst,he⟩ := h r hr hrp
      · exact ⟨s,hs,hsr,t,ht,c,hc,hst,(stepL c ⟨t,ht,hc⟩ s hs).1.1 he⟩
      · exact ⟨s,hs,hsr,t,ht,c,hc,hst,(stepL c ⟨t,ht,hc⟩ s hs).1.2 he⟩
    exact fun p hp => ⟨eq_rewrite p hp,mem_rewrite p hp,rev_rewrite p hp⟩
  exact fun a ha b hb => hs _ ((pair_mem_product R M _ _ _ _).2 ⟨ha,hb⟩) a b rfl

#print axioms eq_mono
#print axioms mem_mono
#print axioms eq_refl
#print axioms atlas_symmetry
end KaragilaYuan.SyntacticForcingModel.InternalAtomic

