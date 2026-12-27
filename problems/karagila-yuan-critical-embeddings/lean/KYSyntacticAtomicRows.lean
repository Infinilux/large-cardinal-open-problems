import KYSyntacticGroundTables
import KYSyntacticInternalFoundation

/-! The actual equality and two oriented membership rows on literal
ordered-pair name codes in any first-order ZF model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open InternalZF InternalTables InternalFoundation
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1400000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

abbrev le (p q : A) := sub R q p

def Cell (T a b p tag : A) : Prop :=
  R (pair R M (pair R M a b) (pair R M p tag)) T

def cellAt {n} (T a b p tag : Fin n) : Formula n :=
  .ex (.ex ((pairAt 1 a.succ.succ b.succ.succ).and
    ((pairAt 0 p.succ.succ tag.succ.succ).and (pairMemAt T.succ.succ 1 0))))

theorem realize_cellAt_any {n} (T a b p tag : Fin n) (ρ : Fin n → A) :
    realize R (cellAt T a b p tag) ρ ↔ Cell R M (ρ T) (ρ a) (ρ b) (ρ p) (ρ tag) := by
  simp only [cellAt,Cell,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
  change (∃ x y, x=pair R M (ρ a) (ρ b) ∧ y=pair R M (ρ p) (ρ tag) ∧
    R (pair R M x y) (ρ T)) ↔ _
  exact ⟨fun ⟨x,y,hx,hy,he⟩ => hx ▸ hy ▸ he,fun h => ⟨_,_,rfl,rfl,h⟩⟩

def lowerAt {n} (lo hi Q : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex ((pairAt lo.succ.succ.succ.succ 3 2).and
    ((pairAt hi.succ.succ.succ.succ 1 0).and
      (Axioms.disj
        ((Formula.eq 2 0).and (GroundHS.childAt 1 3 Q.succ.succ.succ.succ))
        ((Formula.eq 3 1).and (GroundHS.childAt 0 2 Q.succ.succ.succ.succ))))))))

theorem realize_lowerAt_any {n} (lo hi Q : Fin n) (ρ : Fin n → A) :
    realize R (lowerAt lo hi Q) ρ ↔
      PairLower R M (child R M (ρ Q)) (child R M (ρ Q)) (ρ lo) (ρ hi) := by
  simp only [lowerAt,PairLower,realize,realize_pairAt_any R M,realize_childAt_any R M,Axioms.realize_disj]
  rfl

def eqRow (forward : Bool) (Q T a b p tag : A) : Prop :=
  ∀ r, R r Q → ∀ c, R (pair R M r c) (if forward then a else b) →
    ∀ s, R s Q → le R s p → le R s r →
      Cell R M T (if forward then c else a) (if forward then b else c) s tag

def memRow (forward : Bool) (Q T a b p tag : A) : Prop :=
  ∀ r, R r Q → le R r p →
    ∃ s, R s Q ∧ le R s r ∧ ∃ t, R t Q ∧ ∃ c,
      R (pair R M t c) (if forward then b else a) ∧ le R s t ∧
        Cell R M T (if forward then a else c) (if forward then c else b) s tag

def eqSliceAt {n} (f : Bool) (Q T a b p tag : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 Q.succ)
    (Axioms.all (Axioms.imp (pairMemAt (if f then a.succ.succ else b.succ.succ) 1 0)
      (Axioms.all (Axioms.imp (.mem 0 Q.succ.succ.succ)
        (Axioms.imp (subAt p.succ.succ.succ 0)
          (Axioms.imp (subAt 2 0)
            (cellAt T.succ.succ.succ (if f then 1 else a.succ.succ.succ)
              (if f then b.succ.succ.succ else 1) 0 tag.succ.succ.succ))))))))

theorem realize_eqSliceAt_any {n} (f : Bool) (Q T a b p tag : Fin n) (ρ : Fin n → A) :
    realize R (eqSliceAt f Q T a b p tag) ρ ↔ eqRow R M f (ρ Q) (ρ T) (ρ a) (ρ b) (ρ p) (ρ tag) := by
  cases f <;> simp only [eqSliceAt,eqRow,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_pairMemAt_any R M,realize_subAt R,realize_cellAt_any R M,Bool.false_eq_true,↓reduceIte] <;> rfl

def memSliceAt {n} (f : Bool) (Q T a b p tag : Fin n) : Formula n :=
  let up (i : Fin n) := i.succ.succ.succ.succ
  let last := (pairMemAt (if f then up b else up a) 1 0).and
    ((subAt 1 2).and (cellAt (up T) (if f then up a else 0) (if f then 0 else up b) 2 (up tag)))
  Axioms.all (Axioms.imp (.mem 0 Q.succ) (Axioms.imp (subAt p.succ 0)
    (.ex ((Formula.mem 0 Q.succ.succ).and ((subAt 1 0).and
      (.ex ((Formula.mem 0 Q.succ.succ.succ).and (.ex last))))))))

theorem realize_memSliceAt_any {n} (f : Bool) (Q T a b p tag : Fin n) (ρ : Fin n → A) :
    realize R (memSliceAt f Q T a b p tag) ρ ↔ memRow R M f (ρ Q) (ρ T) (ρ a) (ρ b) (ρ p) (ρ tag) := by
  cases f <;> simp only [memSliceAt,memRow,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_pairMemAt_any R M,realize_subAt R,realize_cellAt_any R M,Bool.false_eq_true,↓reduceIte] <;> rfl

structure Tags where
  eq : A
  mem : A
  rev : A
  distinct₁ : eq ≠ mem
  distinct₂ : eq ≠ rev
  distinct₃ : mem ≠ rev

def atomicBitAt {n} (node T key Q eqTag memTag revTag : Fin n) : Formula n :=
  let up (i : Fin n) := i.succ.succ.succ.succ
  let e := (eqSliceAt true (up Q) (up T) 3 2 1 (up memTag)).and
    (eqSliceAt false (up Q) (up T) 3 2 1 (up revTag))
  let l := memSliceAt true (up Q) (up T) 3 2 1 (up eqTag)
  let r := memSliceAt false (up Q) (up T) 3 2 1 (up eqTag)
  let which := Axioms.disj ((Formula.eq 0 (up eqTag)).and e)
    (Axioms.disj ((Formula.eq 0 (up memTag)).and l) ((Formula.eq 0 (up revTag)).and r))
  .ex (.ex (.ex (.ex ((pairAt (up node) 3 2).and
    ((pairAt (up key) 1 0).and ((Formula.mem 1 (up Q)).and which))))))

def KindRow (Q T a b p z eqTag memTag revTag : A) : Prop :=
  (z=eqTag ∧ eqRow R M true Q T a b p memTag ∧ eqRow R M false Q T a b p revTag) ∨
    (z=memTag ∧ memRow R M true Q T a b p eqTag) ∨
    (z=revTag ∧ memRow R M false Q T a b p eqTag)

theorem realize_atomicBitAt {n} (node T key Q eqTag memTag revTag : Fin n) (ρ : Fin n → A) :
    realize R (atomicBitAt node T key Q eqTag memTag revTag) ρ ↔
      ∃ a b p z, ρ node=pair R M a b ∧ ρ key=pair R M p z ∧ R p (ρ Q) ∧
        KindRow R M (ρ Q) (ρ T) a b p z (ρ eqTag) (ρ memTag) (ρ revTag) := by
  simp only [atomicBitAt,KindRow,realize,Axioms.realize_disj,realize_pairAt_any R M,
    realize_eqSliceAt_any R M,realize_memSliceAt_any R M]
  rfl

def ChildClosed (Q d : A) : Prop :=
  ∀ a, R a d → ∀ b, child R M Q b a → R b d

noncomputable def tagSet (Z : Tags (A:=A)) : A :=
  union R M (single R M Z.eq) (upair R M Z.mem Z.rev)

theorem mem_tagSet (Z : Tags (A:=A)) (a : A) :
    R a (tagSet R M Z) ↔ a=Z.eq ∨ a=Z.mem ∨ a=Z.rev :=
  (mem_union R M _ _ _).trans ((mem_single R M _ _).or (mem_upair R M _ _ _))

noncomputable def atomicRule (Q d : A) (Z : Tags (A:=A)) : Rule (A:=A) 4 where
  nodes := product R M d d
  keys := product R M Q (tagSet R M Z)
  env := ![Q,Z.eq,Z.mem,Z.rev]
  lowerF := lowerAt 0 1 2
  bitF := atomicBitAt 0 1 2 3 4 5 6

theorem atomic_lower (Q d : A) (Z : Tags (A:=A)) (a b : A) :
    lower R (atomicRule R M Q d Z) a b ↔ PairLower R M (child R M Q) (child R M Q) a b :=
  realize_lowerAt_any R M 0 1 2 (extend a (extend b (atomicRule R M Q d Z).env))

theorem atomic_bit (Q d : A) (Z : Tags (A:=A)) (T a b p z : A) (hp : R p Q) :
    bit R (atomicRule R M Q d Z) (pair R M a b) T (pair R M p z) ↔
      KindRow R M Q T a b p z Z.eq Z.mem Z.rev := by
  let v := extend (pair R M a b) (extend T (extend (pair R M p z) (atomicRule R M Q d Z).env))
  change realize R (atomicBitAt 0 1 2 3 4 5 6) v ↔ _
  rw [realize_atomicBitAt R M]
  change (∃ a' b' p' z', pair R M a b=pair R M a' b' ∧ pair R M p z=pair R M p' z' ∧ R p' Q ∧
    KindRow R M Q T a' b' p' z' Z.eq Z.mem Z.rev) ↔ _
  constructor
  · rintro ⟨a',b',p',z',he,hu,_,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj R M he
    obtain ⟨rfl,rfl⟩ := pair_inj R M hu
    exact h
  · exact fun h => ⟨a,b,p,z,rfl,rfl,hp,h⟩

#print axioms realize_atomicBitAt
#print axioms atomic_bit


theorem atomic_local (Q d : A) (Z : Tags (A:=A)) (hc : ChildClosed R M Q d) :
    LocalRule R M (atomicRule R M Q d Z) := by
  intro node hn key hk T U agree
  obtain ⟨a,b,ha,hb,rfl⟩ := (mem_product R M _ _ _).1 hn
  obtain ⟨p,z,hp,hz,rfl⟩ := (mem_product R M _ _ _).1 hk
  rw [atomic_bit R M Q d Z T a b p z hp,atomic_bit R M Q d Z U a b p z hp]
  have left (c q tag : A) (hca : child R M Q c a) (hq : R q Q) (ht : R tag (tagSet R M Z)) :
      Cell R M T c b q tag ↔ Cell R M U c b q tag :=
    agree (pair R M c b) ((pair_mem_product R M _ _ _ _).2 ⟨hc a ha c hca,hb⟩)
      ((atomic_lower R M Q d Z _ _).2 ⟨c,b,a,b,rfl,rfl,.inl ⟨rfl,hca⟩⟩)
      (pair R M q tag) ((pair_mem_product R M _ _ _ _).2 ⟨hq,ht⟩)
  have right (c q tag : A) (hcb : child R M Q c b) (hq : R q Q) (ht : R tag (tagSet R M Z)) :
      Cell R M T a c q tag ↔ Cell R M U a c q tag :=
    agree (pair R M a c) ((pair_mem_product R M _ _ _ _).2 ⟨ha,hc b hb c hcb⟩)
      ((atomic_lower R M Q d Z _ _).2 ⟨a,c,a,b,rfl,rfl,.inr ⟨rfl,hcb⟩⟩)
      (pair R M q tag) ((pair_mem_product R M _ _ _ _).2 ⟨hq,ht⟩)
  have eL : eqRow R M true Q T a b p Z.mem ↔ eqRow R M true Q U a b p Z.mem := by
    have ht := (mem_tagSet R M Z Z.mem).2 (.inr (.inl rfl))
    exact ⟨fun h r hr c hc s hs hsp hsr => (left c s Z.mem ⟨r,hr,hc⟩ hs ht).1 (h r hr c hc s hs hsp hsr),
      fun h r hr c hc s hs hsp hsr => (left c s Z.mem ⟨r,hr,hc⟩ hs ht).2 (h r hr c hc s hs hsp hsr)⟩
  have eR : eqRow R M false Q T a b p Z.rev ↔ eqRow R M false Q U a b p Z.rev := by
    have ht := (mem_tagSet R M Z Z.rev).2 (.inr (.inr rfl))
    exact ⟨fun h r hr c hc s hs hsp hsr => (right c s Z.rev ⟨r,hr,hc⟩ hs ht).1 (h r hr c hc s hs hsp hsr),
      fun h r hr c hc s hs hsp hsr => (right c s Z.rev ⟨r,hr,hc⟩ hs ht).2 (h r hr c hc s hs hsp hsr)⟩
  have mL : memRow R M true Q T a b p Z.eq ↔ memRow R M true Q U a b p Z.eq := by
    have ht := (mem_tagSet R M Z Z.eq).2 (.inl rfl)
    constructor <;> intro h r hr hrp <;> obtain ⟨s,hs,hsr,o,ho,c,hb,hso,hcell⟩ := h r hr hrp
    · exact ⟨s,hs,hsr,o,ho,c,hb,hso,(right c s Z.eq ⟨o,ho,hb⟩ hs ht).1 hcell⟩
    · exact ⟨s,hs,hsr,o,ho,c,hb,hso,(right c s Z.eq ⟨o,ho,hb⟩ hs ht).2 hcell⟩
  have mR : memRow R M false Q T a b p Z.eq ↔ memRow R M false Q U a b p Z.eq := by
    have ht := (mem_tagSet R M Z Z.eq).2 (.inl rfl)
    constructor <;> intro h r hr hrp <;> obtain ⟨s,hs,hsr,o,ho,c,hb,hso,hcell⟩ := h r hr hrp
    · exact ⟨s,hs,hsr,o,ho,c,hb,hso,(left c s Z.eq ⟨o,ho,hb⟩ hs ht).1 hcell⟩
    · exact ⟨s,hs,hsr,o,ho,c,hb,hso,(left c s Z.eq ⟨o,ho,hb⟩ hs ht).2 hcell⟩
  unfold KindRow
  exact (Iff.rfl.and (eL.and eR)).or ((Iff.rfl.and mL).or (Iff.rfl.and mR))

/-- Actual paired-name atomic table existence on an internally coded
descendant-closed bound. No external well-foundedness premise. -/
theorem exists_atomic_table (Q d : A) (Z : Tags (A:=A)) (hc : ChildClosed R M Q d) :
    ∃ T, Good R M (atomicRule R M Q d Z) (product R M d d) T := by
  have hWF : SetWF R (atomicRule R M Q d Z).nodes (lower R (atomicRule R M Q d Z)) := by
    intro s hs hne
    obtain ⟨a,ha,hmin⟩ := pair_setWF R M d d (child_setWF R M Q d) (child_setWF R M Q d) s hs hne
    exact ⟨a,ha,fun b hb hba => hmin b hb ((atomic_lower R M Q d Z b a).1 hba)⟩
  exact total_table R M (atomicRule R M Q d Z) hWF (atomic_local R M Q d Z hc)

theorem atomic_read (Q d : A) (Z : Tags (A:=A)) {T a b p z : A}
    (hT : Good R M (atomicRule R M Q d Z) (product R M d d) T)
    (ha : R a d) (hb : R b d) (hp : R p Q) (hz : R z (tagSet R M Z)) :
    Cell R M T a b p z ↔ KindRow R M Q T a b p z Z.eq Z.mem Z.rev :=
  (hT.2.2.2 _ ((pair_mem_product R M _ _ _ _).2 ⟨ha,hb⟩) _
    ((pair_mem_product R M _ _ _ _).2 ⟨hp,hz⟩)).trans (atomic_bit R M Q d Z T a b p z hp)

theorem equality_unfold (Q d : A) (Z : Tags (A:=A)) {T a b p : A}
    (hT : Good R M (atomicRule R M Q d Z) (product R M d d) T)
    (ha : R a d) (hb : R b d) (hp : R p Q) :
    Cell R M T a b p Z.eq ↔ eqRow R M true Q T a b p Z.mem ∧ eqRow R M false Q T a b p Z.rev := by
  rw [atomic_read R M Q d Z hT ha hb hp ((mem_tagSet R M Z Z.eq).2 (.inl rfl)),KindRow]
  simp only [true_and,Z.distinct₁,Z.distinct₂,false_and,or_false]

theorem membership_unfold (Q d : A) (Z : Tags (A:=A)) {T a b p : A}
    (hT : Good R M (atomicRule R M Q d Z) (product R M d d) T)
    (ha : R a d) (hb : R b d) (hp : R p Q) :
    Cell R M T a b p Z.mem ↔ memRow R M true Q T a b p Z.eq := by
  rw [atomic_read R M Q d Z hT ha hb hp ((mem_tagSet R M Z Z.mem).2 (.inr (.inl rfl))),KindRow]
  simp only [true_and,Z.distinct₁.symm,Z.distinct₃,false_and,false_or,or_false]

theorem reverse_unfold (Q d : A) (Z : Tags (A:=A)) {T a b p : A}
    (hT : Good R M (atomicRule R M Q d Z) (product R M d d) T)
    (ha : R a d) (hb : R b d) (hp : R p Q) :
    Cell R M T a b p Z.rev ↔ memRow R M false Q T a b p Z.eq := by
  rw [atomic_read R M Q d Z hT ha hb hp ((mem_tagSet R M Z Z.rev).2 (.inr (.inr rfl))),KindRow]
  simp only [true_and,Z.distinct₂.symm,Z.distinct₃.symm,false_and,false_or]

#print axioms exists_atomic_table
#print axioms equality_unfold
#print axioms membership_unfold
#print axioms reverse_unfold
end KaragilaYuan.SyntacticForcingModel.InternalAtomic

