import KYSyntacticEndExtension
import KYPortableTailEventual

/-! Atomic forcing is absolute along an end embedding of arbitrary
first-order ZF membership structures. An internal atom table from the
target is transported as a set to the source; only bounded old entries
are inspected by its recursive equations. -/

set_option Elab.async false
set_option maxHeartbeats 2200000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation InternalTables KYGroundModel ZFSyntax
open scoped Classical

universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (j : EndExtension R S)
local notation "e" => j.map

theorem end_union_map (a b : A) : e (union R M a b)=union S N (e a) (e b) := by
  apply ext S N
  intro z
  rw [mem_union S N]
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := j.lift_member _ _ h
    exact ((mem_union R M a b x).mp hx).elim
      (fun ha => .inl ((j.mem_iff _ _).mpr ha)) (fun hb => .inr ((j.mem_iff _ _).mpr hb))
  · rintro (ha|hb)
    · obtain ⟨x,hx,rfl⟩ := j.lift_member _ _ ha
      exact (j.mem_iff _ _).mpr ((mem_union R M a b x).mpr (.inl hx))
    · obtain ⟨x,hx,rfl⟩ := j.lift_member _ _ hb
      exact (j.mem_iff _ _).mpr ((mem_union R M a b x).mpr (.inr hx))

def endTags (Z : Tags (A:=A)) : Tags (A:=B) :=
  ⟨e Z.eq,e Z.mem,e Z.rev,fun h => Z.distinct₁ (j.map.injective h),
    fun h => Z.distinct₂ (j.map.injective h),fun h => Z.distinct₃ (j.map.injective h)⟩

theorem end_tagSet_map (Z : Tags (A:=A)) :
    e (tagSet R M Z)=tagSet S N (endTags R S j Z) := by
  rw [tagSet,tagSet,end_union_map R S M N j,single,single,
    j.upair_map R S M N,j.upair_map R S M N]
  rfl

/-- Components of an old internal pair are old even if both were
initially supplied as arbitrary ambient objects. -/
theorem end_pair_children (z : A) {x y : B} (h : S (pair S N x y) (e z)) :
    ∃ a b, e a=x ∧ e b=y ∧ R (pair R M a b) z := by
  obtain ⟨p,hp,hep⟩ := j.lift_member _ _ h
  have hm : S (upair S N x y) (e p) := hep.symm ▸ (mem_upair S N _ _ _).mpr (.inr rfl)
  obtain ⟨u,_,heu⟩ := j.lift_member _ _ hm
  have hx : S x (e u) := heu.symm ▸ (mem_upair S N _ _ _).mpr (.inl rfl)
  have hy : S y (e u) := heu.symm ▸ (mem_upair S N _ _ _).mpr (.inr rfl)
  obtain ⟨a,_,rfl⟩ := j.lift_member _ _ hx
  obtain ⟨b,_,rfl⟩ := j.lift_member _ _ hy
  exact ⟨a,b,rfl,rfl,(j.edge_iff R S M N z a b).mp h⟩

theorem end_childClosed (Q d : A) (hd : ChildClosed R M Q d) :
    ChildClosed S N (e Q) (e d) := by
  intro a ha b hc
  obtain ⟨a,ha₀,rfl⟩ := j.lift_member _ _ ha
  obtain ⟨r,hr,hb⟩ := hc
  obtain ⟨p,c,ep,rfl,hpc⟩ := end_pair_children R S M N j a hb
  exact (j.mem_iff _ _).mpr (hd a ha₀ c ⟨p,(j.mem_iff _ _).mp (ep.symm ▸ hr),hpc⟩)

theorem end_cell_iff (T a b p z : A) :
    Cell S N (e T) (e a) (e b) (e p) (e z) ↔ Cell R M T a b p z := by
  unfold Cell
  rw [← j.pair_map R S M N a b,← j.pair_map R S M N p z]
  exact j.edge_iff R S M N T _ _

theorem end_eqRow_iff (side : Bool) (Q T a b p z : A) :
    eqRow S N side (e Q) (e T) (e a) (e b) (e p) (e z) ↔ eqRow R M side Q T a b p z := by
  cases side <;> simp only [eqRow,Bool.false_eq_true,↓reduceIte] <;> constructor
  · intro h r hr c hc s hs hsp hsr
    exact (end_cell_iff R S M N j _ _ _ _ _).mp
      (h (e r) ((j.mem_iff _ _).mpr hr) (e c) ((j.edge_iff R S M N _ _ _).mpr hc)
        (e s) ((j.mem_iff _ _).mpr hs) ((j.sub_iff R S _ _).mpr hsp) ((j.sub_iff R S _ _).mpr hsr))
  · intro h r hr c hc s hs hsp hsr
    obtain ⟨r,hr₀,rfl⟩ := j.lift_member _ _ hr
    obtain ⟨_,c,_,rfl,_⟩ := end_pair_children R S M N j b hc
    obtain ⟨s,hs₀,rfl⟩ := j.lift_member _ _ hs
    exact (end_cell_iff R S M N j _ _ _ _ _).mpr
      (h r hr₀ c ((j.edge_iff R S M N _ _ _).mp hc) s hs₀
        ((j.sub_iff R S _ _).mp hsp) ((j.sub_iff R S _ _).mp hsr))
  · intro h r hr c hc s hs hsp hsr
    exact (end_cell_iff R S M N j _ _ _ _ _).mp
      (h (e r) ((j.mem_iff _ _).mpr hr) (e c) ((j.edge_iff R S M N _ _ _).mpr hc)
        (e s) ((j.mem_iff _ _).mpr hs) ((j.sub_iff R S _ _).mpr hsp) ((j.sub_iff R S _ _).mpr hsr))
  · intro h r hr c hc s hs hsp hsr
    obtain ⟨r,hr₀,rfl⟩ := j.lift_member _ _ hr
    obtain ⟨_,c,_,rfl,_⟩ := end_pair_children R S M N j a hc
    obtain ⟨s,hs₀,rfl⟩ := j.lift_member _ _ hs
    exact (end_cell_iff R S M N j _ _ _ _ _).mpr
      (h r hr₀ c ((j.edge_iff R S M N _ _ _).mp hc) s hs₀
        ((j.sub_iff R S _ _).mp hsp) ((j.sub_iff R S _ _).mp hsr))

theorem end_memRow_iff (side : Bool) (Q T a b p z : A) :
    memRow S N side (e Q) (e T) (e a) (e b) (e p) (e z) ↔ memRow R M side Q T a b p z := by
  cases side <;> simp only [memRow,Bool.false_eq_true,↓reduceIte] <;> constructor
  · intro h r hr hpr
    obtain ⟨s,hs,hsr,t,ht,c,hc,hst,hcell⟩ :=
      h (e r) ((j.mem_iff _ _).mpr hr) ((j.sub_iff R S _ _).mpr hpr)
    obtain ⟨s,hs₀,rfl⟩ := j.lift_member _ _ hs
    obtain ⟨t,ht₀,rfl⟩ := j.lift_member _ _ ht
    obtain ⟨_,c,_,rfl,_⟩ := end_pair_children R S M N j a hc
    exact ⟨s,hs₀,(j.sub_iff R S _ _).mp hsr,t,ht₀,c,(j.edge_iff R S M N _ _ _).mp hc,
      (j.sub_iff R S _ _).mp hst,(end_cell_iff R S M N j _ _ _ _ _).mp hcell⟩
  · intro h r hr hpr
    obtain ⟨r,hr₀,rfl⟩ := j.lift_member _ _ hr
    obtain ⟨s,hs,hsr,t,ht,c,hc,hst,hcell⟩  := h r hr₀ ((j.sub_iff R S _ _).mp hpr)
    exact ⟨e s,(j.mem_iff _ _).mpr hs,(j.sub_iff R S _ _).mpr hsr,e t,(j.mem_iff _ _).mpr ht,e c,
      (j.edge_iff R S M N _ _ _).mpr hc,(j.sub_iff R S _ _).mpr hst,(end_cell_iff R S M N j _ _ _ _ _).mpr hcell⟩
  · intro h r hr hpr
    obtain ⟨s,hs,hsr,t,ht,c,hc,hst,hcell⟩ :=
      h (e r) ((j.mem_iff _ _).mpr hr) ((j.sub_iff R S _ _).mpr hpr)
    obtain ⟨s,hs₀,rfl⟩ := j.lift_member _ _ hs
    obtain ⟨t,ht₀,rfl⟩ := j.lift_member _ _ ht
    obtain ⟨_,c,_,rfl,_⟩ := end_pair_children R S M N j b hc
    exact ⟨s,hs₀,(j.sub_iff R S _ _).mp hsr,t,ht₀,c,(j.edge_iff R S M N _ _ _).mp hc,
      (j.sub_iff R S _ _).mp hst,(end_cell_iff R S M N j _ _ _ _ _).mp hcell⟩
  · intro h r hr hpr
    obtain ⟨r,hr₀,rfl⟩ := j.lift_member _ _ hr
    obtain ⟨s,hs,hsr,t,ht,c,hc,hst,hcell⟩  := h r hr₀ ((j.sub_iff R S _ _).mp hpr)
    exact ⟨e s,(j.mem_iff _ _).mpr hs,(j.sub_iff R S _ _).mpr hsr,e t,(j.mem_iff _ _).mpr ht,e c,
      (j.edge_iff R S M N _ _ _).mpr hc,(j.sub_iff R S _ _).mpr hst,(end_cell_iff R S M N j _ _ _ _ _).mpr hcell⟩

theorem end_kindRow_iff (Q T a b p z : A) (Z : Tags (A:=A)) :
    KindRow S N (e Q) (e T) (e a) (e b) (e p) (e z) (e Z.eq) (e Z.mem) (e Z.rev) ↔
    KindRow R M Q T a b p z Z.eq Z.mem Z.rev := by
  simp only [KindRow,j.map.injective.eq_iff,end_eqRow_iff R S M N j,end_memRow_iff R S M N j]

/-- The target-owned table, with no new bits added, is a correctly
bounded table in the larger model. -/
theorem end_good_table {Q d tab : A} (Z : Tags (A:=A))
    (ht : Good R M (atomicRule R M Q d Z) (product R M d d) tab) :
    Good S N (atomicRule S N (e Q) (e d) (endTags R S j Z)) (product S N (e d) (e d)) (e tab) := by
  refine ⟨fun _ h => h,?_,fun _ _ _ hb _ => hb,?_⟩
  · change sub S (e tab) (product S N (product S N (e d) (e d))
      (product S N (e Q) (tagSet S N (endTags R S j Z))))
    rw [← end_tagSet_map R S M N j Z,← j.product_map R S M N Q (tagSet R M Z),
      ← j.product_map R S M N d d,← j.product_map R S M N]
    exact (j.sub_iff R S _ _).mpr ht.2.1
  · intro x hx k hk
    change S k (product S N (e Q) (tagSet S N (endTags R S j Z))) at hk
    obtain ⟨a,b,ha,hb,rfl⟩ := (mem_product S N _ _ _).mp hx
    obtain ⟨p,z,hp,hz,rfl⟩ := (mem_product S N _ _ _).mp hk
    obtain ⟨a,ha₀,rfl⟩ := j.lift_member _ _ ha
    obtain ⟨b,hb₀,rfl⟩ := j.lift_member _ _ hb
    obtain ⟨p,hp₀,rfl⟩ := j.lift_member _ _ hp
    obtain ⟨z,hz₀,rfl⟩ := j.lift_member _ _ ((end_tagSet_map R S M N j Z).symm ▸ hz)
    have xOld := (pair_mem_product R M _ _ _ _).mpr ⟨ha₀,hb₀⟩
    have kOld := (pair_mem_product R M _ _ _ _).mpr ⟨hp₀,hz₀⟩
    have old := ht.2.2.2 (pair R M a b) xOld (pair R M p z) kOld
    exact (end_cell_iff R S M N j _ _ _ _ _).trans (old.trans
      ((atomic_bit R M Q d Z tab a b p z hp₀).trans
        ((end_kindRow_iff R S M N j Q tab a b p z Z).symm.trans
          (atomic_bit S N (e Q) (e d) (endTags R S j Z) (e tab) (e a) (e b) (e p) (e z)
            ((j.mem_iff _ _).mpr hp₀)).symm)))

theorem end_atom_iff (Z : Tags (A:=A)) (Q p a b tag : A) (hp : R p Q) (htag : R tag (tagSet R M Z)) :
    Atom S N (e Q) (endTags R S j Z) (e p) (e a) (e b) (e tag) ↔ Atom R M Q Z p a b tag := by
  obtain ⟨d,hd,ha,hb⟩ := childCover_of_ZF R M Q a b
  obtain ⟨tab,ht⟩ := exists_atomic_table R M Q d Z hd
  have hs : S (e tag) (tagSet S N (endTags R S j Z)) :=
    end_tagSet_map R S M N j Z ▸ ((j.mem_iff _ _).mpr htag)
  exact (atom_read S N (e Q) (e d) (endTags R S j Z)
    (end_childClosed R S M N j Q d hd) (end_good_table R S M N j Z ht)
    ((j.mem_iff _ _).mpr ha) ((j.mem_iff _ _).mpr hb) ((j.mem_iff _ _).mpr hp) hs).trans
      ((end_cell_iff R S M N j tab a b p tag).trans ((atom_read R M Q d Z hd ht ha hb hp htag).symm))

#print axioms end_good_table
#print axioms end_atom_iff

end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

