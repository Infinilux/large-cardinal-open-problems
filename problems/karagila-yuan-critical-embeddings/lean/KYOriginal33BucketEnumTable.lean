import KYOriginal33BucketTable

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open GroundNameAction PortableSlice
open UltrapowerSentence (boundedEx)
open KYGroundModel.PortableMeasure (NamedChoice replace_range)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def enumRowAt {n} (top L e w : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex
    ((pairAt e.succ.succ.succ.succ 3 2).and
      ((pairMemAt L.succ.succ.succ.succ e.succ.succ.succ.succ 1).and
        ((checkAt top.succ.succ.succ.succ 1 0).and
          (.ex ((pairNameAt top.succ.succ.succ.succ.succ 1 3 0).and
            (pairAt w.succ.succ.succ.succ.succ 4 0)))))))))

theorem realize_enumRowAt {n} (top L e w : Fin n) (env : Fin n → A) :
    realize R (enumRowAt top L e w) env ↔ EnumRow R M (env top) (env L) (env e) (env w) := by
  simp only [enumRowAt,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,
    realize_checkAt R,realize_pairNameAt R M]
  change (∃ p a i c, env e=pair R M p a ∧ ordEdge R M (env L) (env e) i ∧
    Check R (env top) i c ∧ ∃ z, z=pairName R M (env top) c a ∧ env w=pair R M p z) ↔ _
  constructor
  · rintro ⟨p,a,i,c,he,hi,hc,z,rfl,hw⟩
    exact ⟨p,a,i,c,he,hi,hc,hw⟩
  · rintro ⟨p,a,i,c,he,hi,hc,hw⟩
    exact ⟨p,a,i,c,he,hi,hc,_,rfl,hw⟩

def enumRootAt {n} (top L d t : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 t.succ)
    (boundedEx d.succ (enumRowAt top.succ.succ L.succ.succ 0 1)))

theorem realize_enumRootAt {n} (top L d t : Fin n) (env : Fin n → A) :
    realize R (enumRootAt top L d t) env ↔ EnumRoot R M (env top) (env L) (env d) (env t) := by
  simp only [enumRootAt,Axioms.realize_all,Axioms.realize_equiv,InternalSeed.realize_boundedEx_any,
    realize,realize_enumRowAt R M]
  change (∀ w, R w (env t) ↔ ∃ u, R u (env d) ∧ EnumRow R M (env top) (env L) u w) ↔ _
  apply forall_congr'
  intro w
  apply iff_congr Iff.rfl
  exact (show (∃ u, R u (env d) ∧ EnumRow R M (env top) (env L) u w) ↔ _ from by
    constructor
    · rintro ⟨u,hu,p,a,i,c,rfl,hi,hc,hw⟩
      exact ⟨p,a,i,c,hu,hi,hc,hw⟩
    · rintro ⟨p,a,i,c,hu,hi,hc,hw⟩
      exact ⟨_,hu,p,a,i,c,rfl,hi,hc,hw⟩)

/-- Construct the labelled graph name using a fixed owned enumeration of
a larger domain: the selected support need not be assigned a new ordinal. -/
theorem exists_enumRoot_over_subset {Q top L d : A}
    (hTot : ∀ e, R e d → ∃ i, ordEdge R M L e i)
    (hOne : ∀ e i j, ordEdge R M L e i → ordEdge R M L e j → i=j)
    (hLab : PortableMove.Labelled R M Q d) : ∃ t, EnumRoot R M top L d t := by
  obtain ⟨t,ht⟩ := replace_range R M d (enumRowAt (2 : Fin 4) 3 1 0) ![top,L] (by
    intro e he
    obtain ⟨p,a,_,hpa⟩ := hLab e he
    obtain ⟨i,hi⟩ := hTot e he
    obtain ⟨c,hc⟩ := exists_check R M top i
    let w := pair R M p (pairName R M top c a)
    refine ⟨w,(realize_enumRowAt R M 2 3 1 0 (extend w (extend e ![top,L]))).2
      ⟨p,a,i,c,hpa,hi,hc,rfl⟩,?_⟩
    intro w' hw
    obtain ⟨p',a',i',c',he',hi',hc',hw'⟩ :=
      (realize_enumRowAt R M 2 3 1 0 (extend w' (extend e ![top,L]))).1 hw
    obtain ⟨rfl,rfl⟩ := pair_inj R M (he'.symm.trans hpa)
    have eqi := hOne e i' i hi' hi
    subst i'
    have eqc := check_unique R M hc' hc
    subst c'
    exact hw')
  refine ⟨t,fun w => (ht w).trans ?_⟩
  constructor
  · rintro ⟨e,he,hw⟩
    obtain ⟨p,a,i,c,rfl,hi,hc,hw'⟩ :=
      (realize_enumRowAt R M 2 3 1 0 (extend w (extend e ![top,L]))).1 hw
    exact ⟨p,a,i,c,he,hi,hc,hw'⟩
  · rintro ⟨p,a,i,c,he,hi,hc,hw⟩
    exact ⟨_,he,(realize_enumRowAt R M 2 3 1 0
      (extend w (extend _ ![top,L]))).2 ⟨p,a,i,c,rfl,hi,hc,hw⟩⟩

theorem exists_whole_enumRoot_table (Q G Inc Act z x top I L : A)
    (htop : R top Q)
    (hTot : ∀ e y, R e I → ChildSupported R M Q G Inc Act z x e y →
      ∃ i, ordEdge R M L (pair R M top y) i)
    (hOne : ∀ e i j, ordEdge R M L e i → ordEdge R M L e j → i=j) :
    ∃ H, (∀ e, R e I → ∃ g, ordEdge R M H e g) ∧
      ∀ e g, ordEdge R M H e g ↔ R e I ∧
        ∃ b, TopBucket R M Q G Inc Act z x e top b ∧ EnumRoot R M top L b g := by
  let env : Fin 8 → A := ![Q,G,Inc,Act,z,x,top,L]
  let Rel (e g : A) := ∃ b, TopBucket R M Q G Inc Act z x e top b ∧ EnumRoot R M top L b g
  let φ : Formula 10 :=
    .ex (.ex ((topBucketAt 4 5 6 7 8 9 3 10 0).and
      ((enumRootAt 10 11 0 1).and (pairAt 2 3 1))))
  have read (e u : A) : realize R φ (extend u (extend e env)) ↔
      ∃ g, u=pair R M e g ∧ Rel e g := by
    simp only [φ,realize,realize_topBucketAt R M,realize_enumRootAt R M,realize_pairAt_any R M]
    exact exists_congr (fun g => ⟨fun ⟨b,hb,hg,h⟩ => ⟨h,b,hb,hg⟩,
      fun ⟨h,b,hb,hg⟩ => ⟨b,hb,hg,h⟩⟩)
  have total (e : A) (he : R e I) : ∃ g, Rel e g := by
    obtain ⟨b,hb⟩ := exists_supported_bucket R M Q G Inc Act z x e top
    obtain ⟨g,hg⟩ := exists_enumRoot_over_subset R M (d:=b) (L:=L) (fun u hu => by
      obtain ⟨y,hy,rfl⟩ := (hb u).1 hu
      exact hTot e y he hy) hOne (top_bucket_labelled R M htop hb)
    exact ⟨g,b,hb,hg⟩
  have unique (e g g' : A) (h : Rel e g) (h' : Rel e g') : g=g' := by
    obtain ⟨b,hb,hg⟩ := h
    obtain ⟨b',hb',hg'⟩ := h'
    have eb := ext R M b' b (fun w => (hb' w).trans (hb w).symm)
    subst b'
    exact ext R M g g' (fun w => (hg w).trans (hg' w).symm)
  obtain ⟨H,hH⟩ := replace_range R M I φ env (by
    intro e he
    obtain ⟨g,hg⟩ := total e he
    refine ⟨pair R M e g,(read e _).2 ⟨g,rfl,hg⟩,?_⟩
    intro u hu
    obtain ⟨g',rfl,hg'⟩ := (read e u).1 hu
    exact congrArg (pair R M e) (unique e g' g hg' hg))
  refine ⟨H,?_,?_⟩
  · intro e he
    obtain ⟨g,hg⟩ := total e he
    exact ⟨g,(hH _).2 ⟨e,he,(read e _).2 ⟨g,rfl,hg⟩⟩⟩
  · intro e g
    constructor
    · intro h
      obtain ⟨e',he',hu⟩ := (hH _).1 h
      obtain ⟨g',eq,hg'⟩ := (read e' _).1 hu
      obtain ⟨rfl,rfl⟩ := pair_inj R M eq
      exact ⟨he',hg'⟩
    · rintro ⟨he,hg⟩
      exact (hH _).2 ⟨e,he,(read e _).2 ⟨g,rfl,hg⟩⟩

/-- One common label domain and a single owned graph for all supports,
obtained by well-ordering the potential source children once. -/
theorem exists_owned_original_support_enumerations (AC : NamedChoice R M)
    (Q G Inc Act z x top I : A) (ht : R top Q) :
    ∃ β L H, CodedOrdinal R β ∧
      (∀ e, R e I → ∃ g, ordEdge R M H e g) ∧
      (∀ e g, ordEdge R M H e g ↔ R e I ∧
        ∃ b, TopBucket R M Q G Inc Act z x e top b ∧ EnumRoot R M top L b g) ∧
      (∀ e y, R e I → ChildSupported R M Q G Inc Act z x e y →
        ∃ j, R j β ∧ ordEdge R M L (pair R M top y) j) ∧
      (∀ e j k, ordEdge R M L e j → ordEdge R M L e k → j=k) ∧
      (∀ e e' j, ordEdge R M L e j → ordEdge R M L e' j → e=e') := by
  obtain ⟨C,hC⟩ := PortableTail.exists_children R M Q x
  let D := product R M (single R M top) C
  obtain ⟨W,hW,hLin⟩ := coded_wellOrder_of_namedChoice R M AC D
  obtain ⟨β,L,hL⟩ := internal_orderType_exists R M hW hLin
  have hβ : CodedOrdinal R β := ⟨hL.target_transitive,internal_orderType_target_linear R M hLin hL⟩
  have total (e y : A) (_ : R e I) (hy : ChildSupported R M Q G Inc Act z x e y) :
      ∃ j, R j β ∧ ordEdge R M L (pair R M top y) j :=
    hL.total _ ((pair_mem_product R M _ _ _ _).2
      ⟨(mem_single R M top top).2 rfl,(hC y).2 hy.1⟩)
  obtain ⟨H,hTot,hH⟩ := exists_whole_enumRoot_table R M Q G Inc Act z x top I L ht
    (fun e y he hy => (total e y he hy).imp (fun _ h => h.2)) hL.single
  refine ⟨β,L,H,hβ,hTot,hH,total,hL.single,?_⟩
  intro e e' j h h'
  have he := (hL.edge_read R M h).1
  have he' := (hL.edge_read R M h').1
  rcases hLin e e' he he' with ee|lt|gt
  · exact ee
  · exact (InternalOmega.not_self R M _ ((hL.order e e' j j h h').2 lt)).elim
  · exact (InternalOmega.not_self R M _ ((hL.order e' e j j h' h).2 gt)).elim

#print axioms exists_owned_original_support_enumerations

#print axioms exists_whole_enumRoot_table
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
