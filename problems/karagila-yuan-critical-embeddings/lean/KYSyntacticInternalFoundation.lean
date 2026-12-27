import KYSyntacticInternalZF

/-! Exact well-foundedness on internally coded subsets for the actual
three-membership descent through a Kuratowski name edge. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalFoundation
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax InternalZF
open GroundOrbit (relabel realize_relabel)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1000000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Path3 (y x : A) : Prop := ∃ a b, R a x ∧ R b a ∧ R y b

private def midAt (second : Bool) : Formula 2 :=
  .ex (.ex (.ex ((Formula.mem 2 4).and ((Formula.mem 0 4).and
    ((Formula.mem (if second then 1 else 3) 2).and
    ((Formula.mem (if second then 3 else 1) (if second then 1 else 3)).and
      (Formula.mem 0 (if second then 3 else 1))))))))

private theorem realize_midAt (second : Bool) (z b : A) :
    realize R (midAt second) (extend z (extend b Fin.elim0)) ↔
      ∃ x w y, R x b ∧ R y b ∧ R (if second then w else z) x ∧
        R (if second then z else w) (if second then w else z) ∧ R y (if second then z else w) := by
  cases second <;> simp only [midAt,realize,Bool.false_eq_true,↓reduceIte] <;> rfl

include M in
/-- An internal bad set without a Path3-minimal root generates one
internal nonempty set, containing only complete path witnesses, with
no membership-minimal element. This uses Foundation, not external WF
or the existence of an external transitive closure. -/
theorem path3_setWF (q : A) : SetWF R q (Path3 R) := by
  intro bad _ hNonempty
  by_contra hn
  have prev (x : A) (hx : R x bad) : ∃ a b y, R y bad ∧ R a x ∧ R b a ∧ R y b := by
    by_contra hp
    apply hn
    refine ⟨x,hx,fun y hy hpath => hp ?_⟩
    obtain ⟨a,b,ha,hb,hyb⟩ := hpath
    exact ⟨a,b,y,hy,ha,hb,hyb⟩
  let first (z : A) := ∃ x b y, R x bad ∧ R y bad ∧ R z x ∧ R b z ∧ R y b
  let second (z : A) := ∃ x a y, R x bad ∧ R y bad ∧ R a x ∧ R z a ∧ R y z
  let F : Def R first := ⟨1,midAt false,extend bad Fin.elim0,
    fun z => realize_midAt R false z bad⟩
  let S : Def R second := ⟨1,midAt true,extend bad Fin.elim0,
    fun z => realize_midAt R true z bad⟩
  let a := sep R M (sUnion R M bad) F
  let b := sep R M (sUnion R M (sUnion R M bad)) S
  let t := union R M bad (union R M a b)
  have ha (z : A) : R z a ↔ first z := by
    refine (mem_sep R M _ _ _).trans ⟨And.right,?_⟩
    intro h
    obtain ⟨x,w,y,hx,hy,hz,hw,hyw⟩ := h
    exact ⟨(mem_sUnion R M _ _).2 ⟨x,hx,hz⟩,x,w,y,hx,hy,hz,hw,hyw⟩
  have hb (z : A) : R z b ↔ second z := by
    refine (mem_sep R M _ _ _).trans ⟨And.right,?_⟩
    intro h
    obtain ⟨x,w,y,hx,hy,hw,hz,hyz⟩ := h
    exact ⟨(mem_sUnion R M _ _).2 ⟨w,(mem_sUnion R M _ _).2 ⟨x,hx,hw⟩,hz⟩,x,w,y,hx,hy,hw,hz,hyz⟩
  have ht (z : A) : R z t ↔ R z bad ∨ first z ∨ second z := by
    exact (mem_union R M _ _ _).trans (Iff.rfl.or
      ((mem_union R M _ _ _).trans ((ha z).or (hb z))))
  obtain ⟨x,hx⟩ := hNonempty
  obtain ⟨y,hy,hmin⟩ := (Axioms.realize_axFoundation R).1 (M _ .foundation)
    t ⟨x,(ht x).2 (.inl hx)⟩
  rcases (ht y).1 hy with h|h|h
  · obtain ⟨a,b,z,hz,ha,hb,hzb⟩ := prev y h
    exact hmin a ha ((ht a).2 (.inr (.inl ⟨y,b,z,h,hz,ha,hb,hzb⟩)))
  · obtain ⟨x,b,z,hx,hz,hy,hb,hzb⟩ := h
    exact hmin b hb ((ht b).2 (.inr (.inr ⟨x,y,z,hx,hz,hy,hb,hzb⟩)))
  · obtain ⟨x,a,z,hx,hz,ha,hy,hzy⟩ := h
    exact hmin z hzy ((ht z).2 (.inl hz))

def child (Q : A) (b a : A) : Prop := ∃ p, R p Q ∧ R (pair R M p b) a

theorem realize_childAt_any {n} (a b Q : Fin n) (ρ : Fin n → A) :
    realize R (GroundHS.childAt a b Q) ρ ↔ child R M (ρ Q) (ρ b) (ρ a) := by
  simp only [GroundHS.childAt,child,realize,realize_pairMemAt_any R M]
  rfl

theorem child_path3 {Q b a : A} (h : child R M Q b a) : Path3 R b a := by
  obtain ⟨p,_,hp⟩ := h
  exact ⟨pair R M p b,upair R M p b,hp,(mem_upair R M _ _ _).2 (.inr rfl),
    (mem_upair R M _ _ _).2 (.inr rfl)⟩

theorem child_setWF (Q d : A) : SetWF R d (child R M Q) := by
  intro s hs hne
  obtain ⟨a,ha,hmin⟩ := path3_setWF R M d s hs hne
  exact ⟨a,ha,fun b hb hl => hmin b hb (child_path3 R M hl)⟩

def PairLower (S T : A → A → Prop) (a b : A) : Prop :=
  ∃ x y p q, a=pair R M x y ∧ b=pair R M p q ∧
    ((y=q ∧ S x p) ∨ (x=p ∧ T y q))

/-- Model-internal product minimization using two *model-owned*
projections by Separation. No externally enumerable set of roots
or external well-foundedness of the relations is used. -/
theorem pair_setWF (d e : A) {S T : A → A → Prop}
    (hd : SetWF R d S) (he : SetWF R e T) :
    SetWF R (product R M d e) (PairLower R M S T) := by
  intro b hb hne
  let lDef : Def R (fun x => ∃ y, R (pair R M x y) b) :=
    ⟨1,.ex (pairMemAt 2 1 0),extend b Fin.elim0,fun x => by
       simp only [realize,realize_pairMemAt_any R M]; rfl⟩
  let l := sep R M d lDef
  have hl (x : A) : R x l ↔ R x d ∧ ∃ y, R (pair R M x y) b := mem_sep R M _ _ _
  obtain ⟨a,ha⟩ := hne
  obtain ⟨x,y,hx,hy,rfl⟩ := (mem_product R M _ _ _).1 (hb a ha)
  obtain ⟨u,hu,hmin⟩ := hd l (fun z hz => ((hl z).1 hz).1)
    ⟨x,(hl x).2 ⟨hx,y,ha⟩⟩
  obtain ⟨w,hw⟩ := ((hl u).1 hu).2
  have hwe : R w e := ((pair_mem_product R M _ _ _ _).1 (hb _ hw)).2
  let rDef : Def R (fun y => R (pair R M u y) b) :=
    ⟨2,pairMemAt 2 1 0,extend u (extend b Fin.elim0),fun y =>
      realize_pairMemAt_any R M 2 1 0 (extend y (extend u (extend b Fin.elim0)))⟩
  let r := sep R M e rDef
  have hr (y : A) : R y r ↔ R y e ∧ R (pair R M u y) b := mem_sep R M _ _ _
  obtain ⟨v,hv,hmin'⟩ := he r (fun z hz => ((hr z).1 hz).1) ⟨w,(hr w).2 ⟨hwe,hw⟩⟩
  refine ⟨pair R M u v,((hr v).1 hv).2,?_⟩
  rintro a ha ⟨x,y,p,q,rfl,hq,hlo⟩
  obtain ⟨rfl,rfl⟩ := pair_inj R M hq
  obtain ⟨hx,hy⟩ := (pair_mem_product R M _ _ _ _).1 (hb _ ha)
  rcases hlo with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact hmin x ((hl x).2 ⟨hx,_,ha⟩) h
  · exact hmin' y ((hr y).2 ⟨hy,ha⟩) h

#print axioms path3_setWF
#print axioms child_setWF
#print axioms pair_setWF
end KaragilaYuan.SyntacticForcingModel.InternalFoundation

