import Mitchell.FiniteDomain

/-! # Actual singleton-domain evaluation in the extender target -/
namespace Mitchell
open V
universe u

namespace V

noncomputable abbrev sing (x : V.{u}) := duo x x

theorem mem_sing {x y : V.{u}} : y ∈ᵥ sing x ↔ y = x :=
  mem_duo.trans ⟨fun e => e.elim id id, Or.inl⟩

theorem sing_inj {x y : V.{u}} (h : sing x = sing y) : x = y :=
  mem_sing.mp (h ▸ (mem_sing.mpr rfl : x ∈ᵥ sing x))

theorem finite_sing (x : V.{u}) : finiteN 1 (sing x) := by
  refine ⟨x,mem_sing.mpr rfl,trivial,?_⟩
  exact fun y hy h => h.2 (mem_sing.mp hy)

theorem finite_one {s : V.{u}} (h : finiteN 1 s) : ∃ x, s = sing x := by
  obtain ⟨x,hx,_,hr⟩ := h
  refine ⟨x,V.ext (fun y => Iff.trans ?_ mem_sing.symm)⟩
  exact ⟨fun hmem =>
    Classical.byContradiction (fun hne => hr y hmem ⟨trivial,hne⟩), fun e => e.symm ▸ hx⟩

end V

/-- A graph between literal sets. This formulation makes all the
quantifiers bounded without losing actual totality or functionality. -/
def FunGraph (D R G : V.{u}) : Prop :=
  (∀ p, p ∈ᵥ G → ∃ x, x ∈ᵥ D ∧ ∃ y, y ∈ᵥ R ∧ op x y = p) ∧
  (∀ x, x ∈ᵥ D → ∃ y, y ∈ᵥ R ∧ op x y ∈ᵥ G) ∧
  (∀ x, x ∈ᵥ D → ∀ y, y ∈ᵥ R → ∀ z, z ∈ᵥ R →
    op x y ∈ᵥ G → op x z ∈ᵥ G → y = z)

theorem FunGraph.typed {D R G x y : V.{u}} (hG : FunGraph D R G)
    (h : op x y ∈ᵥ G) : x ∈ᵥ D ∧ y ∈ᵥ R := by
  obtain ⟨a,ha,b,hb,he⟩ := hG.1 _ h
  obtain ⟨rfl,rfl⟩ := op_inj he
  exact ⟨ha,hb⟩

theorem FunGraph.unique {D R G x y z : V.{u}} (hG : FunGraph D R G)
    (hy : op x y ∈ᵥ G) (hz : op x z ∈ᵥ G) : y = z :=
  hG.2.2 x (hG.typed hy).1 y (hG.typed hy).2 z (hG.typed hz).2 hy hz

theorem bd_funGraph : Ternary.{u} FunGraph := by
  intro _ _ _ _ hD hR hG
  unfold FunGraph
  apply BD.and
  · apply BD.all hG
    apply BD.some hD.old
    apply BD.some hR.old.old
    exact bd_op Var.new.old .new Var.new.old.old
  apply BD.and
  · apply BD.all hD
    apply BD.some hR.old
    exact bd_edge Var.new.old .new hG.old.old
  apply BD.all hD
  apply BD.all hR.old
  apply BD.all hR.old.old
  apply BD.imp (bd_edge Var.new.old.old Var.new.old hG.old.old.old)
  apply BD.imp (bd_edge Var.new.old.old .new hG.old.old.old)
  exact BD.eq Var.new.old .new

namespace Ladder
variable (A : Ladder.{u}) {f j : A.Carrier → A.Carrier}

noncomputable def singletonTable (ν : V.{u}) (F : A.Carrier → V.{u}) : V.{u} :=
  collect (fun x : {x : A.Carrier // A.inc x ∈ᵥ ν} => op (sing (A.inc x)) (F x))

noncomputable def singletonRange (ν : V.{u}) (F : A.Carrier → V.{u}) : V.{u} :=
  collect (fun x : {x : A.Carrier // A.inc x ∈ᵥ ν} => F x)

theorem singleton_mem_domain {x ν : V.{u}} (hν : ν ∈ᵥ A.D) :
    sing x ∈ᵥ A.finiteDomain 1 ν ↔ x ∈ᵥ ν := by
  rw [finiteDomain_mem A 1 hν]
  exact ⟨fun h => h.1 _ (mem_sing.mpr rfl),fun h =>
    ⟨fun _ e => (mem_sing.mp e).symm ▸ h,finite_sing _⟩⟩

theorem singletonTable_edge {ν : V.{u}} {F : A.Carrier → V.{u}}
    (x : A.Carrier) (y : V.{u}) :
    op (sing (A.inc x)) y ∈ᵥ A.singletonTable ν F ↔ A.inc x ∈ᵥ ν ∧ F x = y := by
  constructor
  · intro h
    obtain ⟨i,he⟩ := mem_collect.mp h
    obtain ⟨he₁,he₂⟩ := op_inj he
    have e := A.inc_inj (sing_inj he₁)
    exact ⟨e ▸ i.property,e ▸ he₂⟩
  · rintro ⟨h,rfl⟩
    exact mem_collect.mpr ⟨⟨x,h⟩,rfl⟩

theorem singletonTable_graph {ν : V.{u}} (hν : ν ∈ᵥ A.D) (F : A.Carrier → V.{u}) :
    FunGraph (A.finiteDomain 1 ν) (A.singletonRange ν F) (A.singletonTable ν F) := by
  refine ⟨?_ ,?_ ,?_⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := mem_collect.mp hp
    exact ⟨_,(A.singleton_mem_domain hν).mpr i.property,_,mem_collect.mpr ⟨i,rfl⟩,rfl⟩
  · intro x hx
    obtain ⟨b,rfl⟩ := finite_one ((A.finiteDomain_mem 1 hν).mp hx).2
    have hb := (A.singleton_mem_domain hν).mp hx
    obtain ⟨i,rfl⟩ := A.exists_inc (A.trans _ hν _ hb)
    exact ⟨F i,mem_collect.mpr ⟨⟨i,hb⟩,rfl⟩,(A.singletonTable_edge i _).mpr ⟨hb,rfl⟩⟩
  · intro x hx y _ z _ hy hz
    obtain ⟨b,rfl⟩ := finite_one ((A.finiteDomain_mem 1 hν).mp hx).2
    obtain ⟨i,rfl⟩ := A.exists_inc (A.trans _ hν _ ((A.singleton_mem_domain hν).mp hx))
    exact ((A.singletonTable_edge i _).mp hy).2.symm.trans
      ((A.singletonTable_edge i _).mp hz).2

private theorem collapse_sing_inc (hf : Good f) (a : A.Carrier) :
    Rep.collapse hf ⟨a,fun x => sing (A.inc x)⟩ = sing (A.inc a) := by
  have ei : Rep.collapse hf ⟨a,A.inc⟩ = A.inc a := by
    rw [← A.base_eq]
    exact Rep.collapse_point A.founded hf a
  rw [← ei]
  let W : Fin 2 → A.Carrier → V.{u} := push A.inc (push (fun x => sing (A.inc x)) Fin.elim0)
  obtain ⟨p,hp⟩ := bd_duo (x := fun v : Env 2 => v 0) (y := fun v => v 0)
    (z := fun v => v 1) ⟨0,fun _ => rfl⟩ ⟨0,fun _ => rfl⟩ ⟨1,fun _ => rfl⟩
  symm
  apply (hp (Ult hf) (transitive hf) (fun i => Rep.collapse hf ⟨a,W i⟩)
    (fun _ => ⟨_,rfl⟩)).mp
  apply (los hf p a W).mpr
  exact (hf.toMap.top _).mono hf.toMap (fun x _ =>
    (hp AllV (fun _ _ => trivial) (fun i => W i x) (fun _ => trivial)).mpr rfl)

/-- Direct evaluation at the literal singleton in the image domain. -/
theorem singleton_evaluated (hf : Good f) (a : A.Carrier) (F : A.Carrier → V.{u})
    {ν : V.{u}} (hν : ν ∈ᵥ A.D) (ha : A.inc a ∈ᵥ J hf ν) :
    op (sing (A.inc a)) (Rep.collapse hf ⟨a,F⟩) ∈ᵥ J hf (A.singletonTable ν F) := by
  let K := A.down ν hν
  have ha' : a ∈ᵣ f K := by
    change A.inc a ∈ᵥ A.inc (f K)
    rw [← A.J_inc hf, A.inc_down]
    exact ha
  have hStar : Star f (fun x => x ∈ᵣ K) a :=
    (hf.toMap.fo (R := fun K x => x ∈ᵣ K) (by first_order) K a).mpr ha'
  rw [← A.collapse_sing_inc hf a, ← collapse_op, J_const hf _ a, Rep.collapse_el]
  apply (Rep.same_seed hf.toMap _ _ _ _).mpr
  apply hStar.mono hf.toMap
  intro x hx
  apply (A.singletonTable_edge x _).mpr
  change A.inc x ∈ᵥ A.inc K at hx
  rw [A.inc_down] at hx
  exact ⟨hx,rfl⟩

theorem singleton_generated (hj : Start j) (hf : Good f) {z : V.{u}} :
    Ult hf z ↔
      ∃ a ν R G : V.{u}, finiteN 1 a ∧ Sub a A.height ∧ A.LeastSupport hf a ν ∧
        FunGraph (A.finiteDomain 1 ν) R G ∧
        a ∈ᵥ J hf (A.finiteDomain 1 ν) ∧ op a z ∈ᵥ J hf G := by
  constructor
  · intro hz
    obtain ⟨b,hbo,F,rfl⟩ := (ordinal_representative hj hf z).mp hz
    let a := sing (A.inc b)
    have hab : Sub a A.height :=
      fun x hx => (mem_sing.mp hx).symm ▸
        ((A.bridge_height_ordinal.at_stage hbo).mp (A.inside b))
    have haf : finiteN 1 a := finite_sing _
    obtain ⟨ν,hν⟩ := A.least_support_exists hf haf hab
    have hνD := A.bridge_height_ordinal.self_sub ν hν.1
    have hin := (A.finite_support_test (S := A.finiteDomain 1 ν) hf haf hab hν
      (fun _ e => e)).1
    refine ⟨a,ν,A.singletonRange ν F,A.singletonTable ν F,haf,hab,hν,
      A.singletonTable_graph hνD F,hin,?_⟩
    exact A.singleton_evaluated hf b F hνD (hν.2.1 _ (mem_sing.mpr rfl))
  · rintro ⟨a,ν,R,G,_,_,_,hG,_,he⟩
    have hG' := (bd_funGraph.move (elementary_J hf) (transitive hf)
      (A.finiteDomain 1 ν) R G).mpr hG
    exact transitive hf ((elementary_J hf).1 R) (hG'.typed he).2

end Ladder
end Mitchell

#print axioms Mitchell.Ladder.singletonTable_graph
#print axioms Mitchell.Ladder.singleton_evaluated
#print axioms Mitchell.Ladder.singleton_generated
