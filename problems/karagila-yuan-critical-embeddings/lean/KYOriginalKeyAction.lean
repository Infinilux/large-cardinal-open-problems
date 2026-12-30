import KYOriginalSupportIncidence
import KYSyntacticLiteralEastonGroup

/-! The admitted image of a finite support and the original permutation
graph on stage-row keys. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M

def KeyAction (g x y : A) : Prop :=
  ∃ a i j, x=pair R M a i ∧ y=pair R M a j ∧ RowValue R M g z₀ a z₀ i j

private def owned_key_action_def (g : A) :
    Def R (fun p => ∃ x y, p=pair R M x y ∧ KeyAction R M g x y) := by
  let φ : Formula 3 := .ex (.ex (.ex (.ex (.ex
    ((pairAt 5 4 3).and ((pairAt 4 2 1).and ((pairAt 3 2 0).and
      (PriorEastonRows.rowValueAt 6 7 2 7 1 0))))))))
  refine ⟨2,φ,![g,z₀],fun p => ?_⟩
  simp only [φ,realize,realize_pairAt_any R M,realize_rowValue R M,KeyAction]
  constructor
  · rintro ⟨x,y,a,i,j,hp,hx,hy,h⟩
    exact ⟨x,y,hp,a,i,j,hx,hy,h⟩
  · rintro ⟨x,y,hp,a,i,j,hx,hy,h⟩
    exact ⟨x,y,a,i,j,hp,hx,hy,h⟩

theorem exists_owned_key_action {D B g : A} (keys : RowKeyPool R M D B)
    (rows : ∀ a, R a D → RowPerm R M g z₀ a z₀ a) :
    ∃ F, FunctionCode R M F B B ∧
      ∀ a i j, R a D → R i a → R j a →
        (ordEdge R M F (pair R M a i) (pair R M a j) ↔ RowValue R M g z₀ a z₀ i j) := by
  obtain ⟨F,read,entries⟩ := owned_graph_trace R M B B (KeyAction R M g)
    (owned_key_action_def R M g)
  have keyVal {a i j : A} (h : KeyAction R M g (pair R M a i) (pair R M a j)) :
      RowValue R M g z₀ a z₀ i j := by
    obtain ⟨a',i',j',ex,ey,h⟩ := h
    obtain ⟨rfl,rfl⟩ := pair_inj R M ex
    obtain ⟨_,rfl⟩ := pair_inj R M ey
    exact h
  refine ⟨F,⟨?_,entries,?_⟩,fun a i j ha hi hj => ?_⟩
  · intro x hx
    obtain ⟨a,i,ha,hi,rfl⟩ := (keys x).1 hx
    obtain ⟨j,hj,hv⟩ := (rows a ha).total i hi
    have hJ := (keys _).2 ⟨a,j,ha,hj,rfl⟩
    exact ⟨pair R M a j,hJ,(read _ _).2 ⟨hx,hJ,a,i,j,rfl,rfl,hv⟩⟩
  · intro x y z hxy hxz
    obtain ⟨hx,hy,a,i,j,ex,ey,h⟩ := (read x y).1 hxy
    obtain ⟨_,hz,a',i',j',ex',ez,h'⟩ := (read x z).1 hxz
    obtain ⟨rfl,rfl⟩ := pair_inj R M (ex.symm.trans ex')
    obtain ⟨a₁,i₁,ha,hi,ex₁⟩ := (keys x).1 hx
    obtain ⟨rfl,rfl⟩ := pair_inj R M (ex.symm.trans ex₁)
    obtain ⟨a₂,j₂,_,hj,ey₂⟩ := (keys y).1 hy
    obtain ⟨rfl,rfl⟩ := pair_inj R M (ey.symm.trans ey₂)
    obtain ⟨a₃,j₃,_,hj',ez₂⟩ := (keys z).1 hz
    obtain ⟨rfl,rfl⟩ := pair_inj R M (ez.symm.trans ez₂)
    exact ey.trans ((congrArg (pair R M a) ((rows a ha).single i hi j hj j' hj' ⟨h,h'⟩)).trans ez.symm)
  · exact ⟨fun h => keyVal ((read _ _).1 h).2.2,
      fun h => (read _ _).2 ⟨(keys _).2 ⟨a,i,ha,hi,rfl⟩,(keys _).2 ⟨a,j,ha,hj,rfl⟩,a,i,j,rfl,rfl,h⟩⟩

theorem exists_admitted_image {B F X : A} (hF : FunctionCode R M F B B) :
    ∃ Y, Image R M F X Y := by
  let θ : Def R (fun y => ∃ x, R x X ∧ ordEdge R M F x y) :=
    ⟨2,.ex ((Formula.mem 0 2).and (pairMemAt 3 0 1)),![X,F],fun y => by
      simp only [realize,realize_pairMemAt_any R M,ordEdge]; rfl⟩
  let Y := sep R M B θ
  refine ⟨Y,fun y => (mem_sep R M B θ y).trans ⟨And.right,?_⟩⟩
  rintro ⟨x,hx,he⟩
  obtain ⟨x',y',_,hy',eq⟩ := hF.entries _ he
  exact ⟨((pair_inj R M eq).2).symm ▸ hy',x,hx,he⟩

theorem finite_support_image {B F e Y : A} (hF : FunctionCode R M F B B)
    (he : FiniteSupport R M B e) (hY : Image R M F e Y) : FiniteSupport R M B Y := by
  let φ : Formula 4 := Axioms.all (Axioms.imp (imageAt 2 1 0) (finiteSupportAt 3 0 4))
  let θ : Def R (fun m => ∀ y, Image R M F m y → FiniteSupport R M B y) :=
    ⟨3,φ,![F,B,z₀],fun m => by
      simp only [φ,Axioms.realize_all,Axioms.realize_imp,realize_imageAt R M]
      exact forall_congr' (fun y => imp_congr_right (fun _ =>
        realize_finiteSupportAt R M 3 0 4 (extend y (extend m ![F,B,z₀])) rfl))⟩
  refine finite_induct R M θ ?_ ?_ he Y hY
  · intro y hi
    have eq : y=z₀ := ext R M _ _ (fun p => ⟨fun hp => by
      obtain ⟨x,hx,_⟩ := (hi p).1 hp
      exact (InternalOmega.not_mem_zero R M x hx).elim,
      fun hp => (InternalOmega.not_mem_zero R M p hp).elim⟩)
    exact eq.symm ▸ finite_zero R M B
  · intro m x _ hm hx y hi
    obtain ⟨c,hc,hFc⟩ := hF.total x hx
    obtain ⟨Z,hZ⟩ := exists_admitted_image R M (X:=m) hF
    have eq : y=insertOne R M c Z := by
      apply ext R M
      intro q
      rw [hi,mem_insertOne R M,hZ]
      constructor
      · rintro ⟨p,hp,hFp⟩
        rcases (mem_insertOne R M _ _ _).1 hp with hp|hp
        · exact .inl (hF.single x q c (hp ▸ hFp) hFc)
        · exact .inr ⟨p,hp,hFp⟩
      · rintro (rfl|⟨p,hp,he⟩)
        · exact ⟨x,(mem_insertOne R M _ _ _).2 (.inl rfl),hFc⟩
        · exact ⟨p,(mem_insertOne R M _ _ _).2 (.inr hp),he⟩
    exact eq.symm ▸ finite_insert R M (hm Z hZ) hc

#print axioms exists_owned_key_action
#print axioms finite_support_image
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

