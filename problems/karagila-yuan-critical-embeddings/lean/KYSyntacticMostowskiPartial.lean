import KYSyntacticInternalRankBounds

/-! Owned partial solutions to the Mostowski recursion on a coded
relation.  The calculation uses no ambient well-foundedness; only
Foundation for definable subsets of the domain is used. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open UltrapowerSentence (boundedAll boundedEx)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1150000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

structure PartialMostowski (D rel S F : A) : Prop where
  subDom : sub R S D
  closed : ∀ x y, R x S → R y D → ordEdge R M rel y x → R y S
  total : ∀ x, R x S → ∃ v, ordEdge R M F x v
  entries : ∀ p, R p F → ∃ x v, R x S ∧ p=pair R M x v
  single : ∀ x u v, ordEdge R M F x u → ordEdge R M F x v → u=v
  recursion : ∀ x v, ordEdge R M F x v → ∀ b, R b v ↔
    ∃ y, R y D ∧ ordEdge R M rel y x ∧ ordEdge R M F y b

theorem PartialMostowski.source_mem {D rel S F x v : A}
    (h : PartialMostowski R M D rel S F) (he : ordEdge R M F x v) : R x S := by
  obtain ⟨x',v',hx,e⟩ := h.entries _ he
  exact (pair_inj R M e).1.symm ▸ hx

def mostowskiClosedAt {n} (D rel S : Fin n) : Formula n :=
  boundedAll S (boundedAll D.succ (Axioms.imp (pairMemAt rel.succ.succ 0 1) (.mem 0 S.succ.succ)))

def mostowskiTotalAt {n} (S F : Fin n) : Formula n :=
  boundedAll S (.ex (pairMemAt F.succ.succ 1 0))

def mostowskiEntriesAt {n} (S F : Fin n) : Formula n :=
  boundedAll F (.ex (.ex ((Formula.mem 1 S.succ.succ.succ).and (pairAt 2 1 0))))

def mostowskiSingleAt {n} (F : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.all (Axioms.imp
    ((pairMemAt F.succ.succ.succ 2 1).and (pairMemAt F.succ.succ.succ 2 0)) (.eq 1 0))))

def mostowskiRecursionAt {n} (D rel F : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.imp (pairMemAt F.succ.succ 1 0)
    (Axioms.all (Axioms.equiv (.mem 0 1)
      (boundedEx D.succ.succ.succ
        ((pairMemAt rel.succ.succ.succ.succ 0 3).and (pairMemAt F.succ.succ.succ.succ 0 1)))))))

def partialMostowskiAt {n} (D rel S F : Fin n) : Formula n :=
  (subAt S D).and ((mostowskiClosedAt D rel S).and ((mostowskiTotalAt S F).and
    ((mostowskiEntriesAt S F).and ((mostowskiSingleAt F).and (mostowskiRecursionAt D rel F)))))

theorem realize_partialMostowskiAt {n} (D rel S F : Fin n) (env : Fin n → A) :
    realize R (partialMostowskiAt D rel S F) env ↔
      PartialMostowski R M (env D) (env rel) (env S) (env F) := by
  simp only [partialMostowskiAt,mostowskiClosedAt,mostowskiTotalAt,mostowskiEntriesAt,
    mostowskiSingleAt,mostowskiRecursionAt,realize,realize_subAt R,
    realize_model_boundedAll R,realize_model_boundedEx R,Axioms.realize_all,Axioms.realize_imp,
    Axioms.realize_equiv,realize_pairAt_any R M,realize_pairMemAt_any R M]
  constructor
  · rintro ⟨hs,hc,ht,he,h1,hr⟩
    exact ⟨hs,fun x y hx hy e => hc x hx y hy e,ht,he,
      fun x u v e e' => h1 x u v ⟨e,e'⟩,hr⟩
  · intro h
    exact ⟨h.subDom,fun x hx y hy e => h.closed x y hx hy e,h.total,h.entries,
      fun x u v e => h.single x u v e.1 e.2,h.recursion⟩

private def disagreeAt {n} (F G x : Fin n) : Formula n :=
  .ex (.ex ((pairMemAt F.succ.succ x.succ.succ 1).and
    ((pairMemAt G.succ.succ x.succ.succ 0).and (.not (.eq 1 0)))))

private theorem realize_disagreeAt {n} (F G x : Fin n) (env : Fin n → A) :
    realize R (disagreeAt F G x) env ↔
      ∃ u v, ordEdge R M (env F) (env x) u ∧ ordEdge R M (env G) (env x) v ∧ u≠v := by
  simp only [disagreeAt,ordEdge,realize,realize_pairMemAt_any R M]
  rfl

/-- Agreement is proved by internal induction on the source domain,
not by following an externally well-founded presentation. -/
theorem partialMostowski_agree {D rel S T F G : A}
    (hw : SetWF R D (ordEdge R M rel))
    (hF : PartialMostowski R M D rel S F) (hG : PartialMostowski R M D rel T G) :
    ∀ x, R x D → ∀ u v, ordEdge R M F x u → ordEdge R M G x v → u=v := by
  classical
  let P x := ∀ u v, ordEdge R M F x u → ordEdge R M G x v → u=v
  have bad : Def R (fun x => ¬ P x) :=
    ⟨2,disagreeAt 1 2 0,![F,G],by
      intro x
      refine (realize_disagreeAt R M 1 2 0 (extend x ![F,G])).trans ⟨?_,?_⟩
      · rintro ⟨u,v,hx,hy,hn⟩ h
        exact hn (h u v hx hy)
      · intro hn
        by_contra h
        exact hn (fun u v hF' hG' => by
          by_contra he
          exact h ⟨u,v,hF',hG',he⟩)⟩
  apply inductionOn_def R M hw bad
  intro x _ ih u v hu hv
  apply ext R M
  intro b
  constructor
  · intro hb
    obtain ⟨y,hy,hrel,hFb⟩ := (hF.recursion x u hu b).1 hb
    have hyT := hG.closed x y (hG.source_mem R M hv) hy hrel
    obtain ⟨c,hGc⟩ := hG.total y hyT
    have eq := ih y hy hrel b c hFb hGc
    exact (hG.recursion x v hv b).2 ⟨y,hy,hrel,eq.symm ▸ hGc⟩
  · intro hb
    obtain ⟨y,hy,hrel,hGb⟩ := (hG.recursion x v hv b).1 hb
    have hyS := hF.closed x y (hF.source_mem R M hu) hy hrel
    obtain ⟨c,hFc⟩ := hF.total y hyS
    have eq := ih y hy hrel c b hFc hGb
    exact (hF.recursion x u hu b).2 ⟨y,hy,hrel,eq ▸ hFc⟩

#print axioms realize_partialMostowskiAt
#print axioms partialMostowski_agree
end KaragilaYuan.SyntacticForcingModel.InternalZF
