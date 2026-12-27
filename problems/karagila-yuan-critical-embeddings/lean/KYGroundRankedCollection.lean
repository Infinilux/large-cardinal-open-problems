import KYInternalHierarchy
import KYGroundRank

/-! Replacement gives Collection with actual ground rank bounds, not
with a chosen ambient family of witnesses. -/
namespace KYGroundModel.GroundCollection

open GroundDischarge GroundHS GroundRank GroundOrbit KaragilaYuan.InternalLos
open scoped Classical
universe u

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def rankAt {n} (a r : Fin n) : Formula n :=
  .ex (.ex ((leastTransAt a.succ.succ 1).and
    ((graphAt 1 0).and (pairMemAt 0 a.succ.succ r.succ.succ))))

include M in
theorem realize_rankAt {n} (a r : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (rankAt a r) ρ ↔ (ρ r).val = (ρ a).val.rank.toZFSet := by
  simp only [rankAt,realize,realize_leastTransAt C,realize_pairMemAt C M]
  change (∃ d f : GroundType C, rootExact C (ρ a) d ∧
    realize GroundMem (graphAt 1 0) (extend f (extend d ρ)) ∧
    ZFSet.pair (ρ a).val (ρ r).val ∈ f.val) ↔ _
  constructor
  · rintro ⟨d,f,hd,hf,hr⟩
    have hf' := (realize_graphAt C M 1 0 _ hd.2.1).1 hf
    obtain ⟨z,_,hz⟩ := (hf' _).1 hr
    obtain ⟨hz₁,hz₂⟩ := ZFSet.pair_inj.1 hz
    exact hz₂.trans (congrArg (fun z : ZFSet => z.rank.toZFSet) hz₁.symm)
  · intro hr
    obtain ⟨d,f,hd,hf⟩ := exists_ground_rank_graph C M (ρ a)
    exact ⟨d,f,hd,(realize_graphAt C M 1 0 _ hd.2.1).2 hf,
      (hf _).2 ⟨(ρ a).val,hd.1,congrArg (ZFSet.pair (ρ a).val) hr⟩⟩

def minimumRank {n} (φ : Formula (n+2)) : Formula (n+2) :=
  .and (.ex ((rankAt 0 1).and
    (relabel (Fin.cons 0 (fun i => i.succ.succ)) φ)))
  (Axioms.all (Axioms.all (Axioms.imp
    ((rankAt 1 0).and (relabel (Fin.cons 1 (fun i => i.succ.succ.succ)) φ))
    (.not (.mem 0 2)))))

include M in
theorem realize_minimumRank {n} (φ : Formula (n+2)) (ρ : Fin n → GroundType C)
    (x r : GroundType C) :
    realize GroundMem (minimumRank φ) (extend r (extend x ρ)) ↔
      (∃ y : GroundType C, r.val = y.val.rank.toZFSet ∧
        realize GroundMem φ (extend y (extend x ρ))) ∧
      ∀ y : GroundType C, realize GroundMem φ (extend y (extend x ρ)) →
        y.val.rank.toZFSet ∉ r.val := by
  have env₁ (y : GroundType C) :
      extend y (extend r (extend x ρ)) ∘
        Fin.cons 0 (fun i : Fin (n+1) => i.succ.succ) = extend y (extend x ρ) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have env₂ (y s : GroundType C) :
      extend s (extend y (extend r (extend x ρ))) ∘
        Fin.cons 1 (fun i : Fin (n+1) => i.succ.succ.succ) = extend y (extend x ρ) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  simp only [minimumRank,realize,Axioms.realize_all,Axioms.realize_imp,
    realize_rankAt C M,realize_relabel,env₁,env₂]
  apply and_congr_right'
  change (∀ y s : GroundType C, s.val = y.val.rank.toZFSet ∧
    realize GroundMem φ (extend y (extend x ρ)) → s.val ∉ r.val) ↔ _
  exact ⟨fun h y hy => h y ⟨_,rankGround_of_groundZF C M y.val y.property⟩ ⟨rfl,hy⟩,
    fun h y s ⟨hs,hy⟩ => hs.symm ▸ h y hy⟩

include M in
/-- Ground Collection, with an actual internal rank stage as the
collecting set. No choice of a ground witness family is used. -/
theorem ranked_collection {n} (φ : Formula (n+2))
    (ρ : Fin n → GroundType C) (A : GroundType C) :
    ∃ B : GroundType C, ∀ x : GroundType C, x.val ∈ A.val →
      (∃ y, realize GroundMem φ (extend y (extend x ρ))) →
      ∃ y : GroundType C, y.val ∈ B.val ∧ realize GroundMem φ (extend y (extend x ρ)) := by
  have sepAx := (ZFSyntax.realize_allClose GroundMem _).mp (M _ (.separation (.ex φ))) ρ
  obtain ⟨A',hA'⟩ := (ZFSyntax.realize_axSeparation GroundMem (.ex φ) ρ).mp sepAx A
  have eligible (x : GroundType C) :
      x.val ∈ A'.val ↔ x.val ∈ A.val ∧ ∃ y, realize GroundMem φ (extend y (extend x ρ)) :=
    hA' x
  have minimum (x : GroundType C) (hx : x.val ∈ A'.val) :
      ∃ r, realize GroundMem (minimumRank φ) (extend r (extend x ρ)) ∧
        ∀ s, realize GroundMem (minimumRank φ) (extend s (extend x ρ)) → s = r := by
    let T : Set Ordinal.{u} := {α | ∃ y : GroundType C, y.val.rank = α ∧
      realize GroundMem φ (extend y (extend x ρ))}
    have hT : T.Nonempty := by
      obtain ⟨y,hy⟩ := ((eligible x).1 hx).2
      exact ⟨_,y,rfl,hy⟩
    obtain ⟨α,⟨y,hy,hyφ⟩,hmin⟩ := wellFounded_lt.has_min T hT
    let r : GroundType C := ⟨y.val.rank.toZFSet,rankGround_of_groundZF C M y.val y.property⟩
    have rh : realize GroundMem (minimumRank φ) (extend r (extend x ρ)) :=
      (realize_minimumRank C M φ ρ x r).2 ⟨⟨y,rfl,hyφ⟩,fun w hw hm =>
        hmin w.val.rank ⟨w,rfl,hw⟩ (hy ▸ Ordinal.toZFSet_mem_toZFSet_iff.mp hm)⟩
    refine ⟨r,rh,fun s hs => ?_⟩
    obtain ⟨⟨z,hz,hzφ⟩,hno⟩ := (realize_minimumRank C M φ ρ x s).1 hs
    apply Subtype.ext
    change s.val = y.val.rank.toZFSet
    rw [hz]
    congr 1
    apply le_antisymm
    · exact le_of_not_gt (fun h => hno y hyφ (hz.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr h))
    · exact le_of_not_gt (fun h => hmin _ ⟨z,rfl,hzφ⟩ (hy ▸ h))
  obtain ⟨R,hR,hRanks⟩ := replace_ground_range C M A' (minimumRank φ) ρ minimum
  let γ : GroundType C := ⟨R.rank.toZFSet,rankGround_of_groundZF C M R hR⟩
  obtain ⟨B,hB⟩ := InternalHierarchy.exists_hierarchy_stage C M γ (ZFSet.isOrdinal_toZFSet _)
  refine ⟨B,?_⟩
  intro x hx hw
  have hx' := (eligible x).2 ⟨hx,hw⟩
  obtain ⟨r,hr,_⟩ := minimum x hx'
  have hrR : r.val ∈ R := (hRanks r).2 ⟨x,hx',hr⟩
  obtain ⟨⟨y,he,hy⟩,_⟩ := (realize_minimumRank C M φ ρ x r).1 hr
  have hyRank : y.val.rank < γ.val.rank := by
    have hlt := ZFSet.rank_lt_of_mem hrR
    simpa only [γ,he,Ordinal.rank_toZFSet] using hlt
  exact ⟨y,(hB y).2 hyRank,hy⟩

#print axioms realize_rankAt
#print axioms ranked_collection

end KYGroundModel.GroundCollection
