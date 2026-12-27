import KYGroundNatCheckTable
import KYCriticalSentenceParts
import KYWBaseClosure

set_option maxHeartbeats 350000
set_option Elab.async false

namespace KYGroundModel.GroundOmegaIteration

open KYForcingNames GroundDischarge GroundHS GroundCollection GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.WBaseClosure
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYFinalRank (ωSet natSet mem_ωSet natSet_inj)
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)


/-- A finite-run certificate uses actual ground graphs and the successor
operation on finite von Neumann ordinals. -/
def stepAt {n} (run step idx : Fin n) : Formula n :=
  .ex (.ex (.ex ((insertAt 2 idx.succ.succ.succ idx.succ.succ.succ).and
    ((pairMemAt run.succ.succ.succ idx.succ.succ.succ 1).and
      ((pairMemAt run.succ.succ.succ 2 0).and (pairMemAt step.succ.succ.succ 1 0))))))

include M in
theorem realize_stepAt {n} (run step idx : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (stepAt run step idx) ρ ↔
      ∃ a b : GroundType C,
        ZFSet.pair (ρ idx).val a.val ∈ (ρ run).val ∧
        ZFSet.pair (insert (ρ idx).val (ρ idx).val) b.val ∈ (ρ run).val ∧
        ZFSet.pair a.val b.val ∈ (ρ step).val := by
  simp only [stepAt,realize,realize_pairMemAt C M,realize_insertAt C]
  change (∃ j a b : GroundType C, j.val = insert (ρ idx).val (ρ idx).val ∧
    ZFSet.pair (ρ idx).val a.val ∈ (ρ run).val ∧ ZFSet.pair j.val b.val ∈ (ρ run).val ∧
      ZFSet.pair a.val b.val ∈ (ρ step).val) ↔ _
  exact ⟨fun ⟨j,a,b,hj,ha,hb,hs⟩ => ⟨a,b,ha,hj ▸ hb,hs⟩,
    fun ⟨a,b,ha,hb,hs⟩ => ⟨⟨_,insert_ground C M (ρ idx).property (ρ idx).property⟩,
      a,b,rfl,ha,hb,hs⟩⟩

def runAt {n} (run step seed zero cutoff : Fin n) : Formula n :=
  .and (pairMemAt run zero seed) (.and (functionalAt run)
    (Axioms.all (Axioms.imp (.mem 0 cutoff.succ) (stepAt run.succ step.succ 0))))

include M in
theorem realize_runAt {n} (run step seed zero cutoff : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (runAt run step seed zero cutoff) ρ ↔
      ZFSet.pair (ρ zero).val (ρ seed).val ∈ (ρ run).val ∧
      KYFinalRank.Functional (ρ run).val ∧ ∀ i : GroundType C, i.val ∈ (ρ cutoff).val →
        ∃ a b : GroundType C, ZFSet.pair i.val a.val ∈ (ρ run).val ∧
          ZFSet.pair (insert i.val i.val) b.val ∈ (ρ run).val ∧
          ZFSet.pair a.val b.val ∈ (ρ step).val := by
  simp only [runAt,realize,realize_pairMemAt C M,realize_functionalAt C M,
    Axioms.realize_all,Axioms.realize_imp,realize_stepAt C (M:=M)]
  rfl

def outputF : Formula 5 :=
  .ex (.ex (.and (pairAt 2 3 1) (.and (pairMemAt 0 3 1) (runAt 0 4 5 6 3))))

variable {C} {M}
variable {D S : GroundType C} (Ω : GroundType C)

noncomputable def runPrefix (f : ℕ → GroundType C) : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => insert (ZFSet.pair (natSet n) (f n).val) (runPrefix f n)

theorem mem_prefix (f : ℕ → GroundType C) (p : ZFSet.{u}) (n : ℕ) :
    p ∈ runPrefix f n ↔ ∃ j < n, p = ZFSet.pair (natSet j) (f j).val := by
  induction n with
  | zero => simp [runPrefix]
  | succ n ih =>
    rw [runPrefix,ZFSet.mem_insert_iff,ih]
    constructor
    · rintro (h|⟨j,hj,he⟩)
      · exact ⟨n,Nat.lt_succ_self n,h⟩
      · exact ⟨j,hj.trans (Nat.lt_succ_self n),he⟩
    · rintro ⟨j,hj,he⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|rfl
      · exact .inr ⟨j,hl,he⟩
      · exact .inl he

include M in
theorem prefix_ground (hΩ : Ω.val = ωSet) (f : ℕ → GroundType C) (n : ℕ) :
    runPrefix f n ∈ C.ground := by
  induction n with
  | zero => exact empty_ground C M
  | succ n ih =>
    have hn : natSet n ∈ Ω.val := hΩ.symm ▸ (mem_ωSet _).2 ⟨n,rfl⟩
    exact insert_ground C M (rawPair_ground C M (C.transitive hn Ω.property) (f n).property) ih

noncomputable def natIndex (hΩ : Ω.val = ωSet) (n : ℕ) : GroundType C :=
  ⟨natSet n,C.transitive (hΩ.symm ▸ (mem_ωSet _).2 ⟨n,rfl⟩) Ω.property⟩

noncomputable def initZero (C : CodedGround P) (M : GroundModelZF C) : GroundType C := ⟨∅,empty_ground C M⟩

include M in
theorem outputF_correct (hΩ : Ω.val = ωSet) (f : ℕ → GroundType C)
    (hstep : ∀ j, ZFSet.pair (f j).val (f (j+1)).val ∈ S.val)
    (hS : KYFinalRank.Functional S.val) (n : ℕ) (out : GroundType C) :
    realize GroundMem outputF (extend out (extend (natIndex Ω hΩ n) ![S,f 0,initZero C M])) ↔
      out.val = ZFSet.pair (natSet n) (f n).val := by
  simp only [outputF,realize,ground_realize_pairAt C M,realize_pairMemAt C M,realize_runAt C (M:=M)]
  change (∃ a t : GroundType C, out.val = ZFSet.pair (natSet n) a.val ∧
    ZFSet.pair (natSet n) a.val ∈ t.val ∧ ZFSet.pair ∅ (f 0).val ∈ t.val ∧
    KYFinalRank.Functional t.val ∧ (∀ i : GroundType C, i.val ∈ natSet n →
      ∃ x y : GroundType C, ZFSet.pair i.val x.val ∈ t.val ∧
        ZFSet.pair (insert i.val i.val) y.val ∈ t.val ∧ ZFSet.pair x.val y.val ∈ S.val)) ↔ _
  constructor
  · rintro ⟨a,t,hz,ha,hzero,ht,hrec⟩
    have exactlyAt (j : ℕ) (hj : j ≤ n) : ZFSet.pair (natSet j) (f j).val ∈ t.val := by
      induction j with
      | zero => simpa only [natSet_zero] using hzero
      | succ j ih =>
        have hlt := Nat.lt_of_succ_le hj
        have hmem := (mem_natSet_iff _ _).2 ⟨j,hlt,rfl⟩
        obtain ⟨x,y,hx,hy,hxy⟩ := hrec (natIndex Ω hΩ j) hmem
        have he : x = f j := Subtype.ext (ht _ _ _ hx (ih hlt.le))
        have he' : y = f (j+1) := Subtype.ext (hS _ _ _ (he ▸ hxy) (hstep j))
        simpa only [natSet_succ,he',natIndex] using hy
    exact hz.trans (congrArg (ZFSet.pair (natSet n)) (ht _ _ _ ha (exactlyAt n le_rfl)))
  · intro hz
    let t : GroundType C := ⟨runPrefix f (n+1),prefix_ground (M:=M) Ω hΩ f (n+1)⟩
    refine ⟨f n,t,hz,(mem_prefix f _ _).2 ⟨n,Nat.lt_succ_self n,rfl⟩,?_,?_,?_⟩
    · rw [←natSet_zero]
      exact (mem_prefix f _ _).2 ⟨0,Nat.succ_pos n,rfl⟩
    · intro i a b ha hb
      obtain ⟨j,_,hj⟩ := (mem_prefix f _ _).1 ha
      obtain ⟨k,_,hk⟩ := (mem_prefix f _ _).1 hb
      obtain ⟨hij,ha'⟩ := ZFSet.pair_inj.1 hj
      obtain ⟨hik,hb'⟩ := ZFSet.pair_inj.1 hk
      exact ha'.trans ((natSet_inj (hij.symm.trans hik)).symm ▸ hb'.symm)
    · intro i hi
      obtain ⟨j,hj,he⟩ := (mem_natSet_iff i.val n).1 hi
      refine ⟨f j,f (j+1),(mem_prefix f _ _).2 ⟨j,hj.trans (Nat.lt_succ_self n),?_⟩,
        (mem_prefix f _ _).2 ⟨j+1,Nat.succ_lt_succ hj,?_⟩,hstep j⟩
      · rw [he]
      · rw [he,natSet_succ]

include M in
/-- Finite certificates and one ground Replacement collect the full graph.
No claim that the ground contains arbitrary externally chosen ω-sequences. -/
theorem omega_iteration_graph (hΩ : Ω.val = ωSet) (f : ℕ → GroundType C) (hDom : ∀ j, (f j).val ∈ D.val)
    (hstep : ∀ j, ZFSet.pair (f j).val (f (j+1)).val ∈ S.val)
    (hS : KYFinalRank.Functional S.val) :
    ∃ G : GroundType C, GraphFunction G.val Ω.val D.val ∧
      ∀ j, ZFSet.pair (natSet j) (f j).val ∈ G.val := by
  obtain ⟨g,hg,hgmem⟩ := replace_ground_range C M Ω outputF ![S,f 0,initZero C M] (by
    intro i hi
    obtain ⟨n,he⟩ := (mem_ωSet i.val).1 (hΩ ▸ hi)
    have hi' : i = natIndex Ω hΩ n := Subtype.ext he
    subst i
    let out : GroundType C := ⟨_,rawPair_ground C M (natIndex Ω hΩ n).property (f n).property⟩
    exact ⟨out,(outputF_correct (M:=M) Ω hΩ f hstep hS n out).2 rfl,
      fun v hv => Subtype.ext ((outputF_correct (M:=M) Ω hΩ f hstep hS n v).1 hv)⟩)
  let G : GroundType C := ⟨g,hg⟩
  have exact (p : GroundType C) : p.val ∈ G.val ↔ ∃ n, p.val = ZFSet.pair (natSet n) (f n).val := by
    constructor
    · intro hp
      obtain ⟨i,hi,ht⟩ := (hgmem p).1 hp
      obtain ⟨n,he⟩ := (mem_ωSet i.val).1 (hΩ ▸ hi)
      have hi' : i = natIndex Ω hΩ n := Subtype.ext he
      subst i
      exact ⟨n,(outputF_correct (M:=M) Ω hΩ f hstep hS n p).1 ht⟩
    · rintro ⟨n,he⟩
      refine (hgmem p).2 ⟨natIndex Ω hΩ n,?_,(outputF_correct (M:=M) Ω hΩ f hstep hS n p).2 he⟩
      rw [hΩ]
      exact (mem_ωSet _).2 ⟨n,rfl⟩
  have hp (n : ℕ) : ZFSet.pair (natSet n) (f n).val ∈ G.val := by
    let p : GroundType C := ⟨_,rawPair_ground C M (natIndex Ω hΩ n).property (f n).property⟩
    exact (exact p).2 ⟨n,rfl⟩
  refine ⟨G,⟨?_,?_,?_⟩,hp⟩
  · intro i hi
    obtain ⟨n,rfl⟩ := (mem_ωSet i).1 (hΩ ▸ hi)
    exact ⟨_,hDom n,hp n⟩
  · intro p hp'
    obtain ⟨n,he⟩ := (exact ⟨p,C.transitive hp' G.property⟩).1 hp'
    refine ⟨natSet n,?_,(f n).val,hDom n,he⟩
    rw [hΩ]
    exact (mem_ωSet _).2 ⟨n,rfl⟩
  · intro i a b ha hb
    obtain ⟨n,hn⟩ := (exact ⟨_,C.transitive ha G.property⟩).1 ha
    obtain ⟨m,hm⟩ := (exact ⟨_,C.transitive hb G.property⟩).1 hb
    obtain ⟨hin,ha'⟩ := ZFSet.pair_inj.1 hn
    obtain ⟨him,hb'⟩ := ZFSet.pair_inj.1 hm
    exact ha'.trans ((natSet_inj (hin.symm.trans him)).symm ▸ hb'.symm)

#print axioms omega_iteration_graph
end KYGroundModel.GroundOmegaIteration
