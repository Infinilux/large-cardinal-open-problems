import IndependentLabels
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Directed translation edges have a matching of at least one third
of the edge set, yielding the uniform bad-event probability estimate. -/
namespace InfiniteGroupRamsey
open Set Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G]

def edgeSupport (d u : G) : Finset G := {u,d*u}

lemma edgeSupport_disjoint {d u v : G} (hu : v≠u) (hdu : v≠d*u)
    (hdi : v≠d⁻¹*u) : Disjoint (edgeSupport d u) (edgeSupport d v) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [edgeSupport,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with he|he
  · exact hu he.symm
  · exact hdi (by rw [he]; group)
  · exact hdu he.symm
  · exact hu (mul_left_cancel he).symm

def Matching (d : G) (M : Finset G) : Prop :=
  ∀ u∈M, ∀ v∈M, u≠v → Disjoint (edgeSupport d u) (edgeSupport d v)

lemma large_matching (d : G) (H : Finset G) :
    ∃ M⊆H, H.card≤3*M.card ∧ Matching d M := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h0 : H=∅
    · subst H; exact ⟨∅,subset_rfl,by simp,by simp [Matching]⟩
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.2 h0
    let R := H\({u,d*u,d⁻¹*u}:Finset G)
    have hR : R ⊂ H := by
      apply Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset,?_⟩
      intro he
      have hui : u∈R := by change u∈H\({u,d*u,d⁻¹*u}:Finset G); rw [he]; exact hu
      simp [R] at hui
    obtain ⟨M,hMR,hcard,hm⟩ := ih R hR
    have huM : u∉M := fun hh => by have := hMR hh; simp [R] at this
    refine ⟨insert u M,Finset.insert_subset hu (hMR.trans hR.le),?_,?_⟩
    · have hdel : ({u,d*u,d⁻¹*u}:Finset G).card≤3 := by
        exact (Finset.card_insert_le _ _).trans (by
          have hh := Finset.card_insert_le (d*u) ({d⁻¹*u}:Finset G)
          simp only [Finset.card_singleton] at hh
          omega)
      have hc := Finset.le_card_sdiff ({u,d*u,d⁻¹*u}:Finset G) H
      change H.card - ({u,d*u,d⁻¹*u}:Finset G).card ≤ R.card at hc
      rw [Finset.card_insert_of_notMem huM]
      omega
    · intro x hx y hy hxy
      have aux : ∀ v∈M, Disjoint (edgeSupport d u) (edgeSupport d v) := by
        intro v hv
        have h := (Finset.mem_sdiff.1 (hMR hv)).2
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
        exact edgeSupport_disjoint h.1 h.2.1 h.2.2
      rcases Finset.mem_insert.1 hx with he|hx
      · subst x
        rcases Finset.mem_insert.1 hy with he|hy
        · exact False.elim (hxy he.symm)
        · exact aux _ hy
      · rcases Finset.mem_insert.1 hy with he|hy
        · subst y; exact (aux _ hx).symm
        · exact hm _ hx _ hy hxy

def allFail (d : G) (H : Finset G) : Set (G→Bool) :=
  good (fun u => edgeSuccess u (d*u)) H

def support (d : G) (H : Finset G) : Finset G := H.biUnion (edgeSupport d)

lemma allFail_supported (d : G) (H : Finset G) :
    Supported (support d H) (allFail d H) :=
  Supported.good (fun u => edge_supported u (d*u)) H

omit [DecidableEq G] in
lemma allFail_subset {d : G} {H M : Finset G} (h : M⊆H) :
    allFail d H ⊆ allFail d M := good_mono _ h

lemma support_card (d : G) (H : Finset G) : (support d H).card≤2*H.card := by
  unfold support
  apply (Finset.card_biUnion_le).trans
  calc
    ∑ u∈H, (edgeSupport d u).card ≤ ∑ _u∈H, 2 := Finset.sum_le_sum fun u _ => by
      unfold edgeSupport
      exact (Finset.card_insert_le _ _).trans (by simp)
    _ = 2*H.card := by simp [Nat.mul_comm]

lemma matching_probability {d : G} (hd : d≠1) (M : Finset G)
    (hm : Matching d M) : (bits G).real (allFail d M)=(3/4:ℝ)^M.card := by
  classical
  induction M using Finset.induction_on with
  | empty => simp [allFail]
  | @insert u M hu ih =>
    have hm' : Matching d M := fun a ha b hb hne => hm a (Finset.mem_insert_of_mem ha)
      b (Finset.mem_insert_of_mem hb) hne
    have hdis : Disjoint (edgeSupport d u) (support d M) := by
      rw [Finset.disjoint_left]
      intro v hv he
      obtain ⟨a,ha,hva⟩ := Finset.mem_biUnion.1 he
      have hne : u≠a := fun hh => hu (hh.symm ▸ ha)
      exact (Finset.disjoint_left.1 (hm u (Finset.mem_insert_self _ _) a
        (Finset.mem_insert_of_mem ha) hne)) hv hva
    have hp := supported_independent (edge_supported u (d*u)).compl
      (allFail_supported d M) hdis
    have hset : allFail d (insert u M) =
        edgeFailure u (d*u) ∩ allFail d M := by
      unfold allFail edgeFailure
      rw [good_insert]
      ext z; simp [and_comm]
    have hne : u≠d*u := by
      intro he
      apply hd
      have he' : 1*u=d*u := by simpa using he
      exact (mul_right_cancel he').symm
    change (bits G).real (edgeFailure u (d*u) ∩ allFail d M)=_ at hp
    rw [hset,hp]
    change (bits G).real (edgeFailure u (d*u)) * _ = _
    rw [edge_failure_probability hne,ih hm',Finset.card_insert_of_notMem hu,pow_succ,mul_comm]

/-- The no-success event for all starts H is exponentially unlikely.
The simple bound c=1/12 suffices, using 3/4 ≤ exp(-1/4). -/
lemma allFail_probability {d : G} (hd : d≠1) (H : Finset G) :
    (bits G).real (allFail d H) ≤ Real.exp (-(H.card:ℝ)/12) := by
  obtain ⟨M,hMH,hcard,hm⟩ := large_matching d H
  have hle := measureReal_mono (μ:=bits G) (allFail_subset (d:=d) hMH)
  rw [matching_probability hd M hm] at hle
  have hbase : (3/4:ℝ)≤Real.exp (-1/4) := by
    linarith [Real.add_one_le_exp (-1/4)]
  have hp : (3/4:ℝ)^M.card ≤ (Real.exp (-1/4))^M.card :=
    pow_le_pow_left₀ (by norm_num) hbase _
  rw [← Real.exp_nat_mul] at hp
  have hcardR : (H.card:ℝ) ≤ 3*(M.card:ℝ) := by exact_mod_cast hcard
  exact hle.trans (hp.trans (Real.exp_le_exp.2 (by linarith)))

#print axioms large_matching
#print axioms allFail_probability
end
end InfiniteGroupRamsey
