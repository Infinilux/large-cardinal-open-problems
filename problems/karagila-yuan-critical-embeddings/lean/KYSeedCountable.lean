import KYSeedUltrafilter

/-! Derive countable completeness for the seed set on actual W sequences,
using Separation in W and ordinary elementarity. No arbitrary ambient
sequence is asserted to be a W object. -/
namespace KYGroundModel
open KYForcingNames
open KYForcingNames.Atomic (GenericOver)
open KaragilaYuan InternalLos
open UniformSupportChoice.ActualNameBridge

universe u v

def seqCommonFormula (app : Formula 3) : Formula 3 :=
  Formula.all ((Formula.mem 0 2).imp
    (.ex ((app.rename (vec3 0 1 4)).and (.mem 2 0))))

theorem realize_seqCommon {A : Type*} (R : A → A → Prop)
    (app : Formula 3) (z omega seq : A) :
    realize R (seqCommonFormula app) (vec3 z omega seq) ↔
      ∀ n, R n omega → ∃ y, applicationAt R app seq n y ∧ R z y := by
  simp only [seqCommonFormula, realize_all, realize_imp, realize, realize_rename,
    map_vec3, applicationAt]; rfl

def boundedSeqIntersection (app : Formula 3) : Formula 4 :=
  Formula.all ((Formula.mem 0 1).iff
    ((Formula.mem 0 2).and ((seqCommonFormula app).rename (vec3 0 3 4))))

theorem realize_boundedSeqIntersection {A : Type*} (R : A → A → Prop)
    (app : Formula 3) (B I omega seq : A) :
    realize R (boundedSeqIntersection app) (vec4 B I omega seq) ↔
      ∀ z, R z B ↔ R z I ∧ ∀ n, R n omega →
        ∃ y, applicationAt R app seq n y ∧ R z y := by
  simp only [boundedSeqIntersection, realize_all, realize_iff, realize, realize_rename,
    map_vec3]
  exact forall_congr' (fun z => iff_congr Iff.rfl
    (and_congr Iff.rfl (realize_seqCommon R app z omega seq)))

theorem map_vec4 {A B : Type*} (f : A → B) (a b c d : A) :
    (fun i => f (vec4 a b c d i)) = vec4 (f a) (f b) (f c) (f d) := by
  simp only [vec4, map_extend, map_vec3]

variable {P : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]

theorem derivedSeed_countablyComplete
    (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (hH : Antitone H) (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, V.admits x → V.admits (g • x))
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundSep : GroundSeparation V (Generated H))
    (generic : GenericOver
      (FirstOrder.obligations (admittedHS V (Generated H)) (admittedHS V (Generated H))) F)
    (U index omega power : WType V (acceptable H) F)
    (natIdx : ℕ → WType V (acceptable H) F)
    (sourceNat : ∀ n : WType V (acceptable H) F, WMem n omega ↔ ∃ k, natIdx k = n)
    {N : Type*} (R : N → N → Prop) (j : WType V (acceptable H) F → N) (seed : N)
    (seedIndex : R seed (j index))
    (targetNat : ∀ n, R n (j omega) → ∃ k, j (natIdx k) = n)
    (elementary : ∀ {n} (φ : Formula n) (ρ : Fin n → WType V (acceptable H) F),
      realize R φ (fun i => j (ρ i)) ↔ realize WMem φ ρ)
    (power_spec : ∀ A : WType V (acceptable H) F, WMem A power ↔ A.val ⊆ index.val)
    (derived : ∀ A : WType V (acceptable H) F, WMem A U ↔ WMem A power ∧ R seed (j A))
    (app : Formula 3)
    (seqApp : ∀ (seq : WType V (acceptable H) F) (a : ℕ → WType V (acceptable H) F),
      (∀ z, z ∈ seq.val ↔ ∃ n, ZFSet.pair (natIdx n).val (a n).val = z) →
      ∀ k y, applicationAt WMem app seq (natIdx k) y ↔ y = a k) :
    WCountablyComplete V H F (fun n => (natIdx n).val) U := by
  constructor
  intro seq a hGraph hU
  have ha := seqApp seq a hGraph
  obtain ⟨B,hB⟩ := separation_los_internal V H F hH normal groundAction ord groundSep generic
    (seqCommonFormula app) (vec2 omega seq) index
  change WType V (acceptable H) F at B
  have hsub : B.val ⊆ index.val := by
    intro z hz
    have hzW : InW V (acceptable H) F z := transitive B.2 hz
    exact ((hB ⟨z,hzW⟩).1 hz).1
  have hsource : realize WMem (boundedSeqIntersection app) (vec4 B index omega seq) := by
    apply (realize_boundedSeqIntersection WMem app B index omega seq).2
    intro z
    exact (hB z).trans (Iff.rfl.and (realize_seqCommon WMem app z omega seq))
  have htgt : realize R (boundedSeqIntersection app) (vec4 (j B) (j index) (j omega) (j seq)) := by
    rw [← map_vec4 j B index omega seq]
    exact (elementary _ _).2 hsource
  have hseed : R seed (j B) :=
    ((realize_boundedSeqIntersection R app (j B) (j index) (j omega) (j seq)).1 htgt seed).2
      ⟨seedIndex, by
        rintro n hn
        obtain ⟨k,rfl⟩ := targetNat n hn
        refine ⟨j (a k), ?_, ((derived (a k)).1 (hU k)).2⟩
        rw [applicationAt, ← map_vec3]
        exact (elementary app _).2 ((ha k (a k)).2 rfl)⟩
  refine ⟨B,(derived B).2 ⟨(power_spec B).2 hsub,hseed⟩, ?_⟩
  intro z
  constructor
  · intro hz k
    have hzW : InW V (acceptable H) F z := transitive B.2 hz
    have hc := (realize_seqCommon WMem app ⟨z,hzW⟩ omega seq).1 ((hB ⟨z,hzW⟩).1 hz).2
    obtain ⟨y,hy,hzY⟩ := hc (natIdx k) ((sourceNat _).2 ⟨k,rfl⟩)
    exact (ha k y).1 hy ▸ hzY
  · intro hz
    have hzW : InW V (acceptable H) F z := transitive (a 0).2 (hz 0)
    have hzIndex := ((power_spec (a 0)).1 ((derived (a 0)).1 (hU 0)).1) (hz 0)
    apply (hB ⟨z,hzW⟩).2
    refine ⟨hzIndex, (realize_seqCommon WMem app ⟨z,hzW⟩ omega seq).2 ?_⟩
    intro n hn
    obtain ⟨k,rfl⟩ := (sourceNat n).1 hn
    exact ⟨a k,(ha k (a k)).2 rfl,hz k⟩

#print axioms derivedSeed_countablyComplete
end KYGroundModel
