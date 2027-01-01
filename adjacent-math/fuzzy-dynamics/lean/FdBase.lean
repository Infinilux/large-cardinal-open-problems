-- 整题覆盖：本文件为仓库已有形式化（Problem 6.1(a) 强敏感传递，含函数版陈述），
-- 本次核实编译通过并作为基础模块；(b) 反例见 FdCounter*.lean，(c) 见 FdProximal.lean。
-- 实值定义（度量、等级等）被 Mathlib 实数运算迫使 noncomputable，文件头已注明。
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Alvarez–López-Martínez arXiv:2510.20240, Problem 6.1(a).
Normal upper-semicontinuous fuzzy sets of compact support with the
actual max-product Hausdorff endograph distance. -/
namespace EndographStrongSensitivity
noncomputable section

open Set Metric
open scoped ENNReal
variable {X : Type*} [MetricSpace X]

/-- Geometric representation of a normal upper-semicontinuous fuzzy set
with compact support. The equivalence with functions is below. -/
structure Fuzzy (X : Type*) [MetricSpace X] where
  E : Set (X × ℝ)
  closed : IsClosed E
  zero : ∀ x, (x,0) ∈ E
  bound : ∀ p ∈ E, 0 ≤ p.2 ∧ p.2 ≤ 1
  down : ∀ {x a b}, (x,a) ∈ E → 0 ≤ b → b ≤ a → (x,b) ∈ E
  normal : ∃ x, (x,1) ∈ E
  support : ∃ K : Set X, IsCompact K ∧ ∀ p ∈ E, 0 < p.2 → p.1 ∈ K

def zeroSlice : Set (X×ℝ) := {p | p.2=0}

theorem zero_closed : IsClosed (zeroSlice : Set (X×ℝ)) :=
  isClosed_eq continuous_snd continuous_const

def segment (a : X×ℝ) : Set (X×ℝ) :=
  {p | p.1=a.1 ∧ 0≤p.2 ∧ p.2≤a.2}

theorem segment_closed (a : X×ℝ) : IsClosed (segment a) :=
  (isClosed_eq continuous_fst continuous_const).inter
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_const))

def finiteSet (S : Set (X×ℝ)) (hf : S.Finite)
    (hb : ∀ a ∈ S, 0≤a.2 ∧ a.2≤1) (hn : ∃ x, (x,1)∈S) : Fuzzy X where
  E := zeroSlice ∪ ⋃ a ∈ S, segment a
  closed := zero_closed.union (hf.isClosed_biUnion fun a _ => segment_closed a)
  zero := fun x => Or.inl rfl
  bound := by
    intro p hp
    rcases hp with h|h
    · change p.2=0 at h
      simp [h]
    · obtain ⟨a,ha⟩ := mem_iUnion.mp h
      obtain ⟨haS,hp⟩ := mem_iUnion.mp ha
      exact ⟨hp.2.1,hp.2.2.trans (hb _ haS).2⟩
  down := by
    intro x a b hp h0 hba
    rcases hp with hp|hp
    · exact Or.inl (le_antisymm (hba.trans_eq hp) h0)
    · obtain ⟨s,hs⟩ := mem_iUnion.mp hp
      obtain ⟨hsS,hs⟩ := mem_iUnion.mp hs
      exact Or.inr (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hsS,⟨hs.1,h0,hba.trans hs.2.2⟩⟩⟩)
  normal := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,Or.inr (mem_iUnion.mpr ⟨(x,1),mem_iUnion.mpr ⟨hx,⟨rfl,by norm_num,le_rfl⟩⟩⟩)⟩
  support := by
    refine ⟨Prod.fst '' S,(hf.image _).isCompact,?_⟩
    intro p hp hh
    rcases hp with hp|hp
    · exact False.elim (hh.ne' hp)
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hp
      obtain ⟨haS,ha⟩ := mem_iUnion.mp ha
      exact ⟨a,haS,ha.1.symm⟩

theorem mem_finiteSet (S : Set (X×ℝ)) (hf : S.Finite)
    (hb : ∀ a ∈ S, 0≤a.2 ∧ a.2≤1) (hn : ∃ x, (x,1)∈S) (p : X×ℝ) :
    p ∈ (finiteSet S hf hb hn).E ↔
    p.2=0 ∨ ∃ a∈S, p.1=a.1 ∧ 0≤p.2 ∧ p.2≤a.2 := by
  change (_ ∨ p ∈ ⋃ a ∈ S, segment a) ↔ _
  simp only [zeroSlice,mem_ofPred_eq,mem_iUnion,segment]
  simp only [exists_prop]

theorem finite_member (S : Set (X×ℝ)) (hf : S.Finite)
    (hb : ∀ a ∈ S, 0≤a.2 ∧ a.2≤1) (hn : ∃ x, (x,1)∈S) {p : X×ℝ} (hp : p∈S) :
    p ∈ (finiteSet S hf hb hn).E :=
  (mem_finiteSet S hf hb hn p).mpr (Or.inr ⟨p,hp,rfl,(hb p hp).1,le_rfl⟩)

/-- Zadeh action on endographs: image of positive heights, with zero
height automatically present over every point in the codomain. -/
def zadehSet (f : X→X) (u : Fuzzy X) : Set (X×ℝ) :=
  zeroSlice ∪ (fun p : X×ℝ => (f p.1,p.2)) '' u.E

theorem mem_zadeh (f : X→X) (u : Fuzzy X) (p : X×ℝ) :
    p ∈ zadehSet f u ↔ p.2=0 ∨ ∃ q ∈ u.E, f q.1=p.1 ∧ q.2=p.2 := by
  simp [zadehSet,zeroSlice,Prod.ext_iff]

def zadeh (f : X→X) (hf : Continuous f) (u : Fuzzy X) : Fuzzy X where
  E := zadehSet f u
  closed := by
    obtain ⟨K,hK,hpos⟩ := u.support
    let S := u.E ∩ (K ×ˢ Icc 0 1)
    have hs : IsCompact S := (hK.prod isCompact_Icc).of_isClosed_subset
      (u.closed.inter (hK.isClosed.prod isClosed_Icc)) inter_subset_right
    have he : zadehSet f u =
        zeroSlice ∪ (fun p : X×ℝ => (f p.1,p.2)) '' S := by
      ext p
      constructor
      · intro hp
        rcases (mem_zadeh f u p).mp hp with hp|⟨q,hq,he1,he2⟩
        · exact Or.inl hp
        · by_cases h0 : q.2=0
          · exact Or.inl (he2.symm.trans h0)
          · have hh := u.bound _ hq
            exact Or.inr ⟨q,⟨hq,hpos _ hq (lt_of_le_of_ne hh.1 (Ne.symm h0)),hh⟩,Prod.ext he1 he2⟩
      · rintro (h|⟨q,hq,rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨q,hq.1,rfl⟩
    rw [he]
    exact zero_closed.union ((hs.image ((hf.comp continuous_fst).prodMk continuous_snd)).isClosed)
  zero := fun _ => Or.inl rfl
  bound := by
    intro p hp
    rcases (mem_zadeh f u p).mp hp with h|⟨q,hq,_,he⟩
    · simp [h]
    · rw [← he]; exact u.bound q hq
  down := by
    intro x a b h h0 hba
    rcases (mem_zadeh f u (x,a)).mp h with hh|⟨q,hq,hx,ha⟩
    · exact Or.inl (le_antisymm (hba.trans_eq hh) h0)
    · exact (mem_zadeh f u (x,b)).mpr (Or.inr ⟨(q.1,b),u.down hq h0 (hba.trans_eq ha.symm),hx,rfl⟩)
  normal := by
    obtain ⟨x,hx⟩ := u.normal
    exact ⟨f x,(mem_zadeh f u (f x,1)).mpr (Or.inr ⟨(x,1),hx,rfl,rfl⟩)⟩
  support := by
    obtain ⟨K,hK,hpos⟩ := u.support
    refine ⟨f '' K,hK.image hf,?_⟩
    intro p hp h0
    rcases (mem_zadeh f u p).mp hp with hh|⟨q,hq,hx,ha⟩
    · exact False.elim (h0.ne' hh)
    · exact ⟨q.1,hpos q hq (ha ▸ h0),hx⟩

theorem finite_approx (u : Fuzzy X) (ε : ℝ) (hε : 0<ε) :
    ∃ (S : Set (X×ℝ)) (hf : S.Finite) (hb : ∀ a ∈ S, 0≤a.2 ∧ a.2≤1)
      (hn : ∃ x, (x,1)∈S),
      hausdorffDist u.E (finiteSet S hf hb hn).E ≤ ε := by
  obtain ⟨K,hK,hpos⟩ := u.support
  let T := u.E ∩ (K ×ˢ Icc 0 1)
  have ht : IsCompact T := (hK.prod isCompact_Icc).of_isClosed_subset
      (u.closed.inter (hK.isClosed.prod isClosed_Icc)) inter_subset_right
  obtain ⟨S,hST,hSf,hcover⟩ := ht.finite_cover_balls hε
  obtain ⟨x,hx⟩ := u.normal
  let S' := insert (x,1) S
  have hsub : S'⊆u.E := by
    intro p hp
    rcases hp with rfl|hp
    · exact hx
    · exact (hST hp).1
  let hf := hSf.insert (x,1)
  let hb := fun a ha => u.bound a (hsub ha)
  let hn : ∃ x, (x,1)∈S' := ⟨x,mem_insert _ _⟩
  refine ⟨S',hf,hb,hn,?_⟩
  apply hausdorffDist_le_of_mem_dist hε.le
  · intro p hp
    by_cases hz : p.2=0
    · exact ⟨(p.1,0),(finiteSet S' hf hb hn).zero _,by simpa [← hz] using hε.le⟩
    · have hh := u.bound p hp
      have hm : p∈T := ⟨hp,hpos p hp (lt_of_le_of_ne hh.1 (Ne.symm hz)),hh⟩
      obtain ⟨a,ha⟩ := mem_iUnion.mp (hcover hm)
      obtain ⟨haS,hd⟩ := mem_iUnion.mp ha
      exact ⟨a,finite_member S' hf hb hn (mem_insert_of_mem _ haS),(mem_ball.mp hd).le⟩
  · intro p hp
    rcases (mem_finiteSet S' hf hb hn p).mp hp with h|⟨a,ha,he,hp0,hpa⟩
    · refine ⟨p,?_,by simp [hε.le]⟩
      simpa [← h] using u.zero p.1
    · refine ⟨p,?_,by simp [hε.le]⟩
      have hh := u.down (hsub ha) hp0 hpa
      rwa [← he] at hh

def dE (u v : Fuzzy X) : ℝ := hausdorffDist u.E v.E

theorem dE_finite (u v : Fuzzy X) : hausdorffEDist u.E v.E ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal 1) ENNReal.ofReal_ne_top
  apply hausdorffEDist_le_of_mem_edist
  · intro p hp
    refine ⟨(p.1,0),v.zero _,?_⟩
    rw [edist_dist,Prod.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    simpa [abs_of_nonneg (u.bound p hp).1] using (u.bound p hp).2
  · intro p hp
    refine ⟨(p.1,0),u.zero _,?_⟩
    rw [edist_dist,Prod.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    simpa [abs_of_nonneg (v.bound p hp).1] using (v.bound p hp).2

theorem dE_triangle (u v w : Fuzzy X) : dE u w ≤ dE u v+dE v w :=
  hausdorffDist_triangle (dE_finite u v)

theorem dE_symm (u v : Fuzzy X) : dE u v=dE v u := hausdorffDist_comm

def moveSet (S : Set (X×ℝ)) (y : S → X) : Set (X×ℝ) :=
  Set.range fun a : S => (y a,a.val.2)

omit [MetricSpace X] in
theorem moved_finite {S : Set (X×ℝ)} (hf : S.Finite) (y : S → X) :
    (moveSet S y).Finite := by
  let _ := hf.fintype
  exact Set.finite_range _

omit [MetricSpace X] in
theorem moved_bound {S : Set (X×ℝ)} (hb : ∀ a∈S, 0≤a.2 ∧ a.2≤1) (y : S → X) :
    ∀ a∈moveSet S y, 0≤a.2 ∧ a.2≤1 := by
  rintro p ⟨a,rfl⟩
  exact hb a a.property

omit [MetricSpace X] in
theorem moved_normal {S : Set (X×ℝ)} (hn : ∃ x, (x,1)∈S) (y : S → X) :
    ∃ x, (x,1)∈moveSet S y := by
  obtain ⟨x,hx⟩ := hn
  exact ⟨y ⟨(x,1),hx⟩,⟨⟨(x,1),hx⟩,rfl⟩⟩

def movedFuzzy {S : Set (X×ℝ)} (hf : S.Finite) (hb : ∀ a∈S, 0≤a.2 ∧ a.2≤1)
    (hn : ∃ x, (x,1)∈S) (y : S → X) : Fuzzy X :=
  finiteSet (moveSet S y) (moved_finite hf y) (moved_bound hb y) (moved_normal hn y)

theorem move_distance {S : Set (X×ℝ)} (hf : S.Finite) (hb : ∀ a∈S, 0≤a.2 ∧ a.2≤1)
    (hn : ∃ x, (x,1)∈S) (y : S → X) {ε : ℝ} (hε : 0≤ε)
    (hclose : ∀ a : S, dist a.val.1 (y a)≤ε) :
    dE (finiteSet S hf hb hn) (movedFuzzy hf hb hn y) ≤ ε := by
  apply hausdorffDist_le_of_mem_dist hε
  · intro p hp
    rcases (mem_finiteSet S hf hb hn p).mp hp with h|⟨a,ha,he,hp0,hpa⟩
    · refine ⟨p,?_,by simp [hε]⟩
      simpa [← h] using (movedFuzzy hf hb hn y).zero p.1
    · let i : S := ⟨a,ha⟩
      refine ⟨(y i,p.2),?_,?_⟩
      · apply (mem_finiteSet _ _ _ _ _).mpr
        exact Or.inr ⟨(y i,a.2),⟨i,rfl⟩,rfl,hp0,hpa⟩
      · rw [Prod.dist_eq]
        simpa [he] using hclose i
  · intro p hp
    rcases (mem_finiteSet _ _ _ _ p).mp hp with h|⟨a,ha,he,hp0,hpa⟩
    · refine ⟨p,?_,by simp [hε]⟩
      simpa [← h] using (finiteSet S hf hb hn).zero p.1
    · obtain ⟨i,rfl⟩ := ha
      refine ⟨(i.val.1,p.2),?_,?_⟩
      · exact (mem_finiteSet _ _ _ _ _).mpr (Or.inr ⟨i,i.property,rfl,hp0,hpa⟩)
      · rw [Prod.dist_eq]
        simpa [he,dist_comm] using hclose i

def Strong (f : X→X) : Prop :=
  ∃ η : ℝ, 0<η ∧ ∀ x : X, ∀ δ>0, ∃ N : ℕ, ∀ n≥N,
    ∃ y : X, dist x y<δ ∧ η < dist ((f^[n]) x) ((f^[n]) y)

theorem finite_sensitive {f : X→X} {η ε : ℝ} (hε : 0<ε)
    (h : ∀ x : X, ∀ δ>0, ∃ N : ℕ, ∀ n≥N,
      ∃ y : X, dist x y<δ ∧ η < dist ((f^[n]) x) ((f^[n]) y))
    (S : Set (X×ℝ)) (hS : S.Finite) :
    ∃ N : ℕ, ∀ n≥N, ∀ a∈S, ∃ y : X,
      dist a.1 y<ε ∧ η < dist ((f^[n]) a.1) ((f^[n]) y) := by
  induction S,hS using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S ha hfin ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := h a.1 ε hε
    refine ⟨max N M,?_⟩
    intro n hn b hb
    rcases hb with rfl | hb
    · exact hM n (le_trans (le_max_right _ _) hn)
    · exact hN n (le_trans (le_max_left _ _) hn) _ hb

theorem zadeh_comp_E (f g : X→X) (hf : Continuous f) (hg : Continuous g) (u : Fuzzy X) :
    (zadeh f hf (zadeh g hg u)).E = (zadeh (f∘g) (hf.comp hg) u).E := by
  ext p
  change p∈zadehSet f (zadeh g hg u) ↔ p∈zadehSet (f∘g) u
  constructor
  · intro h
    rcases (mem_zadeh _ _ _).mp h with h|⟨q,hq,h1,h2⟩
    · exact Or.inl h
    · rcases (mem_zadeh g u q).mp hq with h|⟨r,hr,h3,h4⟩
      · exact Or.inl (h2.symm.trans h)
      · exact (mem_zadeh _ _ _).mpr (Or.inr ⟨r,hr,by simpa [Function.comp_apply,h3] using h1,h4.trans h2⟩)
  · intro h
    rcases (mem_zadeh _ _ _).mp h with h|⟨q,hq,h1,h2⟩
    · exact Or.inl h
    · refine (mem_zadeh _ _ _).mpr (Or.inr ⟨(g q.1,q.2),?_,h1,h2⟩)
      exact (mem_zadeh g u _).mpr (Or.inr ⟨q,hq,rfl,rfl⟩)

theorem Fuzzy.ext_E (u v : Fuzzy X) (h : u.E=v.E) : u=v := by
  cases u
  cases v
  cases h
  rfl

theorem zadeh_iterate_E (f : X→X) (hf : Continuous f) (n : ℕ) (u : Fuzzy X) :
    ((zadeh f hf)^[n] u).E = (zadeh (f^[n]) (hf.iterate n) u).E := by
  induction n with
  | zero =>
    ext p
    change p∈u.E ↔ p∈zadehSet id u
    rw [mem_zadeh]
    constructor
    · intro hp
      exact Or.inr ⟨p,hp,rfl,rfl⟩
    · rintro (h|⟨q,hq,h1,h2⟩)
      · simpa [← h] using u.zero p.1
      · exact (Prod.ext h1 h2) ▸ hq
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := Fuzzy.ext_E _ _ ih
    rw [h,zadeh_comp_E]
    simp only [zadeh,zadehSet,Function.iterate_succ']

theorem separation {S : Set (X×ℝ)} (hfS : S.Finite)
    (hb : ∀ a∈S, 0≤a.2 ∧ a.2≤1) (hn : ∃ x, (x,1)∈S)
    (y : S → X) (g : X→X) (hg : Continuous g) (x : X) (hx : (x,1)∈S)
    {s : ℝ} (hs : s≤1) (hsep : ∀ a : S, s ≤ dist (g x) (g (y a))) :
    s ≤ dE (zadeh g hg (finiteSet S hfS hb hn)) (zadeh g hg (movedFuzzy hfS hb hn y)) := by
  have hp : (g x,1) ∈ (zadeh g hg (finiteSet S hfS hb hn)).E :=
    (mem_zadeh _ _ _).mpr (Or.inr ⟨(x,1),finite_member _ _ _ _ hx,rfl,rfl⟩)
  have he : s ≤ infDist (g x,1) (zadeh g hg (movedFuzzy hfS hb hn y)).E := by
    apply (le_infDist ⟨(g x,0),(zadeh g hg (movedFuzzy hfS hb hn y)).zero _⟩).mpr
    intro q hq
    rcases (mem_zadeh _ _ q).mp hq with h|⟨z,hz,hz1,hz2⟩
    · rw [Prod.dist_eq]
      apply le_trans hs
      exact le_trans (by simp [h]) (le_max_right _ _)
    · rcases (mem_finiteSet _ _ _ _ z).mp hz with h|⟨a,ha,h1,_,_⟩
      · rw [Prod.dist_eq]
        apply le_trans hs
        exact le_trans (by simp [← hz2,h]) (le_max_right _ _)
      · obtain ⟨i,rfl⟩ := ha
        rw [Prod.dist_eq]
        apply le_trans (hsep i)
        rw [← hz1,h1]
        exact le_max_left _ _
  exact he.trans (infDist_le_hausdorffDist_of_mem hp (dE_finite _ _))

def StrongFuzzy (f : X→X) (hf : Continuous f) : Prop :=
  ∃ η : ℝ, 0<η ∧ ∀ u : Fuzzy X, ∀ δ>0, ∃ N : ℕ, ∀ n≥N,
    ∃ v : Fuzzy X, dE u v<δ ∧ η < dE ((zadeh f hf)^[n] u) ((zadeh f hf)^[n] v)

theorem problem_6_1a (f : X→X) (hf : Continuous f) (h : Strong f) : StrongFuzzy f hf := by
  obtain ⟨η,hη,h⟩ := h
  let s := min 1 (η/2)
  have hs : 0<s := lt_min (by norm_num) (by linarith)
  refine ⟨s/4,by positivity,?_⟩
  intro u δ hδ
  let ε := δ/4
  have hε : 0<ε := by positivity
  obtain ⟨S,hSf,hSb,hSn,happrox⟩ := finite_approx u ε hε
  let w := finiteSet S hSf hSb hSn
  obtain ⟨x,hx⟩ := hSn
  obtain ⟨N,hN⟩ := finite_sensitive hε h S hSf
  refine ⟨N,?_⟩
  intro n hn
  let g := f^[n]
  have hg := hf.iterate n
  have chooseY : ∀ a : S, ∃ y : X, dist a.val.1 y≤ε ∧ s≤dist (g x) (g y) := by
    intro a
    obtain ⟨z,hz,hfar⟩ := hN n hn a a.property
    by_cases hnear : η/2 ≤ dist (g x) (g a.val.1)
    · exact ⟨a.val.1,by simp [hε.le],(min_le_right _ _).trans hnear⟩
    · refine ⟨z,hz.le,?_⟩
      apply le_trans (min_le_right _ _)
      have ht := dist_triangle (g a.val.1) (g x) (g z)
      rw [dist_comm (g a.val.1) (g x)] at ht
      change η < dist (g a.val.1) (g z) at hfar
      linarith
  choose y hy using chooseY
  let v := movedFuzzy hSf hSb ⟨x,hx⟩ y
  have hwbound : dE u w ≤ ε := happrox
  have hw : dE u w < δ := lt_of_le_of_lt hwbound (by dsimp [ε]; linarith)
  have hvw : dE w v ≤ ε := move_distance _ _ _ _ hε.le (fun a => (hy a).1)
  have huv : dE u v<δ := by
    have ht := dE_triangle u w v
    dsimp [ε] at hwbound hvw
    linarith
  have hsep : s ≤ dE (zadeh g hg w) (zadeh g hg v) :=
    separation _ _ _ _ g hg x hx (min_le_left _ _) (fun a => (hy a).2)
  have htri := dE_triangle (zadeh g hg w) (zadeh g hg u) (zadeh g hg v)
  rw [dE_symm (zadeh g hg w) (zadeh g hg u)] at htri
  have hcases : s/4 < dE (zadeh g hg u) (zadeh g hg w) ∨
      s/4 < dE (zadeh g hg u) (zadeh g hg v) := by
    by_contra! hh
    linarith [hh.1,hh.2]
  rcases hcases with hc|hc
  · refine ⟨w,hw,?_⟩
    unfold dE at hc ⊢
    rw [zadeh_iterate_E,zadeh_iterate_E]
    exact hc
  · refine ⟨v,huv,?_⟩
    unfold dE at hc ⊢
    rw [zadeh_iterate_E,zadeh_iterate_E]
    exact hc

/-- Literal function-space description used in the source: values in [0,1],
upper-semicontinuity, normality and compact closure of the positive support. -/
def IsSourceFuzzy (u : X→ℝ) : Prop :=
  (∀ x, 0≤u x ∧ u x≤1) ∧ UpperSemicontinuous u ∧
    (∃ x, u x=1) ∧ IsCompact (closure {x | 0<u x})

def fromFunction (u : X→ℝ) (hu : IsSourceFuzzy u) : Fuzzy X where
  E := {p | 0≤p.2 ∧ p.2≤u p.1}
  closed := (isClosed_le continuous_const continuous_snd).inter hu.2.1.IsClosed_hypograph
  zero := fun x => ⟨le_rfl,(hu.1 x).1⟩
  bound := fun p h => ⟨h.1,h.2.trans (hu.1 p.1).2⟩
  down := fun h h0 hba => ⟨h0,hba.trans h.2⟩
  normal := by
    obtain ⟨x,hx⟩ := hu.2.2.1
    exact ⟨x,⟨by norm_num,by simp [hx]⟩⟩
  support := ⟨_,hu.2.2.2,fun _ h hp => subset_closure (hp.trans_le h.2)⟩

theorem fiber_greatest (u : Fuzzy X) (x : X) :
    ∃ a : ℝ, IsGreatest {t | (x,t)∈u.E} a := by
  have hclosed : IsClosed {t : ℝ | (x,t)∈u.E} :=
    u.closed.preimage (continuous_const.prodMk continuous_id)
  have hcompact : IsCompact {t : ℝ | (x,t)∈u.E} :=
    isCompact_Icc.of_isClosed_subset hclosed (fun t ht => u.bound (x,t) ht)
  exact hcompact.exists_isGreatest ⟨0,u.zero x⟩

def value (u : Fuzzy X) (x : X) := (fiber_greatest u x).choose

theorem value_greatest (u : Fuzzy X) (x : X) :
    IsGreatest {t | (x,t)∈u.E} (value u x) := (fiber_greatest u x).choose_spec

theorem value_bounds (u : Fuzzy X) (x : X) : 0≤value u x ∧ value u x≤1 :=
  u.bound _ (value_greatest u x).1

theorem endograph_iff (u : Fuzzy X) (p : X×ℝ) : p∈u.E ↔ 0≤p.2 ∧ p.2≤value u p.1 := by
  constructor
  · intro h
    exact ⟨(u.bound p h).1,(value_greatest u p.1).2 h⟩
  · intro h
    exact u.down (value_greatest u p.1).1 h.1 h.2

theorem value_is_source (u : Fuzzy X) : IsSourceFuzzy (value u) := by
  refine ⟨value_bounds u,?_,?_,?_⟩
  · apply upperSemicontinuous_iff_IsClosed_hypograph.mpr
    have he : {p : X×ℝ | p.2≤value u p.1} = u.E ∪ {p | p.2≤0} := by
      ext p
      rw [mem_union,endograph_iff]
      simp only [mem_ofPred_eq]
      constructor
      · intro h
        by_cases h0 : 0≤p.2
        · exact Or.inl ⟨h0,h⟩
        · exact Or.inr (by linarith)
      · rintro (h|h)
        · exact h.2
        · exact h.trans (value_bounds u p.1).1
    rw [he]
    exact u.closed.union (isClosed_le continuous_snd continuous_const)
  · obtain ⟨x,hx⟩ := u.normal
    exact ⟨x,le_antisymm (value_bounds u x).2 ((value_greatest u x).2 hx)⟩
  · obtain ⟨K,hK,h⟩ := u.support
    refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
    intro x hx
    exact h (x,value u x) (value_greatest u x).1 hx

theorem fromFunction_value (u : X→ℝ) (hu : IsSourceFuzzy u) :
    value (fromFunction u hu)=u := by
  funext x
  apply le_antisymm
  · exact (value_greatest (fromFunction u hu) x).1 |>.2
  · exact (value_greatest (fromFunction u hu) x).2 ⟨(hu.1 x).1,le_rfl⟩

theorem fromFunction_endograph (u : Fuzzy X) :
    (fromFunction (value u) (value_is_source u)).E = u.E := by
  ext p
  exact (endograph_iff u p).symm

/-- The actual Zadeh supremum over the inverse fiber, with empty fibers
assigned zero. -/
def sourceZadeh (f : X→X) (u : X→ℝ) (y : X) : ℝ :=
  sSup (insert 0 (u '' {x | f x=y}))

theorem zadeh_sup_value (f : X→X) (hf : Continuous f) (u : Fuzzy X) (y : X) :
    value (zadeh f hf u) y = sourceZadeh f (value u) y := by
  unfold sourceZadeh
  have hbd : BddAbove (insert 0 (value u '' {x | f x=y})) := by
    refine ⟨1,?_⟩
    rintro a (rfl|⟨x,_,rfl⟩)
    · norm_num
    · exact (value_bounds u x).2
  apply le_antisymm
  · by_cases h0 : value (zadeh f hf u) y=0
    · rw [h0]
      exact le_csSup hbd (mem_insert _ _)
    · have hp := (value_greatest (zadeh f hf u) y).1
      rcases (mem_zadeh f u (y,value (zadeh f hf u) y)).mp hp with h|⟨q,hq,hqy,hqa⟩
      · exact False.elim (h0 h)
      · have hh : value (zadeh f hf u) y≤value u q.1 := by
          change q.2 = value (zadeh f hf u) y at hqa
          rw [← hqa]
          exact (value_greatest u q.1).2 hq
        exact hh.trans (le_csSup hbd (Or.inr ⟨q.1,hqy,rfl⟩))
  · apply csSup_le (insert_nonempty _ _)
    rintro a (rfl|⟨x,hx,rfl⟩)
    · exact (value_bounds _ _).1
    · exact (value_greatest (zadeh f hf u) y).2
        ((mem_zadeh f u (y,value u x)).mpr (Or.inr ⟨(x,value u x),(value_greatest u x).1,hx,rfl⟩))

/-- Source formulation and geometric formulation coincide pointwise. -/
theorem sourceZadeh_closed (f : X→X) (hf : Continuous f) (u : X→ℝ)
    (hu : IsSourceFuzzy u) : IsSourceFuzzy (sourceZadeh f u) := by
  have he : value (zadeh f hf (fromFunction u hu)) = sourceZadeh f u := by
    funext y
    rw [zadeh_sup_value,fromFunction_value]
  rw [← he]
  exact value_is_source _

def sourceDE (u v : X→ℝ) : ℝ :=
  hausdorffDist {p : X×ℝ | 0≤p.2 ∧ p.2≤u p.1}
    {p : X×ℝ | 0≤p.2 ∧ p.2≤v p.1}

theorem sourceDE_value (u v : Fuzzy X) : sourceDE (value u) (value v) = dE u v := by
  unfold sourceDE dE
  congr 1
  · ext p
    exact (endograph_iff u p).symm
  · ext p
    exact (endograph_iff v p).symm

theorem iterate_source_value (f : X→X) (hf : Continuous f) (n : ℕ) (u : Fuzzy X) :
    value ((zadeh f hf)^[n] u) = (sourceZadeh f)^[n] (value u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    funext x
    rw [zadeh_sup_value,ih]

/-- Literal original problem with real-valued normal USC fuzzy sets,
compact support, fiberwise supremum Zadeh action and max-product
Hausdorff distance. The ambient vertical space can be ℝ or its [0,1]
subspace, since all endograph heights are in [0,1] and the induced metrics
agree on the endographs. -/
theorem problem_6_1a_literal (f : X→X) (hf : Continuous f) (h : Strong f) :
    ∃ η : ℝ, 0<η ∧ ∀ u : X→ℝ, IsSourceFuzzy u → ∀ δ>0, ∃ N : ℕ,
      ∀ n≥N, ∃ v : X→ℝ, IsSourceFuzzy v ∧ sourceDE u v < δ ∧
        η < sourceDE ((sourceZadeh f)^[n] u) ((sourceZadeh f)^[n] v) := by
  obtain ⟨η,hη,hstrong⟩ := problem_6_1a f hf h
  refine ⟨η,hη,?_⟩
  intro u hu δ hδ
  let U := fromFunction u hu
  have hu' : value U=u := fromFunction_value u hu
  obtain ⟨N,hN⟩ := hstrong U δ hδ
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨v,hv,hfar⟩ := hN n hn
  refine ⟨value v,value_is_source v,?_,?_⟩
  · rw [← hu',sourceDE_value]
    exact hv
  · rw [← hu',← iterate_source_value f hf,← iterate_source_value f hf,sourceDE_value]
    exact hfar

#print axioms problem_6_1a_literal
#print axioms sourceZadeh_closed
#print axioms fromFunction_endograph
#print axioms zadeh_sup_value
#print axioms problem_6_1a

end
end EndographStrongSensitivity
