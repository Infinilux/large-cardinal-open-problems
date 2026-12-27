import KYGroundDescendants

/-! Pure ground membership formulas for ranked subname certificates and
for hereditary symmetry using support incidence and actual action graphs. -/

namespace KYGroundModel.GroundHS

open KYForcingNames
open GroundDischarge
open KaragilaYuan.InternalLos
open scoped Classical

universe u v
variable {P : Type u}

/-- The actual ground-level relation that a Kuratowski pair belongs to a set. -/
def pairMemAt {n : ℕ} (r a b : Fin n) : Formula n :=
  .ex (.and (.mem 0 r.succ) (pairAt 0 a.succ b.succ))

theorem realize_pairMemAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (r a b : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (pairMemAt r a b) ρ ↔ ZFSet.pair (ρ a).1 (ρ b).1 ∈ (ρ r).1 := by
  simp only [pairMemAt, realize, ground_realize_pairAt C M]
  change (∃ d : GroundType C, GroundMem d (ρ r) ∧ d.1 = ZFSet.pair (ρ a).1 (ρ b).1) ↔ _
  constructor
  · rintro ⟨d, hd, he⟩
    exact he ▸ hd
  · intro h
    exact ⟨⟨_, C.transitive h (ρ r).2⟩, h, rfl⟩

/-- A child is recorded by a pair carrying a condition label in the actual
set of condition codes. -/
def childAt {n : ℕ} (parent child conditions : Fin n) : Formula n :=
  .ex (.and (.mem 0 conditions.succ) (pairMemAt parent.succ 0 child.succ))

theorem realize_childAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (parent child conditions : Fin n) (ρ : Fin n → GroundType C)
    (complete : ∀ p, C.condCode p ∈ (ρ conditions).1)
    (sound : ∀ c ∈ (ρ conditions).1, ∃ p, C.condCode p = c) :
    realize GroundMem (childAt parent child conditions) ρ ↔ CodeChild C (ρ parent).1 (ρ child).1 := by
  simp only [childAt, realize, realize_pairMemAt C M]
  change (∃ d : GroundType C, GroundMem d (ρ conditions) ∧
    ZFSet.pair d.1 (ρ child).1 ∈ (ρ parent).1) ↔ _
  constructor
  · rintro ⟨d, hd, hp⟩
    obtain ⟨p, hp'⟩ := sound d.1 hd
    exact ⟨p, hp'.symm ▸ hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨⟨C.condCode p, C.transitive (complete p) (ρ conditions).2⟩, complete p, hp⟩

/-- Descendant test with a ground certificate T and an auxiliary rank t.
A witness may stay entirely in the ground even though the ambient proof
of soundness uses well-foundedness. -/
def reachAt {n : ℕ} (root target conditions : Fin n) : Formula n :=
  .ex (.ex (.and (pairMemAt 1 target.succ.succ 0)
    (Axioms.all (Axioms.all (Axioms.imp (pairMemAt 3 1 0)
      (Axioms.disj (.eq 1 root.succ.succ.succ.succ)
        (.ex (.ex (.and (.mem 0 2) (.and (pairMemAt 5 1 0)
          (childAt 1 3 conditions.succ.succ.succ.succ.succ.succ)))))))))))

private def InternalCertificate (C : CodedGround P) (root T : GroundType C) : Prop :=
  ∀ x t : GroundType C, ZFSet.pair x.1 t.1 ∈ T.1 →
    x = root ∨ ∃ y s : GroundType C, s.1 ∈ t.1 ∧ ZFSet.pair y.1 s.1 ∈ T.1 ∧
      CodeChild C y.1 x.1

private theorem cert_internal_iff (C : CodedGround P) (root T : GroundType C) :
    InternalCertificate C root T ↔ RankedCertificate C root.1 T.1 := by
  constructor
  · intro h x t ht
    obtain ⟨hxg, htg⟩ := pair_components_ground C T.2 ht
    rcases h ⟨x, hxg⟩ ⟨t, htg⟩ ht with he | ⟨y,s,hs,hy,hc⟩
    · exact .inl (congrArg Subtype.val he)
    · exact .inr ⟨y.1,s.1,hs,hy,hc⟩
  · intro h x t ht
    rcases h x.1 t.1 ht with he | ⟨y,s,hs,hy,hc⟩
    · exact .inl (Subtype.ext he)
    · obtain ⟨hyg,hsg⟩ := pair_components_ground C T.2 hy
      exact .inr ⟨⟨y,hyg⟩,⟨s,hsg⟩,hs,hy,hc⟩

/-- Exact internally definable descendant relation for all ground-coded
roots and targets, using no external sequence closure. -/
theorem realize_reachAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (root target conditions : Fin n) (ρ : Fin n → GroundType C)
    (complete : ∀ p, C.condCode p ∈ (ρ conditions).1)
    (sound : ∀ c ∈ (ρ conditions).1, ∃ p, C.condCode p = c) :
    realize GroundMem (reachAt root target conditions) ρ ↔ CodeReach C (ρ root).1 (ρ target).1 := by
  have hshape :
      realize GroundMem (reachAt root target conditions) ρ ↔
        ∃ T t : GroundType C, ZFSet.pair (ρ target).1 t.1 ∈ T.1 ∧
          InternalCertificate C (ρ root) T := by
    simp only [reachAt, Axioms.realize_all, Axioms.realize_imp, Axioms.realize_disj, realize,
      realize_pairMemAt C M, InternalCertificate]
    apply exists_congr
    intro T
    apply exists_congr
    intro t
    apply and_congr_right'
    apply forall_congr'
    intro x
    apply forall_congr'
    intro s
    apply imp_congr_right
    intro _
    apply or_congr_right
    apply exists_congr
    intro y
    apply exists_congr
    intro r
    refine Iff.rfl.and (Iff.rfl.and ?_)
    exact realize_childAt C M 1 3 conditions.succ.succ.succ.succ.succ.succ
      (extend r (extend y (extend s (extend x (extend t (extend T ρ)))))) complete sound
  rw [hshape]
  constructor
  · rintro ⟨T, t, ht, hT⟩
    exact certificate_sound C ((cert_internal_iff C _ T).mp hT) t.1 _ ht
  · intro h
    obtain ⟨T, hT, t, ht, hmem, hc⟩ := certificate_of_reach C M (ρ root).2 h
    exact ⟨⟨T, hT⟩, ⟨t, ht⟩, hmem, (cert_internal_iff C _ ⟨T, hT⟩).mpr hc⟩

section ActualSupport

variable {G : Type v} [Group G] [MulAction G P]

/-- Exact internally available codes for group elements and support
indices, plus the graph of membership in each designated subgroup. -/
structure SupportCodes (C : CodedGround P) (H : ℕ → Subgroup G) where
  groupCode : G → GroundType C
  indexCode : ℕ → GroundType C
  groups : GroundType C
  indices : GroundType C
  incidence : GroundType C
  group_mem : ∀ g, (groupCode g).1 ∈ groups.1
  group_exact : ∀ c : GroundType C, c.1 ∈ groups.1 → ∃ g, groupCode g = c
  index_mem : ∀ n, (indexCode n).1 ∈ indices.1
  index_exact : ∀ c : GroundType C, c.1 ∈ indices.1 → ∃ n, indexCode n = c
  incidence_correct : ∀ n g,
    ZFSet.pair (indexCode n).1 (groupCode g).1 ∈ incidence.1 ↔ g ∈ H n

/-- A ground-coded set representing the actual action on the descendants
of this specific root. No single ground set for the action on the class of
all ground names is required. The graph is genuine action, not an HS test. -/
structure RootActionGraph (C : CodedGround P) (H : ℕ → Subgroup G)
    (D : SupportCodes C H) (root : GroundType C) where
  graph : GroundType C
  correct : ∀ (g : G) (a b : GroundType C) {x y : Name P},
    CodeReach C root.1 a.1 → CodeReach C root.1 b.1 →
    C.decode a.1 = some x → C.decode b.1 = some y →
    (ZFSet.pair (D.groupCode g).1 (ZFSet.pair a.1 b.1) ∈ graph.1 ↔ g • x = y)

/-- Membership of the fixed-point triple (g,a,a) in the actual action graph. -/
def fixedAt {n : ℕ} (action g a : Fin n) : Formula n :=
  .ex (.and (pairAt 0 a.succ a.succ) (pairMemAt action.succ g.succ 0))

theorem realize_fixedAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (action g a : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (fixedAt action g a) ρ ↔
      ZFSet.pair (ρ g).1 (ZFSet.pair (ρ a).1 (ρ a).1) ∈ (ρ action).1 := by
  simp only [fixedAt, realize, ground_realize_pairAt C M, realize_pairMemAt C M]
  change (∃ t : GroundType C, t.1 = ZFSet.pair (ρ a).1 (ρ a).1 ∧
    ZFSet.pair (ρ g).1 t.1 ∈ (ρ action).1) ↔ _
  constructor
  · rintro ⟨t, ht, ha⟩
    exact ht ▸ ha
  · intro h
    have hg := singleton_ground C M (ρ a).2
    have hg' := pair_ground C M (ρ a).2 (ρ a).2
    exact ⟨⟨_, pair_ground C M hg hg'⟩, rfl, h⟩

/-- Existence of a support, with the stabilizer test made by the graph. -/
def symmetricAt {n : ℕ} (a groups indices incidence action : Fin n) : Formula n :=
  .ex (.and (.mem 0 indices.succ)
    (Axioms.all (Axioms.imp
      (.and (.mem 0 groups.succ.succ) (pairMemAt incidence.succ.succ 1 0))
      (fixedAt action.succ.succ 0 a.succ.succ))))

theorem realize_symmetricAt (C : CodedGround P) (M : GroundModelZF C)
    (H : ℕ → Subgroup G) (D : SupportCodes C H) (root : GroundType C)
    (E : RootActionGraph C H D root) {n : ℕ}
    (a groups indices incidence action : Fin n) (ρ : Fin n → GroundType C)
    (hG : ρ groups = D.groups) (hI : ρ indices = D.indices)
    (hS : ρ incidence = D.incidence) (hE : ρ action = E.graph)
    {x : Name P} (hReach : CodeReach C root.1 (ρ a).1) (hx : C.decode (ρ a).1 = some x) :
    realize GroundMem (symmetricAt a groups indices incidence action) ρ ↔
      Name.Symmetric (Generated H) x := by
  rw [symmetric_iff]
  simp only [symmetricAt, Axioms.realize_all, Axioms.realize_imp, realize,
    realize_pairMemAt C M, realize_fixedAt C M]
  change (∃ i : GroundType C, GroundMem i (ρ indices) ∧ ∀ g : GroundType C,
    GroundMem g (ρ groups) ∧ ZFSet.pair i.1 g.1 ∈ (ρ incidence).1 →
      ZFSet.pair g.1 (ZFSet.pair (ρ a).1 (ρ a).1) ∈ (ρ action).1) ↔ _
  rw [hG, hI, hS, hE]
  constructor
  · rintro ⟨i, hi, hw⟩
    obtain ⟨k, rfl⟩ := D.index_exact i hi
    refine ⟨k, fun g hg ↦ ?_⟩
    exact (E.correct g (ρ a) (ρ a) hReach hReach hx hx).mp
      (hw (D.groupCode g) ⟨D.group_mem g, (D.incidence_correct k g).mpr hg⟩)
  · rintro ⟨k,hk⟩
    refine ⟨D.indexCode k, D.index_mem k, ?_⟩
    rintro g ⟨hg, hinc⟩
    obtain ⟨h, rfl⟩ := D.group_exact g hg
    exact (E.correct h (ρ a) (ρ a) hReach hReach hx hx).mpr
      (hk h ((D.incidence_correct k h).mp hinc))

/-- The pure ground formula for hereditary symmetry: every descendant
code passes the support test. The target quantifier ranges over actual
ground objects, not over ambient names or ambient subtypes. -/
def hsAt {n : ℕ} (a conditions groups indices incidence action : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (reachAt a.succ 0 conditions.succ)
    (symmetricAt 0 groups.succ indices.succ incidence.succ action.succ))

/-- Exact internal hereditary symmetry for a successfully decoded root.
The hypotheses identify actual graph data, not the intended truth value of HS. -/
theorem realize_hsAt (C : CodedGround P) (M : GroundModelZF C)
    (exactCode : PowerNames.NoJunk C) (H : ℕ → Subgroup G) (D : SupportCodes C H)
    {n : ℕ} (a conditions groups indices incidence action : Fin n) (ρ : Fin n → GroundType C)
    (E : RootActionGraph C H D (ρ a))
    (complete : ∀ p, C.condCode p ∈ (ρ conditions).1)
    (sound : ∀ c ∈ (ρ conditions).1, ∃ p, C.condCode p = c)
    (hG : ρ groups = D.groups) (hI : ρ indices = D.indices)
    (hS : ρ incidence = D.incidence) (hE : ρ action = E.graph)
    {x : Name P} (hx : C.decode (ρ a).1 = some x) :
    realize GroundMem (hsAt a conditions groups indices incidence action) ρ ↔
      Name.HS (Generated H) x := by
  rw [hs_iff_code_descendants C exactCode _ hx]
  simp only [hsAt, Axioms.realize_all, Axioms.realize_imp]
  have hReach (z : GroundType C) :
      realize GroundMem (reachAt a.succ 0 conditions.succ) (extend z ρ) ↔
        CodeReach C (ρ a).1 z.1 :=
    realize_reachAt C M _ _ _ (extend z ρ) complete sound
  have hSym (z : GroundType C) {y : Name P} (hr : CodeReach C (ρ a).1 z.1)
      (hd : C.decode z.1 = some y) :
      realize GroundMem (symmetricAt 0 groups.succ indices.succ incidence.succ action.succ)
          (extend z ρ) ↔ Name.Symmetric (Generated H) y :=
    realize_symmetricAt C M H D (ρ a) E 0 groups.succ indices.succ incidence.succ action.succ
      (extend z ρ) hG hI hS hE hr hd
  constructor
  · intro h b y hr hd
    let z : GroundType C := ⟨b, reach_ground C (ρ a).2 hr⟩
    exact (hSym z hr hd).mp (h z ((hReach z).mpr hr))
  · intro h z hz
    have hr := (hReach z).mp hz
    obtain ⟨y, hy, _⟩ := reach_decode C exactCode hx hr
    exact (hSym z hr hy).mpr (h z.1 y hr hy)

end ActualSupport

#print axioms realize_reachAt
#print axioms realize_symmetricAt
#print axioms realize_hsAt

end KYGroundModel.GroundHS
