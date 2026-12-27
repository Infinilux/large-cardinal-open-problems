import KYGroundOrbitReplacement
import KYWCodeOperations

/-! Actual W rank domains from internal first-order ZF. Power sets in
the construction are the internal power sets of the same model. -/

namespace KYGroundModel.InternalHierarchy

open GroundDischarge GroundHS GroundOrbit KaragilaYuan.InternalLos
open scoped Classical
universe u v

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def throughAt {n : ℕ} (a θ : Fin n) : Formula n :=
  Axioms.disj (.mem a θ) (.eq a θ)

def subsetAt {n : ℕ} (a b : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 a.succ) (.mem 0 b.succ))

def hierarchyAt {n : ℕ} (θ f : Fin n) : Formula n :=
  .and (Axioms.all (Axioms.imp (throughAt 0 θ.succ) (.ex (pairMemAt f.succ.succ 1 0))))
    (.and (Axioms.all (Axioms.imp (.mem 0 f.succ)
      (.ex (.ex (.and (throughAt 1 θ.succ.succ.succ) (pairAt 2 1 0))))))
    (Axioms.all (Axioms.all (Axioms.imp (pairMemAt f.succ.succ 1 0)
      (Axioms.all (Axioms.equiv (.mem 0 1)
        (.ex (.ex (.and (.mem 1 4) (.and (pairMemAt f.succ.succ.succ.succ.succ 1 0)
          (subsetAt 2 0)))))))))))

def powersetAt {n : ℕ} (p a : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 p.succ) (subsetAt 0 a.succ))

private theorem realize_subsetAt {n : ℕ} (a b : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (subsetAt a b) ρ ↔ (ρ a).val ⊆ (ρ b).val := by
  simp only [subsetAt, realize, Axioms.realize_all, Axioms.realize_imp]
  change (∀ t : GroundType C, t.val ∈ (ρ a).val → t.val ∈ (ρ b).val) ↔ _
  exact ⟨fun h _ ht => h ⟨_,C.transitive ht (ρ a).property⟩ ht,fun h _ ht => h ht⟩

private theorem realize_powersetAt {n : ℕ} (p a : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (powersetAt p a) ρ ↔
      ∀ x : GroundType C, x.val ∈ (ρ p).val ↔ x.val ⊆ (ρ a).val := by
  simp only [powersetAt, realize, Axioms.realize_all, Axioms.realize_equiv,
    realize_subsetAt C]
  rfl

/-- The rank stage is defined semantically, with objects only from this model. -/
def Stage (α v : GroundType C) : Prop :=
  ∀ x : GroundType C, x.val∈v.val ↔ x.val.rank < α.val.rank

def Through (α a : GroundType C) : Prop := a.val∈α.val ∨ a=α

structure Exact (α f : GroundType C) : Prop where
  total : ∀ a : GroundType C, Through C α a → ∃ v : GroundType C, ZFSet.pair a.val v.val∈f.val
  entries : ∀ p : ZFSet.{u}, p∈f.val → ∃ a v : GroundType C,
    Through C α a ∧ Stage C a v ∧ p=ZFSet.pair a.val v.val

private theorem stage_unique {a v w : GroundType C} (hv : Stage C a v) (hw : Stage C a w) :
    v=w := by
  apply Subtype.ext
  apply ZFSet.ext
  intro x
  exact ⟨fun h => (hw ⟨x,C.transitive h v.property⟩).mpr ((hv _).mp h),
    fun h => (hv ⟨x,C.transitive h w.property⟩).mpr ((hw _).mp h)⟩

private theorem thru_ord {α a : GroundType C} (hα : α.val.IsOrdinal) (ha : Through C α a) :
    a.val.IsOrdinal := by
  rcases ha with h|rfl
  · exact hα.mem h
  · exact hα

private theorem thru_down {α a b : GroundType C} (hα : α.val.IsOrdinal)
    (ha : Through C α a) (hb : b.val∈a.val) : b.val∈α.val := by
  rcases ha with h|rfl
  · exact hα.isTransitive.mem_trans hb h
  · exact hb

private theorem stage_subset {a v x : GroundType C} (hv : Stage C a v) :
    x.val ⊆ v.val ↔ x.val.rank ≤ a.val.rank := by
  rw [ZFSet.rank_le_iff]
  constructor
  · intro h _ ht
    exact (hv ⟨_,C.transitive ht x.property⟩).mp (h ht)
  · intro h _ ht
    exact (hv ⟨_,C.transitive ht x.property⟩).mpr (h ht)

private theorem lt_rank_iff_ordinal_below {a x : GroundType C} (ha : a.val.IsOrdinal) :
    x.val.rank < a.val.rank ↔ ∃ b : GroundType C, b.val∈a.val ∧ x.val.rank ≤ b.val.rank := by
  constructor
  · intro h
    have h' : x.val.rank.toZFSet∈a.val :=
      ha.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr h
    exact ⟨⟨_,C.transitive h' a.property⟩,h',by simp⟩
  · rintro ⟨b,hb,hx⟩
    exact hx.trans_lt (ZFSet.rank_lt_of_mem hb)

private theorem exact_value {α f a v : GroundType C} (h : Exact C α f)
    (hp : ZFSet.pair a.val v.val∈f.val) : Through C α a ∧ Stage C a v := by
  obtain ⟨b,w,hb,hw,he⟩ := h.entries _ hp
  obtain ⟨h₁,h₂⟩ := ZFSet.pair_injective he
  have hab : a=b := Subtype.ext h₁
  have hvw : v=w := Subtype.ext h₂
  subst b
  subst w
  exact ⟨hb,hw⟩

private theorem exact_unique {α f g : GroundType C} (hf : Exact C α f) (hg : Exact C α g) :
    f=g := by
  have sub {f g : GroundType C} (h₁ : Exact C α f) (h₂ : Exact C α g) : f.val⊆g.val := by
    intro p hp
    obtain ⟨a,v,ha,hv,rfl⟩ := h₁.entries _ hp
    obtain ⟨w,hw⟩ := h₂.total a ha
    have he := stage_unique C hv (exact_value C h₂ hw).2
    exact he.symm ▸ hw
  exact Subtype.ext (ZFSet.ext fun _ => ⟨fun hp => sub hf hg hp,fun hp => sub hg hf hp⟩)

include M in
/-- The pure formula for the hierarchy graph is exact on every actual
ordinal. The key identity uses internal powers but actual ambient rank. -/
theorem realize_hierarchyAt {n : ℕ} (θ f : Fin n) (ρ : Fin n → GroundType C)
    (hθ : (ρ θ).val.IsOrdinal) :
    realize GroundMem (hierarchyAt θ f) ρ ↔ Exact C (ρ θ) (ρ f) := by
  simp only [hierarchyAt, throughAt, Axioms.realize_all, Axioms.realize_imp, Axioms.realize_equiv,
    Axioms.realize_disj, realize_pairMemAt C M, ground_realize_pairAt C M, realize_subsetAt C,
    realize]
  let A := ρ θ
  let F := ρ f
  change ((∀ a : GroundType C, Through C A a → ∃ r : GroundType C, ZFSet.pair a.val r.val∈F.val) ∧
    (∀ p : GroundType C, p.val∈F.val → ∃ a r : GroundType C,
      Through C A a ∧ p.val=ZFSet.pair a.val r.val) ∧
    (∀ a r : GroundType C, ZFSet.pair a.val r.val∈F.val → ∀ x : GroundType C,
      x.val∈r.val ↔ ∃ b s : GroundType C, b.val∈a.val ∧ ZFSet.pair b.val s.val∈F.val ∧
        x.val⊆s.val)) ↔ Exact C A F
  constructor
  · rintro ⟨htot,hparts,hrec⟩
    have hv (a : ZFSet.{u}) : ∀ (ag : a∈C.ground),
        Through C A ⟨a,ag⟩ → ∀ r : GroundType C,
        ZFSet.pair a r.val∈F.val → Stage C ⟨a,ag⟩ r := by
      induction a using ZFSet.mem_wf.induction with
      | h a ih =>
        intro ag ha r hr x
        let ac : GroundType C := ⟨a,ag⟩
        rw [lt_rank_iff_ordinal_below C (thru_ord C hθ ha)]
        constructor
        · intro hx
          obtain ⟨b,s,hb,hp,hs⟩ := (hrec ac r hr x).mp hx
          have hB : Through C A b := .inl (thru_down C hθ ha hb)
          exact ⟨b,hb,(stage_subset C (ih b.val hb b.property hB s hp)).mp hs⟩
        · rintro ⟨b,hb,hx⟩
          have hB : Through C A b := .inl (thru_down C hθ ha hb)
          obtain ⟨s,hs⟩ := htot b hB
          exact (hrec ac r hr x).mpr ⟨b,s,hb,hs,
            (stage_subset C (ih b.val hb b.property hB s hs)).mpr hx⟩
    refine ⟨htot,?_⟩
    intro p hp
    obtain ⟨a,r,ha,he⟩ := hparts ⟨p,C.transitive hp F.property⟩ hp
    exact ⟨a,r,ha,hv a.val a.property ha r (he ▸ hp),he⟩
  · intro h
    refine ⟨h.total,?_,?_⟩
    · intro p hp
      obtain ⟨a,r,ha,_,he⟩ := h.entries _ hp
      exact ⟨a,r,ha,he⟩
    · intro a r hp x
      obtain ⟨ha,hr⟩ := exact_value C h hp
      rw [hr x,lt_rank_iff_ordinal_below C (thru_ord C hθ ha)]
      constructor
      · rintro ⟨b,hb,hl⟩
        obtain ⟨s,hs⟩ := h.total b (.inl (thru_down C hθ ha hb))
        exact ⟨b,s,hb,hs,(stage_subset C (exact_value C h hs).2).mpr hl⟩
      · rintro ⟨b,s,hb,hs,hsub⟩
        exact ⟨b,hb,(stage_subset C (exact_value C h hs).2).mp hsub⟩


def graphOut : Formula 2 := hierarchyAt 1 0

def powerOut : Formula 2 :=
  .ex (.ex (.and (hierarchyAt 3 1) (.and (pairMemAt 1 3 0) (powersetAt 2 0))))

private def InternalPower (x p : GroundType C) : Prop :=
  ∀ y : GroundType C, y.val∈p.val ↔ y.val⊆x.val

private def FromPower (a p : GroundType C) : Prop :=
  ∃ f v : GroundType C, Exact C a f ∧ ZFSet.pair a.val v.val∈f.val ∧ InternalPower C v p

include M in
private theorem realize_powerOut (a p : GroundType C) (ha : a.val.IsOrdinal) :
    realize GroundMem powerOut (extend p (extend a Fin.elim0)) ↔ FromPower C a p := by
  simp only [powerOut, FromPower, realize, realize_pairMemAt C M, realize_powersetAt C]
  exact exists_congr (fun f => exists_congr fun v =>
    (realize_hierarchyAt C M 3 1 (extend v (extend f (extend p (extend a Fin.elim0)))) ha).and Iff.rfl)

private theorem power_unique {a p q : GroundType C}
    (hp : InternalPower C a p) (hq : InternalPower C a q) : p=q := by
  apply Subtype.ext
  apply ZFSet.ext
  intro x
  exact ⟨fun hx => (hq ⟨x,C.transitive hx p.property⟩).mpr ((hp _).mp hx),
    fun hx => (hp ⟨x,C.transitive hx q.property⟩).mpr ((hq _).mp hx)⟩

include M in
private theorem collect (B : GroundType C) (φ : Formula 2)
    (R : GroundType C → GroundType C → Prop)
    (hr : ∀ a b, a.val∈B.val → (realize GroundMem φ (extend b (extend a Fin.elim0)) ↔ R a b))
    (hs : ∀ a : GroundType C, a.val∈B.val → ∃ b, R a b ∧ ∀ b', R a b' → b'=b) :
    ∃ Y : GroundType C, ∀ z : GroundType C, z.val∈Y.val ↔
      ∃ a : GroundType C, a.val∈B.val ∧ R a z := by
  obtain ⟨Y,hY,hmem⟩ := replace_ground_range C M B φ Fin.elim0 (by
    intro a ha
    obtain ⟨b,hb,huniq⟩ := hs a ha
    exact ⟨b,(hr a b ha).mpr hb,fun b' hb' => huniq b' ((hr a b' ha).mp hb')⟩)
  exact ⟨⟨Y,hY⟩,fun z => (hmem z).trans (exists_congr fun a =>
    and_congr_right (hr a z))⟩

include M in
private theorem insert_ground {a T : ZFSet.{u}} (ha : a∈C.ground) (hT : T∈C.ground) :
    insert a T∈C.ground := by
  have hh := sUnion_ground C M (pair_ground C M (singleton_ground C M ha) hT)
  convert hh using 1
  exact ZFSet.ext (fun _ => by simp [ZFSet.mem_insert_iff,ZFSet.mem_singleton])

include M in
/-- The complete hierarchy graph through the actual ordinal α is coded by
an actual set in the model. Recursion collects internally definable
graphs and internally computed powers, rather than arbitrary sequences. -/
theorem exists_hierarchy_graph (α : GroundType C) (hα : α.val.IsOrdinal) :
    ∃ f : GroundType C, Exact C α f := by
  have H (a : ZFSet.{u}) : ∀ ha : a∈C.ground, a.IsOrdinal →
      ∃ f : GroundType C, Exact C ⟨a,ha⟩ f := by
    induction a using ZFSet.mem_wf.induction with
    | h a ih =>
      intro hag ha
      let α : GroundType C := ⟨a,hag⟩
      obtain ⟨Gs,hGs⟩ := collect C M α graphOut (Exact C)
        (fun b g hb => realize_hierarchyAt C M 1 0 (extend g (extend b Fin.elim0)) (ha.mem hb)) (by
          intro b hb
          obtain ⟨f,hf⟩ := ih b.val hb b.property (ha.mem hb)
          exact ⟨f,hf,fun g hg => exact_unique C hg hf⟩)
      obtain ⟨Ps,hPs⟩ := collect C M α powerOut (FromPower C)
        (fun b p hb => realize_powerOut C M b p (ha.mem hb)) (by
          intro b hb
          obtain ⟨f,hf⟩ := ih b.val hb b.property (ha.mem hb)
          obtain ⟨v,hv⟩ := hf.total b (.inr rfl)
          obtain ⟨p,hpg,hp⟩ := internal_power_ground C M v.property
          let pc : GroundType C := ⟨p,hpg⟩
          have hp' : InternalPower C v pc := fun x => (hp x.val).trans (and_iff_right x.property)
          refine ⟨pc,⟨f,v,hf,hv,hp'⟩,?_⟩
          rintro q ⟨g,w,hg,hw,hq⟩
          have he := stage_unique C (exact_value C hf hv).2 (exact_value C hg hw).2
          subst w
          exact power_unique C hq hp')
      let v : GroundType C := ⟨ZFSet.sUnion Ps.val,sUnion_ground C M Ps.property⟩
      have hstage : Stage C α v := by
        intro x
        change x.val∈ZFSet.sUnion Ps.val ↔ x.val.rank<a.rank
        rw [ZFSet.mem_sUnion,lt_rank_iff_ordinal_below C (a:=α) ha]
        constructor
        · rintro ⟨p,hp,hxp⟩
          let pc : GroundType C := ⟨p,C.transitive hp Ps.property⟩
          obtain ⟨b,hb,f,y,hf,hy,hPow⟩ := (hPs pc).mp hp
          exact ⟨b,hb,(stage_subset C (exact_value C hf hy).2).mp ((hPow x).mp hxp)⟩
        · rintro ⟨b,hb,hxb⟩
          obtain ⟨f,hf⟩ := ih b.val hb b.property (ha.mem hb)
          obtain ⟨y,hy⟩ := hf.total b (.inr rfl)
          obtain ⟨p,hpg,hp⟩ := internal_power_ground C M y.property
          let pc : GroundType C := ⟨p,hpg⟩
          have hp' : InternalPower C y pc := fun z => (hp z.val).trans (and_iff_right z.property)
          exact ⟨p,(hPs pc).mpr ⟨b,hb,f,y,hf,hy,hp'⟩,
            (hp' x).mpr ((stage_subset C (exact_value C hf hy).2).mpr hxb)⟩
      let G : GroundType C := ⟨insert (ZFSet.pair a v.val) (ZFSet.sUnion Gs.val),
        insert_ground C M (rawPair_ground C M hag v.property) (sUnion_ground C M Gs.property)⟩
      refine ⟨G,⟨?_,?_⟩⟩
      · intro b hb
        by_cases he : b=α
        · subst b
          exact ⟨v,ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
        · rcases hb with hb|hb
          · obtain ⟨f,hf⟩ := ih b.val hb b.property (ha.mem hb)
            obtain ⟨y,hy⟩ := hf.total b (.inr rfl)
            exact ⟨y,ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_sUnion.mpr
              ⟨f.val,(hGs f).mpr ⟨b,hb,hf⟩,hy⟩))⟩
          · exact (he hb).elim
      · intro p hp
        change p∈insert (ZFSet.pair a v.val) (ZFSet.sUnion Gs.val) at hp
        rcases ZFSet.mem_insert_iff.mp hp with hp|hp
        · exact ⟨α,v,.inr rfl,hstage,hp⟩
        · obtain ⟨f,hf,hpf⟩ := ZFSet.mem_sUnion.mp hp
          obtain ⟨b,hb,hExact⟩ := (hGs ⟨f,C.transitive hf Gs.property⟩).mp hf
          obtain ⟨c,y,hc,hs,hp⟩ := hExact.entries _ hpf
          exact ⟨c,y,.inl (by
            rcases hc with hc|rfl
            · exact ha.isTransitive.mem_trans hc hb
            · exact hb),hs,hp⟩
  exact H α.val α.property hα

include M in
theorem exists_hierarchy_stage (α : GroundType C) (hα : α.val.IsOrdinal) :
    ∃ v : GroundType C, Stage C α v := by
  obtain ⟨f,hf⟩ := exists_hierarchy_graph C M α hα
  obtain ⟨v,hv⟩ := hf.total α (.inr rfl)
  exact ⟨v,(exact_value C hf hv).2⟩

include M in
/-- The successor rank domain: if κ is an actual ground ordinal then the
rank≤κ part of the ground is an actual set of that same ground. -/
theorem exists_succ_rank_domain (κ : Ordinal.{u}) (hκ : κ.toZFSet∈C.ground) :
    ∃ d : GroundType C, ∀ x : GroundType C, x.val∈d.val ↔ x.val.rank < Order.succ κ := by
  have hg : (Order.succ κ).toZFSet∈C.ground := by
    rw [Order.succ_eq_add_one, Ordinal.toZFSet_add_one]
    exact insert_ground C M hκ hκ
  obtain ⟨d,hd⟩ := exists_hierarchy_stage C M ⟨_,hg⟩ (ZFSet.isOrdinal_toZFSet _)
  refine ⟨d,fun x => ?_⟩
  simpa only [Ordinal.rank_toZFSet] using hd x


open UniformSupportChoice.ActualNameBridge

/-- On the evaluated symmetric model, discharge the `dom`/ `rankSpec`
premises directly from actual W's ZF and admission of the endpoint κ.
The characterization is valid even for ambient comparison sets. -/
theorem rank_domain_of_modelOfZF {G : Type v} [Group G] [MulAction G P]
    (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (hZF : ZFSyntax.WModelOfZF (WMem (V:=V) (S:=acceptable H) (F:=F)))
    (κ : Ordinal.{u}) (hκ : InW V (acceptable H) F κ.toZFSet) :
    ∃ dom : WType V (acceptable H) F,
      dom.val.IsTransitive ∧
      ∀ x : ZFSet.{u}, x∈dom.val ↔ InW V (acceptable H) F x ∧ x.rank < Order.succ κ := by
  let C := evaluatedSetCarrier V H F
  obtain ⟨d,hd⟩ := exists_succ_rank_domain C hZF κ hκ
  let dom : WType V (acceptable H) F := d
  have hd' (x : ZFSet.{u}) : x∈dom.val ↔ InW V (acceptable H) F x ∧ x.rank < Order.succ κ := by
    constructor
    · intro hx
      have h := KYGroundModel.transitive dom.property hx
      exact ⟨h,(hd ⟨x,h⟩).mp hx⟩
    · rintro ⟨h,hr⟩
      exact (hd ⟨x,h⟩).mpr hr
  refine ⟨dom,?_,hd'⟩
  intro x hx y hy
  have hx' := (hd' x).mp hx
  exact (hd' y).mpr ⟨KYGroundModel.transitive hx'.1 hy,
    (ZFSet.rank_lt_of_mem hy).trans hx'.2⟩

#print axioms KYGroundModel.InternalHierarchy.realize_hierarchyAt
#print axioms KYGroundModel.InternalHierarchy.exists_hierarchy_graph
#print axioms KYGroundModel.InternalHierarchy.exists_hierarchy_stage
#print axioms KYGroundModel.InternalHierarchy.exists_succ_rank_domain
#print axioms KYGroundModel.InternalHierarchy.rank_domain_of_modelOfZF

end KYGroundModel.InternalHierarchy

