import KYGroundOrbitReplacement
import KYOrdinalAdmission

/-! Set-coded rank certificates and their absoluteness for a transitive ground.
The existence proof below uses only first-order ground Replacement instances. -/

namespace KYGroundModel.GroundRank

open GroundDischarge GroundHS GroundOrbit KaragilaYuan.InternalLos
open scoped Classical
universe u v

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def transAt {n : ℕ} (d : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 d.succ)
    (Axioms.all (Axioms.imp (.mem 0 1) (.mem 0 d.succ.succ))))

def leastTransAt {n : ℕ} (x d : Fin n) : Formula n :=
  .and (.mem x d) (.and (transAt d)
    (Axioms.all (Axioms.imp (.and (.mem x.succ 0) (transAt 0))
      (Axioms.all (Axioms.imp (.mem 0 d.succ.succ) (.mem 0 1))))))

def rootExact (x d : GroundType C) : Prop :=
  x.val ∈ d.val ∧ d.val.IsTransitive ∧
    ∀ e : GroundType C, x.val ∈ e.val → e.val.IsTransitive → d.val ⊆ e.val

theorem realize_transAt {n : ℕ} (d : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (transAt d) ρ ↔ (ρ d).val.IsTransitive := by
  simp only [transAt, Axioms.realize_all, Axioms.realize_imp, realize]
  change (∀ a : GroundType C, a.val ∈ (ρ d).val →
    ∀ b : GroundType C, b.val ∈ a.val → b.val ∈ (ρ d).val) ↔ _
  refine ⟨fun h a ha b hb => ?_, fun h a ha b hb => h a.val ha hb⟩
  have hag := C.transitive ha (ρ d).property
  exact h ⟨a,hag⟩ ha ⟨b,C.transitive hb hag⟩ hb

theorem realize_leastTransAt {n : ℕ} (x d : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (leastTransAt x d) ρ ↔ rootExact C (ρ x) (ρ d) := by
  simp only [leastTransAt, realize, Axioms.realize_all, Axioms.realize_imp,
    realize_transAt C, rootExact]
  change ((ρ x).val ∈ (ρ d).val ∧ (ρ d).val.IsTransitive ∧
    ∀ e : GroundType C, (ρ x).val ∈ e.val ∧ e.val.IsTransitive →
      ∀ a : GroundType C, a.val ∈ (ρ d).val → a.val ∈ e.val) ↔ _
  refine ⟨?_, ?_⟩
  · rintro ⟨hx,ht,hm⟩
    exact ⟨hx,ht,fun e he he' a ha => hm e ⟨he,he'⟩ ⟨a,C.transitive ha (ρ d).property⟩ ha⟩
  · rintro ⟨hx,ht,hm⟩
    exact ⟨hx,ht,fun e he _ ha => hm e he.1 he.2 ha⟩

/-- No ambient rank symbol occurs in the pure membership certificate formula.
The first two clauses say the graph has exactly the indicated domain; the
third says each value is the union of the successors of the input's
members' values. Functionality is derived, not postulated. -/
def graphAt {n : ℕ} (d f : Fin n) : Formula n :=
  .and (Axioms.all (Axioms.imp (.mem 0 d.succ) (.ex (pairMemAt f.succ.succ 1 0))))
    (.and (Axioms.all (Axioms.imp (.mem 0 f.succ)
      (.ex (.ex (.and (.mem 1 d.succ.succ.succ) (pairAt 2 1 0))))))
    (Axioms.all (Axioms.all (Axioms.imp (pairMemAt f.succ.succ 1 0)
      (Axioms.all (Axioms.equiv (.mem 0 1)
        (.ex (.ex (.and (.mem 1 4) (.and (pairMemAt f.succ.succ.succ.succ.succ 1 0)
          (Axioms.disj (.mem 2 0) (.eq 2 0))))))))))))

/-- The actual ambient rank graph on the set-coded domain. -/
def graphExact (d f : ZFSet.{u}) : Prop :=
  ∀ p : ZFSet.{u}, p ∈ f ↔ ∃ a ∈ d, p = ZFSet.pair a a.rank.toZFSet

private theorem pair_right_in_ground {a b f : ZFSet.{u}} (hf : f ∈ C.ground)
    (hp : ZFSet.pair a b ∈ f) : b ∈ C.ground :=
  C.transitive (ZFSet.mem_pair.mpr (.inr rfl))
    (C.transitive (ZFSet.mem_pair.mpr (.inr rfl) :
      ({a,b} : ZFSet.{u}) ∈ ZFSet.pair a b) (C.transitive hp hf))

private theorem mem_rankCode_iff {t a : ZFSet.{u}} :
    t ∈ a.rank.toZFSet ↔ ∃ b ∈ a, t ∈ b.rank.toZFSet ∨ t = b.rank.toZFSet := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    obtain ⟨b, hb, hib⟩ := ZFSet.lt_rank_iff.mp hi
    rcases lt_or_eq_of_le hib with hh|hh
    · exact ⟨b,hb,.inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr hh)⟩
    · exact ⟨b,hb,.inr (congrArg Ordinal.toZFSet hh)⟩
  · rintro ⟨b,hb,h|h⟩
    · obtain ⟨i, hi, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hi.trans (ZFSet.rank_lt_of_mem hb))
    · rw [h]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ZFSet.rank_lt_of_mem hb)

include M in
theorem realize_graphAt {n : ℕ} (d f : Fin n) (ρ : Fin n → GroundType C)
    (ht : (ρ d).val.IsTransitive) :
    realize GroundMem (graphAt d f) ρ ↔ graphExact (ρ d).val (ρ f).val := by
  simp only [graphAt, Axioms.realize_all, Axioms.realize_imp, Axioms.realize_equiv,
    Axioms.realize_disj, realize_pairMemAt C M, ground_realize_pairAt C M, realize]
  let D := (ρ d).val
  let F := (ρ f).val
  change ((∀ a : GroundType C, a.val∈D → ∃ r : GroundType C, ZFSet.pair a.val r.val∈F) ∧
    (∀ p : GroundType C, p.val∈F → ∃ a r : GroundType C,
      a.val∈D ∧ p.val=ZFSet.pair a.val r.val) ∧
    (∀ a r : GroundType C, ZFSet.pair a.val r.val∈F → ∀ t : GroundType C,
      t.val∈r.val ↔ ∃ b s : GroundType C, b.val∈a.val ∧ ZFSet.pair b.val s.val∈F ∧
        (t.val∈s.val ∨ t=s))) ↔ graphExact D F
  have hFg : F ∈ C.ground := (ρ f).property
  have hDg : D ∈ C.ground := (ρ d).property
  constructor
  · rintro ⟨htot, hparts, hrec⟩
    have hrank (a : ZFSet.{u}) (ha : a∈D) (r : ZFSet.{u})
        (hf : ZFSet.pair a r∈F) : r = a.rank.toZFSet := by
      induction a using ZFSet.mem_wf.induction generalizing r with
      | h a ih =>
        let ac : GroundType C := ⟨a,C.transitive ha hDg⟩
        let rc : GroundType C := ⟨r,pair_right_in_ground C hFg hf⟩
        apply ZFSet.ext
        intro t
        rw [mem_rankCode_iff]
        constructor
        · intro htr
          obtain ⟨b,s,hb,hs,hm⟩ := (hrec ac rc hf ⟨t,C.transitive htr rc.property⟩).mp htr
          have he := ih b.val hb (ht.mem_trans hb ha) s.val hs
          exact ⟨b.val,hb,hm.imp (fun h => he ▸ h)
            (fun h => (congrArg Subtype.val h).trans he)⟩
        · rintro ⟨b,hb,hh⟩
          have hbD := ht.mem_trans hb ha
          let bc : GroundType C := ⟨b,C.transitive hbD hDg⟩
          obtain ⟨s,hs⟩ := htot bc hbD
          have he := ih b hb hbD s.val hs
          have h' : t∈s.val ∨ t=s.val := hh.imp (fun h => he.symm ▸ h) (fun h => h.trans he.symm)
          have htg : t∈C.ground := h'.elim
            (fun h => C.transitive h s.property) (fun h => h.symm ▸ s.property)
          exact (hrec ac rc hf ⟨t,htg⟩).mpr
            ⟨bc,s,hb,hs,h'.imp id Subtype.ext⟩
    intro p
    constructor
    · intro hp
      obtain ⟨a,r,ha,hr⟩ := hparts ⟨p,C.transitive hp hFg⟩ hp
      exact ⟨a.val,ha,hr.trans (congrArg (ZFSet.pair a.val) (hrank a.val ha r.val (hr ▸ hp)))⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨r,hr⟩ := htot ⟨a,C.transitive ha hDg⟩ ha
      exact (hrank a ha r.val hr) ▸ hr
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      have hp := (h _).mpr ⟨a.val,ha,rfl⟩
      exact ⟨⟨_,pair_right_in_ground C hFg hp⟩,hp⟩
    · intro p hp
      obtain ⟨a,ha,he⟩ := (h p.val).mp hp
      exact ⟨⟨a,C.transitive ha hDg⟩,⟨_,pair_right_in_ground C hFg (he ▸ hp)⟩,ha,he⟩
    · intro a r har t
      have hvalue {b s : ZFSet.{u}} (hbs : ZFSet.pair b s∈F) : s = b.rank.toZFSet := by
        obtain ⟨w,_,hw⟩ := (h _).mp hbs
        obtain ⟨rfl,he⟩ := ZFSet.pair_injective hw
        exact he
      rw [hvalue har, mem_rankCode_iff]
      constructor
      · rintro ⟨b,hb,hh⟩
        obtain ⟨w,hw,he⟩ := (h _).mp har
        have he' := (ZFSet.pair_injective he).1
        have hbD := ht.mem_trans hb (he'.symm ▸ hw)
        have hp := (h _).mpr ⟨b,hbD,rfl⟩
        exact ⟨⟨b,C.transitive hbD hDg⟩,⟨_,pair_right_in_ground C hFg hp⟩,hb,hp,
          hh.imp id Subtype.ext⟩
      · rintro ⟨b,s,hb,hs,hts⟩
        have he := hvalue hs
        exact ⟨b.val,hb,hts.imp (fun h' => he ▸ h')
          (fun h' => (congrArg Subtype.val h').trans he)⟩


def rootOut : Formula 2 := leastTransAt 1 0

def graphOut : Formula 2 := .ex (.and (leastTransAt 2 0) (graphAt 0 1))

def succRankOut : Formula 2 :=
  .ex (.ex (.ex (.and (leastTransAt 4 2) (.and (graphAt 2 1)
    (.and (pairMemAt 1 4 0) (Axioms.all (Axioms.equiv (.mem 0 4)
      (Axioms.disj (.mem 0 1) (.eq 0 1)))))))))

private theorem rootExact_unique {x d e : GroundType C}
    (hd : rootExact C x d) (he : rootExact C x e) : d = e :=
  Subtype.ext (ZFSet.ext (fun _ => ⟨fun h => hd.2.2 e he.1 he.2.1 h,fun h => he.2.2 d hd.1 hd.2.1 h⟩))

private theorem exact_unique {d f g : ZFSet.{u}} (hf : graphExact d f) (hg : graphExact d g) :
    f = g := ZFSet.ext fun p => (hf p).trans (hg p).symm

private theorem rootOut_realize (x d : GroundType C) :
    realize GroundMem rootOut (extend d (extend x Fin.elim0)) ↔ rootExact C x d :=
  realize_leastTransAt C 1 0 _

include M in
private theorem graphOut_realize (x f : GroundType C) :
    realize GroundMem graphOut (extend f (extend x Fin.elim0)) ↔
      ∃ d : GroundType C, rootExact C x d ∧ graphExact d.val f.val := by
  simp only [graphOut, realize, realize_leastTransAt C]
  apply exists_congr
  intro d
  exact and_congr_right fun hd => realize_graphAt C M 0 1 _ hd.2.1

include M in
private theorem insert_self_ground {r : ZFSet.{u}} (hr : r∈C.ground) :
    insert r r ∈ C.ground := by
  have h := sUnion_ground C M (pair_ground C M hr (singleton_ground C M hr))
  convert h using 1
  apply ZFSet.ext
  intro t
  rw [ZFSet.mem_insert_iff, ZFSet.mem_sUnion]
  constructor
  · rintro (he|ht)
    · exact ⟨{r},ZFSet.mem_pair.mpr (.inr rfl),ZFSet.mem_singleton.mpr he⟩
    · exact ⟨r,ZFSet.mem_pair.mpr (.inl rfl),ht⟩
  · rintro ⟨b,hb,ht⟩
    rcases ZFSet.mem_pair.mp hb with rfl|rfl
    · exact .inr ht
    · exact .inl (ZFSet.mem_singleton.mp ht)

include M in
private theorem succRankOut_realize (x s : GroundType C) :
    realize GroundMem succRankOut (extend s (extend x Fin.elim0)) ↔
      ∃ d f : GroundType C, rootExact C x d ∧ graphExact d.val f.val ∧
        s.val = insert x.val.rank.toZFSet x.val.rank.toZFSet := by
  simp only [succRankOut, realize, realize_leastTransAt C, realize_pairMemAt C M,
    Axioms.realize_all, Axioms.realize_equiv, Axioms.realize_disj]
  constructor
  · rintro ⟨d,f,r,hd,hf,hr,hs⟩
    have hf' := (realize_graphAt C M 2 1 (extend r (extend f (extend d
      (extend s (extend x Fin.elim0))))) hd.2.1).mp hf
    obtain ⟨a,_,ha⟩ := hf' _ |>.mp hr
    obtain ⟨rfl,he⟩ := ZFSet.pair_injective ha
    refine ⟨d,f,hd,hf',?_⟩
    change r.val = x.val.rank.toZFSet at he
    rw [← he]
    apply ZFSet.ext
    intro t
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro ht
      exact ((hs ⟨t,C.transitive ht s.property⟩).mp ht).elim Or.inr
        (fun eq => .inl (congrArg Subtype.val eq))
    · rintro (rfl|ht)
      · exact (hs r).mpr (.inr rfl)
      · exact (hs ⟨t,C.transitive ht r.property⟩).mpr (.inl ht)
  · rintro ⟨d,f,hd,hf,hs⟩
    have hr := (hf _).mpr ⟨x.val,hd.1,rfl⟩
    let r : GroundType C := ⟨_,pair_right_in_ground C f.property hr⟩
    refine ⟨d,f,r,hd,(realize_graphAt C M 2 1 _ hd.2.1).mpr hf,hr,?_⟩
    intro t
    change t.val∈s.val ↔ t.val∈r.val ∨ t=r
    change s.val = insert r.val r.val at hs
    rw [hs,ZFSet.mem_insert_iff]
    exact (or_comm.trans (or_congr Iff.rfl ⟨Subtype.ext,congrArg Subtype.val⟩))

include M in
/-- Replacement for a fixed parameter-free binary pure membership formula,
returned as an exact ambient membership characterization. -/
private theorem collect (x : GroundType C)
    (φ : Formula 2) (R : GroundType C → GroundType C → Prop)
    (hφ : ∀ y z, realize GroundMem φ (extend z (extend y Fin.elim0)) ↔ R y z)
    (hs : ∀ y : GroundType C, y.val ∈ x.val → ∃ z, R y z ∧ ∀ w, R y w → w=z) :
    ∃ s : GroundType C, ∀ z : GroundType C, z.val∈s.val ↔
      ∃ y : GroundType C, y.val∈x.val ∧ R y z := by
  obtain ⟨s,hsg,hm⟩ := replace_ground_range C M x φ Fin.elim0 (by
    intro y hy
    obtain ⟨z,hz,hu⟩ := hs y hy
    exact ⟨z,(hφ y z).mpr hz,fun w hw => hu w ((hφ y w).mp hw)⟩)
  exact ⟨⟨s,hsg⟩,fun z => (hm z).trans (exists_congr fun y =>
    and_congr_right' (hφ y z))⟩

include M in
/-- Internal Replacement and Union give the actual least among the ground
transitive sets containing x as an element. The induction is ambient
well-founded membership, but every collected family is internally defined. -/
theorem exists_least_ground_transitive (x : GroundType C) :
    ∃ d : GroundType C, rootExact C x d := by
  have H (a : ZFSet.{u}) : ∀ ha : a∈C.ground, ∃ d : GroundType C, rootExact C ⟨a,ha⟩ d := by
    induction a using ZFSet.mem_wf.induction with
    | h a ih =>
      intro ha
      let x : GroundType C := ⟨a,ha⟩
      obtain ⟨B,hB⟩ := collect C M x rootOut (rootExact C) (rootOut_realize C) (by
        intro y hy
        obtain ⟨d,hd⟩ := ih y.val hy y.property
        exact ⟨d,hd,fun e he => rootExact_unique C he hd⟩)
      let T : ZFSet.{u} := ZFSet.sUnion B.val
      have Tg := sUnion_ground C M B.property
      let D : GroundType C := ⟨insert a T,?_⟩
      · refine ⟨D,ZFSet.mem_insert_iff.mpr (.inl rfl),?_,?_⟩
        · intro b hb c hc
          change b∈insert a T at hb
          change c∈insert a T
          apply ZFSet.mem_insert_iff.mpr
          right
          rcases ZFSet.mem_insert_iff.mp hb with rfl|hb
          · obtain ⟨d,hd⟩ := ih c hc (C.transitive hc ha)
            exact ZFSet.mem_sUnion.mpr ⟨d.val,(hB d).mpr
              ⟨⟨c,C.transitive hc ha⟩,hc,hd⟩,hd.1⟩
          · obtain ⟨d,hd,hb'⟩ := ZFSet.mem_sUnion.mp hb
            obtain ⟨y,_,hy⟩ := (hB ⟨d,C.transitive hd B.property⟩).mp hd
            exact ZFSet.mem_sUnion.mpr ⟨d,hd,hy.2.1.mem_trans hc hb'⟩
        · intro e he ht b hb
          change b∈insert a T at hb
          rcases ZFSet.mem_insert_iff.mp hb with rfl|hb
          · exact he
          · obtain ⟨d,hd,hb'⟩ := ZFSet.mem_sUnion.mp hb
            obtain ⟨y,hy,hroot⟩ := (hB ⟨d,C.transitive hd B.property⟩).mp hd
            exact hroot.2.2 e (ht.mem_trans hy he) ht hb'
      · have h := sUnion_ground C M (pair_ground C M (singleton_ground C M ha) Tg)
        convert h using 1
        apply ZFSet.ext
        intro b
        change b∈insert a (ZFSet.sUnion B.val) ↔ _
        simp [ZFSet.mem_sUnion, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  exact H x.val x.property


include M in
private theorem insert_ground {a T : ZFSet.{u}} (ha : a∈C.ground) (hT : T∈C.ground) :
    insert a T ∈ C.ground := by
  have h := sUnion_ground C M (pair_ground C M (singleton_ground C M ha) hT)
  convert h using 1
  apply ZFSet.ext
  intro b
  simp [ZFSet.mem_insert_iff, ZFSet.mem_singleton]

include M in
private theorem mem_least_ground_transitive (x d : GroundType C) (hd : rootExact C x d)
    (z : ZFSet.{u}) : z∈d.val ↔ z=x.val ∨
      ∃ y e : GroundType C, y.val∈x.val ∧ rootExact C y e ∧ z∈e.val := by
  obtain ⟨B,hB⟩ := collect C M x rootOut (rootExact C) (rootOut_realize C) (by
    intro y _
    obtain ⟨e,he⟩ := exists_least_ground_transitive C M y
    exact ⟨e,he,fun e' he' => rootExact_unique C he' he⟩)
  let T := ZFSet.sUnion B.val
  let D : GroundType C := ⟨insert x.val T,
    insert_ground C M x.property (sUnion_ground C M B.property)⟩
  have hxD : x.val∈D.val := ZFSet.mem_insert_iff.mpr (.inl rfl)
  have hDT : D.val.IsTransitive := by
    intro b hb c hc
    change b∈insert x.val T at hb
    change c∈insert x.val T
    apply ZFSet.mem_insert_iff.mpr
    right
    rcases ZFSet.mem_insert_iff.mp hb with h|hb
    · rw [h] at hc
      let y : GroundType C := ⟨c,C.transitive hc x.property⟩
      obtain ⟨e,he⟩ := exists_least_ground_transitive C M y
      exact ZFSet.mem_sUnion.mpr ⟨e.val,(hB e).mpr ⟨y,hc,he⟩,he.1⟩
    · obtain ⟨e,he,hb'⟩ := ZFSet.mem_sUnion.mp hb
      obtain ⟨y,_,hroot⟩ := (hB ⟨e,C.transitive he B.property⟩).mp he
      exact ZFSet.mem_sUnion.mpr ⟨e,he,hroot.2.1.mem_trans hc hb'⟩
  constructor
  · intro hz
    have h := hd.2.2 D hxD hDT hz
    change z∈insert x.val T at h
    rcases ZFSet.mem_insert_iff.mp h with h|h
    · exact .inl h
    · obtain ⟨e,he,hze⟩ := ZFSet.mem_sUnion.mp h
      let G : GroundType C := ⟨e,C.transitive he B.property⟩
      obtain ⟨y,hy,hroot⟩ := (hB G).mp he
      exact .inr ⟨y,G,hy,hroot,hze⟩
  · rintro (rfl|⟨y,e,hy,he,hze⟩)
    · exact hd.1
    · exact he.2.2 d (hd.2.1.mem_trans hy hd.1) hd.2.1 hze

include M in
/-- Well-founded recursion building the actual ground rank graph, using
two fixed pure Replacement instances to collect child graphs and child
successor-ordinal codes. No ground closure under arbitrary external
functions or sequences is needed. -/
theorem exists_ground_rank_graph (x : GroundType C) :
    ∃ d f : GroundType C, rootExact C x d ∧ graphExact d.val f.val := by
  have H (a : ZFSet.{u}) : ∀ ha : a∈C.ground,
      ∃ d f : GroundType C, rootExact C ⟨a,ha⟩ d ∧ graphExact d.val f.val := by
    induction a using ZFSet.mem_wf.induction with
    | h a ih =>
      intro ha
      let x : GroundType C := ⟨a,ha⟩
      obtain ⟨d,hd⟩ := exists_least_ground_transitive C M x
      obtain ⟨F,hF⟩ := collect C M x graphOut
        (fun y f => ∃ e : GroundType C, rootExact C y e ∧ graphExact e.val f.val)
        (graphOut_realize C M) (by
          intro y hy
          obtain ⟨e,f,he,hf⟩ := ih y.val hy y.property
          refine ⟨f,⟨e,he,hf⟩,?_⟩
          rintro g ⟨e',he',hg⟩
          have heq := rootExact_unique C he' he
          subst e'
          exact Subtype.ext (exact_unique hg hf))
      obtain ⟨S,hS⟩ := collect C M x succRankOut
        (fun y s => ∃ e f : GroundType C, rootExact C y e ∧ graphExact e.val f.val ∧
          s.val = insert y.val.rank.toZFSet y.val.rank.toZFSet)
        (succRankOut_realize C M) (by
          intro y hy
          obtain ⟨e,f,he,hf⟩ := ih y.val hy y.property
          have hpair := (hf _).mpr ⟨y.val,he.1,rfl⟩
          have hr := pair_right_in_ground C f.property hpair
          let s : GroundType C := ⟨_,insert_self_ground C M hr⟩
          refine ⟨s,⟨e,f,he,hf,rfl⟩,?_⟩
          rintro g ⟨_,_,_,_,hg⟩
          exact Subtype.ext hg)
      have hr : ZFSet.sUnion S.val = a.rank.toZFSet := by
        apply ZFSet.ext
        intro t
        rw [ZFSet.mem_sUnion, mem_rankCode_iff]
        constructor
        · rintro ⟨s,hs,ht⟩
          obtain ⟨b,hb,_,_,_,_,he⟩ := (hS ⟨s,C.transitive hs S.property⟩).mp hs
          change s = insert b.val.rank.toZFSet b.val.rank.toZFSet at he
          rw [he,ZFSet.mem_insert_iff] at ht
          exact ⟨b.val,hb,ht.elim Or.inr Or.inl⟩
        · rintro ⟨b,hb,ht⟩
          let y : GroundType C := ⟨b,C.transitive hb ha⟩
          obtain ⟨e,f,he,hf⟩ := ih b hb y.property
          have hpair := (hf _).mpr ⟨b,he.1,rfl⟩
          have hbg := pair_right_in_ground C f.property hpair
          let s : GroundType C := ⟨_,insert_self_ground C M hbg⟩
          exact ⟨s.val,(hS s).mpr ⟨y,hb,e,f,he,hf,rfl⟩,
            ZFSet.mem_insert_iff.mpr (ht.elim Or.inr Or.inl)⟩
      have hrg : a.rank.toZFSet∈C.ground := hr ▸ sUnion_ground C M S.property
      let f : GroundType C := ⟨insert (ZFSet.pair a a.rank.toZFSet) (ZFSet.sUnion F.val),
        insert_ground C M (rawPair_ground C M ha hrg) (sUnion_ground C M F.property)⟩
      refine ⟨d,f,hd,?_⟩
      intro p
      change p∈insert (ZFSet.pair a a.rank.toZFSet) (ZFSet.sUnion F.val) ↔ _
      rw [ZFSet.mem_insert_iff, ZFSet.mem_sUnion]
      constructor
      · rintro (rfl|⟨g,hg,hpg⟩)
        · exact ⟨a,hd.1,rfl⟩
        · obtain ⟨y,hy,e,he,hgr⟩ := (hF ⟨g,C.transitive hg F.property⟩).mp hg
          obtain ⟨b,hbe,hpb⟩ := (hgr p).mp hpg
          exact ⟨b,(mem_least_ground_transitive C M x d hd b).mpr (.inr ⟨y,e,hy,he,hbe⟩),hpb⟩
      · rintro ⟨b,hbd,rfl⟩
        rcases (mem_least_ground_transitive C M x d hd b).mp hbd with h|⟨y,e,hy,he,hbe⟩
        · exact .inl (congrArg (fun z : ZFSet.{u} => ZFSet.pair z z.rank.toZFSet) h)
        · obtain ⟨e',g,he',hg⟩ := ih y.val hy y.property
          have hd' := rootExact_unique C he' he
          subst e'
          exact .inr ⟨g.val,(hF g).mpr ⟨y,hy,e,he,hg⟩,(hg _).mpr ⟨b,hbe,rfl⟩⟩
  exact H x.val x.property

include M in
/-- The rank-code premise in KYOrdinalAdmission follows from the first-order
ZF axiom/schema assumptions of the actual transitive ground. -/
theorem rankGround_of_groundZF : ∀ a ∈ C.ground, a.rank.toZFSet ∈ C.ground := by
  intro a ha
  obtain ⟨d,f,hd,hf⟩ := exists_ground_rank_graph C M ⟨a,ha⟩
  exact pair_right_in_ground C f.property ((hf _).mpr ⟨a,hd.1,rfl⟩)

include M in
/-- Exact ordinal admission, with the ground-rank assumption discharged. -/
theorem ordinal_in_ground_of_groundZF {G : Type v} [Group G] [MulAction G P]
    (S : Set (Subgroup G)) (F : Set P) (a : ZFSet.{u})
    (ha : InW C.arena S F a) (ho : a.IsOrdinal) : a ∈ C.ground :=
  ordinal_in_ground C (rankGround_of_groundZF C M) S F a ha ho

include M in
/-- Check-name admission for symmetric-model ordinals after obtaining their
actual membership in the ground. The ground check-code obligation itself
remains separate. -/
theorem admit_check_of_W_ordinal_of_groundZF {G : Type v} [Group G] [MulAction G P]
    (top : P) (checkGround : ∀ a ∈ C.ground, C.arena.admits (KYForcingNames.Name.check top a))
    (S : Set (Subgroup G)) (F : Set P) (a : ZFSet.{u})
    (ha : InW C.arena S F a) (ho : a.IsOrdinal) :
    C.arena.admits (KYForcingNames.Name.check top a) :=
  admit_check_of_W_ordinal C top (rankGround_of_groundZF C M) checkGround S F a ha ho

#print axioms KYGroundModel.GroundRank.admit_check_of_W_ordinal_of_groundZF
#print axioms KYGroundModel.GroundRank.realize_graphAt
#print axioms KYGroundModel.GroundRank.exists_least_ground_transitive
#print axioms KYGroundModel.GroundRank.exists_ground_rank_graph
#print axioms KYGroundModel.GroundRank.rankGround_of_groundZF
#print axioms KYGroundModel.GroundRank.ordinal_in_ground_of_groundZF

end KYGroundModel.GroundRank

