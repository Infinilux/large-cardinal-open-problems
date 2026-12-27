import KYGroundRank
import KYInternalCriticalPoint

/-! Pure graph, rank-domain, critical movement and countable-closure
predicates for internal set-sized embeddings. Elementarity is checked
separately by the full Tarski certificate, not a finite scheme. -/

namespace KYGroundModel.CriticalSentenceParts

open GroundDischarge GroundHS GroundRank KaragilaYuan.InternalLos
open GroundOrbit (relabel realize_relabel)
open scoped Classical
universe u

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def arrowAt {n : ℕ} (g a b : Fin n) : Formula n :=
  .and
    (Axioms.all (Axioms.imp (.mem 0 a.succ) (.ex (.and (.mem 0 b.succ.succ)
      (pairMemAt g.succ.succ 1 0)))))
    (.and (Axioms.all (Axioms.imp (.mem 0 g.succ) (.ex (.ex
      (.and (.mem 1 a.succ.succ.succ) (.and (.mem 0 b.succ.succ.succ) (pairAt 2 1 0)))))))
      (Axioms.all (Axioms.all (Axioms.all
        (Axioms.imp (.and (pairMemAt g.succ.succ.succ 2 1) (pairMemAt g.succ.succ.succ 2 0))
          (.eq 1 0))))))

structure GraphFunction (g a b : ZFSet.{u}) : Prop where
  total : ∀ x ∈ a, ∃ y ∈ b, ZFSet.pair x y∈g
  entries : ∀ p ∈ g, ∃ x ∈ a, ∃ y ∈ b, p=ZFSet.pair x y
  single : ∀ x y z, ZFSet.pair x y∈g → ZFSet.pair x z∈g → y=z

include M in
theorem realize_arrowAt {n : ℕ} (g a b : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (arrowAt g a b) ρ ↔ GraphFunction (ρ g).val (ρ a).val (ρ b).val := by
  simp only [arrowAt,realize,Axioms.realize_all,Axioms.realize_imp,
    realize_pairMemAt C M,ground_realize_pairAt C M]
  let A := ρ a
  let B := ρ b
  let G := ρ g
  change ((∀ x : GroundType C, x.val∈A.val → ∃ y : GroundType C, y.val∈B.val ∧
    ZFSet.pair x.val y.val∈G.val) ∧
    (∀ p : GroundType C, p.val∈G.val → ∃ x y : GroundType C,
      x.val∈A.val ∧ y.val∈B.val ∧ p.val=ZFSet.pair x.val y.val) ∧
    (∀ x y z : GroundType C, (ZFSet.pair x.val y.val∈G.val ∧ ZFSet.pair x.val z.val∈G.val) →
      y=z)) ↔ _
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := h₁ ⟨x,C.transitive hx A.property⟩ hx
      exact ⟨y.val,hy,hxy⟩
    · intro p hp
      obtain ⟨x,y,hx,hy,he⟩ := h₂ ⟨p,C.transitive hp G.property⟩ hp
      exact ⟨x.val,hx,y.val,hy,he⟩
    · intro x y z hxy hxz
      obtain ⟨hx,hy⟩ := pair_components_ground C G.property hxy
      obtain ⟨_,hz⟩ := pair_components_ground C G.property hxz
      exact congrArg Subtype.val (h₃ ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨hxy,hxz⟩)
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := h.total x.val hx
      exact ⟨⟨y,C.transitive hy B.property⟩,hy,hxy⟩
    · intro p hp
      obtain ⟨x,hx,y,hy,he⟩ := h.entries p.val hp
      exact ⟨⟨x,C.transitive hx A.property⟩,⟨y,C.transitive hy B.property⟩,hx,hy,he⟩
    · intro x y z hh
      exact Subtype.ext (h.single x.val y.val z.val hh.1 hh.2)

/-- Quantifies over the model's sequence graphs, not arbitrary external
sequences. The first parameter is the admitted omega object. -/
def countablyClosedAt {n : ℕ} (ω N : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (arrowAt 0 ω.succ N.succ) (.mem 0 N.succ))

include M in
theorem realize_countablyClosedAt {n : ℕ} (ω N : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (countablyClosedAt ω N) ρ ↔
      ∀ f : GroundType C, GraphFunction f.val (ρ ω).val (ρ N).val → f.val∈(ρ N).val := by
  simp only [countablyClosedAt,Axioms.realize_all,Axioms.realize_imp,realize_arrowAt C M,realize]
  rfl

def rankValueAt {n : ℕ} (x r : Fin n) : Formula n :=
  .ex (.ex (.and (leastTransAt x.succ.succ 1) (.and (graphAt 1 0)
    (pairMemAt 0 x.succ.succ r.succ.succ))))

include M in
theorem realize_rankValueAt {n : ℕ} (x r : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (rankValueAt x r) ρ ↔ (ρ r).val=(ρ x).val.rank.toZFSet := by
  simp only [rankValueAt,realize,realize_leastTransAt C,realize_pairMemAt C M]
  constructor
  · rintro ⟨d,f,hd,hf,hp⟩
    have hg := (realize_graphAt C M 1 0 (extend f (extend d ρ)) hd.2.1).mp hf
    obtain ⟨a,_,he⟩ := (hg _).mp hp
    obtain ⟨hxa,hr⟩ := ZFSet.pair_injective he
    change (ρ x).val=a at hxa
    exact hr.trans (congrArg (fun z : ZFSet.{u} => z.rank.toZFSet) hxa.symm)
  · intro he
    obtain ⟨d,f,hd,hf⟩ := exists_ground_rank_graph C M (ρ x)
    refine ⟨d,f,hd,(realize_graphAt C M 1 0 (extend f (extend d ρ)) hd.2.1).mpr hf,?_⟩
    exact (hf _).mpr ⟨(ρ x).val,hd.1,congrArg (ZFSet.pair (ρ x).val) he⟩

def rankDomainAt {n : ℕ} (a κ : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 a.succ) (.ex (.and (rankValueAt 1 0)
    (Axioms.disj (.mem 0 κ.succ.succ) (.eq 0 κ.succ.succ)))))

include M in
theorem realize_rankDomainAt {n : ℕ} (a κ : Fin n) (ρ : Fin n → GroundType C)
    (hκ : (ρ κ).val.IsOrdinal) :
    realize GroundMem (rankDomainAt a κ) ρ ↔
      ∀ x : GroundType C, x.val∈(ρ a).val ↔ x.val.rank≤(ρ κ).val.rank := by
  simp only [rankDomainAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,realize,
    realize_rankValueAt C M]
  have h (x : GroundType C) :
      (∃ r : GroundType C, r.val=x.val.rank.toZFSet ∧ (r.val∈(ρ κ).val ∨ r=ρ κ)) ↔
        x.val.rank≤(ρ κ).val.rank := by
    constructor
    · rintro ⟨r,hr,hlo|he⟩
      · have hlo' : x.val.rank.toZFSet ∈ (ρ κ).val.rank.toZFSet := by
          rw [hκ.toZFSet_rank_eq,←hr]
          exact hlo
        exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hlo').le
      · have he' : x.val.rank.toZFSet=(ρ κ).val.rank.toZFSet := hr.symm.trans
          ((congrArg Subtype.val he).trans hκ.toZFSet_rank_eq.symm)
        exact (Ordinal.toZFSet_injective he').le
    · intro hx
      have hg := rankGround_of_groundZF C M x.val x.property
      let r : GroundType C := ⟨x.val.rank.toZFSet,hg⟩
      rcases lt_or_eq_of_le hx with hl|he
      · exact ⟨r,rfl,.inl (hκ.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hl)⟩
      · exact ⟨r,rfl,.inr (Subtype.ext ((congrArg Ordinal.toZFSet he).trans hκ.toZFSet_rank_eq))⟩
  exact forall_congr' (fun x => iff_congr Iff.rfl (h x))


def ordinalAt {n : ℕ} (a : Fin n) : Formula n :=
  relabel (fun _ : Fin 1 => a) vonNeumannOneFormula

theorem realize_ordinalAt {n : ℕ} (a : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (ordinalAt a) ρ ↔ (ρ a).val.IsOrdinal := by
  rw [ordinalAt,realize_relabel]
  change realize GroundMem vonNeumannOneFormula (fun _ => ρ a) ↔ _
  rw [realize_vonNeumannOne]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro y hy z hz
      exact h₁ ⟨y,C.transitive hy (ρ a).property⟩
        ⟨z,C.transitive hz (C.transitive hy (ρ a).property)⟩ hy hz
    · intro z y x hzy hyx hxa
      have hx := C.transitive hxa (ρ a).property
      have hy := C.transitive hyx hx
      exact h₂ ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,C.transitive hzy hy⟩ hxa hyx hzy
  · intro h
    exact ⟨fun y z hy hz => h.isTransitive.mem_trans hz hy,
      fun x y z hx hy hz => h.mem_trans' hz hy hx⟩

def criticalMovementAt {n : ℕ} (κ g : Fin n) : Formula n :=
  .and (Axioms.all (Axioms.imp (.mem 0 κ.succ) (pairMemAt g.succ 0 0)))
    (.ex (.and (ordinalAt 0) (.and (.mem κ.succ 0) (pairMemAt g.succ κ.succ 0))))

include M in
theorem realize_criticalMovementAt {n : ℕ} (κ g : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (criticalMovementAt κ g) ρ ↔
      (∀ x∈(ρ κ).val, ZFSet.pair x x∈(ρ g).val) ∧
      ∃ η : GroundType C, η.val.IsOrdinal ∧ (ρ κ).val∈η.val ∧
        ZFSet.pair (ρ κ).val η.val∈(ρ g).val := by
  simp only [criticalMovementAt,realize,Axioms.realize_all,Axioms.realize_imp,
    realize_pairMemAt C M,realize_ordinalAt C]
  change ((∀ x : GroundType C, x.val∈(ρ κ).val → ZFSet.pair x.val x.val∈(ρ g).val) ∧ _) ↔ _
  exact and_congr_left' ⟨fun h _ hx => h ⟨_,C.transitive hx (ρ κ).property⟩ hx,
    fun h x hx => h x.val hx⟩

/-- The exact non-elementarity-free kernel of the unwanted target
embedding predicate. No satisfaction condition is smuggled into it. -/
def rankCriticalClosedKernel {n : ℕ} (κ d N g ω : Fin n) : Formula n :=
  .and (ordinalAt κ) (.and (rankDomainAt d κ) (.and (transAt N)
    (.and (arrowAt g d N) (.and (criticalMovementAt κ g) (countablyClosedAt ω N)))))

include M in
theorem realize_rankCriticalClosedKernel {n : ℕ} (κ d N g ω : Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (rankCriticalClosedKernel κ d N g ω) ρ ↔
      (ρ κ).val.IsOrdinal ∧
      (∀ x : GroundType C, x.val∈(ρ d).val ↔ x.val.rank ≤ (ρ κ).val.rank) ∧
      (ρ N).val.IsTransitive ∧ GraphFunction (ρ g).val (ρ d).val (ρ N).val ∧
      (∀ x∈(ρ κ).val, ZFSet.pair x x∈(ρ g).val) ∧
      (∃ η : GroundType C, η.val.IsOrdinal ∧ (ρ κ).val∈η.val ∧
        ZFSet.pair (ρ κ).val η.val∈(ρ g).val) ∧
      (∀ f : GroundType C, GraphFunction f.val (ρ ω).val (ρ N).val → f.val∈(ρ N).val) := by
  simp only [rankCriticalClosedKernel,realize,realize_ordinalAt C,realize_transAt C,
    realize_arrowAt C M,realize_criticalMovementAt C M,realize_countablyClosedAt C M]
  exact and_congr_right (fun ho => (realize_rankDomainAt C M d κ ρ ho).and
    (and_congr_right' (and_congr_right' and_assoc)))


def emptyAt {n : ℕ} (x : Fin n) : Formula n :=
  Axioms.all (.not (.mem 0 x.succ))

def succAt {n : ℕ} (x y : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 y.succ) (Axioms.disj (.eq 0 x.succ) (.mem 0 x.succ)))

def inductiveAt {n : ℕ} (a : Fin n) : Formula n :=
  .and (.ex (.and (.mem 0 a.succ) (emptyAt 0)))
    (Axioms.all (Axioms.imp (.mem 0 a.succ)
      (.ex (.and (.mem 0 a.succ.succ) (succAt 1 0)))))

def InductiveSet (a : ZFSet.{u}) : Prop :=
  (∅ : ZFSet.{u})∈a ∧ ∀ x∈a, insert x x∈a

theorem realize_emptyAt {n : ℕ} (a : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (emptyAt a) ρ ↔ (ρ a).val=∅ := by
  simp only [emptyAt,Axioms.realize_all,realize]
  change (∀ x : GroundType C, x.val∉(ρ a).val) ↔ _
  exact ⟨fun h => (ZFSet.eq_empty _).mpr fun x hx => h ⟨x,C.transitive hx (ρ a).property⟩ hx,
    fun h x hx => ZFSet.notMem_empty x.val (h ▸ hx)⟩

theorem realize_succAt {n : ℕ} (a b : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (succAt a b) ρ ↔ (ρ b).val=insert (ρ a).val (ρ a).val := by
  simp only [succAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,realize]
  change (∀ x : GroundType C, x.val∈(ρ b).val ↔ x=ρ a ∨ x.val∈(ρ a).val) ↔ _
  constructor
  · intro h
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hx
      exact ((h ⟨x,C.transitive hx (ρ b).property⟩).mp hx).imp (congrArg Subtype.val) id
    · rintro (rfl|hx)
      · exact (h (ρ a)).mpr (.inl rfl)
      · exact (h ⟨x,C.transitive hx (ρ a).property⟩).mpr (.inr hx)
  · intro h x
    rw [h,ZFSet.mem_insert_iff]
    exact or_congr ⟨Subtype.ext,congrArg Subtype.val⟩ Iff.rfl

theorem realize_inductiveAt {n : ℕ} (a : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (inductiveAt a) ρ ↔ InductiveSet (ρ a).val := by
  simp only [inductiveAt,realize,Axioms.realize_all,Axioms.realize_imp,
    realize_emptyAt C,realize_succAt C]
  change ((∃ e : GroundType C, e.val∈(ρ a).val ∧ e.val=∅) ∧
    (∀ x : GroundType C, x.val∈(ρ a).val → ∃ y : GroundType C,
      y.val∈(ρ a).val ∧ y.val=insert x.val x.val)) ↔ _
  constructor
  · rintro ⟨⟨e,he,he'⟩,h⟩
    refine ⟨he' ▸ he,fun x hx => ?_⟩
    obtain ⟨y,hy,hy'⟩ := h ⟨x,C.transitive hx (ρ a).property⟩ hx
    exact hy' ▸ hy
  · rintro ⟨h₀,h⟩
    exact ⟨⟨⟨∅,C.transitive h₀ (ρ a).property⟩,h₀,rfl⟩,fun x hx =>
      ⟨⟨_,C.transitive (h x.val hx) (ρ a).property⟩,h x.val hx,rfl⟩⟩

private theorem natCode_mem_inductive {a : ZFSet.{u}} (ha : InductiveSet a) (n : ℕ) :
    (n : Ordinal.{u}).toZFSet ∈ a := by
  induction n with
  | zero => simpa using ha.1
  | succ n ih =>
    rw [Nat.cast_succ,Ordinal.toZFSet_add_one]
    exact ha.2 _ ih

def subsetAt {n : ℕ} (a b : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 a.succ) (.mem 0 b.succ))

theorem realize_subsetAt {n : ℕ} (a b : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (subsetAt a b) ρ ↔ (ρ a).val⊆(ρ b).val := by
  simp only [subsetAt,realize,Axioms.realize_all,Axioms.realize_imp]
  change (∀ x : GroundType C, x.val∈(ρ a).val → x.val∈(ρ b).val) ↔ _
  exact ⟨fun h x hx => h ⟨x,C.transitive hx (ρ a).property⟩ hx,fun h _ hx => h hx⟩

def omegaAt {n : ℕ} (a : Fin n) : Formula n :=
  .and (inductiveAt a) (Axioms.all (Axioms.imp (inductiveAt 0) (subsetAt a.succ 0)))

include M in
/-- In an actual transitive ZF ground the least inductive set's pure
definition picks out the literal natural-number ordinal. -/
theorem actual_omega_ground : (Ordinal.omega0.{u}).toZFSet∈C.ground := by
  have h := M _ .infinity
  change ∃ a : GroundType C, realize GroundMem (inductiveAt 0)
    (KaragilaYuan.InternalLos.extend a Axioms.emptyEnv) at h
  obtain ⟨a,ha⟩ := h
  have hi : InductiveSet a.val :=
    (realize_inductiveAt C 0 (KaragilaYuan.InternalLos.extend a Axioms.emptyEnv)).mp ha
  have hout : ∀ n : ℕ, (n : Ordinal.{u}) < a.val.rank := fun n => by
    have h' := ZFSet.rank_lt_of_mem (natCode_mem_inductive hi n)
    simpa only [Ordinal.rank_toZFSet] using h'
  have hle : Ordinal.omega0.{u} ≤ a.val.rank :=
    le_of_forall_lt (fun o ho => by
      obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ho
      exact hout n)
  have hrg := rankGround_of_groundZF C M a.val a.property
  rcases lt_or_eq_of_le hle with hl|he
  · exact C.transitive (Ordinal.toZFSet_mem_toZFSet_iff.mpr hl) hrg
  · exact (congrArg Ordinal.toZFSet he).symm ▸ hrg

private theorem omega_inductive : InductiveSet (Ordinal.omega0.{u}).toZFSet := by
  refine ⟨?_,?_⟩
  · simpa using (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0.{u} 0))
  · intro x hx
    obtain ⟨o,ho,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ho
    rw [← Ordinal.toZFSet_add_one,Ordinal.toZFSet_mem_toZFSet_iff]
    simpa only [Nat.cast_succ] using (Ordinal.natCast_lt_omega0.{u} (n+1))

include M in
theorem realize_omegaAt {n : ℕ} (a : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (omegaAt a) ρ ↔ (ρ a).val=(Ordinal.omega0.{u}).toZFSet := by
  simp only [omegaAt,realize,Axioms.realize_all,Axioms.realize_imp,
    realize_inductiveAt C,realize_subsetAt C]
  let Ω : GroundType C := ⟨_,actual_omega_ground C M⟩
  have ho (b : ZFSet.{u}) (hb : InductiveSet b) : Ω.val⊆b := by
    intro x hx
    obtain ⟨o,ho,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ho
    exact natCode_mem_inductive hb n
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ZFSet.ext fun _ => ⟨fun h => h₂ Ω omega_inductive h,fun h => ho _ h₁ h⟩
  · intro he
    refine ⟨he.symm ▸ omega_inductive,fun b hb x hx => ho b.val hb ?_⟩
    change x∈(Ordinal.omega0.{u}).toZFSet
    rwa [← he]

#print axioms KYGroundModel.CriticalSentenceParts.realize_omegaAt
#print axioms KYGroundModel.CriticalSentenceParts.realize_arrowAt
#print axioms KYGroundModel.CriticalSentenceParts.realize_rankValueAt
#print axioms KYGroundModel.CriticalSentenceParts.realize_rankCriticalClosedKernel

end KYGroundModel.CriticalSentenceParts

