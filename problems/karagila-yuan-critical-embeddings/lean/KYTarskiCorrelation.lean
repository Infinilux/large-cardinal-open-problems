import KYTarskiAssignmentBook

/-! Correlation of actual ground `ω → D` and `ω → N` assignments along
an admitted Kuratowski embedding graph.  The table is formed by internal
Separation, with a pure formula and no assumed environment enumeration. -/

namespace KYGroundModel.TarskiCorrelation

open GroundDischarge GroundHS GroundOrbit CriticalSentenceParts UltrapowerSentence
  TarskiSyntax TarskiAssignment KaragilaYuan.InternalLos
open scoped Classical
universe u
noncomputable section

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

/-- The two graph lookups at each numeral must give an edge of g. -/
def matchAt {n} (Ω D N g r s : Fin n) : Formula n :=
  boundedAll Ω
    (boundedEx D.succ
      (boundedEx N.succ.succ
        (.and (pairMemAt r.succ.succ.succ 2 1)
          (.and (pairMemAt s.succ.succ.succ 2 0) (pairMemAt g.succ.succ.succ 1 0)))))

def Matches (Ω D N g r s : GroundType C) : Prop :=
  ∀ i : GroundType C, i.val∈Ω.val →
    ∃ x : GroundType C, x.val∈D.val ∧ ∃ y : GroundType C, y.val∈N.val ∧
      ZFSet.pair i.val x.val ∈ r.val ∧ ZFSet.pair i.val y.val ∈ s.val ∧
        ZFSet.pair x.val y.val ∈ g.val

include M in
theorem realize_matchAt {n} (Ω D N g r s : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (matchAt Ω D N g r s) ρ ↔
      Matches C (ρ Ω) (ρ D) (ρ N) (ρ g) (ρ r) (ρ s) := by
  simp only [matchAt,Matches,realize_boundedAll C,realize_boundedEx C,realize,
    realize_pairMemAt C M]
  rfl

def corrEntryAt {n} (q Ω D N E F g : Fin n) : Formula n :=
  boundedEx E (boundedEx F.succ
    (.and (pairAt q.succ.succ 1 0)
      (matchAt Ω.succ.succ D.succ.succ N.succ.succ g.succ.succ 1 0)))

def CorrEntry (Ω D N E F g : GroundType C) (q : ZFSet.{u}) : Prop :=
  ∃ r : GroundType C, r.val∈E.val ∧ ∃ s : GroundType C, s.val∈F.val ∧
    q=ZFSet.pair r.val s.val ∧ Matches C Ω D N g r s

include M in
theorem realize_corrEntryAt {n} (q Ω D N E F g : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (corrEntryAt q Ω D N E F g) ρ ↔
      CorrEntry C (ρ Ω) (ρ D) (ρ N) (ρ E) (ρ F) (ρ g) (ρ q).val := by
  simp only [corrEntryAt,CorrEntry,realize_boundedEx C,realize,ground_realize_pairAt C M,
    realize_matchAt C M]
  rfl

/-- Full equality with the correlation table; no extra elements are allowed. -/
def correlationAt {n} (R Ω D N E F g : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 R.succ)
    (corrEntryAt 0 Ω.succ D.succ N.succ E.succ F.succ g.succ))

def IsCorrelation (R Ω D N E F g : GroundType C) : Prop :=
  ∀ q : GroundType C, q.val ∈ R.val ↔ CorrEntry C Ω D N E F g q.val

include M in
theorem realize_correlationAt {n} (R Ω D N E F g : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (correlationAt R Ω D N E F g) ρ ↔
      IsCorrelation C (ρ R) (ρ Ω) (ρ D) (ρ N) (ρ E) (ρ F) (ρ g) := by
  simp only [correlationAt,IsCorrelation,Axioms.realize_all,Axioms.realize_equiv,
    realize_corrEntryAt C M,realize]
  rfl

include M in
theorem exists_correlation (Ω D N E F g : GroundType C) :
    ∃ R : GroundType C, IsCorrelation C R Ω D N E F g := by
  let ρ : Fin 6 → GroundType C := ![Ω,D,N,E,F,g]
  obtain ⟨R,hR⟩ := form_separated_table C M (prod_ground C M E.property F.property)
    (CorrEntry C Ω D N E F g)
    ⟨6,corrEntryAt 0 1 2 3 4 5 6,ρ,fun q _ =>
      (realize_corrEntryAt C M 0 1 2 3 4 5 6 (extend q ρ)).symm⟩ (by
      rintro q ⟨r,hr,s,hs,rfl,_⟩
      exact ZFSet.pair_mem_prod.mpr ⟨hr,hs⟩)
  exact ⟨R,fun q => hR q.val⟩

variable {D N E F g R : GroundType C}
variable (hE : IsPool C (omegaObj C M) D E) (hF : IsPool C (omegaObj C M) N F)

/-- Extract the exact two graph values at each numeral. -/
theorem matches_iff_get (r : Env C E) (s : Env C F) :
    Matches C (omegaObj C M) D N g r.val s.val ↔
      ∀ n, ZFSet.pair (get C M hE r n).val.val (get C M hF s n).val.val ∈ g.val := by
  constructor
  · intro h n
    obtain ⟨x,_,y,_,hx,hy,hg⟩ := h (atom C M n) (naturalCode_mem_omega n)
    change ZFSet.pair (naturalCode n) x.val ∈ r.val.val at hx
    change ZFSet.pair (naturalCode n) y.val ∈ s.val.val at hy
    rw [(get_iff_pair C M hE r n x).mp hx,(get_iff_pair C M hF s n y).mp hy] at hg
    exact hg
  · intro h i hi
    obtain ⟨n,hn⟩ := exists_naturalCode hi
    exact ⟨(get C M hE r n).val,(get C M hE r n).property,
      (get C M hF s n).val,(get C M hF s n).property,
      hn ▸ get_pair C M hE r n,hn ▸ get_pair C M hF s n,h n⟩

theorem correlated_iff_get (hR : IsCorrelation C R (omegaObj C M) D N E F g)
    (r : Env C E) (s : Env C F) :
    TarskiCertificate.Pair C R r.val s.val ↔
      ∀ n, ZFSet.pair (get C M hE r n).val.val (get C M hF s n).val.val ∈ g.val := by
  let q : GroundType C := ⟨_,rawPair_ground C M r.val.property s.val.property⟩
  change q.val ∈ R.val ↔ _
  rw [hR q,← matches_iff_get C M hE hF]
  constructor
  · rintro ⟨r',_,s',_,h,hm⟩
    obtain ⟨hr,hs⟩ := ZFSet.pair_injective h
    exact (Subtype.ext hr : r.val=r').symm ▸ (Subtype.ext hs : s.val=s').symm ▸ hm
  · exact fun h => ⟨r.val,r.property,s.val,s.property,rfl,h⟩

/-- A constant admitted assignment graph is the actual Cartesian product
of the canonical ω and the singleton of its value. -/
def constant (a : Value C D) : Env C E := by
  let Ω := omegaObj C M
  let r : GroundType C := ⟨ZFSet.prod Ω.val {a.val.val},
    prod_ground C M Ω.property (singleton_ground C M a.val.property)⟩
  have hr : GraphFunction r.val Ω.val D.val := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact ⟨a.val.val,a.property,ZFSet.pair_mem_prod.mpr ⟨hi,ZFSet.mem_singleton.mpr rfl⟩⟩
    · intro p hp
      obtain ⟨i,hi,x,hx,h⟩ := ZFSet.mem_prod.mp hp
      exact ⟨i,hi,x,(ZFSet.mem_singleton.mp hx).symm ▸ a.property,h⟩
    · intro i x y hx hy
      exact (ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hx).2).trans
        (ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hy).2).symm
  exact ⟨r,(hE r).mpr hr⟩

theorem get_constant (a : Value C D) (n : ℕ) :
    get C M hE (constant C M hE a) n = a := by
  apply Subtype.ext
  symm
  exact (get_iff_pair C M hE _ n a.val).mp
    (ZFSet.pair_mem_prod.mpr ⟨naturalCode_mem_omega n,ZFSet.mem_singleton.mpr rfl⟩)

theorem constant_correlated (hR : IsCorrelation C R (omegaObj C M) D N E F g)
    (a : Value C D) (b : Value C N)
    (hab : ZFSet.pair a.val.val b.val.val ∈ g.val) :
    TarskiCertificate.Pair C R (constant C M hE a).val (constant C M hF b).val := by
  apply (correlated_iff_get C M hE hF hR _ _).mpr
  intro n
  simpa only [get_constant C M] using hab

theorem push_correlated (hR : IsCorrelation C R (omegaObj C M) D N E F g)
    (r : Env C E) (s : Env C F) (a : Value C D) (b : Value C N)
    (hrs : TarskiCertificate.Pair C R r.val s.val)
    (hab : ZFSet.pair a.val.val b.val.val ∈ g.val) :
    TarskiCertificate.Pair C R (push C M hE a r).val (push C M hF b s).val := by
  have hr := (prepend_iff_get C M hE r (push C M hE a r) a).mp
    ((push_spec C M hE a r _).mpr rfl)
  have hs := (prepend_iff_get C M hF s (push C M hF b s) b).mp
    ((push_spec C M hF b s _).mpr rfl)
  apply (correlated_iff_get C M hE hF hR _ _).mpr
  intro n
  cases n with
  | zero => simpa only [hr.1,hs.1] using hab
  | succ n => simpa only [hr.2 n,hs.2 n] using (correlated_iff_get C M hE hF hR r s).mp hrs n

/-- Complete all finite tuples, by prepending paired values to a paired
constant ground assignment.  This is the precise cover input of the
unbounded Tarski-comparison theorem. -/
theorem covers_finite (hR : IsCorrelation C R (omegaObj C M) D N E F g)
    (e : Value C D → Value C N)
    (edges : ∀ a, ZFSet.pair a.val.val (e a).val.val∈g.val)
    (a₀ : Value C D) :
    ∀ {n} (ρ : Fin n → Value C D), ∃ r : Env C E, ∃ s : Env C F,
      TarskiCertificate.Pair C R r.val s.val ∧
        (∀ i, get C M hE r i.val=ρ i) ∧ (∀ i, get C M hF s i.val=e (ρ i)) := by
  intro n
  induction n with
  | zero =>
    intro ρ
    exact ⟨constant C M hE a₀,constant C M hF (e a₀),
      constant_correlated C M hE hF hR a₀ (e a₀) (edges a₀),
      fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    intro ρ
    obtain ⟨r,s,hrs,hr,hs⟩ := ih (fun i => ρ i.succ)
    let r' := push C M hE (ρ 0) r
    let s' := push C M hF (e (ρ 0)) s
    have hr' := (prepend_iff_get C M hE r r' (ρ 0)).mp
      ((push_spec C M hE (ρ 0) r r').mpr rfl)
    have hs' := (prepend_iff_get C M hF s s' (e (ρ 0))).mp
      ((push_spec C M hF (e (ρ 0)) s s').mpr rfl)
    refine ⟨r',s',push_correlated C M hE hF hR r s (ρ 0) (e (ρ 0)) hrs (edges (ρ 0)),?_,?_⟩
    · exact Fin.cases hr'.1 (fun i => (hr'.2 i.val).trans (hr i))
    · exact Fin.cases hs'.1 (fun i => (hs'.2 i.val).trans (hs i))

#print axioms exists_correlation
#print axioms correlated_iff_get
#print axioms covers_finite

end
end KYGroundModel.TarskiCorrelation
