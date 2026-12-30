import KYPortableCohenSwap
import KYSyntacticInitialNoninjection

set_option Elab.async false
set_option maxHeartbeats 3100000

/-! Internal cardinal freshness for the literal Cohen coordinates.
Selecting the least injection code for each projected row/column is
a pure Separation operation in the arbitrary source model. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen

open InternalLos InternalZF
open KYGroundModel ZFSyntax GroundHS GroundDischarge
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Projects (column : Bool) (a t x : A) : Prop :=
  ∃ n i d b, t=tuple R M a n i d b ∧ x=(if column then d else i)

def projectsAt {k} (column : Bool) (a t x : Fin k) : Formula k :=
  let up (i : Fin k) := i.succ.succ.succ.succ
  .ex (.ex (.ex (.ex ((PriorEastonConditions.tupleAt (up t) (up a) 3 2 1 0).and
    (Formula.eq (up x) (if column then 1 else 2))))))

theorem realize_projectsAt {k} (column : Bool) (a t x : Fin k) (ρ : Fin k → A) :
    realize R (projectsAt column a t x) ρ ↔ Projects R M column (ρ a) (ρ t) (ρ x) := by
  cases column <;> simp only [projectsAt,Projects,realize,realize_tupleAt R M,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem projects_functional {column : Bool} {a t x y : A} (hx : Projects R M column a t x)
    (hy : Projects R M column a t y) : x=y := by
  obtain ⟨n,i,d,b,ex,hx⟩ := hx
  obtain ⟨n',i',d',b',ey,hy⟩ := hy
  obtain ⟨_,_,ei,ed,_⟩ := tuple_inj R M (ex.symm.trans ey)
  exact hx.trans (by rw [ei,ed,←hy])

def Hit (column : Bool) (a D F x y : A) : Prop :=
  ∃ t, R t D ∧ ordEdge R M F t y ∧ Projects R M column a t x

def hitAt {k} (column : Bool) (a D F x y : Fin k) : Formula k :=
  .ex ((Formula.mem 0 D.succ).and ((pairMemAt F.succ 0 y.succ).and
    (projectsAt column a.succ 0 x.succ)))

theorem realize_hitAt {k} (column : Bool) (a D F x y : Fin k) (ρ : Fin k → A) :
    realize R (hitAt column a D F x y) ρ ↔ Hit R M column (ρ a) (ρ D) (ρ F) (ρ x) (ρ y) := by
  simp only [hitAt,Hit,ordEdge,realize,realize_pairMemAt_any R M,realize_projectsAt R M]
  rfl

def LeastHit (column : Bool) (a D F x y : A) : Prop :=
  Hit R M column a D F x y ∧ ∀ z, R z y → ¬ Hit R M column a D F x z

def leastHitAt {k} (column : Bool) (a D F x y : Fin k) : Formula k :=
  (hitAt column a D F x y).and (Axioms.all (Axioms.imp (Formula.mem 0 y.succ)
    (.not (hitAt column a.succ D.succ F.succ x.succ 0))))

theorem realize_leastHitAt {k} (column : Bool) (a D F x y : Fin k) (ρ : Fin k → A) :
    realize R (leastHitAt column a D F x y) ρ ↔ LeastHit R M column (ρ a) (ρ D) (ρ F) (ρ x) (ρ y) := by
  simp only [leastHitAt,LeastHit,Axioms.realize_all,Axioms.realize_imp,realize,realize_hitAt R M]
  rfl

theorem injection_of_projected_rows (column : Bool) {a D F β B : A}
    (hβ : CodedOrdinal R β) (hF : CodedInjection R M D β F)
    (onto : ∀ x, R x B → ∃ t, R t D ∧ Projects R M column a t x) :
    ∃ J, CodedInjection R M B β J := by
  let P x y := LeastHit R M column a D F x y
  let φ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and (leastHitAt column 3 4 5 1 0)))
  have hφ : Def R (fun z => ∃ x y, z=pair R M x y ∧ P x y) :=
    ⟨3,φ,![a,D,F],fun z => by simp only [φ,P,realize,realize_pairAt_any R M,realize_leastHitAt R M]; rfl⟩
  obtain ⟨J,hJ,hEntries⟩ := owned_graph_trace R M B β P hφ
  refine ⟨J,CodedInjection.of_trace R M hJ hEntries ?_ ?_ ?_⟩
  · intro x hx
    let φ' : Def R (Hit R M column a D F x) :=
      ⟨4,hitAt column 1 2 3 4 0,![a,D,F,x],
        fun y => realize_hitAt R M column 1 2 3 4 0 (extend y ![a,D,F,x])⟩
    let N := InternalZF.sep R M β φ'
    have data (y : A) : R y N ↔ R y β ∧ Hit R M column a D F x y := mem_sep R M β φ' y
    obtain ⟨t,ht,hProj⟩ := onto x hx
    obtain ⟨y,hy,he⟩ := hF.total t ht
    obtain ⟨z,hz,hmin⟩ := (Axioms.realize_axFoundation R).mp (M _ .foundation) N
      ⟨y,(data y).mpr ⟨hy,t,ht,he,hProj⟩⟩
    obtain ⟨hzβ,hHit⟩ := (data z).mp hz
    exact ⟨z,hzβ,hHit,fun u hu hU => hmin u hu ((data u).mpr ⟨hβ.1 u z hu hzβ,hU⟩)⟩
  · intro x y z _ hy hz hY hZ
    rcases hβ.2 y z hy hz with e|h|h
    · exact e
    · exact (hZ.2 y h hY.1).elim
    · exact (hY.2 z h hZ.1).elim
  · intro x y z _ _ _ hx hy
    obtain ⟨t,_,ht,hp⟩ := hx.1
    obtain ⟨u,_,hu,hq⟩ := hy.1
    have eq := hF.one t u z ht hu
    exact projects_functional R M hp (eq.symm ▸ hq)

theorem missing_projection (column : Bool) {a D F β L : A}
    (hL : CodedInitial R M L) (hβ : R β L) (hF : CodedInjection R M D β F) :
    ∃ x, R x L ∧ ∀ t, R t D → ¬ Projects R M column a t x := by
  by_contra! no
  exact CodedInitial.no_injection_to_member R M hL hβ
    (injection_of_projected_rows R M column (CodedOrdinal.member R M hL.1 hβ) hF no)

theorem stage_fresh_column {a p D L β F : A} (hL : CodedInitial R M L)
    (hβ : R β L) (hF : CodedInjection R M D β F)
    (slice : ∀ n i d b, R (tuple R M a n i d b) p → R (tuple R M a n i d b) D) :
    ∃ δ, R δ L ∧ FreshColumn R M p a δ := by
  obtain ⟨δ,hδ,hNo⟩ := missing_projection R M true hL hβ hF (a:=a)
  refine ⟨δ,hδ,fun n i b h => ?_⟩
  exact hNo _ (slice n i δ b h) ⟨n,i,δ,b,rfl,rfl⟩

def AddExcluded (F ξ β x y : A) : Prop :=
  (x=ξ ∧ y=β) ∨ (x≠ξ ∧ ordEdge R M F x y)

def addExcludedAt {n} (F ξ β x y : Fin n) : Formula n :=
  Axioms.disj ((Formula.eq x ξ).and (Formula.eq y β))
    ((Formula.not (.eq x ξ)).and (pairMemAt F x y))

theorem realize_addExcludedAt {n} (F ξ β x y : Fin n) (ρ : Fin n → A) :
    realize R (addExcludedAt F ξ β x y) ρ ↔ AddExcluded R M (ρ F) (ρ ξ) (ρ β) (ρ x) (ρ y) := by
  simp only [addExcludedAt,AddExcluded,ordEdge,Axioms.realize_disj,realize,realize_pairMemAt_any R M]

theorem add_excluded_into_successor {L H β F ξ : A}
    (hH : ∀ x, R x H ↔ R x L ∧ x≠ξ) (hF : CodedInjection R M H β F) :
    ∃ J, CodedInjection R M L (InternalOmega.succ R M β) J := by
  let P := AddExcluded R M F ξ β
  let φ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and (addExcludedAt 3 4 5 1 0)))
  have hφ : Def R (fun z => ∃ x y, z=pair R M x y ∧ P x y) :=
    ⟨3,φ,![F,ξ,β],fun z => by simp only [φ,P,realize,realize_pairAt_any R M,realize_addExcludedAt R M]; rfl⟩
  obtain ⟨J,hJ,hEntries⟩ := owned_graph_trace R M L (InternalOmega.succ R M β) P hφ
  have avoid {x : A} (he : ordEdge R M F x β) : False :=
    InternalOmega.not_self R M β (hF.read R M he).2
  refine ⟨J,CodedInjection.of_trace R M hJ hEntries ?_ ?_ ?_⟩
  · intro x hx
    by_cases he : x=ξ
    · exact ⟨β,(InternalOmega.mem_succ R M β β).mpr (.inl rfl),.inl ⟨he,rfl⟩⟩
    · obtain ⟨y,hy,hey⟩ := hF.total x ((hH x).mpr ⟨hx,he⟩)
      exact ⟨y,(InternalOmega.mem_succ R M β y).mpr (.inr hy),.inr ⟨he,hey⟩⟩
  · rintro x y z _ _ _ (⟨ex,ey⟩|⟨hx,hy⟩) (⟨ex',ez⟩|⟨hx',hz⟩)
    · exact ey.trans ez.symm
    · exact (hx' ex).elim
    · exact (hx ex').elim
    · exact hF.single x y z hy hz
  · rintro x y z _ _ _ (⟨ex,ez⟩|⟨hx,hxz⟩) (⟨ey,ez'⟩|⟨hy,hyz⟩)
    · exact ex.trans ey.symm
    · exact (avoid (ez ▸ hyz)).elim
    · exact (avoid (ez' ▸ hxz)).elim
    · exact hF.one x y z hxz hyz

theorem stage_fresh_other_row {a n p D L β F ξ : A}
    (hL : CodedInitial R M L) (hβ : R β L) (hNext : R (InternalOmega.succ R M β) L)
    (hF : CodedInjection R M D β F)
    (slice : ∀ n i d b, R (tuple R M a n i d b) p → R (tuple R M a n i d b) D) :
    ∃ ζ, R ζ L ∧ ξ≠ζ ∧ FreshRow R M p a n ζ := by
  let φ : Def R (fun ζ => ζ≠ξ) := ⟨1,.not (.eq 0 1),fun _ => ξ,fun _ => Iff.rfl⟩
  let H := InternalZF.sep R M L φ
  have hH (x : A) : R x H ↔ R x L ∧ x≠ξ := mem_sep R M L φ x
  by_contra! hNo
  have sur (x : A) (hx : R x H) : ∃ t, R t D ∧ Projects R M false a t x := by
    obtain ⟨hxl,hne⟩ := (hH x).mp hx
    have noFresh : ¬ FreshRow R M p a n x := hNo x hxl hne.symm
    unfold FreshRow at noFresh
    push Not at noFresh
    obtain ⟨d,b,ht⟩ := noFresh
    exact ⟨_,slice n x d b ht,n,x,d,b,rfl,rfl⟩
  obtain ⟨J,hJ⟩ := injection_of_projected_rows R M false (CodedOrdinal.member R M hL.1 hβ) hF sur
  exact CodedInitial.no_injection_to_member R M hL hNext (add_excluded_into_successor R M hH hJ)

#print axioms stage_fresh_column
#print axioms stage_fresh_other_row
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
