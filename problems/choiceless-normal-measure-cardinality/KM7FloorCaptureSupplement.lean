import KM7NativeGeneric
import Karagila7Kaplan.NativeBasisConjugation
import KM7HSFloor
import KM7ExactList

/-! Supplement to the 2b510b3 archive: proves the actual Kaplan finite-floor seed, repair, bounded trace, subset capture and normal trace downward. No Kaplan classification of all measures has yet been proved. Compile beside the extracted archive via `lake env lean --trust=0 -DwarningAsError=true KM7FloorCaptureSupplement.lean`. -/


/-! Actual pointwise repair of two conditions with compatible collapsed
projections. The correcting coordinate permutation is an internal set. -/
set_option autoImplicit false
namespace K7.Native
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal Karagila7.Native
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {X L J p q : M.Domain}

set_predicate RepairAt_d / repair_at_m (p q x a b) in M using (Extensional M) :=
 ⟪(∃ i j, Entry_d(x,i,p) ∧ Entry_d(x,j,q) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(a,i) ∧ Formula.satisfies_extensionalEq_iff_eq(b,j)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(a,j) ∧ Formula.satisfies_extensionalEq_iff_eq(b,i)) ∨
     (¬ Formula.satisfies_extensionalEq_iff_eq(a,i) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(a,j) ∧
       Formula.satisfies_extensionalEq_iff_eq(a,b)))) ∨
   ((¬ ∃ i j, Entry_d(x,i,p) ∧ Entry_d(x,j,q)) ∧ Formula.satisfies_extensionalEq_iff_eq(a,b))⟫

include Z
/-- Swap the two assigned letters on common coordinates and use the
identity elsewhere. If they already agree, the swap is the identity. -/
theorem repairPerm_exists (hp : KapCondition_d I X L J p) (hq : KapCondition_d I X L J q) :
    ∃ A, CoordPerm (M := M) X L A ∧ ∀ x a b, CoordValue_d (M := M) A x a b ↔
      M.mem x X ∧ M.mem a L ∧ M.mem b L ∧ RepairAt_d (M := M) p q x a b := by
  classical
  obtainₛ P,hP := ⟪L × L⟫ using I
  obtainₛ W,hW := ⟪X × P⟫ using I
  obtainₛ A,hA := ⟪u ∈ W | ∃ x v a b, KPair_d(u,x,v) ∧ KPair_d(v,a,b) ∧ RepairAt_d(p,q,x,a,b)⟫
  have rd (x a b : M.Domain) : CoordValue_d (M := M) A x a b ↔
      M.mem x X ∧ M.mem a L ∧ M.mem b L ∧ RepairAt_d (M := M) p q x a b := by
    constructor
    · rintro ⟨v,hv,u,hu,hAu⟩
      obtain ⟨hWu,x',v',a',b',hu',hv',hh⟩ := (hA u).mp hAu
      obtain ⟨x'',hx,v'',hP',hu''⟩ := (hW u).mp hWu
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hu hu'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hu hu''
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hv hv'
      obtain ⟨a',ha,b',hb,hv'⟩ := (hP v).mp hP'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hv hv'
      exact ⟨hx,ha,hb,hh⟩
    · rintro ⟨hx,ha,hb,hh⟩
      obtain ⟨v,hv⟩ := I.total a b
      obtain ⟨u,hu⟩ := I.total x v
      exact ⟨v,hv,u,hu,(hA u).mpr ⟨(hW u).mpr ⟨x,hx,v,(hP v).mpr ⟨a,ha,b,hb,hv⟩,hu⟩,
        x,v,a,b,hu,hv,hh⟩⟩
  have symmetric {x a b : M.Domain} (h : CoordValue_d (M := M) A x a b) :
      CoordValue_d (M := M) A x b a := by
    obtain ⟨hx,ha,hb,h⟩ := (rd x a b).mp h
    refine (rd x b a).mpr ⟨hx,hb,ha,?_⟩
    rcases h with ⟨i,j,xi,xj,h₁|h₂|h₃⟩|⟨no,eq⟩
    · exact .inl ⟨i,j,xi,xj,.inr (.inl ⟨h₁.2,h₁.1⟩)⟩
    · exact .inl ⟨i,j,xi,xj,.inl ⟨h₂.2,h₂.1⟩⟩
    · exact .inl ⟨i,j,xi,xj,.inr (.inr ⟨h₃.2.2 ▸ h₃.1,h₃.2.2 ▸ h₃.2.1,h₃.2.2.symm⟩)⟩
    · exact .inr ⟨no,eq.symm⟩
  have total (x a : M.Domain) (hx : M.mem x X) (ha : M.mem a L) : ∃ b, CoordValue_d (M := M) A x a b := by
    by_cases hit : ∃ i j, Entry_d M x i p ∧ Entry_d M x j q
    · obtain ⟨i,j,xi,xj⟩ := hit
      by_cases ai : a = i
      · exact ⟨j,(rd x a j).mpr ⟨hx,ha,(hq.1.2 x j xj).2,.inl ⟨i,j,xi,xj,.inl ⟨ai,rfl⟩⟩⟩⟩
      · by_cases aj : a = j
        · exact ⟨i,(rd x a i).mpr ⟨hx,ha,(hp.1.2 x i xi).2,.inl ⟨i,j,xi,xj,.inr (.inl ⟨aj,rfl⟩)⟩⟩⟩
        · exact ⟨a,(rd x a a).mpr ⟨hx,ha,ha,.inl ⟨i,j,xi,xj,.inr (.inr ⟨ai,aj,rfl⟩)⟩⟩⟩
    · exact ⟨a,(rd x a a).mpr ⟨hx,ha,ha,.inr ⟨hit,rfl⟩⟩⟩
  have functional (x a b c : M.Domain) (ab : CoordValue_d (M := M) A x a b)
      (ac : CoordValue_d (M := M) A x a c) : b = c := by
    rcases ((rd x a b).mp ab).2.2.2 with ⟨i,j,xi,xj,h⟩|⟨no,eq⟩
    · rcases ((rd x a c).mp ac).2.2.2 with ⟨i',j',xi',xj',h'⟩|⟨no,_⟩
      · have ei := hp.1.1.2 x i i' xi xi'
        have ej := hq.1.1.2 x j j' xj xj'
        subst i'; subst j'
        rcases h with h|h|h <;> rcases h' with k|k|k
        · exact h.2.trans k.2.symm
        · exact h.2.trans ((h.1.symm.trans k.1).symm.trans k.2.symm)
        · exact (k.1 h.1).elim
        · exact h.2.trans ((h.1.symm.trans k.1).symm.trans k.2.symm)
        · exact h.2.trans k.2.symm
        · exact (k.2.1 h.1).elim
        · exact (h.1 k.1).elim
        · exact (h.2.1 k.1).elim
        · exact h.2.2.symm.trans k.2.2
      · exact (no ⟨i,j,xi,xj⟩).elim
    · rcases ((rd x a c).mp ac).2.2.2 with ⟨i,j,xi,xj,_⟩|⟨_,eq'⟩
      · exact (no ⟨i,j,xi,xj⟩).elim
      · exact eq.symm.trans eq'
  exact ⟨A,⟨fun x a b h => let k := (rd x a b).mp h; ⟨k.1,k.2.1,k.2.2.1⟩,total,
    fun x b hx hb => (total x b hx hb).elim fun a h => ⟨a,symmetric h⟩,
    functional,fun x a b c ac bc => functional x c a b (symmetric ac) (symmetric bc)⟩,rd⟩

/-- Two locally agreeing Kaplan partial functions have an actual common
extension, using union closure of the nowhere-stationary ideal. -/
theorem kapUnion (hp : KapCondition_d I X L J p) (hq : KapCondition_d I X L J q)
    (agree : ∀ x a b, Entry_d M x a p → Entry_d M x b q → a = b)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J) :
    ∃ r, KapCondition_d I X L J r ∧ M.MemberSubset p r ∧ M.MemberSubset q r := by
  obtainₛ r,hr := ⟪p ∪ q⟫
  have read x a : Entry_d M x a r ↔ Entry_d M x a p ∨ Entry_d M x a q := by
    constructor
    · rintro ⟨v,hv,vr⟩
      exact ((hr v).mp vr).elim (fun h => .inl ⟨v,hv,h⟩) (fun h => .inr ⟨v,hv,h⟩)
    · rintro (⟨v,hv,vp⟩|⟨v,hv,vq⟩)
      · exact ⟨v,hv,(hr v).mpr (.inl vp)⟩
      · exact ⟨v,hv,(hr v).mpr (.inr vq)⟩
  obtain ⟨d,hd,dp⟩ := hp.2
  obtain ⟨d',hd',dq⟩ := hq.2
  obtainₛ w,hw := ⟪d ∪ d'⟫
  refine ⟨r,⟨⟨⟨?_,?_⟩,?_⟩,w,unionSmall d d' w hd hd' hw,?_⟩,
    fun x h => (hr x).mpr (.inl h),fun x h => (hr x).mpr (.inr h)⟩
  · intro v hv
    exact ((hr v).mp hv).elim (hp.1.1.1 v) (hq.1.1.1 v)
  · intro x a b xa xb
    rcases (read x a).mp xa with ha|ha <;> rcases (read x b).mp xb with hb|hb
    · exact hp.1.1.2 x a b ha hb
    · exact agree x a b ha hb
    · exact (agree x b a hb ha).symm
    · exact hq.1.1.2 x a b ha hb
  · intro x a xa
    exact ((read x a).mp xa).elim (hp.1.2 x a) (hq.1.2 x a)
  · intro x
    constructor
    · intro hx
      rcases (hw x).mp hx with h|h
      · obtain ⟨a,xa⟩ := (dp x).mp h
        exact ⟨a,(read x a).mpr (.inl xa)⟩
      · obtain ⟨a,xa⟩ := (dq x).mp h
        exact ⟨a,(read x a).mpr (.inr xa)⟩
    · rintro ⟨a,xa⟩
      exact (hw x).mpr (((read x a).mp xa).imp (fun h => (dp x).mpr ⟨a,h⟩) (fun h => (dq x).mpr ⟨a,h⟩))

variable {P : GenericPresentation M} {E r C A R f H D s t : M.Domain}
/-- The repair respects the same protected labels and protected coordinates
as the HS support. Its exceptional set is the domain of p, already small.
The projected pair's compatibility is used exactly for the named labels. -/
theorem Projection.repairConditions (F : Projection Z P X L J E r C A R f)
    (hH : ∀ U, M.mem U H ↔ GroupGraphCode_d (M := M) X L J P.B U)
    (ps : Entry_d M p s f) (qt : Entry_d M q t f)
    (compatible : ∃ v, M.mem v A ∧ M.MemberSubset s v ∧ M.MemberSubset t v)
    (prot : ∀ x a b, M.mem x D → Entry_d M x a p → Entry_d M x b q → a = b)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J) :
    ∃ U V p' w, M.mem U H ∧ CoordPerm (M := M) X L V ∧
      CoordActionCode_d (M := M) P.B V U ∧ EventualCode_d (M := M) X J V ∧ FixesCoordinates (M := M) X V E D ∧
      Entry_d M p p' U ∧ M.mem w P.B ∧ M.MemberSubset p' w ∧ M.MemberSubset q w := by
  obtain ⟨pb,sb,ps'⟩ := (F.graph p s).mp ps
  obtain ⟨qb,tb,qt'⟩ := (F.graph q t).mp qt
  have hp := (F.src.pool p).mp pb
  have hq := (F.src.pool q).mp qb
  obtain ⟨v,vb,sv,tv⟩ := compatible
  have hv := (F.pool v).mp vb
  have same x a b (pa : Entry_d M x a p) (qb : Entry_d M x b q) : a = b ∨ (¬ M.mem a E ∧ ¬ M.mem b E) := by
    obtain ⟨c,_,ac⟩ := F.cut.total a
    obtain ⟨d,_,bd⟩ := F.cut.total b
    have vc := entryOfSub sv ((ps' x c).mpr ⟨a,pa,ac⟩)
    have vd := entryOfSub tv ((qt' x d).mpr ⟨b,qb,bd⟩)
    have cd := hv.1.1.2 x c d vc vd
    exact F.cut.same ac (cd.symm ▸ bd)
  obtain ⟨V,perm,read⟩ := repairPerm_exists Z hp hq
  obtain ⟨K,hK,dom⟩ := hp.2
  have off x a b (hx : M.mem x X) (nx : ¬ M.mem x K) :
      CoordValue_d (M := M) V x a b ↔ M.mem a L ∧ M.mem b L ∧ a = b := by
    have no : ¬ ∃ i j, Entry_d M x i p ∧ Entry_d M x j q := fun ⟨i,j,xi,xj⟩ => nx ((dom x).mpr ⟨i,xi⟩)
    constructor
    · intro h
      obtain ⟨_,ha,hb,hs⟩ := (read x a b).mp h
      exact ⟨ha,hb,hs.elim (fun ⟨i,j,xi,xj,_⟩ => (no ⟨i,j,xi,xj⟩).elim) And.right⟩
    · rintro ⟨ha,hb,eq⟩
      exact (read x a b).mpr ⟨hx,ha,hb,.inr ⟨no,eq⟩⟩
  have ev : EventualCode_d (M := M) X J V := ⟨K,hK,fun x hx y hy nx ny a b => (off x a b hx nx).trans (off y a b hy ny).symm⟩
  have fixed : FixesCoordinates (M := M) X V E D := by
    constructor
    · intro x a b hx ab
      rcases ((read x a b).mp ab).2.2.2 with ⟨i,j,xi,xj,h⟩|⟨_,h⟩
      · have eq := prot x i j hx xi xj
        subst j
        exact h.elim (fun h => h.1.trans h.2.symm) (fun h => h.elim (fun h => h.1.trans h.2.symm) (fun h => h.2.2))
      · exact h
    · intro x a b _ ha ab
      rcases ((read x a b).mp ab).2.2.2 with ⟨i,j,xi,xj,h⟩|⟨_,h⟩
      · rcases same x i j xi xj with eq|⟨ni,nj⟩
        · subst j
          exact h.elim (fun h => h.1.trans h.2.symm) (fun h => h.elim (fun h => h.1.trans h.2.symm) (fun h => h.2.2))
        · exact h.elim (fun h => (ni (h.1 ▸ ha)).elim) (fun h => h.elim (fun h => (nj (h.1 ▸ ha)).elim) (fun h => h.2.2))
      · exact h
  obtain ⟨U,hU,act⟩ := action_in_groundGroup Z hH perm ev
  have mapped : ∃ pp, M.mem pp P.B ∧ Entry_d M p pp U := by
    obtain ⟨U',aut,entries⟩ := kapCoordinate_aut Z F.src.pool F.src.rel perm
    obtain ⟨pp,pp'⟩ := aut.total p pb
    obtain ⟨_,ppb,c⟩ := (entries p pp).mp pp'
    exact ⟨pp,ppb,(act.2 p pp).mpr ⟨pb,ppb,c⟩⟩
  obtain ⟨p',p'b,actp⟩ := mapped
  have hp' := (F.src.pool p').mp p'b
  have agree x a b (pa : Entry_d M x a p') (qb : Entry_d M x b q) : a = b := by
    obtain ⟨i,pi,ia⟩ := ((act.2 p p').mp actp).2.2 x a |>.mp pa
    have xa := hp.1.2 x i pi
    have ib := (read x i b).mpr ⟨xa.1,xa.2,(hq.1.2 x b qb).2,.inl ⟨i,b,pi,qb,.inl ⟨rfl,rfl⟩⟩⟩
    exact perm.functional x i a b ia ib
  obtain ⟨w,hw,pw,qw⟩ := kapUnion Z hp' hq agree unionSmall
  exact ⟨U,V,p',w,hU,perm,act,ev,fixed,actp,(F.src.pool w).mpr hw,pw,qw⟩

/-- Assign all coordinates in a ground-small set: the old values are kept
and missing values are assigned one fixed ground letter. -/
theorem extendDomain (hp : KapCondition_d I X L J p) (hr : M.mem r L)
    (hD : M.mem D J) (dx : M.MemberSubset D X)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J) :
    ∃ q, KapCondition_d I X L J q ∧ M.MemberSubset p q ∧ ∀ x, M.mem x D → ∃ a, Entry_d M x a q := by
  classical
  obtainₛ W,hW := ⟪X × L⟫ using I
  obtainₛ q,hq := ⟪v ∈ W | ∃ x a, KPair_d(v,x,a) ∧ (Entry_d(x,a,p) ∨
    (x ∈ D ∧ ¬ (∃ b, Entry_d(x,b,p)) ∧ a = r))⟫
  have read x a : Entry_d M x a q ↔ Entry_d M x a p ∨ (M.mem x D ∧ ¬ (∃ b, Entry_d M x b p) ∧ a = r) := by
    constructor
    · rintro ⟨v,tag,hv⟩
      obtain ⟨_,x',a',tag',h⟩ := (hq v).mp hv
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact h
    · intro h
      obtain ⟨v,hv⟩ := I.total x a
      have bd : M.mem x X ∧ M.mem a L := h.elim (hp.1.2 x a) (fun ⟨xd,_,ar⟩ => ⟨dx x xd,ar.symm ▸ hr⟩)
      exact ⟨v,hv,(hq v).mpr ⟨(hW v).mpr ⟨x,bd.1,a,bd.2,hv⟩,x,a,hv,h⟩⟩
  have assign x (hx : M.mem x D) : ∃ a, Entry_d M x a q := by
    by_cases has : ∃ a, Entry_d M x a p
    · obtain ⟨a,ha⟩ := has
      exact ⟨a,(read x a).mpr (.inl ha)⟩
    · exact ⟨r,(read x r).mpr (.inr ⟨hx,has,rfl⟩)⟩
  obtain ⟨K,hK,dp⟩ := hp.2
  obtainₛ Y,hY := ⟪K ∪ D⟫
  refine ⟨q,⟨⟨⟨?_,?_⟩,?_⟩,Y,unionSmall K D Y hK hD hY,?_⟩,?_,assign⟩
  · intro v hv
    obtain ⟨_,x,a,tag,_⟩ := (hq v).mp hv
    exact ⟨x,a,tag⟩
  · intro x a b xa xb
    rcases (read x a).mp xa with ha|⟨_,na,ar⟩ <;> rcases (read x b).mp xb with hb|⟨_,nb,br⟩
    · exact hp.1.1.2 x a b ha hb
    · exact (nb ⟨a,ha⟩).elim
    · exact (na ⟨b,hb⟩).elim
    · exact ar.trans br.symm
  · intro x a xa
    exact ((read x a).mp xa).elim (hp.1.2 x a) (fun ⟨xd,_,ar⟩ => ⟨dx x xd,ar.symm ▸ hr⟩)
  · intro x
    constructor
    · intro hx
      rcases (hY x).mp hx with h|h
      · obtain ⟨a,xa⟩ := (dp x).mp h
        exact ⟨a,(read x a).mpr (.inl xa)⟩
      · exact assign x h
    · rintro ⟨a,xa⟩
      exact (hY x).mpr (((read x a).mp xa).imp (fun h => (dp x).mpr ⟨a,h⟩) (fun h => h.1))
  · apply subOfEntry Z hp.1.1.1
    exact fun x a xa => (read x a).mpr (.inl xa)

/-- The seed is an actual member of the full generic, not an extra
hypothesis: assigning a ground-small set is dense. -/
theorem Projection.seedExists (F : Projection Z P X L J E r C A R f)
    (hD : M.mem D J) (dx : M.MemberSubset D X)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J) :
    ∃ seed, P.G seed ∧ ∀ x, M.mem x D → ∃ a, Entry_d M x a seed := by
  let B := P.B
  obtainₛ T,hT := ⟪p ∈ B | ∀ x ∈ D, ∃ a, Entry_d(x,a,p)⟫
  obtain ⟨p,gp⟩ := P.gen.inhabited
  have dense : Dense_d M P.B P.R P.z (fun q => M.mem q T) p := by
    intro q bq
    obtain ⟨v,hv,qv,assign⟩ := extendDomain Z ((F.src.pool q).mp bq.1) F.cut.star hD dx unionSmall
    have vb := (F.src.pool v).mpr hv
    exact ⟨v,⟨vb,F.src.ne Z vb,(F.src.rel v q).mpr ⟨vb,bq.1,qv⟩⟩,(hT v).mpr ⟨vb,assign⟩⟩
  obtain ⟨seed,g,hs⟩ := P.gen.meets p gp T dense
  exact ⟨seed,g,((hT seed).mp hs).2⟩

/-- Discharges *all* the repair and seed inputs of LocalProjection for this
actual Kaplan projection. The stabilizer is precisely the ground support
level used in the symmetric name construction. -/
theorem Projection.localRepair (F : Projection Z P X L J E r C A R f)
    (hH : ∀ U, M.mem U H ↔ GroupGraphCode_d (M := M) X L J P.B U)
    (hAut : ∀ U, M.mem U H → Aut_d M P.B P.R P.z U)
    (hD : M.mem D J) (dx : M.MemberSubset D X)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J) :
    ∃ J₀ : LocalProjection P (F.strict.projected Z), J₀.π = f ∧
      ∀ a, J₀.stabilizer a ↔ M.mem a H ∧ CoordSupportLevel (M := M) X L J P.B E D a := by
  obtain ⟨seed,g,assign⟩ := F.seedExists Z hD dx unionSmall
  let stab : M.Domain → Prop := fun a => M.mem a H ∧ CoordSupportLevel (M := M) X L J P.B E D a
  have repair : ∀ p q s t, P.Below p seed → P.Below q seed → Entry_d M p s f → Entry_d M q t f →
     (F.strict.projected Z).Compatible s t →
     ∃ a p', stab a ∧ Aut_d M P.B P.R P.z a ∧ Entry_d M p p' a ∧ P.Compatible p' q := by
    intro p q s t ps qs pS qT comp
    obtain ⟨v,vs,vt⟩ := comp
    have cb : ∃ v, M.mem v A ∧ M.MemberSubset s v ∧ M.MemberSubset t v :=
      ⟨v,vs.1,((F.rel v s).mp vs.2.2).2.2,((F.rel v t).mp vt.2.2).2.2⟩
    have agree x a b (xd : M.mem x D) (pa : Entry_d M x a p) (qb : Entry_d M x b q) : a = b := by
      obtain ⟨c,xc⟩ := assign x xd
      have pc := entryOfSub ((F.src.rel p seed).mp ps.2.2).2.2 xc
      have qc := entryOfSub ((F.src.rel q seed).mp qs.2.2).2.2 xc
      exact (((F.src.pool p).mp ps.1).1.1.2 x a c pa pc).trans (((F.src.pool q).mp qs.1).1.1.2 x b c qb qc).symm
    obtain ⟨U,V,p',w,hU,perm,act,ev,fix,pp,wB,pw,qw⟩ := F.repairConditions Z hH pS qT cb agree unionSmall
    refine ⟨U,p',⟨hU,V,perm,ev,act,fix⟩,hAut U hU,pp, w,?_,?_⟩
    · exact ⟨wB,F.src.ne Z wB,(F.src.rel w p').mpr ⟨wB,(hAut U hU).domain p p' pp |>.2,pw⟩⟩
    · exact ⟨wB,F.src.ne Z wB,(F.src.rel w q).mpr ⟨wB,qs.1,qw⟩⟩
  exact ⟨F.strict.localize Z stab seed g repair,rfl,fun _ => Iff.rfl⟩

#print axioms repairPerm_exists
#print axioms kapUnion
#print axioms Projection.repairConditions
#print axioms extendDomain
#print axioms Projection.seedExists
#print axioms Projection.localRepair
end K7.Native


/-! An actual projected generic floor captures the bounded trace of any
supported hereditary-symmetric name. In particular, a normal measure's
trace is an actual normal measure in that ZFC floor, not an external class. -/
set_option autoImplicit false
namespace K7.Native.Projection
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal Karagila7.Native KY.Guarded LargeCardinal
universe u
variable {M : Structure.{u}} {P : GenericPresentation M} {X L J E r C A R f H ω D : M.Domain}
variable {Z : M.Models ZF}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem actualTrace (F : Projection Z P X L J E r C A R f)
    (tag : KapGuardTag_d (M := M) P.z P.B X L J H ω)
    (basis : KaplanBasis P Z H ω J)
    (fin : Finite_d I ω E)
    (hH : ∀ U, M.mem U H ↔ GroupGraphCode_d (M := M) X L J P.B U)
    (hD : M.mem D J) (dx : M.MemberSubset D X)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J) :
    ∃ e : F.quotient.Domain → (symmetric P Z basis).Domain,
      Function.Injective e ∧
      (∀ x y, (symmetric P Z basis).mem y (e x) ↔ ∃ z, F.quotient.mem z x ∧ e z = y) ∧
      ∀ (U : (symmetric P Z basis).Domain) (b : M.Domain),
        P.Value b U.val →
        (∀ V, M.mem V H → CoordSupportLevel (M := M) X L J P.B E D V → Nmap_d M V b b) →
        ∀ w : F.quotient.Domain, (∀ x, (symmetric P Z basis).mem (e x) U → F.quotient.mem x w) →
        ∃ T : F.quotient.Domain, ∀ x, F.quotient.mem x T ↔ (symmetric P Z basis).mem (e x) U := by
  obtain ⟨J₀,jπ,jstab⟩ := F.localRepair Z hH basis.act hD dx unionSmall
  obtain ⟨K,rev,π⟩ := F.inverseGraph
  obtain ⟨e,inj,full,eVal⟩ := F.hsFloor tag basis fin π rev
  let charts : J₀.Charts e := {
    outer := Subtype.val
    outerMem := fun _ _ => Iff.rfl
    inner := id
    innerMem := fun _ _ => Iff.rfl
    onto := fun x => ⟨x,rfl⟩
    lifts := by
      intro T supp
      obtainₛ S,hS,L,lf,graph := ⟪a ∈ T ↦ h | Nmap_d(K,a,h)⟫ using I
      case total => exact fun a _ => nmap_exists_l M Z K a
      case unique => exact fun a _ h h' hh hh' => nmap_unique_l M Z.1 (check_ind_l M Z) K a h h' hh hh'
      refine ⟨L,fun a ha => (lf.2.2 a ha).elim fun h hh => ⟨h,hh.2⟩,?_⟩
      intro a h ha ah
      have map := ((graph a h).mp ah).2
      refine ⟨?_,?_⟩
      · intro V st au
        obtain ⟨hv,B,perm,_,act,fix⟩ := (jstab V).mp st
        exact π.fixed Z au (fun p q pq b => (rev b p).trans ((F.invariant perm fix act pq b).trans (rev b q).symm)) map
      · intro x val
        change P.Value h (e x).val
        rw [eVal x]
        exact π.read Z val map }
  refine ⟨e,inj,full,?_⟩
  intro U b val fix w bound
  exact J₀.boundedTrace Z charts val (fun V st _ => let hh := (jstab V).mp st; fix V hh.1 hh.2) w bound

#print axioms actualTrace
end K7.Native.Projection

namespace K7.Native.Projection
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal Karagila7.Native KY.Guarded LargeCardinal
universe u
variable {M : Structure.{u}} {P : GenericPresentation M} {X L J E r C A R f H ω D : M.Domain}
variable {Z : M.Models ZF}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The same actual floor simultaneously contains every supported subset of
an embedded ordinal (indeed, any embedded set) and every supported normal
measure's trace. The latter is a genuine normal measure in the floor. -/
theorem actualFloorCapture (F : Projection Z P X L J E r C A R f)
    (tag : KapGuardTag_d (M := M) P.z P.B X L J H ω)
    (basis : KaplanBasis P Z H ω J)
    (fin : Finite_d I ω E)
    (hH : ∀ U, M.mem U H ↔ GroupGraphCode_d (M := M) X L J P.B U)
    (hD : M.mem D J) (dx : M.MemberSubset D X)
    (unionSmall : ∀ d d' w, M.mem d J → M.mem d' J →
      (∀ x, M.mem x w ↔ M.mem x d ∨ M.mem x d') → M.mem w J) :
    ∃ e : F.quotient.Domain → (symmetric P Z basis).Domain,
      Function.Injective e ∧
      (∀ x y, (symmetric P Z basis).mem y (e x) ↔ ∃ z, F.quotient.mem z x ∧ e z = y) ∧
      ∀ (U : (symmetric P Z basis).Domain) (b : M.Domain), P.Value b U.val →
        (∀ V, M.mem V H → CoordSupportLevel (M := M) X L J P.B E D V → Nmap_d M V b b) →
        ∀ k : F.quotient.Domain,
          ((symmetric P Z basis).MemberSubset U (e k) → ∃ x, e x = U) ∧
          (Nm_measure_d (M := symmetric P Z basis) (e k) U →
            ∃ V : F.quotient.Domain, Nm_measure_d k V ∧ ∀ x,
              F.quotient.mem x V ↔ (symmetric P Z basis).mem (e x) U) := by
  obtain ⟨e,inj,full,capture⟩ := F.actualTrace tag basis fin hH hD dx unionSmall
  let W := symmetric P Z basis
  have WZ := basis.zf Z P.gen
  have NZ := F.zf
  have mem {a x : F.quotient.Domain} : F.quotient.mem x a ↔ W.mem (e x) (e a) := (KP.kp_mem_image_l e inj full).symm
  refine ⟨e,inj,full,?_⟩
  intro U b val fix k
  constructor
  · intro sub
    obtain ⟨T,tr⟩ := capture U b val fix k (fun x hx => mem.mpr (sub _ hx))
    refine ⟨T,WZ.1.eq_of_same_members (e T) U ?_⟩
    intro y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := (full T y).mp hy
      exact (tr x).mp hx
    · intro hy
      obtain ⟨x,hx,rfl⟩ := (full k y).mp (sub y hy)
      exact (full T (e x)).mpr ⟨x,(tr x).mpr hy,rfl⟩
  · intro nu
    obtain ⟨pow,powRead⟩ := ZF.exists_powerSet NZ k
    obtain ⟨V,tr⟩ := capture U b val fix pow (fun x xu => (powRead x).mpr (fun a ha =>
      mem.mpr (nu.ultra.1.1 (e x) xu _ (mem.mp ha))))
    exact ⟨V,K7.normalTraceDownward WZ NZ e inj full tr nu,tr⟩

#print axioms actualFloorCapture
end K7.Native.Projection
