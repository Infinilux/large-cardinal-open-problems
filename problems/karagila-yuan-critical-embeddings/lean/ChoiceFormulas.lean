import RankBuckets
import RealizationOperations
import KYAtomicForcing

namespace UniformSupportChoice.ActualNameBridge

open KYForcingNames
open KYForcingNames.Atomic
open UniformSupportChoice.LosBridge
universe u v

variable {P I : Type u} [Preorder P] {G : Type v} [Group G] [MulAction G P]
variable {H : ℕ → Subgroup G} {Γ : Set P} {bounded : Name P → Prop}

/-- Read membership in a family row using only two atomic membership
conditions and a descendant name for the row's value set. -/
def rowMemberForce (top : P) (idx : I → ZFSet.{u}) (family : Name P)
    (p : P) (i : I) (a : Name P) : Prop :=
  ∃ b, Relation.ReflTransGen child family b ∧
    MemForce p (kpairName top (Name.check top (idx i)) b) family ∧ MemForce p a b

theorem rowMemberForce_equivariant
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (top : P) (htop : ∀ g : G, g • top = top) (idx : I → ZFSet.{u})
    {family : Name P} (g : G) (hg : g • family = family) (p : P) (i : I) (a : Name P) :
    rowMemberForce top idx family (g • p) i (g • a) ↔ rowMemberForce top idx family p i a := by
  have move (k : G) (hk : k • family = family) (q : P) (x : Name P)
      (hx : rowMemberForce top idx family q i x) :
      rowMemberForce top idx family (k • q) i (k • x) := by
    obtain ⟨b,hb,hr,hv⟩ := hx
    have hs : ∀ (r : G) {a b : Name P}, child a b → child (r • a) (r • b) :=
      fun r {_ _} hc => (Name.child_smul_iff r).mpr hc
    have hb' := descendant_smul hs k hb
    rw [hk] at hb'
    have hr' := ((atomic_equivariant ord k q (kpairName top (Name.check top (idx i)) b)
      family).2.1).mpr hr
    rw [hk,smul_kpairName k _ (htop k),Name.smul_check k _ (htop k)] at hr'
    exact ⟨k • b,hb',hr',((atomic_equivariant ord k q x b).2.1).mpr hv⟩
  refine ⟨?_,move g hg p a⟩
  intro h
  have hg' : g⁻¹ • family = family := (congrArg (g⁻¹ • ·) hg).symm.trans (inv_smul_smul _ _)
  simpa only [inv_smul_smul] using move g⁻¹ hg' (g • p) (g • a) h

/-- Atomic truth is used only on a specified admissible pool. The pool
contains the candidate names, descendants used as row values, and their
ordered-pair names with the ground indices. -/
theorem rowMemberForce_truth (top : P) (ht : top ∈ Γ) (idx : I → ZFSet.{u})
    (family : Name P) (D : I → ZFSet.{u})
    (pool : Set (Name P)) (generic : GenericOver (obligations pool) Γ)
    (closed : ∀ ⦃x y⦄, x ∈ pool → Name.Child y x → y ∈ pool)
    (hf : family ∈ pool)
    (hpairs : ∀ i b, Relation.ReflTransGen child family b →
      kpairName top (Name.check top (idx i)) b ∈ pool)
    (hrows : ∀ i, ZFSet.pair (idx i) (D i) ∈ Name.val Γ family)
    (hfun : ∀ i v, ZFSet.pair (idx i) v ∈ Name.val Γ family → v = D i)
    (i : I) (a : Name P) (ha : a ∈ pool) :
    (∃ p ∈ Γ, rowMemberForce top idx family p i a) ↔ Name.val Γ a ∈ D i := by
  have hp (b : Name P) (hb : Relation.ReflTransGen child family b) : b ∈ pool := by
    induction hb with
    | refl => exact hf
    | tail _ h ih => exact closed ih h
  have rowTruth (b : Name P) (hb : Relation.ReflTransGen child family b) :=
    (atomic_truth pool Γ generic closed _ family (hpairs i b hb) hf).2.1
  have memTruth (b : Name P) (hb : Relation.ReflTransGen child family b) :=
    (atomic_truth pool Γ generic closed a b ha (hp b hb)).2.1
  constructor
  · rintro ⟨p,hp',b,hb,hr,hm⟩
    have hr' := (rowTruth b hb).mp ⟨p,hp',hr⟩
    rw [val_kpairName ht,Name.val_check ht] at hr'
    exact (hfun i _ hr') ▸ (memTruth b hb).mp ⟨p,hp',hm⟩
  · intro h
    have he : ({idx i,D i} : ZFSet.{u}) ∈ ZFSet.pair (idx i) (D i) := by
      unfold ZFSet.pair
      exact ZFSet.mem_pair.mpr (Or.inr rfl)
    have hf' : D i ∈ ({idx i,D i} : ZFSet.{u}) := ZFSet.mem_pair.mpr (Or.inr rfl)
    obtain ⟨b,hb,heq⟩ := val_descendant_of_mem_chain Γ
      (((Relation.ReflTransGen.single (hrows i)).tail he).tail hf')
    have hr : Name.val Γ (kpairName top (Name.check top (idx i)) b) ∈ Name.val Γ family := by
      rw [val_kpairName ht,Name.val_check ht,heq]
      exact hrows i
    obtain ⟨p,hp',hr'⟩ := (rowTruth b hb).mpr hr
    obtain ⟨q,hq,hm'⟩ := (memTruth b hb).mpr (heq.symm ▸ h)
    obtain ⟨r,hrF,hrp,hrq⟩ := generic.directed hp' hq
    exact ⟨r,hrF,b,hb,memForce_mono hrp hr',memForce_mono hrq hm'⟩

theorem real_neg {N : Set (P × I)} (gen : CodeGeneric (I := I) H Γ)
    (hN : ∃ k, GroundFixedAt H k N) (i : I) :
    i ∈ realize Γ (NegName N) ↔ i ∉ realize Γ N := by
  constructor
  · rintro ⟨p,hp,hneg⟩ ⟨q,hq,hpos⟩
    obtain ⟨r,_,hrp,hrq⟩ := gen.directed p hp q hq
    exact hneg q hpos ⟨r,hrp,hrq⟩
  · intro h
    obtain ⟨p,hp,hd⟩ := gen.meetsDecisions N hN i
    rcases hd with ⟨q,hpq,hN⟩ | hneg
    · exact (h ⟨q,gen.upwards hp hpq,hN⟩).elim
    · exact ⟨p,hp,hneg⟩

theorem real_inter {S T : Set (P × I)} (gen : CodeGeneric (I := I) H Γ) (i : I) :
    i ∈ realize Γ (InterName S T) ↔ i ∈ realize Γ S ∧ i ∈ realize Γ T := by
  constructor
  · rintro ⟨r,hr,p,q,hrp,hrq,hS,hT⟩
    exact ⟨⟨p,gen.upwards hr hrp,hS⟩,⟨q,gen.upwards hr hrq,hT⟩⟩
  · rintro ⟨⟨p,hp,hS⟩,⟨q,hq,hT⟩⟩
    obtain ⟨r,hr,hrp,hrq⟩ := gen.directed p hp q hq
    exact ⟨r,hr,p,q,hrp,hrq,hS,hT⟩

private def HitCode (M : P → I → Name P → Prop) (n : ℕ) : Set (P × I) :=
  {q | ∃ a ∈ bucket H child bounded n, M q.1 q.2 a}

private def ValueCode (M : P → I → Name P → Prop) (a : Name P) : Set (P × I) :=
  {q | M q.1 q.2 a}

private def EarlierCode (M : P → I → Name P → Prop) (n : ℕ)
    (j : bucket H child bounded n) : Set (P × I) :=
  {q | ∃ k, WellOrderingRel k j ∧ M q.1 q.2 k.val}

/-- The hit, miss, and first-index formulas are *built* from atomic
row-membership conditions. The negative tests use explicit incompatible
condition codes, not an assumed truth lemma for quantification over
all earlier indices. -/
noncomputable def formulasFromRowMember
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q) (hH : Antitone H)
    (hnorm : ∀ n, (H n).Normal) (gen : CodeGeneric (I := I) H Γ)
    (rankInvariant : ∀ (g : G) (a : Name P), bounded a → bounded (g • a))
    (D : I → Set ZFSet.{u}) (m : ℕ)
    (M : P → I → Name P → Prop)
    (equiv : ∀ g ∈ H m, ∀ p i a, M (g • p) i (g • a) ↔ M p i a)
    (truth : ∀ i a, bounded a → HS H child a →
      ((∃ p ∈ Γ, M p i a) ↔ Name.val Γ a ∈ D i)) :
    FormulaInterface H child bounded Γ (Name.val Γ) D m := by
  have child_move : ∀ g : G, ∀ {a b : Name P}, child a b → child (g • a) (g • b) :=
    fun g {_ _} hc => (Name.child_smul_iff g).mpr hc
  have hh (n) : GroundFixedAt H m (HitCode (H := H) (bounded := bounded) M n) := by
    intro g hg p i
    constructor
    · rintro ⟨a,ha,hM⟩
      have hb := (bucket_smul_iff hnorm child_move rankInvariant (g⁻¹ • a) n g).mp
        (by simpa only [smul_inv_smul] using ha)
      exact ⟨g⁻¹ • a,hb,(equiv g hg p i (g⁻¹ • a)).mp (by simpa only [smul_inv_smul] using hM)⟩
    · rintro ⟨a,ha,hM⟩
      exact ⟨g • a,bucket_smul hnorm child_move rankInvariant ha g,
        (equiv g hg p i a).mpr hM⟩
  have eh (n) (i) :
      i ∈ realize Γ (HitCode (H := H) (bounded := bounded) M n) ↔
        i ∈ B H child bounded (Name.val Γ) D n := by
    constructor
    · rintro ⟨p,hp,a,ha,hm⟩
      exact ⟨⟨a,ha⟩,(truth i a ha.1 ha.2.1).mp ⟨p,hp,hm⟩⟩
    · rintro ⟨a,ha⟩
      obtain ⟨p,hp,hm⟩ := (truth i a.val a.property.1 a.property.2.1).mpr ha
      exact ⟨p,hp,a.val,a.property,hm⟩
  have hv (n) (j : bucket H child bounded n) :
      GroundFixedAt H (max m n) (ValueCode M j.val) := by
    intro g hg p i
    have he := equiv g (hH (Nat.le_max_left _ _) hg) p i j.val
    rw [j.property.2.2 g (hH (Nat.le_max_right _ _) hg)] at he
    exact he
  have hprev (n) (j : bucket H child bounded n) :
      GroundFixedAt H (max m n) (EarlierCode M n j) := by
    intro g hg p i
    constructor
    · rintro ⟨k,hk,hm⟩
      exact ⟨k,hk,(hv n k g hg p i).mp hm⟩
    · rintro ⟨k,hk,hm⟩
      exact ⟨k,hk,(hv n k g hg p i).mpr hm⟩
  have eprev (n) (j : bucket H child bounded n) (i) :
      i ∈ realize Γ (EarlierCode M n j) ↔
        ∃ k, WellOrderingRel k j ∧ Name.val Γ k.val ∈ D i := by
    constructor
    · rintro ⟨p,hp,k,hlt,hm⟩
      exact ⟨k,hlt,(truth i k.val k.property.1 k.property.2.1).mp ⟨p,hp,hm⟩⟩
    · rintro ⟨k,hk,hMem⟩
      obtain ⟨p,hp,hm⟩ := (truth i k.val k.property.1 k.property.2.1).mpr hMem
      exact ⟨p,hp,k,hk,hm⟩
  refine {
    hit := fun p n i => (p,i) ∈ HitCode (H := H) (bounded := bounded) M n
    miss := fun p n i => (p,i) ∈ NegName (HitCode (H := H) (bounded := bounded) M n)
    first := fun n p i j => (p,i) ∈ InterName (ValueCode M j.val) (NegName (EarlierCode M n j))
    hit_symm := fun g hg p n i => hh n g hg p i
    miss_symm := fun g hg p n i => negName_fixed ord (hh n) g hg p i
    first_symm := ?_
    hit_truth := eh
    miss_truth := ?_
    first_truth := ?_
  }
  · intro n g hg p i j
    have he := interName_fixed ord hH (hv n j) (negName_fixed ord (hprev n j))
    exact he g (by simpa only [max_self] using hg) p i
  · intro n i
    exact (real_neg gen ⟨m,hh n⟩ i).trans (not_congr (eh n i))
  · intro n i j
    change i ∈ realize Γ (InterName (ValueCode M j.val) (NegName (EarlierCode M n j))) ↔ _
    rw [real_inter gen,real_neg gen ⟨max m n,hprev n j⟩,eprev]
    have he : i ∈ realize Γ (ValueCode M j.val) ↔ Name.val Γ j.val ∈ D i :=
      truth i j.val j.property.1 j.property.2.1
    rw [he]
    exact and_congr_right' ⟨fun h k hk hm => h ⟨k,hk,hm⟩,fun h ⟨k,hk,hm⟩ => h k hk hm⟩


/-- Section 3 for an actual family graph, using no additional formula
interface. Only the atomic forcing obligations in the selected pool and
the elementary supported-code deciding sets have to be met. -/
theorem actual_u_choice_atomic {top : P} {U : Set (Set I)}
    (ht : top ∈ Γ) (htop : ∀ g : G, g • top = top)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (hH : Antitone H) (hnorm : ∀ n, (H n).Normal)
    (gen : CodeGeneric (I := I) H Γ) (hU : InternalU H Γ U)
    (idx : I → ZFSet.{u}) (hidx : Function.Injective idx)
    (D : I → ZFSet.{u}) (family : Name P)
    (hfamily : Name.HS (acceptable H) family) (hD : ∀ i, ∃ v, v ∈ D i)
    (hrows : ∀ i, ZFSet.pair (idx i) (D i) ∈ Name.val Γ family)
    (hfun : ∀ i v, ZFSet.pair (idx i) v ∈ Name.val Γ family → v = D i)
    (pool : Set (Name P)) (generic : GenericOver (obligations pool) Γ)
    (closed : ∀ ⦃x y⦄, x ∈ pool → Name.Child y x → y ∈ pool)
    (hf : family ∈ pool)
    (hpairs : ∀ i b, Relation.ReflTransGen child family b →
      kpairName top (Name.check top (idx i)) b ∈ pool)
    (hpool : ∀ a, nameRank a < nameRank family + 1 → a ∈ pool) :
    ∃ S N : Name P, Name.HS (acceptable H) S ∧ Name.HS (acceptable H) N ∧
      {i | idx i ∈ Name.val Γ S} ∈ U ∧
      (∀ i, idx i ∈ Name.val Γ S ↔ ∃ v, ZFSet.pair (idx i) v ∈ Name.val Γ N) ∧
      (∀ i v w, ZFSet.pair (idx i) v ∈ Name.val Γ N →
        ZFSet.pair (idx i) w ∈ Name.val Γ N → v = w) ∧
      (∀ i v, ZFSet.pair (idx i) v ∈ Name.val Γ N → v ∈ D i) := by
  obtain ⟨m,hm⟩ := (Name.hs_iff _ _).mp hfamily |>.1
  have rankInv (g : G) (a : Name P) (h : nameRank a < nameRank family + 1) :
      nameRank (g • a) < nameRank family + 1 := by
    rwa [nameRank_smul]
  let F := formulasFromRowMember ord hH hnorm gen rankInv
    (fun i => {v | v ∈ D i}) m (rowMemberForce top idx family)
    (fun g hg p i a => rowMemberForce_equivariant ord top htop idx g (hm hg) p i a)
    (fun i a ha _ => rowMemberForce_truth top ht idx family D pool generic closed hf
      hpairs hrows hfun i a (hpool a ha))
  exact actual_u_choice_of_graph_name ht htop hH hU idx hidx hfamily hD hrows F

#print axioms UniformSupportChoice.ActualNameBridge.actual_u_choice_atomic

#print axioms UniformSupportChoice.ActualNameBridge.rowMemberForce_truth
#print axioms UniformSupportChoice.ActualNameBridge.formulasFromRowMember

end UniformSupportChoice.ActualNameBridge

