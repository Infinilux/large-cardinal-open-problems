import KYPortableCohenNoChoiceNative
import KYPortableCohenFamilyHS

/-! The paper's support buckets as actual set codes in an arbitrary
source model. Candidate names range over a bounded, model-owned
descendant pool; a fixed support index is an internal object. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS GroundNameAction
open PortableMove
open PortableCohen (LiteralGroupLaws)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 750000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Fixed (Q G Inc Act z n a : A) : Prop :=
  ∀ h, R h G → R (pair R M n h) Inc → Moves R M Q Act h z a a

def fixedAt {m : ℕ} (Q G Inc Act z n a : Fin m) : Formula m :=
  Axioms.all (Axioms.imp ((Formula.mem 0 G.succ).and (pairMemAt Inc.succ n.succ 0))
    (moveQueryAt a.succ a.succ Q.succ Act.succ 0 z.succ))

theorem realize_fixedAt {m} (Q G Inc Act z n a : Fin m) (ρ : Fin m → A) :
    realize R (fixedAt Q G Inc Act z n a) ρ ↔ Fixed R M (ρ Q) (ρ G) (ρ Inc) (ρ Act) (ρ z) (ρ n) (ρ a) := by
  simp only [fixedAt,Fixed,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_pairMemAt_any R M,realize_moveQuery R M,and_imp]
  rfl

/-- Actual same-index conjugation. Merely transporting a support to
some different index does not make the nth bucket invariant. -/
def SameIndexConjugation (Q G I Inc Act : A) : Prop :=
  ∀ g, R g G → ∀ n, R n I → ∀ h, R h G → R (pair R M n h) Inc →
    ∃ f k, R f G ∧ R (pair R M n f) Inc ∧
      CondCompose R M Q Act f g k ∧ CondTriangle R M Q Act g h k

theorem fixed_moves_forward {Q G I Inc Act z n g a b : A}
    (norm : SameIndexConjugation R M Q G I Inc Act) (hg : R g G) (hn : R n I)
    (hm : Moves R M Q Act g z a b) (h : Fixed R M Q G Inc Act z n a) :
    Fixed R M Q G Inc Act z n b := by
  intro k hk hkn
  obtain ⟨f,l,hf,hfn,hc,ht⟩ := norm g hg n hn k hk hkn
  exact moves_triangle R M ht hm (moves_compose R M hc (h f hf hfn) hm)

theorem fixed_moves_iff {Q G I Inc Act z n g a b : A}
    (law : LiteralGroupLaws R M Q G I Inc Act)
    (norm : SameIndexConjugation R M Q G I Inc Act) (hg : R g G) (hn : R n I)
    (hm : Moves R M Q Act g z a b) :
    Fixed R M Q G Inc Act z n a ↔ Fixed R M Q G Inc Act z n b := by
  obtain ⟨h,hh,ih⟩ := law.inv g hg
  exact ⟨fixed_moves_forward R M norm hg hn hm,
    fixed_moves_forward R M norm hh hn (moves_inverse R M ih hm)⟩

def DescPool (Q a D : A) : Prop :=
  ∀ y, R y D ↔ RankedReach R M Q a y

theorem exists_desc_pool (Q a : A) : ∃ D, DescPool R M Q a D := by
  obtain ⟨B,hB,ha,_⟩ := childCover_of_ZF R M Q a a
  let d := InternalZF.sep R M B (reachDef R M Q a)
  refine ⟨d,fun y => (mem_sep R M B (reachDef R M Q a) y).trans ?_⟩
  exact ⟨And.right,fun h => ⟨rankedReach_mem_closed R M h ha hB,h⟩⟩

theorem desc_pool_childClosed {Q a D : A} (h : DescPool R M Q a D) : ChildClosed R M Q D :=
  fun y hy z hz => (h z).2 (rankedReach_child R M ((h y).1 hy) hz)

theorem closedHS_of_descendant {Q G I Inc Act z a y : A}
    (ha : ClosedHS R M a Q G I Inc Act z) (hy : RankedReach R M Q a y) :
    ClosedHS R M y Q G I Inc Act z := by
  obtain ⟨D,haD,hD,loc⟩ := ha
  exact ⟨D,rankedReach_mem_closed R M hy haD hD,hD,loc⟩

def MovesPool (Q Act g z D : A) : Prop :=
  (∀ a, R a D → ∃ b, R b D ∧ Moves R M Q Act g z a b) ∧
  (∀ b, R b D → ∃ a, R a D ∧ Moves R M Q Act g z a b)

theorem desc_pool_moves {Q G I Inc Act z g a D : A} (hd : DescPool R M Q a D)
    (law : LiteralGroupLaws R M Q G I Inc Act) (hg : R g G) (ha : Moves R M Q Act g z a a) :
    MovesPool R M Q Act g z D := by
  obtain ⟨h,_,ih⟩ := law.inv g hg
  constructor
  · intro x hx
    obtain ⟨y,hy,hm⟩ := moves_descendant R M (moves_inverse R M ih ha) ((hd x).1 hx)
    exact ⟨y,(hd y).2 hy,moves_inverse R M (fun q p hq hp => (ih p q hp hq).symm) hm⟩
  · intro y hy
    obtain ⟨x,hx,hm⟩ := moves_descendant R M ha ((hd y).1 hy)
    exact ⟨x,(hd x).2 hx,hm⟩

def BucketRoot (Q G Inc Act z top D n b : A) : Prop :=
  ∀ w, R w b ↔ ∃ a, R a D ∧ Fixed R M Q G Inc Act z n a ∧ w=pair R M top a

def bucketEntryAt {m} (Q G Inc Act z top D n w : Fin m) : Formula m :=
  .ex ((Formula.mem 0 D.succ).and
    ((fixedAt Q.succ G.succ Inc.succ Act.succ z.succ n.succ 0).and (pairAt w.succ top.succ 0)))

theorem realize_bucketEntryAt {m} (Q G Inc Act z top D n w : Fin m) (ρ : Fin m → A) :
    realize R (bucketEntryAt Q G Inc Act z top D n w) ρ ↔
      ∃ a, R a (ρ D) ∧ Fixed R M (ρ Q) (ρ G) (ρ Inc) (ρ Act) (ρ z) (ρ n) a ∧ ρ w=pair R M (ρ top) a := by
  simp only [bucketEntryAt,realize,realize_fixedAt R M,realize_pairAt_any R M]
  rfl

def bucketAt {m} (Q G Inc Act z top D n b : Fin m) : Formula m :=
  Axioms.all (Axioms.equiv (Formula.mem 0 b.succ)
    (bucketEntryAt Q.succ G.succ Inc.succ Act.succ z.succ top.succ D.succ n.succ 0))

theorem realize_bucketAt {m} (Q G Inc Act z top D n b : Fin m) (ρ : Fin m → A) :
    realize R (bucketAt Q G Inc Act z top D n b) ρ ↔
      BucketRoot R M (ρ Q) (ρ G) (ρ Inc) (ρ Act) (ρ z) (ρ top) (ρ D) (ρ n) (ρ b) := by
  simp only [bucketAt,BucketRoot,Axioms.realize_all,Axioms.realize_equiv,realize,realize_bucketEntryAt R M]
  rfl

theorem existsUnique_bucket_root (Q G Inc Act z top D n : A) :
    ∃! b, BucketRoot R M Q G Inc Act z top D n b := by
  let φ : Def R (fun w => ∃ a, R a D ∧ Fixed R M Q G Inc Act z n a ∧ w=pair R M top a) :=
    ⟨8,bucketEntryAt 1 2 3 4 5 6 7 8 0,![Q,G,Inc,Act,z,top,D,n],fun w =>
      realize_bucketEntryAt R M 1 2 3 4 5 6 7 8 0 (extend w ![Q,G,Inc,Act,z,top,D,n])⟩
  let B := product R M (single R M top) D
  let b := InternalZF.sep R M B φ
  have h (w : A) : R w b ↔ ∃ a, R a D ∧ Fixed R M Q G Inc Act z n a ∧ w=pair R M top a := by
    refine (mem_sep R M B φ w).trans ⟨And.right,?_⟩
    rintro ⟨a,ha,hf,rfl⟩
    exact ⟨(pair_mem_product R M _ _ _ _).2 ⟨(mem_single R M top top).2 rfl,ha⟩,a,ha,hf,rfl⟩
  exact ⟨b,h,fun c hc => ext R M c b (fun w => (hc w).trans (h w).symm)⟩

theorem bucket_root_entry {Q G Inc Act z top D n b : A}
    (h : BucketRoot R M Q G Inc Act z top D n b) (p a : A) :
    R (pair R M p a) b ↔ p=top ∧ R a D ∧ Fixed R M Q G Inc Act z n a := by
  constructor
  · intro hp
    obtain ⟨v,hv,hf,he⟩ := (h _).1 hp
    obtain ⟨ep,ev⟩ := pair_inj R M he
    exact ⟨ep,ev.symm ▸ hv,ev.symm ▸ hf⟩
  · rintro ⟨rfl,hp,hf⟩
    exact (h _).2 ⟨a,hp,hf,rfl⟩

theorem bucket_fixed_by_pool_move {Q G I Inc Act z top D n b g : A}
    (law : LiteralGroupLaws R M Q G I Inc Act)
    (norm : SameIndexConjugation R M Q G I Inc Act) (hg : R g G) (hn : R n I)
    (ht : R top Q) (htg : CondMove R M Act g top top)
    (hm : MovesPool R M Q Act g z D) (h : BucketRoot R M Q G Inc Act z top D n b) :
    Moves R M Q Act g z b b := by
  apply (moves_iff_steps R M Q Act g z b b).2
  constructor
  · intro p a _ ha
    obtain ⟨ep,haD,hfa⟩ := (bucket_root_entry R M h p a).1 ha
    subst p
    obtain ⟨a',ha'D,ha'⟩ := hm.1 a haD
    exact ⟨top,a',ht,(bucket_root_entry R M h top a').2
      ⟨rfl,ha'D,(fixed_moves_iff R M law norm hg hn ha').1 hfa⟩,htg,ha'⟩
  · intro p a' _ ha'
    obtain ⟨ep,ha'D,hfa'⟩ := (bucket_root_entry R M h p a').1 ha'
    subst p
    obtain ⟨a,haD,ha⟩ := hm.2 a' ha'D
    exact ⟨top,a,ht,(bucket_root_entry R M h top a).2
      ⟨rfl,haD,(fixed_moves_iff R M law norm hg hn ha).2 hfa'⟩,htg,ha⟩

theorem bucket_inherits_fix {Q G I Inc Act z top a D n b g : A}
    (law : LiteralGroupLaws R M Q G I Inc Act)
    (norm : SameIndexConjugation R M Q G I Inc Act) (hg : R g G) (hn : R n I)
    (ht : R top Q) (htg : CondMove R M Act g top top)
    (Dsc : DescPool R M Q a D) (ha : Moves R M Q Act g z a a)
    (h : BucketRoot R M Q G Inc Act z top D n b) :
    Moves R M Q Act g z b b :=
  bucket_fixed_by_pool_move R M law norm hg hn ht htg (desc_pool_moves R M Dsc law hg ha) h

theorem bucket_closedHS {Q G I Inc Act z top a D n b : A}
    (law : LiteralGroupLaws R M Q G I Inc Act)
    (norm : SameIndexConjugation R M Q G I Inc Act) (hn : R n I)
    (ht : R top Q) (htop : ∀ g, R g G → CondMove R M Act g top top)
    (Dsc : DescPool R M Q a D) (ha : ClosedHS R M a Q G I Inc Act z)
    (h : BucketRoot R M Q G Inc Act z top D n b) :
    ClosedHS R M b Q G I Inc Act z := by
  have loc := (closedHS_iff_every_internal_descendant R M a Q G I Inc Act z).1 ha a (fun _ h _ => h)
  obtain ⟨m,hm,hFix⟩ := (uniformSym_exact R M a Q G I Inc Act z).1 loc.2
  apply closedHS_of_children R M
  · apply PortableSlice.localOK_of_rows R M
    · intro w hw
      obtain ⟨y,_,_,he⟩ := (h w).1 hw
      exact ⟨top,ht,y,he⟩
    · exact ⟨m,hm,fun g hg hmg => bucket_inherits_fix R M law norm hg hn ht (htop g hg)
        Dsc (hFix g hg hmg) h⟩
  · rintro y ⟨p,_,hp⟩
    exact closedHS_of_descendant R M ha ((Dsc y).1 ((bucket_root_entry R M h p y).1 hp).2.1)

#print axioms existsUnique_bucket_root
#print axioms bucket_closedHS
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket
