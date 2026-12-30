import KYPortableBucketRoots

/-! The full internal-omega sequence of support buckets is one actual
symmetric name. Its root is obtained by model-internal Replacement on
the model's omega, not by a metatheoretic Nat-indexed list. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableMove PortableCheck
open PortableCohen (existsUnique_graph_root LiteralGroupLaws)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 800000
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def BucketSeqItem (Q G Inc Act z top D n w : A) : Prop :=
  ∃ c b, Check R top n c ∧ BucketRoot R M Q G Inc Act z top D n b ∧
    w=pair R M top (PortableSlice.pairName R M top c b)

def bucketSeqItemAt {m} (Q G Inc Act z top D n w : Fin m) : Formula m :=
  let u (i : Fin m) := i.succ.succ.succ
  .ex (.ex (.ex ((checkAt (u top) (u n) 2).and
    ((bucketAt (u Q) (u G) (u Inc) (u Act) (u z) (u top) (u D) (u n) 1).and
      ((PortableSlice.pairNameAt (u top) 2 1 0).and (pairAt (u w) (u top) 0))))))

theorem realize_bucketSeqItemAt {m} (Q G Inc Act z top D n w : Fin m) (ρ : Fin m → A) :
    realize R (bucketSeqItemAt Q G Inc Act z top D n w) ρ ↔
      BucketSeqItem R M (ρ Q) (ρ G) (ρ Inc) (ρ Act) (ρ z) (ρ top) (ρ D) (ρ n) (ρ w) := by
  simp only [bucketSeqItemAt,BucketSeqItem,realize_checkAt R,realize_bucketAt R M,
    PortableSlice.realize_pairNameAt R M,realize_pairAt_any R M,realize]
  exact ⟨fun ⟨c,b,p,hc,hb,ep,ew⟩ => ⟨c,b,hc,hb,ew.trans (congrArg (pair R M (ρ top)) ep)⟩,
    fun ⟨c,b,hc,hb,ew⟩ => ⟨c,b,_,hc,hb,rfl,ew⟩⟩

def BucketSequence (Q G Inc Act z top D Ω t : A) : Prop :=
  ∀ w, R w t ↔ ∃ n, R n Ω ∧ BucketSeqItem R M Q G Inc Act z top D n w

theorem existsUnique_bucket_sequence (Q G Inc Act z top D Ω : A) :
    ∃! t, BucketSequence R M Q G Inc Act z top D Ω t := by
  let φ : Formula 9 := bucketSeqItemAt 2 3 4 5 6 7 8 1 0
  let ρ : Fin 7 → A := ![Q,G,Inc,Act,z,top,D]
  have read (n w : A) : realize R φ (extend w (extend n ρ)) ↔ BucketSeqItem R M Q G Inc Act z top D n w :=
    realize_bucketSeqItemAt R M 2 3 4 5 6 7 8 1 0 (extend w (extend n ρ))
  have unique (n : A) (_ : R n Ω) : ∃! w, realize R φ (extend w (extend n ρ)) := by
    obtain ⟨c,hc,hcU⟩ := existsUnique_check R M top n
    obtain ⟨b,hb,hbU⟩ := existsUnique_bucket_root R M Q G Inc Act z top D n
    refine ⟨_,(read n _).2 ⟨c,b,hc,hb,rfl⟩,?_⟩
    intro w hw
    obtain ⟨c',b',hc',hb',he⟩ := (read n w).1 hw
    exact he.trans (congrArg (pair R M top)
      (congrArg₂ (PortableSlice.pairName R M top) (hcU c' hc') (hbU b' hb')))
  obtain ⟨t,ht,_⟩ := existsUnique_graph_root R M φ ρ Ω unique
  have exactT (w : A) : R w t ↔ ∃ n, R n Ω ∧ BucketSeqItem R M Q G Inc Act z top D n w :=
    (ht w).trans (exists_congr (fun n => Iff.rfl.and (read n w)))
  exact ⟨t,exactT,fun s hs => ext R M s t (fun w => (hs w).trans (exactT w).symm)⟩

theorem bucket_sequence_entry {Q G Inc Act z top D Ω t : A}
    (h : BucketSequence R M Q G Inc Act z top D Ω t) (q w : A) :
    R (pair R M q w) t ↔ q=top ∧
      ∃ n c b, R n Ω ∧ Check R top n c ∧ BucketRoot R M Q G Inc Act z top D n b ∧
        w=PortableSlice.pairName R M top c b := by
  rw [h]
  constructor
  · rintro ⟨n,hn,c,b,hc,hb,he⟩
    obtain ⟨hq,hw⟩ := pair_inj R M he
    exact ⟨hq,n,c,b,hn,hc,hb,hw⟩
  · rintro ⟨hq,n,c,b,hn,hc,hb,he⟩
    subst q
    exact ⟨n,hn,c,b,hc,hb,congrArg (pair R M top) he⟩

structure BucketActions (Q G I Inc Act top Ω : A) : Prop where
  groupLaws : LiteralGroupLaws R M Q G I Inc Act
  normal : SameIndexConjugation R M Q G I Inc Act
  index_exact : Ω = I
  topCondition : R top Q
  topLargest : ∀ p, R p Q → le R p top
  topFixed : ∀ g, R g G → CondMove R M Act g top top
  nonempty : ∃ i, R i I
  meet : PortableSlice.MeetSupports R M G I Inc

theorem bucket_sequence_closedHS {Q G I Inc Act top Ω z a D t : A}
    (S : BucketActions R M Q G I Inc Act top Ω) (pool : DescPool R M Q a D)
    (ha : ClosedHS R M a Q G I Inc Act z)
    (hs : BucketSequence R M Q G Inc Act z top D Ω t) :
    ClosedHS R M t Q G I Inc Act z := by
  have loc := (closedHS_iff_every_internal_descendant R M a Q G I Inc Act z).1 ha a (fun _ h _ => h)
  obtain ⟨m,hm,hFix⟩ := (uniformSym_exact R M a Q G I Inc Act z).1 loc.2
  have fixed (g : A) (hg : R g G) (hmg : R (pair R M m g) Inc) :
      Moves R M Q Act g z t t := by
    apply (moves_iff_steps R M Q Act g z t t).2
    have one (p y : A) (he : R (pair R M p y) t) :
        ∃ q v, R q Q ∧ R (pair R M q v) t ∧ CondMove R M Act g p q ∧ Moves R M Q Act g z y v := by
      obtain ⟨ep,n,c,b,hn,hc,hb,ey⟩ := (bucket_sequence_entry R M hs p y).1 he
      subst p
      subst y
      have cm := check_moves R M (z:=z) hc S.topCondition (S.topFixed g hg)
      have bm := bucket_inherits_fix R M S.groupLaws S.normal hg (S.index_exact ▸ hn)
        S.topCondition (S.topFixed g hg) pool (hFix g hg hmg) hb
      exact ⟨top,_,S.topCondition,he,S.topFixed g hg,
        PortableSlice.pairName_move R M S.topCondition (S.topFixed g hg) cm bm⟩
    constructor
    · intro p y _ he
      exact one p y he
    · intro p y _ he
      obtain ⟨ep,n,c,b,hn,hc,hb,ey⟩ := (bucket_sequence_entry R M hs p y).1 he
      subst p
      subst y
      have cm := check_moves R M (z:=z) hc S.topCondition (S.topFixed g hg)
      have bm := bucket_inherits_fix R M S.groupLaws S.normal hg (S.index_exact ▸ hn)
        S.topCondition (S.topFixed g hg) pool (hFix g hg hmg) hb
      exact ⟨top,_,S.topCondition,he,S.topFixed g hg,
        PortableSlice.pairName_move R M S.topCondition (S.topFixed g hg) cm bm⟩
  apply closedHS_of_children R M
  · apply PortableSlice.localOK_of_rows R M
    · intro w hw
      obtain ⟨n,_,c,b,_,_,e⟩ := (hs w).1 hw
      exact ⟨top,S.topCondition,PortableSlice.pairName R M top c b,e⟩
    · exact ⟨m,hm,fixed⟩
  · rintro y ⟨p,_,hy⟩
    obtain ⟨_,n,c,b,hn,hc,hb,ey⟩ := (bucket_sequence_entry R M hs p y).1 hy
    subst y
    obtain ⟨i,hi⟩ := S.nonempty
    have cHS : ClosedHS R M c Q G I Inc Act z := check_closedHS R M hc S.topCondition hi S.topFixed
    have bHS := bucket_closedHS R M S.groupLaws S.normal (S.index_exact ▸ hn)
      S.topCondition S.topFixed pool ha hb
    have op {x y : A} (hx : ClosedHS R M x Q G I Inc Act z) (hy : ClosedHS R M y Q G I Inc Act z) :
        ClosedHS R M (PortableSlice.doubleName R M top x y) Q G I Inc Act z :=
      PortableSlice.doubleName_closedHS R M S.topCondition S.topFixed S.meet hx hy
    exact op (op cHS cHS) (op cHS bHS)

variable (Q G I Inc Act top Ω : A)
local notation "zero" => InternalOmega.zero R M
local notation "Val" => nativeValues R M Q G I Inc Act
local notation "HS" => HSCode R nativeLanguage Val

structure BucketSequenceData (a : HS) where
  pool : A
  exactPool : DescPool R M Q a.val pool
  graph : HS
  exactGraph : BucketSequence R M Q G Inc Act zero top pool Ω graph.val
  bucket : {n : A // R n Ω} → HS
  exactBucket : ∀ n, BucketRoot R M Q G Inc Act zero top pool n.val (bucket n).val

theorem exists_native_bucket_sequence (S : BucketActions R M Q G I Inc Act top Ω) (a : HS) :
    Nonempty (BucketSequenceData R M Q G I Inc Act top Ω a) := by
  obtain ⟨D,hD⟩ := exists_desc_pool R M Q a.val
  obtain ⟨t,ht,_⟩ := existsUnique_bucket_sequence R M Q G Inc Act zero top D Ω
  have read (x : A) : realize R nativeLanguage.hs (extend x Val) ↔ ClosedHS R M x Q G I Inc Act zero :=
    realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend x Val)
  have ha := (read a.val).1 a.property
  have ex (n : {n : A // R n Ω}) : ∃ b : HS, BucketRoot R M Q G Inc Act zero top D n.val b.val := by
    obtain ⟨b,hb,_⟩ := existsUnique_bucket_root R M Q G Inc Act zero top D n.val
    exact ⟨⟨b,(read b).2 (bucket_closedHS R M S.groupLaws S.normal
      (S.index_exact ▸ n.property) S.topCondition S.topFixed hD ha hb)⟩,hb⟩
  exact ⟨⟨D,hD,⟨t,(read t).2 (bucket_sequence_closedHS R M S hD ha ht)⟩,ht,
    fun n => (ex n).choose,fun n => (ex n).choose_spec⟩⟩

#print axioms existsUnique_bucket_sequence
#print axioms exists_native_bucket_sequence
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableBucket
