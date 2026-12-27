
import KYGroundOrbitAdmission

/-! Finite ordinal check codes are not supplied as an arbitrary ω-list.
A finite prefix certifies the canonical top-labelled recursion, and one
ground Replacement instance collects the whole fixed code table. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames KYForcingNames.Name GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open UniformSupportChoice.ActualNameBridge (actualSeqName)
open KYFinalRank (ωSet natSet mem_ωSet natSet_inj)
open scoped Classical

universe u

theorem natSet_zero : natSet.{u} 0 = ∅ := by
  unfold natSet
  rw [Nat.cast_zero,Ordinal.toZFSet_zero]

theorem natSet_succ (n : ℕ) : natSet.{u} (n+1) = insert (natSet n) (natSet n) := by
  unfold natSet
  rw [Nat.cast_succ,Ordinal.toZFSet_add_one]

theorem mem_natSet_iff (x : ZFSet.{u}) (n : ℕ) :
    x∈natSet n ↔ ∃ m<n, x=natSet m := by
  unfold natSet
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp (ha.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨m,by exact_mod_cast ha,rfl⟩
  · rintro ⟨m,hm,rfl⟩
    exact ⟨m,by exact_mod_cast hm,rfl⟩

variable {P : Type u}

theorem insert_ground (C : CodedGround P) (M : GroundModelZF C)
    {x a : ZFSet.{u}} (hx : x∈C.ground) (ha : a∈C.ground) :
    insert x a ∈ C.ground := by
  have he : insert x a = ZFSet.sUnion ({({x} : ZFSet.{u}),a} : ZFSet.{u}) := by
    ext z
    rw [ZFSet.mem_insert_iff,ZFSet.mem_sUnion]
    constructor
    · rintro (rfl|hz)
      · exact ⟨{z},ZFSet.mem_pair.mpr (Or.inl rfl),ZFSet.mem_singleton.mpr rfl⟩
      · exact ⟨a,ZFSet.mem_pair.mpr (Or.inr rfl),hz⟩
    · rintro ⟨b,hb,hz⟩
      rcases ZFSet.mem_pair.mp hb with rfl|rfl
      · exact Or.inl (ZFSet.mem_singleton.mp hz)
      · exact Or.inr hz
  rw [he]
  exact sUnion_ground C M (pair_ground C M (singleton_ground C M hx) ha)

noncomputable def natCheckCode (q : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => insert (ZFSet.pair q (natCheckCode q n)) (natCheckCode q n)

theorem natCheck_ground (C : CodedGround P) (M : GroundModelZF C)
    (q : GroundType C) (n : ℕ) : natCheckCode q.val n∈C.ground := by
  induction n with
  | zero => exact empty_ground C M
  | succ n ih => exact insert_ground C M (rawPair_ground C M q.property ih) ih

theorem mem_natCheckCode (q b : ZFSet.{u}) (n : ℕ) :
    b ∈ natCheckCode q n ↔ ∃ i<n, b=ZFSet.pair q (natCheckCode q i) := by
  induction n with
  | zero => simp [natCheckCode]
  | succ n ih =>
    rw [natCheckCode, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl|⟨i,hi,he⟩)
      · exact ⟨n,Nat.lt_succ_self n,rfl⟩
      · exact ⟨i,hi.trans (Nat.lt_succ_self n),he⟩
    · rintro ⟨i,hi,he⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
      · exact Or.inr ⟨i,hl,he⟩
      · exact Or.inl he

theorem generic_check_entry_iff {top p : P} (x : ZFSet.{u}) (v : Name P) :
    (p,v) ∈ (Name.check top x).entries ↔ p=top ∧ ∃ y∈x, v=Name.check top y := by
  induction x using Quotient.inductionOn with
  | _ z =>
    rcases z with ⟨J,f⟩
    change (p,v) ∈ (Name.check top (ZFSet.mk ⟨J,f⟩)).entries ↔ _
    rw [Name.check_mk]
    constructor
    · rintro ⟨i,hi⟩
      have hp : top=p := congrArg Prod.fst hi
      have hv : Name.mk (RawName.check top (f i))=v := congrArg Prod.snd hi
      exact ⟨hp.symm,ZFSet.mk (f i),ZFSet.mk_mem_iff.mpr ⟨i,PSet.Equiv.rfl⟩,
        hv.symm.trans (Name.check_mk _ _).symm⟩
    · rintro ⟨hp,y,hy,rfl⟩
      have hy' : ZFSet.mk y.out ∈ ZFSet.mk (⟨J,f⟩ : PSet.{u}) := (ZFSet.mk_out y).symm ▸ hy
      obtain ⟨i,hi⟩ := ZFSet.mk_mem_iff.mp hy'
      have he : ZFSet.mk (f i)=y := (ZFSet.sound hi).symm.trans (ZFSet.mk_out y)
      exact ⟨i,Prod.ext hp.symm ((Name.check_mk _ _).symm.trans (congrArg (Name.check top) he))⟩

theorem decode_natCheck (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (top : P) (n : ℕ) :
    C.decode (natCheckCode (C.condCode top) n)=some (Name.check top (natSet n)) := by
  have hq := C.transitive (D.conditionMem top) D.conditionGround
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply decode_literal_root C D (natCheck_ground C M ⟨_,hq⟩ n)
    · intro z hz
      obtain ⟨m,hm,he⟩ := (mem_natCheckCode _ _ _).mp hz
      exact ⟨top,_,_,he,ih m hm⟩
    · intro p w
      rw [generic_check_entry_iff]
      constructor
      · rintro ⟨rfl,y,hy,rfl⟩
        obtain ⟨m,hm,rfl⟩ := (mem_natSet_iff _ _).mp hy
        exact ⟨_,(mem_natCheckCode _ _ _).mpr ⟨m,hm,rfl⟩,ih m hm⟩
      · rintro ⟨b,hb,hdec⟩
        obtain ⟨m,hm,he⟩ := (mem_natCheckCode _ _ _).mp hb
        obtain ⟨hp,hb'⟩ := ZFSet.pair_injective he
        subst b
        exact ⟨D.conditionInjective hp,_,(mem_natSet_iff _ _).mpr ⟨m,hm,rfl⟩,
          Option.some.inj (hdec.symm.trans (ih m hm))⟩

noncomputable def natCodePrefix (q : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => insert (ZFSet.pair (natSet n) (natCheckCode q n)) (natCodePrefix q n)

theorem mem_natCodePrefix (q b : ZFSet.{u}) (n : ℕ) :
    b ∈ natCodePrefix q n ↔ ∃ i<n, b=ZFSet.pair (natSet i) (natCheckCode q i) := by
  induction n with
  | zero => simp [natCodePrefix]
  | succ n ih =>
    rw [natCodePrefix,ZFSet.mem_insert_iff,ih]
    constructor
    · rintro (rfl|⟨i,hi,he⟩)
      · exact ⟨n,Nat.lt_succ_self n,rfl⟩
      · exact ⟨i,hi.trans (Nat.lt_succ_self n),he⟩
    · rintro ⟨i,hi,he⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
      · exact Or.inr ⟨i,hl,he⟩
      · exact Or.inl he

theorem natCodePrefix_ground (C : CodedGround P) (M : GroundModelZF C)
    (q : GroundType C) (hω : ωSet∈C.ground) (n : ℕ) : natCodePrefix q.val n∈C.ground := by
  induction n with
  | zero => exact empty_ground C M
  | succ n ih =>
    exact insert_ground C M (rawPair_ground C M
      (C.transitive ((mem_ωSet _).mpr ⟨n,rfl⟩) hω) (natCheck_ground C M q n)) ih

def insertAt {n : ℕ} (z a b : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 z.succ) (Axioms.disj (.eq 0 a.succ) (.mem 0 b.succ)))

theorem realize_insertAt (C : CodedGround P) {n : ℕ} (z a b : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (insertAt z a b) ρ ↔ (ρ z).val=insert (ρ a).val (ρ b).val := by
  simp only [insertAt,Axioms.realize_all,Axioms.realize_equiv,Axioms.realize_disj,realize]
  change (∀ x : GroundType C, x.val∈(ρ z).val ↔ x=ρ a ∨ x.val∈(ρ b).val) ↔ _
  constructor
  · intro h
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hx
      exact ((h ⟨x,C.transitive hx (ρ z).property⟩).mp hx).imp (congrArg Subtype.val) id
    · rintro (rfl|hx)
      · exact (h _).mpr (Or.inl rfl)
      · exact (h ⟨x,C.transitive hx (ρ b).property⟩).mpr (Or.inr hx)
  · intro h x
    rw [h,ZFSet.mem_insert_iff]
    exact or_congr Subtype.ext_iff.symm Iff.rfl

def functionalAt {n : ℕ} (t : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.all (Axioms.imp
    (.and (pairMemAt t.succ.succ.succ 2 1) (pairMemAt t.succ.succ.succ 2 0)) (.eq 1 0))))

theorem realize_functionalAt (C : CodedGround P) (M : GroundModelZF C)
    {n : ℕ} (t : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (functionalAt t) ρ ↔ KYFinalRank.Functional (ρ t).val := by
  simp only [functionalAt,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairMemAt C M]
  change (∀ i a b : GroundType C,
    ZFSet.pair i.val a.val∈(ρ t).val ∧ ZFSet.pair i.val b.val∈(ρ t).val → a=b) ↔ _
  constructor
  · intro h i a b ha hb
    obtain ⟨hi,hag⟩ := pair_components_ground C (ρ t).property ha
    obtain ⟨_,hbg⟩ := pair_components_ground C (ρ t).property hb
    exact congrArg Subtype.val (h ⟨i,hi⟩ ⟨a,hag⟩ ⟨b,hbg⟩ ⟨ha,hb⟩)
  · rintro h i a b ⟨ha,hb⟩
    exact Subtype.ext (h _ _ _ ha hb)

def nextCodeAt {n : ℕ} (t q i : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.and (insertAt 3 i.succ.succ.succ.succ i.succ.succ.succ.succ)
    (.and (pairMemAt t.succ.succ.succ.succ i.succ.succ.succ.succ 2)
      (.and (pairMemAt t.succ.succ.succ.succ 3 1)
        (.and (pairAt 0 q.succ.succ.succ.succ 2) (insertAt 1 0 2))))))))

theorem realize_nextCodeAt (C : CodedGround P) (M : GroundModelZF C)
    {n : ℕ} (t q i : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (nextCodeAt t q i) ρ ↔
      ∃ a b : ZFSet.{u}, ZFSet.pair (ρ i).val a∈(ρ t).val ∧
        ZFSet.pair (insert (ρ i).val (ρ i).val) b∈(ρ t).val ∧
        b=insert (ZFSet.pair (ρ q).val a) a := by
  simp only [nextCodeAt,realize,realize_pairMemAt C M,ground_realize_pairAt C M,realize_insertAt]
  change (∃ j a b e : GroundType C,
    j.val=insert (ρ i).val (ρ i).val ∧ ZFSet.pair (ρ i).val a.val∈(ρ t).val ∧
      ZFSet.pair j.val b.val∈(ρ t).val ∧ e.val=ZFSet.pair (ρ q).val a.val ∧
      b.val=insert e.val a.val) ↔ _
  constructor
  · rintro ⟨j,a,b,e,hj,ha,hb,he,hs⟩
    exact ⟨a.val,b.val,ha,hj ▸ hb,he ▸ hs⟩
  · rintro ⟨a,b,ha,hb,hs⟩
    have hag := (pair_components_ground C (ρ t).property ha).2
    have hbg := (pair_components_ground C (ρ t).property hb).2
    refine ⟨⟨_,insert_ground C M (ρ i).property (ρ i).property⟩,⟨a,hag⟩,⟨b,hbg⟩,
      ⟨_,rawPair_ground C M (ρ q).property hag⟩,rfl,ha,hb,rfl,hs⟩

def runAt {n : ℕ} (t q zero i : Fin n) : Formula n :=
  .and (pairMemAt t zero zero) (.and (functionalAt t)
    (Axioms.all (Axioms.imp (.mem 0 i.succ) (nextCodeAt t.succ q.succ 0))))

theorem realize_runAt (C : CodedGround P) (M : GroundModelZF C)
    {n : ℕ} (t q zero i : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (runAt t q zero i) ρ ↔
      ZFSet.pair (ρ zero).val (ρ zero).val ∈ (ρ t).val ∧
        KYFinalRank.Functional (ρ t).val ∧
        ∀ j∈(ρ i).val, ∃ a b : ZFSet.{u}, ZFSet.pair j a∈(ρ t).val ∧
          ZFSet.pair (insert j j) b∈(ρ t).val ∧
          b=insert (ZFSet.pair (ρ q).val a) a := by
  simp only [runAt,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairMemAt C M,
    realize_functionalAt C M,realize_nextCodeAt C M]
  refine and_congr_right' (and_congr_right' ?_)
  exact ⟨fun h j hj => h ⟨j,C.transitive hj (ρ i).property⟩ hj,fun h j hj => h j.val hj⟩

def checkOutput : Formula 4 :=
  .ex (.ex (.and (pairAt 2 3 1) (.and (pairMemAt 0 3 1) (runAt 0 4 5 3))))

theorem checkOutput_correct (C : CodedGround P) (M : GroundModelZF C)
    (q : GroundType C) (hω : ωSet∈C.ground) (n : ℕ) (out : GroundType C) :
    let z : GroundType C := ⟨∅,empty_ground C M⟩
    let i : GroundType C := ⟨natSet n,C.transitive ((mem_ωSet _).mpr ⟨n,rfl⟩) hω⟩
    realize GroundMem checkOutput (extend out (extend i (extend q (extend z Axioms.emptyEnv)))) ↔
      out.val=ZFSet.pair (natSet n) (natCheckCode q.val n) := by
  intro zero i
  simp only [checkOutput,realize,ground_realize_pairAt C M,realize_pairMemAt C M,realize_runAt C M]
  change (∃ a t : GroundType C, out.val=ZFSet.pair (natSet n) a.val ∧
    ZFSet.pair (natSet n) a.val∈t.val ∧ ZFSet.pair (∅ : ZFSet.{u}) ∅∈t.val ∧
    KYFinalRank.Functional t.val ∧ (∀ j∈natSet n, ∃ x y,
      ZFSet.pair j x∈t.val ∧ ZFSet.pair (insert j j) y∈t.val ∧
      y=insert (ZFSet.pair q.val x) x)) ↔ _
  constructor
  · rintro ⟨a,t,hz,ha,hzero,ht,hstep⟩
    have exactCode (k : ℕ) (hk : k≤n) : ZFSet.pair (natSet k) (natCheckCode q.val k)∈t.val := by
      induction k with
      | zero => simpa only [natSet_zero,natCheckCode] using hzero
      | succ k ih =>
        have hlt : k<n := Nat.lt_of_succ_le hk
        have hmem := (mem_natSet_iff _ _).mpr ⟨k,hlt,rfl⟩
        obtain ⟨x,y,hx,hy,he⟩ := hstep (natSet k) hmem
        have hx' := ht _ _ _ hx (ih hlt.le)
        subst x
        rw [←natSet_succ,he] at hy
        exact hy
    rw [hz,ht _ _ _ ha (exactCode n le_rfl)]
  · intro hz
    let a : GroundType C := ⟨_,natCheck_ground C M q n⟩
    let t : GroundType C := ⟨_,natCodePrefix_ground C M q hω (n+1)⟩
    refine ⟨a,t,hz,(mem_natCodePrefix _ _ _).mpr ⟨n,Nat.lt_succ_self n,rfl⟩,?_,?_,?_⟩
    · exact (mem_natCodePrefix _ _ _).mpr ⟨0,Nat.succ_pos n,by rw [natSet_zero,natCheckCode]⟩
    · intro j x y hx hy
      obtain ⟨k,_,hk⟩ := (mem_natCodePrefix _ _ _).mp hx
      obtain ⟨l,_,hl⟩ := (mem_natCodePrefix _ _ _).mp hy
      obtain ⟨hk₁,hk₂⟩ := ZFSet.pair_injective hk
      obtain ⟨hl₁,hl₂⟩ := ZFSet.pair_injective hl
      have he := natSet_inj (hk₁.symm.trans hl₁)
      exact hk₂.trans (he.symm ▸ hl₂.symm)
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := (mem_natSet_iff _ _).mp hj
      refine ⟨natCheckCode q.val k,natCheckCode q.val (k+1),?_,?_,rfl⟩
      · exact (mem_natCodePrefix _ _ _).mpr ⟨k,hk.trans (Nat.lt_succ_self n),rfl⟩
      · exact (mem_natCodePrefix _ _ _).mpr ⟨k+1,Nat.succ_lt_succ hk,by rw [natSet_succ]⟩

/-- The actual complete check-code table is constructed by one ground
Replacement instance from the explicit finite recursion certificate. -/
theorem derive_natCheckTable (C : CodedGround P) (M : GroundModelZF C)
    (D : RootCoding C) (top : P) (hω : ωSet∈C.ground) :
    Nonempty (NatCheckTable C top) := by
  let q : GroundType C := ⟨C.condCode top,C.transitive (D.conditionMem top) D.conditionGround⟩
  let zero : GroundType C := ⟨∅,empty_ground C M⟩
  let params := extend q (extend zero Axioms.emptyEnv)
  let Ω : GroundType C := ⟨ωSet,hω⟩
  have hn (n : ℕ) := C.transitive ((mem_ωSet (natSet n)).mpr ⟨n,rfl⟩) hω
  obtain ⟨T,hT,hExact⟩ := replace_ground_range C M Ω checkOutput params (by
    intro i hi
    obtain ⟨n,hn'⟩ := (mem_ωSet _).mp hi
    have he : i=⟨natSet n,hn n⟩ := Subtype.ext hn'
    subst i
    let out : GroundType C := ⟨_,rawPair_ground C M (hn n) (natCheck_ground C M q n)⟩
    exact ⟨out,(checkOutput_correct C M q hω n out).mpr rfl,fun z hz =>
      Subtype.ext ((checkOutput_correct C M q hω n z).mp hz)⟩)
  refine ⟨⟨⟨T,hT⟩,?_,?_⟩⟩
  · intro n
    let out : GroundType C := ⟨_,rawPair_ground C M (hn n) (natCheck_ground C M q n)⟩
    exact ⟨natCheckCode q.val n,(hExact out).mpr ⟨⟨natSet n,hn n⟩,
      (mem_ωSet _).mpr ⟨n,rfl⟩,(checkOutput_correct C M q hω n out).mpr rfl⟩⟩
  · intro n a ha
    let out : GroundType C := ⟨_,C.transitive ha hT⟩
    obtain ⟨i,hi,ho⟩ := (hExact out).mp ha
    obtain ⟨m,he⟩ := (mem_ωSet _).mp hi
    have he' : i=⟨natSet m,hn m⟩ := Subtype.ext he
    subst i
    have heq := (checkOutput_correct C M q hω m out).mp ho
    have hp := ZFSet.pair_injective heq
    have hnm := natSet_inj hp.1
    rw [hp.2,←hnm]
    exact decode_natCheck C M D top n

private def skipThird (n : ℕ) : Fin (n+2) → Fin (n+3) :=
  Fin.cases 0 (Fin.cases 1 (fun j => j.succ.succ.succ))

private theorem extend_skipThird {T : Type u} {n : ℕ} (x i t : T) (ρ : Fin n → T) :
    extend x (extend i (extend t ρ)) ∘ skipThird n = extend x (extend i ρ) := by
  funext j
  exact Fin.cases rfl (fun a => Fin.cases rfl (fun _ => rfl) a) j

/-- Final ground sequence admission without any ready-made ground
ω-indexed table. The only formula-definability assumption describes
the actual local forcing test on the bounded candidate root pairs. -/
theorem orbitSeq_ground_from_uniform_guardBy {G : Type u} [Preorder P] [Group G] [MulAction G P]
    (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (nojunk : PowerNames.NoJunk C) (K : Subgroup G) (decides : ℕ → P → Name P → Prop)
    (top p : P) (hω : ωSet ∈ C.ground)
    {rootCode B : ZFSet.{u}} {E : Name P}
    (hroot : C.decode rootCode=some E) (hB : B.IsTransitive) (hrootB : rootCode∈B)
    (fixE : ∀ g : K, (g : G) • E=E) 
    {k : ℕ} (ρ : Fin k → GroundType C) (q bound : Fin k)
    (hq : (ρ q).val=C.condCode top)
    (hbound : (ρ bound).val=ZFSet.prod D.conditionSet B) (test : Formula (k+2))
    (hTest : ∀ (n : ℕ) (i x : GroundType C), i.val=natSet n → x.val ∈ (ρ bound).val →
      (realize GroundMem test (extend x (extend i ρ)) ↔ GuardedRootBy C K (decides n) rootCode p x.val)) :
    C.arena.admits (actualSeqName top natSet
      (fun n => Name.glue K (descendantName E (decides n)) p)) := by
  obtain ⟨T⟩ := derive_natCheckTable C M D top hω
  apply orbitSeq_ground_of_guardFormulaBy C M D nojunk K decides top p T hω hroot hB hrootB fixE
    (extend T.table ρ) q.succ 0 bound.succ hq rfl hbound (relabel (skipThird k) test)
  intro n i x hi hx
  rw [realize_relabel,extend_skipThird]
  exact hTest n i x hi hx

theorem orbitSeq_ground_from_uniform_guard {G : Type u} [Preorder P] [Group G] [MulAction G P]
    (C : CodedGround P) (M : GroundModelZF C) (D : RootCoding C)
    (nojunk : PowerNames.NoJunk C) (K : Subgroup G) (pool : Set (Name P))
    (top p : P) (hω : ωSet ∈ C.ground)
    {rootCode B : ZFSet.{u}} {E : Name P}
    (hroot : C.decode rootCode=some E) (hB : B.IsTransitive) (hrootB : rootCode∈B)
    (fixE : ∀ g : K, (g : G) • E=E) (f : ℕ → Name P) (η : Name P)
    {k : ℕ} (ρ : Fin k → GroundType C) (q bound : Fin k)
    (hq : (ρ q).val=C.condCode top)
    (hbound : (ρ bound).val=ZFSet.prod D.conditionSet B) (test : Formula (k+2))
    (hTest : ∀ (n : ℕ) (i x : GroundType C), i.val=natSet n → x.val ∈ (ρ bound).val →
      (realize GroundMem test (extend x (extend i ρ)) ↔ GuardedRoot C K pool rootCode p E (f n) η x.val)) :
    C.arena.admits (actualSeqName top natSet
      (fun n => Name.glue K (nestedValueName pool E (f n) η) p)) :=
  orbitSeq_ground_from_uniform_guardBy C M D nojunk K
    (fun n r y => FirstOrder.Forces pool imageMemberF r (Fin.cons y (KYCohenNames.ChoiceTruth.tripleEnv E (f n) η))) top p hω hroot hB hrootB fixE
    ρ q bound hq hbound test hTest

#print axioms KYGroundModel.GroundOrbit.derive_natCheckTable
#print axioms KYGroundModel.GroundOrbit.orbitSeq_ground_from_uniform_guardBy
#print axioms KYGroundModel.GroundOrbit.orbitSeq_ground_from_uniform_guard
end KYGroundModel.GroundOrbit

