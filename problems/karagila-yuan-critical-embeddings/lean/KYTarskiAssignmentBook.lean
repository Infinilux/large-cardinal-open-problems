import KYTarskiSyntaxBook

/-! The actual assignment half of the pure set-sized satisfaction codebook:
all admitted ω→D graphs, exact lookup, and exact numeral-indexed prepend. -/

namespace KYGroundModel.TarskiAssignment

open GroundDischarge GroundHS GroundOrbit CriticalSentenceParts
  UltrapowerSentence TarskiSyntax KaragilaYuan.InternalLos
open scoped Classical
noncomputable section
universe u

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def IsPool (Ω D E : GroundType C) : Prop :=
  ∀ r : GroundType C, r.val∈E.val ↔ GraphFunction r.val Ω.val D.val

include M in
theorem exists_pool (Ω D : GroundType C) : ∃ E : GroundType C, IsPool C Ω D E := by
  obtain ⟨E,hE,hpow⟩ := internal_power_ground C M (prod_ground C M Ω.property D.property)
  let pred (z : ZFSet.{u}) := GraphFunction z Ω.val D.val
  have hg := sep_ground_of_definable C M hE (R:=pred)
    ⟨2,arrowAt 0 1 2,vec2 Ω D,fun z _ => (realize_arrowAt C M 0 1 2 (extend z (vec2 Ω D))).symm⟩
  refine ⟨⟨_,hg⟩,fun r => ?_⟩
  rw [ZFSet.mem_sep]
  refine and_iff_right_of_imp ?_
  intro hr
  apply (hpow _).mpr
  refine ⟨r.property,?_⟩
  intro z hz
  obtain ⟨i,hi,x,hx,rfl⟩ := hr.entries _ hz
  exact ZFSet.pair_mem_prod.mpr ⟨hi,hx⟩

def Env (E : GroundType C) := {r : GroundType C // r.val∈E.val}
def Value (D : GroundType C) := {x : GroundType C // x.val∈D.val}

variable {D E : GroundType C}

def get (hE : IsPool C (omegaObj C M) D E) (r : Env C E) (n : ℕ) : Value C D := by
  let hex := ((hE r.val).mp r.property).total (naturalCode n) (naturalCode_mem_omega n)
  exact ⟨⟨Classical.choose hex,C.transitive (Classical.choose_spec hex).1 D.property⟩,
    (Classical.choose_spec hex).1⟩

theorem get_pair (hE : IsPool C (omegaObj C M) D E) (r : Env C E) (n : ℕ) :
    ZFSet.pair (naturalCode n) (get C M hE r n).val.val∈r.val.val :=
  (Classical.choose_spec (((hE r.val).mp r.property).total (naturalCode n) (naturalCode_mem_omega n))).2

theorem get_iff_pair (hE : IsPool C (omegaObj C M) D E) (r : Env C E) (n : ℕ)
    (x : GroundType C) :
    ZFSet.pair (naturalCode n) x.val∈r.val.val ↔ x=(get C M hE r n).val := by
  exact ⟨fun h => Subtype.ext (((hE r.val).mp r.property).single _ _ _ h (get_pair C M hE r n)),
    fun h => h.symm ▸ get_pair C M hE r n⟩

def shiftPairAt {n} (Ω z r a i x : Fin n) : Formula n :=
  Axioms.disj (.and (.eq i z) (.eq x a))
    (boundedEx Ω (.and (succAt 0 i.succ) (pairMemAt r.succ 0 x.succ)))

def ShiftPair (Ω z r a i x : GroundType C) : Prop :=
  (i=z ∧ x=a) ∨ ∃ j : GroundType C, j.val∈Ω.val ∧
    i.val=insert j.val j.val ∧ ZFSet.pair j.val x.val∈r.val

include M in
theorem realize_shiftPairAt {n} (Ω z r a i x : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (shiftPairAt Ω z r a i x) ρ ↔
      ShiftPair C (ρ Ω) (ρ z) (ρ r) (ρ a) (ρ i) (ρ x) := by
  simp only [shiftPairAt,ShiftPair,Axioms.realize_disj,realize,realize_boundedEx C,
    realize_succAt C,realize_pairMemAt C M]
  rfl

def prependAt {n} (Ω D z r a t : Fin n) : Formula n :=
  boundedAll Ω (boundedAll D.succ
    (Axioms.equiv (pairMemAt t.succ.succ 1 0)
      (shiftPairAt Ω.succ.succ z.succ.succ r.succ.succ a.succ.succ 1 0)))

def Prepend (Ω D z r a t : GroundType C) : Prop :=
  ∀ i : GroundType C, i.val∈Ω.val → ∀ x : GroundType C, x.val∈D.val →
    (ZFSet.pair i.val x.val∈t.val ↔ ShiftPair C Ω z r a i x)

include M in
theorem realize_prependAt {n} (Ω D z r a t : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (prependAt Ω D z r a t) ρ ↔
      Prepend C (ρ Ω) (ρ D) (ρ z) (ρ r) (ρ a) (ρ t) := by
  simp only [prependAt,Prepend,realize_boundedAll C,Axioms.realize_equiv,
    realize_pairMemAt C M,realize_shiftPairAt C M]
  rfl

theorem shift_zero {r a x : GroundType C} :
    ShiftPair C (omegaObj C M) (atom C M 0) r a (atom C M 0) x ↔ x=a := by
  constructor
  · rintro (⟨_,h⟩|⟨j,hj,he,_⟩)
    · exact h
    · obtain ⟨n,hn⟩ := exists_naturalCode hj
      rw [hn,← naturalCode_succ] at he
      exact (Nat.succ_ne_zero n (naturalCode_injective he.symm)).elim
  · exact fun h => .inl ⟨rfl,h⟩

theorem shift_succ {r a x : GroundType C} (n : ℕ) :
    ShiftPair C (omegaObj C M) (atom C M 0) r a (atom C M (n+1)) x ↔
      ZFSet.pair (naturalCode n) x.val∈r.val := by
  constructor
  · rintro (⟨h,_⟩|⟨j,hj,he,hx⟩)
    · exact (Nat.succ_ne_zero n (naturalCode_injective (congrArg Subtype.val h))).elim
    · obtain ⟨k,hk⟩ := exists_naturalCode hj
      rw [hk,← naturalCode_succ] at he
      have e : n+1=k+1 := naturalCode_injective he
      exact (hk.trans (congrArg naturalCode (Nat.succ.inj e).symm)) ▸ hx
  · intro h
    exact .inr ⟨atom C M n,naturalCode_mem_omega n,naturalCode_succ n,h⟩



def shiftedEntryAt {n} (p Ω D z r a : Fin n) : Formula n :=
  boundedEx Ω (boundedEx D.succ (.and (pairAt p.succ.succ 1 0)
    (shiftPairAt Ω.succ.succ z.succ.succ r.succ.succ a.succ.succ 1 0)))

def ShiftEntry (Ω D z r a : GroundType C) (p : ZFSet.{u}) : Prop :=
  ∃ i : GroundType C, i.val∈Ω.val ∧ ∃ x : GroundType C, x.val∈D.val ∧
    p=ZFSet.pair i.val x.val ∧ ShiftPair C Ω z r a i x

include M in
theorem realize_shiftedEntryAt {n} (p Ω D z r a : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (shiftedEntryAt p Ω D z r a) ρ ↔
      ShiftEntry C (ρ Ω) (ρ D) (ρ z) (ρ r) (ρ a) (ρ p).val := by
  simp only [shiftedEntryAt,ShiftEntry,realize_boundedEx C,ground_realize_pairAt C M,
    realize_shiftPairAt C M,realize]
  rfl

theorem exists_shift_graph (hE : IsPool C (omegaObj C M) D E)
    (r : Env C E) (a : Value C D) :
    ∃ t : Env C E, Prepend C (omegaObj C M) D (atom C M 0) r.val a.val t.val := by
  let Ω := omegaObj C M
  let z := atom C M 0
  let p (x : ZFSet.{u}) := ShiftEntry C Ω D z r.val a.val x
  let ρ : Fin 5 → GroundType C := ![Ω,D,z,r.val,a.val]
  have hg := sep_ground_of_definable C M (prod_ground C M Ω.property D.property) (R:=p)
    ⟨5,shiftedEntryAt 0 1 2 3 4 5,ρ,fun x _ => (realize_shiftedEntryAt C M
      0 1 2 3 4 5 (extend x ρ)).symm⟩
  let t : GroundType C := ⟨_,hg⟩
  have ht (q : ZFSet.{u}) : q∈t.val ↔ p q := by
    change q∈(ZFSet.prod Ω.val D.val).sep p ↔ _
    rw [ZFSet.mem_sep]
    refine and_iff_right_of_imp ?_
    rintro ⟨i,hi,x,hx,rfl,_⟩
    exact ZFSet.pair_mem_prod.mpr ⟨hi,hx⟩
  have hspec (i x : GroundType C) (hi : i.val∈Ω.val) (hx : x.val∈D.val) :
      ZFSet.pair i.val x.val∈t.val ↔ ShiftPair C Ω z r.val a.val i x := by
    rw [ht]
    constructor
    · rintro ⟨j,_,y,_,he,h⟩
      obtain ⟨hj,hy⟩ := ZFSet.pair_injective he
      exact (Subtype.ext hj : i=j).symm ▸ (Subtype.ext hy : x=y).symm ▸ h
    · exact fun h => ⟨i,hi,x,hx,rfl,h⟩
  let v : ℕ → Value C D
    | 0 => a
    | n+1 => get C M hE r n
  have hval (n : ℕ) (x : GroundType C) (hx : x.val∈D.val) :
      ZFSet.pair (naturalCode n) x.val∈t.val ↔ x=(v n).val := by
    have hh := hspec (atom C M n) x (naturalCode_mem_omega n) hx
    cases n with
    | zero => exact hh.trans (shift_zero C M)
    | succ n => exact hh.trans ((shift_succ C M n).trans (get_iff_pair C M hE r n x))
  have hfun : GraphFunction t.val Ω.val D.val := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      obtain ⟨n,rfl⟩ := exists_naturalCode hi
      exact ⟨(v n).val.val,(v n).property,(hval n _ (v n).property).mpr rfl⟩
    · intro q hq
      obtain ⟨i,hi,x,hx,he,_⟩ := (ht q).mp hq
      exact ⟨i.val,hi,x.val,hx,he⟩
    · intro i x y hx hy
      obtain ⟨i',hi,x',hx',he₁,_⟩ := (ht _).mp hx
      obtain ⟨j',_,y',hy',he₂,_⟩ := (ht _).mp hy
      obtain ⟨hi',hxx'⟩ := ZFSet.pair_injective he₁
      obtain ⟨_,hyy'⟩ := ZFSet.pair_injective he₂
      obtain ⟨n,hn⟩ := exists_naturalCode hi
      have hin : i=naturalCode n := hi'.trans hn
      have hxv := (hval n x' hx').mp (by simpa only [hin,hxx'] using hx)
      have hyv := (hval n y' hy').mp (by simpa only [hin,hyy'] using hy)
      exact hxx'.trans ((congrArg Subtype.val (hxv.trans hyv.symm)).trans hyy'.symm)
  refine ⟨⟨t,(hE t).mpr hfun⟩,fun i hi x hx => hspec i x hi hx⟩

theorem prepend_iff_get (hE : IsPool C (omegaObj C M) D E)
    (r t : Env C E) (a : Value C D) :
    Prepend C (omegaObj C M) D (atom C M 0) r.val a.val t.val ↔
      get C M hE t 0=a ∧ ∀ n, get C M hE t (n+1)=get C M hE r n := by
  constructor
  · intro hp
    have h (n : ℕ) := hp (atom C M n) (naturalCode_mem_omega n)
      (get C M hE t n).val (get C M hE t n).property
    exact ⟨Subtype.ext ((shift_zero C M).mp ((h 0).mp (get_pair C M hE t 0))),fun n =>
      Subtype.ext ((get_iff_pair C M hE r n _).mp
        ((shift_succ C M n).mp ((h (n+1)).mp (get_pair C M hE t (n+1)))))⟩
  · rintro ⟨h₀,hs⟩ i hi x hx
    obtain ⟨n,hn⟩ := exists_naturalCode hi
    have h := (get_iff_pair C M hE t n x)
    have he : i=atom C M n := Subtype.ext hn
    subst i
    cases n with
    | zero =>
      refine h.trans ((?_ : x=(get C M hE t 0).val ↔ x=a.val).trans (shift_zero C M).symm)
      exact iff_of_eq (congrArg (fun y : Value C D => x=y.val) h₀)
    | succ n =>
      refine h.trans ((?_ : x=(get C M hE t (n+1)).val ↔ x=(get C M hE r n).val).trans
        ((get_iff_pair C M hE r n x).symm.trans (shift_succ C M n).symm))
      exact iff_of_eq (congrArg (fun y : Value C D => x=y.val) (hs n))

theorem env_ext_of_get (hE : IsPool C (omegaObj C M) D E)
    (r t : Env C E) (h : ∀ n, get C M hE r n=get C M hE t n) : r=t := by
  apply Subtype.ext
  apply Subtype.ext
  ext p
  have hsub (r t : Env C E) (h : ∀ n, get C M hE r n=get C M hE t n) :
      p∈r.val.val → p∈t.val.val := by
    intro hp
    obtain ⟨i,hi,x,hx,rfl⟩ := ((hE r.val).mp r.property).entries p hp
    obtain ⟨n,rfl⟩ := exists_naturalCode hi
    let y : GroundType C := ⟨x,C.transitive hx D.property⟩
    have hy := (get_iff_pair C M hE r n y).mp hp
    exact (get_iff_pair C M hE t n y).mpr (hy.trans (congrArg Subtype.val (h n)))
  exact ⟨hsub r t h,hsub t r (fun n => (h n).symm)⟩

def push (hE : IsPool C (omegaObj C M) D E) (a : Value C D) (r : Env C E) :
    Env C E := Classical.choose (exists_shift_graph C M hE r a)

theorem push_spec (hE : IsPool C (omegaObj C M) D E) (a : Value C D)
    (r t : Env C E) :
    Prepend C (omegaObj C M) D (atom C M 0) r.val a.val t.val ↔ t=push C M hE a r := by
  have hp := Classical.choose_spec (exists_shift_graph C M hE r a)
  constructor
  · intro ht
    have hv₁ := (prepend_iff_get C M hE r t a).mp ht
    have hv₂ := (prepend_iff_get C M hE r (push C M hE a r) a).mp hp
    refine env_ext_of_get C M hE _ _ (fun n => ?_)
    cases n with
    | zero => exact hv₁.1.trans hv₂.1.symm
    | succ n => exact (hv₁.2 n).trans (hv₂.2 n).symm
  · rintro rfl
    exact hp


def lookupEntryAt {n} (p E Ω D : Fin n) : Formula n :=
  boundedEx E (boundedEx Ω.succ (boundedEx D.succ.succ
    (.and (doubleAt p.succ.succ.succ 2 1 0) (pairMemAt 2 1 0))))

def pushEntryAt {n} (p E Ω D z : Fin n) : Formula n :=
  boundedEx E (boundedEx D.succ (boundedEx E.succ.succ
    (.and (doubleAt p.succ.succ.succ 2 1 0)
      (prependAt Ω.succ.succ.succ D.succ.succ.succ z.succ.succ.succ 2 1 0))))

def LookupEntry (E Ω D : GroundType C) (p : ZFSet.{u}) : Prop :=
  ∃ r : GroundType C, r.val∈E.val ∧ ∃ i : GroundType C, i.val∈Ω.val ∧
    ∃ x : GroundType C, x.val∈D.val ∧ p=ZFSet.pair r.val (ZFSet.pair i.val x.val) ∧
      ZFSet.pair i.val x.val∈r.val

def PushEntry (E Ω D z : GroundType C) (p : ZFSet.{u}) : Prop :=
  ∃ r : GroundType C, r.val∈E.val ∧ ∃ a : GroundType C, a.val∈D.val ∧
    ∃ t : GroundType C, t.val∈E.val ∧ p=ZFSet.pair r.val (ZFSet.pair a.val t.val) ∧
      Prepend C Ω D z r a t

include M in
theorem realize_lookupEntryAt {n} (p E Ω D : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (lookupEntryAt p E Ω D) ρ ↔ LookupEntry C (ρ E) (ρ Ω) (ρ D) (ρ p).val := by
  simp only [lookupEntryAt,LookupEntry,realize_boundedEx C,realize_doubleAt C M,
    realize_pairMemAt C M,realize]
  rfl

include M in
theorem realize_pushEntryAt {n} (p E Ω D z : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (pushEntryAt p E Ω D z) ρ ↔ PushEntry C (ρ E) (ρ Ω) (ρ D) (ρ z) (ρ p).val := by
  simp only [pushEntryAt,PushEntry,realize_boundedEx C,realize_doubleAt C M,
    realize_prependAt C M,realize]
  rfl

def lookupTableAt {n} (L E Ω D : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 L.succ) (lookupEntryAt 0 E.succ Ω.succ D.succ))

def pushTableAt {n} (P E Ω D z : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 P.succ) (pushEntryAt 0 E.succ Ω.succ D.succ z.succ))

def assignmentBookAt {n} (Ω D z E L P : Fin n) : Formula n :=
  .and (poolAt Ω D E) (.and (lookupTableAt L E Ω D) (pushTableAt P E Ω D z))

structure AssignmentBook (Ω D z E L P : GroundType C) : Prop where
  pool : IsPool C Ω D E
  lookup : ∀ p : GroundType C, p.val∈L.val ↔ LookupEntry C E Ω D p.val
  push : ∀ p : GroundType C, p.val∈P.val ↔ PushEntry C E Ω D z p.val

include M in
theorem realize_assignmentBookAt {n} (Ω D z E L P : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (assignmentBookAt Ω D z E L P) ρ ↔
      AssignmentBook C (ρ Ω) (ρ D) (ρ z) (ρ E) (ρ L) (ρ P) := by
  simp only [assignmentBookAt,lookupTableAt,pushTableAt,Axioms.realize_all,Axioms.realize_equiv,
    realize_lookupEntryAt C M,realize_pushEntryAt C M,realize_poolAt C M,realize]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.pool,h.lookup,h.push⟩⟩

include M in
theorem form_separated_table {B : ZFSet.{u}} (hB : B∈C.ground)
    (R : ZFSet.{u} → Prop) (hd : DefinableOn C B R) (hR : ∀ z, R z → z∈B) :
    ∃ T : GroundType C, ∀ z : ZFSet.{u}, z∈T.val ↔ R z := by
  refine ⟨⟨_,sep_ground_of_definable C M hB hd⟩,fun z => ?_⟩
  rw [ZFSet.mem_sep]
  exact and_iff_right_of_imp (hR z)

include M in
theorem exists_assignment_book (Ω D z : GroundType C) :
    ∃ E L P : GroundType C, AssignmentBook C Ω D z E L P := by
  obtain ⟨E,hE⟩ := exists_pool C M Ω D
  have hLa := prod_ground C M E.property (prod_ground C M Ω.property D.property)
  obtain ⟨L,hL⟩ := form_separated_table C M hLa (LookupEntry C E Ω D)
    ⟨3,lookupEntryAt 0 1 2 3,vec3 E Ω D,fun p _ =>
      (realize_lookupEntryAt C M 0 1 2 3 (extend p (vec3 E Ω D))).symm⟩ (by
      rintro p ⟨r,hr,i,hi,x,hx,rfl,_⟩
      exact ZFSet.pair_mem_prod.mpr ⟨hr,ZFSet.pair_mem_prod.mpr ⟨hi,hx⟩⟩)
  have hPa := prod_ground C M E.property (prod_ground C M D.property E.property)
  obtain ⟨P,hP⟩ := form_separated_table C M hPa (PushEntry C E Ω D z)
    ⟨4,pushEntryAt 0 1 2 3 4,vec4 E Ω D z,fun p _ =>
      (realize_pushEntryAt C M 0 1 2 3 4 (extend p (vec4 E Ω D z))).symm⟩ (by
      rintro p ⟨r,hr,a,ha,t,ht,rfl,_⟩
      exact ZFSet.pair_mem_prod.mpr ⟨hr,ZFSet.pair_mem_prod.mpr ⟨ha,ht⟩⟩)
  exact ⟨E,L,P,⟨hE,fun p => hL p.val,fun p => hP p.val⟩⟩

include M in
theorem lookup_identifies_get {L P : GroundType C}
    (book : AssignmentBook C (omegaObj C M) D (atom C M 0) E L P)
    (r : Env C E) (n : ℕ) (x : GroundType C) :
    TarskiCertificate.Triple C L r.val (atom C M n) x ↔
      x=(get C M book.pool r n).val := by
  let q : GroundType C := ⟨_,rawPair_ground C M r.val.property
    (rawPair_ground C M (atom C M n).property x.property)⟩
  change q.val∈L.val ↔ _
  rw [book.lookup]
  constructor
  · rintro ⟨s,hs,i,hi,y,hy,he,hp⟩
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_injective he
    obtain ⟨h₃,h₄⟩ := ZFSet.pair_injective h₂
    change naturalCode n=i.val at h₃
    exact (get_iff_pair C M book.pool r n x).mp (by rw [h₁,h₃,h₄]; exact hp)
  · intro h
    have hx := h.symm ▸ (get C M book.pool r n).property
    exact ⟨r.val,r.property,atom C M n,naturalCode_mem_omega n,x,hx,rfl,
      (get_iff_pair C M book.pool r n x).mpr h⟩

include M in
theorem push_identifies_prepend {L P : GroundType C}
    (book : AssignmentBook C (omegaObj C M) D (atom C M 0) E L P)
    (r : Env C E) (a : Value C D) (t : Env C E) :
    TarskiCertificate.Triple C P r.val a.val t.val ↔
      t=push C M book.pool a r := by
  let q : GroundType C := ⟨_,rawPair_ground C M r.val.property
    (rawPair_ground C M a.val.property t.val.property)⟩
  change q.val∈P.val ↔ _
  rw [book.push]
  constructor
  · rintro ⟨s,hs,b,hb,u,hu,he,hp⟩
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_injective he
    obtain ⟨h₃,h₄⟩ := ZFSet.pair_injective h₂
    exact (push_spec C M book.pool a r t).mp
      ((Subtype.ext h₁ : r.val=s).symm ▸ (Subtype.ext h₃ : a.val=b).symm ▸
        (Subtype.ext h₄ : t.val=u).symm ▸ hp)
  · intro h
    exact ⟨r.val,r.property,a.val,a.property,t.val,t.property,rfl,
      (push_spec C M book.pool a r t).mpr h⟩

#print axioms KYGroundModel.TarskiAssignment.exists_assignment_book
#print axioms KYGroundModel.TarskiAssignment.push_identifies_prepend
#print axioms KYGroundModel.TarskiAssignment.lookup_identifies_get

end
end KYGroundModel.TarskiAssignment
