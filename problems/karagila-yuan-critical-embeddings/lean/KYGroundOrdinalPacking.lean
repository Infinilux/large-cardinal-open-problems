import KYPriorOrdinalFinite
import KYPriorEastonStages
import KYPriorOrdinalPackingMath
import KYPriorOrdinalShift
import KYPriorEastonAssembly
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option Elab.async false
namespace KYGroundModel.GroundOrdinalPacking
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonStages (Limit limitAt realize_limitAt Cardinal)
open KYGroundModel.PriorEastonConditions (up5)
open KYGroundModel.PriorOrdinalPacking KYGroundModel.PriorOrdinalFinite
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.WBaseClosure (modelSep)
open KYGroundModel.GroundOmegaIteration (natIndex initZero)
open KYFinalRank (ωSet natSet mem_ωSet natSet_inj)
open Order Ordinal
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
def up4 {n} (i : Fin n) : Fin (n+4) := i.succ.succ.succ.succ


def advAt {n} (S Zero a k y : Fin n) : Formula n :=
  relabel ![S,Zero,a,k,y] (finiteAdvanceAt (n:=5) 0 1 2 3 4)

def Adv (S Zero a k y : T) : Prop :=
  realize GroundMem (finiteAdvanceAt (n:=5) 0 1 2 3 4) ![S,Zero,a,k,y]

theorem realize_advAt {n} (S Zero a k y : Fin n) (η : Fin n → T) :
    realize GroundMem (advAt S Zero a k y) η ↔ Adv C (η S) (η Zero) (η a) (η k) (η y) := by
  rw [advAt,relabel_finiteAdvance]
  exact realize_finiteAdvance_env C S Zero a k y η

def packAt {n} (x bit y B Ω S SO Zero : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex
    ((Formula.mem 3 (up4 B)).and
    ((Axioms.disj (.eq 3 (up4 Zero)) (limitAt 3)).and
    ((Formula.mem 2 (up4 Ω)).and
    ((Formula.mem 1 (up4 Ω)).and
    ((Formula.mem 0 (up4 Ω)).and
    ((advAt (up4 S) (up4 Zero) 3 2 (up4 x)).and
    ((advAt (up4 SO) (up4 Zero) 2 2 1).and
    ((Axioms.disj ((Formula.eq (up4 bit) (up4 Zero)).and (.eq 0 1))
      ((Formula.not (.eq (up4 bit) (up4 Zero))).and (insertAt 0 1 1))).and
      (advAt (up4 S) (up4 Zero) 3 0 (up4 y)))))))))))))

def PackWitness (x bit y B Ω S SO Zero : T) : Prop :=
  ∃ a k d e : T, a.val ∈ B.val ∧ (a=Zero ∨ Limit C a) ∧ k.val ∈ Ω.val ∧
    d.val ∈ Ω.val ∧ e.val ∈ Ω.val ∧ Adv C S Zero a k x ∧ Adv C SO Zero k k d ∧
    (bit=Zero ∧ e=d ∨ bit≠Zero ∧ e.val=insert d.val d.val) ∧ Adv C S Zero a e y

theorem realize_packAt {n} (x bit y B Ω S SO Zero : Fin n) (η : Fin n → T) :
    realize GroundMem (packAt x bit y B Ω S SO Zero) η ↔
      PackWitness C (η x) (η bit) (η y) (η B) (η Ω) (η S) (η SO) (η Zero) := by
  simp only [packAt,realize,PackWitness,Axioms.realize_disj,realize_limitAt C,
    realize_insertAt C,realize_advAt C,up4]
  rfl

structure SuccCtx (B S : T) (o : Ordinal.{u}) : Prop where
  code : B.val = o.toZFSet
  closed : ∀ x<o, x+1<o
  graph : GraphFunction S.val B.val B.val
  entries : ∀ x y : T, ZFSet.pair x.val y.val ∈ S.val ↔
    x.val ∈ B.val ∧ y.val = insert x.val x.val

include M in
theorem make_succCtx (B : T) (o : Ordinal.{u}) (hb : B.val=o.toZFSet)
    (hs : ∀ x<o, x+1<o) : ∃ S : T, SuccCtx C B S o := by
  obtain ⟨S,hS,hSe⟩ := successor_graph C (M:=M) B (fun x hx => by
    obtain ⟨δ,hδ,he⟩ := Ordinal.mem_toZFSet_iff.1 (hb ▸ hx)
    rw [←he,←Ordinal.toZFSet_add_one,hb]
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 (hs δ hδ))
  exact ⟨S,hb,hs,hS,hSe⟩

include M in
theorem advance_at_codes {B S Ω a k y : T} {o baseOrd : Ordinal.{u}} (hΩ : Ω.val=ωSet)
    (h : SuccCtx C B S o) (hbaseOrd : baseOrd<o) (ha : a.val=baseOrd.toZFSet) {n : ℕ} (hk : k.val=natSet n) :
    Adv C S (initZero C M) a k y ↔ y.val = (baseOrd+(n : Ordinal.{u})).toZFSet := by
  let a' : T := ⟨_,C.transitive (h.code.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hbaseOrd) B.property⟩
  have ha' : a=a' := Subtype.ext ha
  have hk' : k=natIndex Ω hΩ n := Subtype.ext hk
  subst a
  subst k
  exact finite_ordinal_correct C (M:=M) Ω B S hΩ o baseOrd h.code hbaseOrd h.closed h.graph h.entries n y

theorem definite_limit {a : T} {o : Ordinal.{u}} (ha : a.val=o.toZFSet) :
    Limit C a ↔ IsSuccLimit o := by
  constructor
  · intro h
    refine isSuccLimit_iff_of_orderBot.2 ⟨?_,isSuccPrelimit_iff_succ_lt.2 ?_⟩
    · intro h0
      exact h.1 (ha.trans (by rw [show o=0 from h0,Ordinal.toZFSet_zero]))
    · intro x hx
      let z : T := ⟨x.toZFSet,C.transitive (ha.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hx)
        a.property⟩
      obtain ⟨y,_,hxy,hy⟩ := h.2 z (ha.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hx)
      obtain ⟨b,hb,he⟩ := Ordinal.mem_toZFSet_iff.1 (ha ▸ hy)
      have hxb : x<b := Ordinal.toZFSet_mem_toZFSet_iff.1 (he ▸ hxy)
      exact (succ_le_of_lt hxb).trans_lt hb
  · intro h
    refine ⟨?_,?_⟩
    · intro h0
      have he := Ordinal.toZFSet_injective (ha.symm.trans (h0.trans Ordinal.toZFSet_zero.symm))
      exact (isSuccLimit_iff_of_orderBot.1 h).1 he
    · intro x hx
      obtain ⟨b,hb,he⟩ := Ordinal.mem_toZFSet_iff.1 (ha ▸ hx)
      have hbs := h.succ_lt hb
      let y : T := ⟨(succ b).toZFSet,C.transitive (ha.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hbs) a.property⟩
      have hya : y.val∈a.val := ha.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hbs
      exact ⟨y,hya,he.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_succ b),hya⟩

theorem bit_value (C : CodedGround P) (M : GroundModelZF C) (bit : GroundType C)
    (hb : bit.val ∈ (KYGroundModel.PriorEastonAssembly.bits C M).val) :
    ∃ b : ℕ, b<2 ∧ bit.val=natSet b := by
  rcases ZFSet.mem_pair.1 hb with h|h
  · exact ⟨0,by decide,h.trans natSet_zero.symm⟩
  · exact ⟨1,by decide,h.trans (by rw [show (1:ℕ)=0+1 from rfl,natSet_succ,natSet_zero]; ext z; simp)⟩

include M in
theorem packing_correct {B S Ω SO x bit y : T} {o : Ordinal.{u}}
    (hΩ : Ω.val=ωSet) (h : SuccCtx C B S o) (hω : SuccCtx C Ω SO Ordinal.omega0)
    (hx : x.val∈B.val) {ε : ℕ} (hε : ε<2) (hbit : bit.val=natSet ε) :
    PackWitness C x bit y B Ω S SO (initZero C M) ↔
      ∃ a : Ordinal.{u}, ∃ n : ℕ, Base a ∧ x.val=(a+n).toZFSet ∧
        y.val=(a+((2*n+ε : ℕ) : Ordinal.{u})).toZFSet := by
  let Zero := initZero C M
  have ztag : Zero.val = natSet 0 := natSet_zero.symm
  have bit_zero : bit=Zero ↔ ε=0 := by
    constructor
    · intro he
      exact natSet_inj (hbit.symm.trans ((congrArg Subtype.val he).trans ztag))
    · rintro rfl
      exact Subtype.ext (hbit.trans ztag.symm)
  constructor
  · rintro ⟨a,k,d,e,ha,hbase,hk,hd,he,hx',hkd,hbit',hy'⟩
    obtain ⟨o',ho',hao⟩ := Ordinal.mem_toZFSet_iff.1 (h.code ▸ ha)
    obtain ⟨n,hn⟩ := (mem_ωSet _).1 (hΩ ▸ hk)
    obtain ⟨j,hj⟩ := (mem_ωSet _).1 (hΩ ▸ hd)
    obtain ⟨l,hl⟩ := (mem_ωSet _).1 (hΩ ▸ he)
    have hBase : Base o' := hbase.imp
      (fun he => Ordinal.toZFSet_injective (hao.trans ((congrArg (fun x : T => x.val) he).trans
        Ordinal.toZFSet_zero.symm)))
      ((definite_limit C hao.symm).1)
    have hx'' := (advance_at_codes C (M:=M) hΩ h ho' hao.symm hn).1 hx'
    have hd' := (advance_at_codes C (M:=M) hΩ hω (Ordinal.natCast_lt_omega0 n) hn hn).1 hkd
    have hj' : j = 2*n := by
      apply natSet_inj
      rw [←hj,hd']
      change ((n : Ordinal.{u}) + n).toZFSet = ((2*n : ℕ) : Ordinal.{u}).toZFSet
      rw [←Nat.cast_add, two_mul]
    have hl' : l = 2*n+ε := by
      rcases hbit' with ⟨hb,hEq⟩|⟨hb,hEq⟩
      · have he0 := bit_zero.1 hb
        have hld : l=j := natSet_inj (hl.symm.trans ((congrArg Subtype.val hEq).trans hj))
        omega
      · have h1 : ε=1 := by
          have hz : ε≠0 := fun h => hb (bit_zero.2 h)
          omega
        have hld : l=j+1 := natSet_inj (hl.symm.trans (hEq.trans
          (by rw [hj,←natSet_succ])))
        omega
    have hy'' := (advance_at_codes C (M:=M) hΩ h ho' hao.symm hl).1 hy'
    exact ⟨o',n,hBase,hx'',hl' ▸ hy''⟩
  · rintro ⟨a,n,hBase,hx',hy'⟩
    have ha : a<o := (le_add_right le_rfl).trans_lt
      (Ordinal.toZFSet_mem_toZFSet_iff.1 (h.code ▸ (hx' ▸ hx)))
    let a' : T := ⟨a.toZFSet,C.transitive (h.code.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 ha)
      B.property⟩
    let k := natIndex Ω hΩ n
    let d := natIndex Ω hΩ (2*n)
    let e := natIndex Ω hΩ (2*n+ε)
    have memNat (m : ℕ) : natSet m∈Ω.val := hΩ.symm ▸ (mem_ωSet _).2 ⟨m,rfl⟩
    have hBase' : a'=Zero ∨ Limit C a' := by
      rcases hBase with ha0 | hlim
      · left
        apply Subtype.ext
        change a.toZFSet = ∅
        rw [ha0,Ordinal.toZFSet_zero]
      · exact .inr ((definite_limit C (a:=a') rfl).2 hlim)
    refine ⟨a',k,d,e,h.code.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 ha,hBase',
      memNat n,memNat (2*n),memNat (2*n+ε),
      (advance_at_codes C (M:=M) hΩ h ha rfl rfl).2 hx',?_,?_,
      (advance_at_codes C (M:=M) hΩ h ha rfl rfl).2 hy'⟩
    · apply (advance_at_codes C (M:=M) hΩ hω (Ordinal.natCast_lt_omega0 n) rfl rfl).2
      change ((2*n : ℕ) : Ordinal.{u}).toZFSet = ((n : Ordinal.{u})+n).toZFSet
      rw [two_mul,Nat.cast_add]
    · by_cases hz : ε=0
      · exact .inl ⟨bit_zero.2 hz,Subtype.ext (by change natSet (2*n+ε)=natSet (2*n); simp [hz])⟩
      · have he1 : ε=1 := by omega
        exact .inr ⟨fun h => hz (bit_zero.1 h),by
          change natSet (2*n+ε) = insert (natSet (2*n)) (natSet (2*n))
          rw [he1,natSet_succ]⟩

def pairPackF : Formula 6 :=
  .ex (.ex (.ex (.ex
    ((pairAt 4 0 1).and ((pairAt 0 3 2).and (packAt 2 3 1 5 6 7 8 9))))))

include M in
theorem realize_pairPackF (p B Ω S SO Zero bit x y : T)
    (hp : p.val=ZFSet.pair (ZFSet.pair bit.val x.val) y.val) :
    realize GroundMem pairPackF (extend p ![B,Ω,S,SO,Zero]) ↔
      PackWitness C x bit y B Ω S SO Zero := by
  simp only [pairPackF,realize,ground_realize_pairAt C M,realize_packAt C]
  change (∃ b x' y' k : T, p.val=ZFSet.pair k.val y'.val ∧
    k.val=ZFSet.pair b.val x'.val ∧ PackWitness C x' b y' B Ω S SO Zero) ↔ _
  constructor
  · rintro ⟨b,x',y',k,hp',hk,h⟩
    have he : ZFSet.pair (ZFSet.pair bit.val x.val) y.val =
        ZFSet.pair (ZFSet.pair b.val x'.val) y'.val := hp.symm.trans (hk ▸ hp')
    obtain ⟨hb,hy⟩ := ZFSet.pair_inj.1 he
    obtain ⟨hbit,hx⟩ := ZFSet.pair_inj.1 hb
    rwa [show b=bit from Subtype.ext hbit.symm,show x'=x from Subtype.ext hx.symm,
      show y'=y from Subtype.ext hy.symm] at h
  · exact fun h => ⟨bit,x,y,⟨_,rawPair_ground C M bit.property x.property⟩,hp,rfl,h⟩

structure PackedGraph (F Γ Bit β : T) : Prop where
  fn : GraphFunction F.val (ZFSet.prod Bit.val β.val) Γ.val
  injective : ∀ x y z : ZFSet.{u}, ZFSet.pair x z∈F.val → ZFSet.pair y z∈F.val → x=y

include M in
/-- Pair two bits with any smaller ordinal by a literal graph into one
still-smaller ordinal. This is the internal size bound needed for finite
unions of local condition/row assignment slices. -/
theorem admitted_two_pack (Ω B β : T) (hΩ : Ω.val=ωSet)
    (hΩB : Ω.val∈B.val) (hB : PriorEastonStages.Cardinal C B) (hβ : β.val∈B.val) :
    ∃ Γ F : T, Γ.val∈B.val ∧ PackedGraph C F Γ (KYGroundModel.PriorEastonAssembly.bits C M) β := by
  let α := B.val.rank
  have hb : B.val = α.toZFSet := hB.1.toZFSet_rank_eq.symm
  have hα : ∀ x<α, x+1<α := by
    intro x hx
    let x' : T := ⟨x.toZFSet,C.transitive (hb.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hx)
      B.property⟩
    have h := PriorOrdinalShift.internal_cardinal_succ_closed C (M:=M) Ω B hΩ hΩB hB
      x' (hb.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hx)
    rw [hb,←show (x+1).toZFSet = insert x.toZFSet x.toZFSet from Ordinal.toZFSet_add_one x,
      Ordinal.toZFSet_mem_toZFSet_iff] at h
    exact h
  obtain ⟨S,hS⟩ := make_succCtx C (M:=M) B α hb hα
  have hw : ∀ x < Ordinal.omega0.{u}, x+1 < Ordinal.omega0.{u} := by
    intro x hx
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hx
    simpa only [Nat.cast_succ] using (Ordinal.natCast_lt_omega0.{u} (n+1))
  obtain ⟨SO,hSO⟩ := make_succCtx C (M:=M) Ω Ordinal.omega0 hΩ hw
  obtain ⟨b,hbα,hβval⟩ := Ordinal.mem_toZFSet_iff.1 (hb ▸ hβ)
  obtain ⟨a,n,hbase,hbn⟩ := split_finite b
  let γ : Ordinal.{u} := a+((2*n+2 : ℕ) : Ordinal.{u})
  have haα : a<α := (le_add_right le_rfl).trans_lt (hbn ▸ hbα)
  have hγ : γ<α := finite_add_closed hα haα (2*n+2)
  let Γ : T := ⟨γ.toZFSet,C.transitive (hb.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hγ)
    B.property⟩
  let Bit := KYGroundModel.PriorEastonAssembly.bits C M
  let Zero := initZero C M
  let bound : T := ⟨ZFSet.prod (ZFSet.prod Bit.val β.val) Γ.val,
    prod_ground C M (prod_ground C M Bit.property β.property) Γ.property⟩
  obtain ⟨F,hF⟩ := modelSep (n:=5) C M pairPackF ![B,Ω,S,SO,Zero] bound
  have edge (bit x y : T) : ZFSet.pair (ZFSet.pair bit.val x.val) y.val ∈ F.val ↔
      bit.val ∈ Bit.val ∧ x.val ∈ β.val ∧ y.val ∈ Γ.val ∧
        PackWitness C x bit y B Ω S SO Zero := by
    constructor
    · intro hp
      let p : T := ⟨_,C.transitive hp F.property⟩
      obtain ⟨hbound,hp'⟩ := (hF p).1 hp
      have hbound' : ZFSet.pair (ZFSet.pair bit.val x.val) y.val ∈
          ZFSet.prod (ZFSet.prod Bit.val β.val) Γ.val := hbound
      obtain ⟨hbx,hy⟩ := ZFSet.pair_mem_prod.1 hbound'
      obtain ⟨hbbit,hx⟩ := ZFSet.pair_mem_prod.1 hbx
      exact ⟨hbbit,hx,hy,(realize_pairPackF C (M:=M) p B Ω S SO Zero bit x y rfl).1 hp'⟩
    · rintro ⟨hbit,hx,hy,hp⟩
      have hbound : ZFSet.pair (ZFSet.pair bit.val x.val) y.val ∈ bound.val :=
        ZFSet.pair_mem_prod.2 ⟨ZFSet.pair_mem_prod.2 ⟨hbit,hx⟩,hy⟩
      let p : T := ⟨_,C.transitive hbound bound.property⟩
      exact (hF p).2 ⟨hbound,(realize_pairPackF C (M:=M) p B Ω S SO Zero bit x y rfl).2 hp⟩
  have hxB {x : T} (hx : x.val∈β.val) : x.val∈B.val := hB.1.isTransitive.mem_trans hx hβ
  have exactVal (bit x y : T) (hp : ZFSet.pair (ZFSet.pair bit.val x.val) y.val ∈ F.val) :
      ∃ ε : ℕ, ε<2 ∧ bit.val=natSet ε ∧ ∃ a : Ordinal.{u}, ∃ n : ℕ,
        Base a ∧ x.val=(a+n).toZFSet ∧ y.val=(a+((2*n+ε : ℕ) : Ordinal.{u})).toZFSet := by
    obtain ⟨hb,hx,hy,hpack⟩ := (edge bit x y).1 hp
    obtain ⟨ε,hε,hbit⟩ := bit_value C M bit hb
    exact ⟨ε,hε,hbit,(packing_correct C (M:=M) hΩ hS hSO (hxB hx) hε hbit).1 hpack⟩
  refine ⟨Γ,F,hb.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hγ,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro p hp
    obtain ⟨b',hb',x,hx,rfl⟩ := ZFSet.mem_prod.1 hp
    let x' : T := ⟨x,C.transitive hx β.property⟩
    let bit : T := ⟨b',C.transitive hb' Bit.property⟩
    obtain ⟨ε,hε,hbε⟩ := bit_value C M bit hb'
    obtain ⟨c,hc,hxc⟩ := Ordinal.mem_toZFSet_iff.1 (hβval.symm ▸ hx)
    obtain ⟨d,m,hbase',hcm⟩ := split_finite c
    have upper : d+((2*m+ε : ℕ) : Ordinal.{u}) < γ :=
      parity_below hbase hε (hcm ▸ hbn ▸ hc) hbase'
    have hy : (d+((2*m+ε : ℕ) : Ordinal.{u})).toZFSet ∈ Γ.val :=
      Ordinal.toZFSet_mem_toZFSet_iff.2 upper
    let y : T := ⟨(d+((2*m+ε : ℕ) : Ordinal.{u})).toZFSet,C.transitive hy Γ.property⟩
    have hw : PackWitness C x' bit y B Ω S SO Zero :=
      (packing_correct C (M:=M) (y:=y) hΩ hS hSO (hxB (x:=x') hx) hε hbε).2
      ⟨d,m,hbase',hxc.symm.trans (congrArg Ordinal.toZFSet hcm),rfl⟩
    exact ⟨y.val,hy,(edge bit x' y).2 ⟨hb',hx,hy,hw⟩⟩
  · intro p hp
    exact ZFSet.mem_prod.1 (((hF ⟨p,C.transitive hp F.property⟩).1 hp).1)
  · intro p y z hy hz
    have hyB : ZFSet.pair p y ∈ ZFSet.prod (ZFSet.prod Bit.val β.val) Γ.val :=
      ((hF ⟨_,C.transitive hy F.property⟩).1 hy).1
    have hzB : ZFSet.pair p z ∈ ZFSet.prod (ZFSet.prod Bit.val β.val) Γ.val :=
      ((hF ⟨_,C.transitive hz F.property⟩).1 hz).1
    obtain ⟨bit,hbit,x,hx,rfl⟩ := ZFSet.mem_prod.1 (ZFSet.pair_mem_prod.1 hyB).1
    let bit' : T := ⟨bit,C.transitive hbit Bit.property⟩
    let x' : T := ⟨x,C.transitive hx β.property⟩
    let y' : T := ⟨y,C.transitive (ZFSet.pair_mem_prod.1 hyB).2 Γ.property⟩
    let z' : T := ⟨z,C.transitive (ZFSet.pair_mem_prod.1 hzB).2 Γ.property⟩
    obtain ⟨ε,_,he,a,n,ha,hx₁,hy₁⟩ := exactVal bit' x' y' hy
    obtain ⟨ε',_,he',b,m,hb,hx₂,hz₂⟩ := exactVal bit' x' z' hz
    obtain ⟨hab,hnm⟩ := split_unique ha hb (Ordinal.toZFSet_injective (hx₁.symm.trans hx₂))
    have hbitEq := natSet_inj (he.symm.trans he')
    subst b; subst m; subst ε'
    exact hy₁.trans hz₂.symm
  · intro p p' y h₁ h₂
    have h₁B : ZFSet.pair p y ∈ ZFSet.prod (ZFSet.prod Bit.val β.val) Γ.val :=
      ((hF ⟨_,C.transitive h₁ F.property⟩).1 h₁).1
    have h₂B : ZFSet.pair p' y ∈ ZFSet.prod (ZFSet.prod Bit.val β.val) Γ.val :=
      ((hF ⟨_,C.transitive h₂ F.property⟩).1 h₂).1
    obtain ⟨bit,hbit,x,hx,rfl⟩ := ZFSet.mem_prod.1 (ZFSet.pair_mem_prod.1 h₁B).1
    obtain ⟨bit₂,hbit₂,x₂,hx₂,rfl⟩ := ZFSet.mem_prod.1 (ZFSet.pair_mem_prod.1 h₂B).1
    let bit' : T := ⟨bit,C.transitive hbit Bit.property⟩
    let bit₂' : T := ⟨bit₂,C.transitive hbit₂ Bit.property⟩
    let x' : T := ⟨x,C.transitive hx β.property⟩
    let x₂' : T := ⟨x₂,C.transitive hx₂ β.property⟩
    let y' : T := ⟨y,C.transitive (ZFSet.pair_mem_prod.1 h₁B).2 Γ.property⟩
    obtain ⟨ε,hε,he,a,n,ha,hx₁,hy₁⟩ := exactVal bit' x' y' h₁
    obtain ⟨ε',hε',he',b,m,hb,hx₂',hy₂⟩ := exactVal bit₂' x₂' y' h₂
    obtain ⟨hxEq,heEq⟩ := parity_injective ha hb hε hε' (Ordinal.toZFSet_injective (hy₁.symm.trans hy₂))
    exact ZFSet.pair_inj.2 ⟨he.trans (heEq.symm ▸ he'.symm),
      hx₁.trans ((congrArg Ordinal.toZFSet hxEq).trans hx₂'.symm)⟩

#print axioms admitted_two_pack

end KYGroundModel.GroundOrdinalPacking
