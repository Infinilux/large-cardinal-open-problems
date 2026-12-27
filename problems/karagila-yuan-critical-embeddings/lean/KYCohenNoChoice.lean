import KYCohenNames
import KYForcingConnectives
import KYGroundTruth
import KYRankGraph

/-! The Section 4 no-choice conclusion in the actual W interpretation.
All row decisions and their dense obstruction are built below. In the
last argument the common extension is in the given generic filter. -/

namespace KYCohenNames.ChoiceTruth

open KYForcingNames Name Atomic FirstOrder
open KYGroundModel
open UniformSupportChoice.ActualNameBridge
open scoped Classical

universe u v
variable {P : Type u} [Preorder P]

def iffF (φ ψ : Formula n) : Formula n := .conj (.implies φ ψ) (.implies ψ φ)

theorem sat_iffF {M : Set ZFSet.{u}} {φ ψ : Formula n} {ρ : Fin n → ZFSet.{u}} :
    Sat M (iffF φ ψ) ρ ↔ (Sat M φ ρ ↔ Sat M ψ ρ) := by
  simp only [iffF,Sat,sat_implies]
  exact iff_iff_implies_and_implies.symm

def doubleF (z x y : Fin n) : Formula n :=
  .all (iffF (.member 0 z.succ) (.disj (.equal 0 x.succ) (.equal 0 y.succ)))

def kpairF (z x y : Fin n) : Formula n :=
  .exists_ (.exists_ (.conj (doubleF 1 x.succ.succ x.succ.succ)
    (.conj (doubleF 0 x.succ.succ y.succ.succ) (doubleF z.succ.succ 1 0))))

def graphF (f i y : Fin n) : Formula n :=
  .exists_ (.conj (kpairF 0 i.succ y.succ) (.member 0 f.succ))

def totalF (family f : Fin n) : Formula n :=
  .all (.all (.implies (graphF family.succ.succ 1 0)
    (.exists_ (.conj (.member 0 1) (graphF f.succ.succ.succ 2 0)))))

def singleF (f : Fin n) : Formula n :=
  .all (.all (.all (.implies (.conj (graphF f.succ.succ.succ 2 1)
    (graphF f.succ.succ.succ 2 0)) (.equal 1 0))))

def pairEnv {T : Type v} (a b : T) : Fin 2 → T :=
  Fin.cons a (Fin.cons b Fin.elim0)

def tripleEnv {T : Type v} (a b c : T) : Fin 3 → T := Fin.cons a (pairEnv b c)

def TransitiveValues (M : Set ZFSet.{u}) : Prop := ∀ {x y}, x ∈ y → y ∈ M → x ∈ M

theorem sat_doubleF {M : Set ZFSet.{u}} (hM : TransitiveValues M)
    (ρ : Fin n → ZFSet.{u}) (z x y : Fin n) (hz : ρ z ∈ M) (hx : ρ x ∈ M) (hy : ρ y ∈ M) :
    Sat M (doubleF z x y) ρ ↔ ρ z = ({ρ x,ρ y} : ZFSet.{u}) := by
  rw [doubleF,sat_all]
  constructor
  · intro h
    apply ZFSet.ext
    intro t
    rw [ZFSet.mem_pair]
    constructor
    · intro ht
      exact (sat_iffF.mp (h t (hM ht hz))).mp ht |> sat_disj.mp
    · intro ht
      have hT : t ∈ M := ht.elim (fun he => he.symm ▸ hx) (fun he => he.symm ▸ hy)
      exact (sat_iffF.mp (h t hT)).mpr (sat_disj.mpr ht)
  · intro he t _
    apply sat_iffF.mpr
    change t ∈ ρ z ↔ Sat M (.disj (.equal 0 x.succ) (.equal 0 y.succ)) (Fin.cons t ρ)
    rw [sat_disj]
    change t ∈ ρ z ↔ t = ρ x ∨ t = ρ y
    rw [he,ZFSet.mem_pair]

theorem sat_kpairF {M : Set ZFSet.{u}} (hM : TransitiveValues M)
    (ρ : Fin n → ZFSet.{u}) (z x y : Fin n) (hz : ρ z ∈ M) (hx : ρ x ∈ M) (hy : ρ y ∈ M) :
    Sat M (kpairF z x y) ρ ↔ ρ z = ZFSet.pair (ρ x) (ρ y) := by
  constructor
  · rintro ⟨a,ha,b,hb,hA,hB,hZ⟩
    have ha' : a = ({ρ x,ρ x} : ZFSet) :=
      (sat_doubleF hM (Fin.cons b (Fin.cons a ρ)) 1 x.succ.succ x.succ.succ ha hx hx).mp hA
    have hb' : b = ({ρ x,ρ y} : ZFSet) :=
      (sat_doubleF hM (Fin.cons b (Fin.cons a ρ)) 0 x.succ.succ y.succ.succ hb hx hy).mp hB
    have hz' : ρ z = ({a,b} : ZFSet) :=
      (sat_doubleF hM (Fin.cons b (Fin.cons a ρ)) z.succ.succ 1 0 hz ha hb).mp hZ
    rw [hz',ha',hb',ZFSet.pair_eq_singleton,ZFSet.pair]
  · intro he
    let a := ({ρ x,ρ x} : ZFSet)
    let b := ({ρ x,ρ y} : ZFSet)
    have hZ : ρ z = ({a,b} : ZFSet) := by
      simpa only [a,b,ZFSet.pair_eq_singleton,ZFSet.pair] using he
    have ha : a ∈ M := hM (hZ.symm ▸ ZFSet.mem_pair.mpr (Or.inl rfl)) hz
    have hb : b ∈ M := hM (hZ.symm ▸ ZFSet.mem_pair.mpr (Or.inr rfl)) hz
    exact ⟨a,ha,b,hb,
      (sat_doubleF hM (Fin.cons b (Fin.cons a ρ)) 1 x.succ.succ x.succ.succ ha hx hx).mpr rfl,
      (sat_doubleF hM (Fin.cons b (Fin.cons a ρ)) 0 x.succ.succ y.succ.succ hb hx hy).mpr rfl,
      (sat_doubleF hM (Fin.cons b (Fin.cons a ρ)) z.succ.succ 1 0 hz ha hb).mpr hZ⟩

theorem sat_graphF {M : Set ZFSet.{u}} (hM : TransitiveValues M)
    (ρ : Fin n → ZFSet.{u}) (f i y : Fin n) (hf : ρ f ∈ M) (hi : ρ i ∈ M) (hy : ρ y ∈ M) :
    Sat M (graphF f i y) ρ ↔ ZFSet.pair (ρ i) (ρ y) ∈ ρ f := by
  constructor
  · rintro ⟨z,hz,hpair,hm⟩
    have hz' : z = ZFSet.pair (ρ i) (ρ y) :=
      (sat_kpairF hM (Fin.cons z ρ) 0 i.succ y.succ hz hi hy).mp hpair
    change z ∈ ρ f at hm
    exact hz' ▸ hm
  · intro h
    let z := ZFSet.pair (ρ i) (ρ y)
    have hz : z ∈ M := hM h hf
    exact ⟨z,hz,(sat_kpairF hM (Fin.cons z ρ) 0 i.succ y.succ hz hi hy).mpr rfl,h⟩

theorem sat_totalF_of_choice {M : Set ZFSet.{u}} (hM : TransitiveValues M)
    (ρ : Fin n → ZFSet.{u}) (fam f : Fin n) (hfam : ρ fam ∈ M) (hf : ρ f ∈ M)
    (h : KYRankGraph.ChoiceFor (ρ fam) (ρ f)) : Sat M (totalF fam f) ρ := by
  rw [totalF,sat_all]
  intro i hi
  rw [sat_all]
  intro a ha
  rw [sat_implies]
  intro hg
  have hm : ZFSet.pair i a ∈ ρ fam :=
    (sat_graphF hM (Fin.cons a (Fin.cons i ρ)) fam.succ.succ 1 0 hfam hi ha).mp hg
  obtain ⟨b,hba,hbf⟩ := h.2.1 i a hm
  have hb := hM hba ha
  exact ⟨b,hb,hba,(sat_graphF hM (Fin.cons b (Fin.cons a (Fin.cons i ρ))) f.succ.succ.succ 2 0 hf hi hb).mpr hbf⟩

theorem sat_singleF_of_functional {M : Set ZFSet.{u}} (hM : TransitiveValues M)
    (ρ : Fin n → ZFSet.{u}) (f : Fin n) (hf : ρ f ∈ M)
    (h : ∀ i a b, ZFSet.pair i a ∈ ρ f → ZFSet.pair i b ∈ ρ f → a = b) :
    Sat M (singleF f) ρ := by
  rw [singleF,sat_all]
  intro i hi
  rw [sat_all]
  intro a ha
  rw [sat_all]
  intro b hb
  rw [sat_implies]
  rintro ⟨hga,hgb⟩
  exact h i a b
    ((sat_graphF hM (Fin.cons b (Fin.cons a (Fin.cons i ρ))) f.succ.succ.succ 2 1 hf hi ha).mp hga)
    ((sat_graphF hM (Fin.cons b (Fin.cons a (Fin.cons i ρ))) f.succ.succ.succ 2 0 hf hi hb).mp hgb)

/-- Atomic equality is reflexive by immediate-subname induction. -/
theorem eqForce_refl (x : Name P) : ∀ p : P, EqForce p x x := by
  induction x using Name.child_wf.induction with
  | h x ih =>
    intro p
    apply (eqForce_iff _ _ _).mpr
    constructor
    · intro r a ha q _ hqr
      exact witness_memForce ⟨r,a,ha,hqr,ih a ⟨r,ha⟩ q⟩
    · intro r a ha q _ hqr
      exact revWitness_revMemForce ⟨r,a,ha,hqr,ih a ⟨r,ha⟩ q⟩

omit [Preorder P] in
theorem entries_pairSetName_iff {p₀ r : P} {a b c : Name P} :
    (r,c) ∈ Name.entries (pairSetName p₀ a b) ↔ r = p₀ ∧ (c = a ∨ c = b) := by
  rw [pairSetName,Name.entries_ofEntries]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq,and_or_left]

theorem memForce_pairSetName_iff (p₀ : P) (hTop : ∀ p, p ≤ p₀)
    (p : P) (a b c : Name P) :
    MemForce p c (pairSetName p₀ a b) ↔ DenseBelow {q | EqForce q c a ∨ EqForce q c b} p := by
  rw [memForce_iff]
  constructor
  · intro h q hq
    obtain ⟨t,ht,r,d,hd,_,he⟩ := h q hq
    obtain ⟨_,hd'⟩ := entries_pairSetName_iff.mp hd
    exact ⟨t,ht,hd'.elim (fun e => Or.inl (e ▸ he)) (fun e => Or.inr (e ▸ he))⟩
  · intro h q hq
    obtain ⟨t,ht,he⟩ := h q hq
    rcases he with he | he
    · exact ⟨t,ht,p₀,a,entries_pairSetName_iff.mpr ⟨rfl,Or.inl rfl⟩,hTop t,he⟩
    · exact ⟨t,ht,p₀,b,entries_pairSetName_iff.mpr ⟨rfl,Or.inr rfl⟩,hTop t,he⟩

/-- Every condition forces the exact unordered pair statement about the
literal top-labelled pair name. -/
theorem force_double_literal (W : Set (Name P)) (p₀ : P) (hTop : ∀ p, p ≤ p₀)
    (p : P) (ρ : Fin n → Name P) (z x y : Fin n) (he : ρ z = pairSetName p₀ (ρ x) (ρ y)) :
    Forces W (doubleF z x y) p ρ := by
  rw [doubleF,force_all_iff]
  intro a _
  constructor
  · apply force_implies_iff.mpr
    intro q _ hq
    apply force_disj_iff.mpr
    change MemForce q a (ρ z) at hq
    rw [he] at hq
    exact (memForce_pairSetName_iff p₀ hTop q _ _ _).mp hq
  · apply force_implies_iff.mpr
    intro q _ hq
    have hm := (force_disj_iff (W := W) (p := q)).mp hq
    change MemForce q a (ρ z)
    rw [he]
    exact (memForce_pairSetName_iff p₀ hTop q _ _ _).mpr hm

def PairClosed (W : Set (Name P)) (p₀ : P) : Prop :=
  ∀ x y, x ∈ W → y ∈ W → pairSetName p₀ x y ∈ W

omit [Preorder P] in
theorem kpair_closed {W : Set (Name P)} {p₀ : P} (hW : PairClosed W p₀) {a b : Name P}
    (ha : a ∈ W) (hb : b ∈ W) : kpairName p₀ a b ∈ W :=
  hW _ _ (hW _ _ ha ha) (hW _ _ ha hb)

theorem force_kpair_literal (W : Set (Name P)) (p₀ : P) (hTop : ∀ p, p ≤ p₀)
    (hW : PairClosed W p₀) (p : P) (ρ : Fin n → Name P) (z x y : Fin n)
    (hx : ρ x ∈ W) (hy : ρ y ∈ W) (he : ρ z = kpairName p₀ (ρ x) (ρ y)) :
    Forces W (kpairF z x y) p ρ := by
  let a := pairSetName p₀ (ρ x) (ρ x)
  let b := pairSetName p₀ (ρ x) (ρ y)
  apply force_exists_of_witness
  refine ⟨a,hW _ _ hx hx,?_⟩
  apply force_exists_of_witness
  refine ⟨b,hW _ _ hx hy,?_⟩
  exact ⟨force_double_literal W p₀ hTop p _ 1 _ _ rfl,
    force_double_literal W p₀ hTop p _ 0 _ _ rfl,
    force_double_literal W p₀ hTop p _ _ 1 0 he⟩

theorem force_graph_literal (W : Set (Name P)) (p₀ : P) (hTop : ∀ p, p ≤ p₀)
    (hW : PairClosed W p₀) (p : P) (ρ : Fin n → Name P) (f i y : Fin n)
    (hi : ρ i ∈ W) (hy : ρ y ∈ W)
    (hm : MemForce p (kpairName p₀ (ρ i) (ρ y)) (ρ f)) : Forces W (graphF f i y) p ρ := by
  apply force_exists_of_witness
  refine ⟨kpairName p₀ (ρ i) (ρ y),kpair_closed hW hi hy,?_⟩
  exact ⟨force_kpair_literal W p₀ hTop hW p _ 0 _ _ hi hy rfl,hm⟩

/-- A forced first-order single-valued statement implies the exact
local functionality law on literal graph entries. -/
theorem force_single_graph (W : Set (Name P)) (p₀ : P) (hTop : ∀ p, p ≤ p₀)
    (hW : PairClosed W p₀) (p : P) (f : Name P)
    (h : Forces W (singleF (0 : Fin 1)) p (fun _ => f)) (q : P) (hqp : q ≤ p)
    (i a b : Name P) (hi : i ∈ W) (ha : a ∈ W) (hb : b ∈ W)
    (hfa : MemForce q (kpairName p₀ i a) f) (hfb : MemForce q (kpairName p₀ i b) f) :
    EqForce q a b := by
  rw [singleF,force_all_iff] at h
  have h₁ := h i hi
  rw [force_all_iff] at h₁
  have h₂ := h₁ a ha
  rw [force_all_iff] at h₂
  have h₃ := h₂ b hb
  rw [force_implies_iff] at h₃
  apply h₃ q hqp
  exact ⟨force_graph_literal W p₀ hTop hW q _ 3 2 1 hi ha hfa,
    force_graph_literal W p₀ hTop hW q _ 3 2 0 hi hb hfb⟩

#print axioms sat_totalF_of_choice
#print axioms force_single_graph

section Cohen

open Cardinal KYEastonCohen
open UniformSupportChoice (blockFix blockFix_mem)

variable {A : Type u}
variable {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}

local notation "ℙ" => EastonCondition I D ν stage cutoffs

theorem family_children {W : Set (Name ℙ)}
    (closed : ∀ ⦃x y⦄, x ∈ W → Name.Child y x → y ∈ W)
    (p₀ : ℙ) (a : A) (code : D a → ZFSet.{u}) (hF : familyName p₀ a code ∈ W) (n : ℕ) :
    Name.check p₀ (natCode n) ∈ W ∧ blockName p₀ a n code ∈ W ∧
      ∀ i, rowName p₀ a n i code ∈ W := by
  let t := Name.check p₀ (natCode n)
  let B := blockName p₀ a n code
  have hPair : blockPairName p₀ a n code ∈ W :=
    closed hF ⟨p₀,entries_family_iff.mpr ⟨rfl,n,rfl⟩⟩
  have hDouble : pairSetName p₀ t B ∈ W :=
    closed hPair ⟨p₀,entries_pairSetName_iff.mpr ⟨rfl,Or.inr rfl⟩⟩
  have ht : t ∈ W := closed hDouble ⟨p₀,entries_pairSetName_iff.mpr ⟨rfl,Or.inl rfl⟩⟩
  have hB : B ∈ W := closed hDouble ⟨p₀,entries_pairSetName_iff.mpr ⟨rfl,Or.inr rfl⟩⟩
  exact ⟨ht,hB,fun i => closed hB ⟨p₀,entries_block_iff.mpr ⟨rfl,i,rfl⟩⟩⟩

/-- A genuine row decision: a first-order graph-value witness is forced
equal to a specific row name. No semantic decision axiom is used below. -/
def RowDecision (W : Set (Name ℙ)) (p₀ : ℙ) (a : A) (code : D a → ZFSet.{u})
    (f : Name ℙ) (n : ℕ) : Set ℙ :=
  {q | ∃ (i : I a) (y : Name ℙ), y ∈ W ∧ EqForce q y (rowName p₀ a n i code) ∧
    Forces W (graphF 0 1 2) q (tripleEnv f (Name.check p₀ (natCode n)) y)}

theorem forces_graphF_asTriple (W : Set (Name P)) (p : P)
    (ρ : Fin n → Name P) (f i y : Fin n) :
    Forces W (graphF f i y) p ρ ↔ Forces W (graphF 0 1 2) p (tripleEnv (ρ f) (ρ i) (ρ y)) :=
  Iff.rfl

theorem rowDecision_dense (W : Set (Name ℙ))
    (closed : ∀ ⦃x y⦄, x ∈ W → Name.Child y x → y ∈ W)
    (p₀ : ℙ) (hTop : ∀ p, p ≤ p₀) (hW : PairClosed W p₀)
    (a : A) (code : D a → ZFSet.{u}) (f : Name ℙ)
    (hFamily : familyName p₀ a code ∈ W) (n : ℕ) {p : ℙ}
    (h : Forces W (totalF 0 1) p (pairEnv (familyName p₀ a code) f)) :
    DenseBelow (RowDecision W p₀ a code f n) p := by
  let i := Name.check p₀ (natCode n)
  let B := blockName p₀ a n code
  obtain ⟨hi,hB,_⟩ := family_children closed p₀ a code hFamily n
  rw [totalF,force_all_iff] at h
  have h₁ := h i hi
  rw [force_all_iff] at h₁
  have h₂ := h₁ B hB
  rw [force_implies_iff] at h₂
  intro q hqp
  have hm : MemForce q (kpairName p₀ i B) (familyName p₀ a code) :=
    witness_memForce ⟨p₀,blockPairName p₀ a n code,entries_family_iff.mpr ⟨rfl,n,rfl⟩,
      hTop q,eqForce_refl _ q⟩
  have hv : Forces W (graphF 2 1 0) q (Fin.cons B (Fin.cons i (pairEnv (familyName p₀ a code) f))) :=
    force_graph_literal W p₀ hTop hW q _ 2 1 0 hi hB hm
  obtain ⟨r,hr,y,hy,hmem,hvalue⟩ := h₂ q hqp hv q le_rfl
  have hm' : MemForce r y B := hmem
  obtain ⟨s,hs,t,z,hz,_,he⟩ := (memForce_iff _ _ _).mp hm' r le_rfl
  obtain ⟨_,j,rfl⟩ := entries_block_iff.mp hz
  have hv' := (forces_graphF_asTriple W r (Fin.cons y (Fin.cons B (Fin.cons i
    (pairEnv (familyName p₀ a code) f)))) 4 2 0).mp hvalue
  exact ⟨s,hs.trans hr,j,y,hy,he,forces_mono W (graphF 0 1 2) hs _ hv'⟩

variable [DecidableEq A]

/-- This explicit ground-eligible dense-below set arranges the common
extension of a row decision and its swap. The condition may be chosen
inside the original generic filter. -/
def obstruction (W : Set (Name ℙ)) (p₀ : ℙ) (a : A) [DecidableEq (I a)]
    (code : D a → ZFSet.{u}) (f : Name ℙ) (n : ℕ) : Set ℙ :=
  {r | ∃ (q : ℙ) (i j : I a) (y : Name ℙ),
    y ∈ W ∧ EqForce q y (rowName p₀ a n i code) ∧
      Forces W (graphF 0 1 2) q (tripleEnv f (Name.check p₀ (natCode n)) y) ∧
      r ≤ q ∧ r ≤ swapAt q a n i j ∧ r ∈ distinguishes a n i j}

theorem obstruction_dense (W : Set (Name ℙ))
    (p₀ : ℙ) (a : A) [DecidableEq (I a)] (code : D a → ZFSet.{u})
    (hν : ℵ₀ ≤ ν a) (hI : ν a ≤ #(I a)) (hD : ν a ≤ #(D a))
    (f : Name ℙ) (n : ℕ) {p : ℙ} (hd : DenseBelow (RowDecision W p₀ a code f n) p) :
    DenseBelow (obstruction W p₀ a code f n) p := by
  intro t ht
  obtain ⟨q,hqt,i,y,hy,he,hv⟩ := hd t ht
  obtain ⟨j,d,r,_,_,hrq,hrs,hfalse,htrue,_⟩ :=
    fresh_transposition q a hν hI hD n i
  exact ⟨r,le_trans hrq hqt,q,i,j,y,hy,he,hv,hrq,hrs,d,hfalse,htrue⟩

def choiceObligations (W : Set (Name ℙ)) (p₀ : ℙ) (a : A) [DecidableEq (I a)]
    (code : D a → ZFSet.{u}) : Set (Set ℙ) :=
  {E | ∃ f ∈ W, ∃ n, E = obstruction W p₀ a code f n}

def allObligations (W : Set (Name ℙ)) (p₀ : ℙ) (a : A) [DecidableEq (I a)]
    (code : D a → ZFSet.{u}) : Set (Set ℙ) :=
  FirstOrder.obligations W W ∪ choiceObligations W p₀ a code

theorem map_pairEnv {X : Type v} {Y : Type u} (f : X → Y) (x y : X) :
    (fun j => f (pairEnv x y j)) = pairEnv (f x) (f y) := by
  funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun i => i.elim0) k) j

theorem map_tripleEnv {X : Type v} {Y : Type u} (f : X → Y) (x y z : X) :
    (fun j => f (tripleEnv x y z j)) = tripleEnv (f x) (f y) (f z) := by
  funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.cases rfl (fun i => i.elim0) l) k) j

omit [Preorder P] in
theorem envIn_pair {W : Set (Name P)} {x y : Name P} (hx : x ∈ W) (hy : y ∈ W) :
    EnvIn W (pairEnv x y) :=
  Fin.cases hx (fun i => Fin.cases hy (fun i => i.elim0) i)

omit [Preorder P] in
theorem envIn_triple {W : Set (Name P)} {x y z : Name P}
    (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) :
    EnvIn W (tripleEnv x y z) :=
  Fin.cases hx (envIn_pair hy hz)

end Cohen

#print axioms rowDecision_dense
#print axioms obstruction_dense

section Final

open Cardinal KYEastonCohen
open UniformSupportChoice (blockFix blockFix_mem)

variable {A : Type u} [DecidableEq A]
variable {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}

local notation "ℙ" => EastonCondition I D ν stage cutoffs

def concretePool (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ ∈ cutoffs, ∃ β, β < δ)
    (V : GroundArena ℙ) : Set (Name ℙ) :=
  admittedHS V (Generated (blockFix I (allowedRows I ν stage cutoffs hν hcut)))

theorem actual_noChoice (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ ∈ cutoffs, ∃ β, β < δ)
    (a : A) [DecidableEq (I a)] (hI : ν a ≤ #(I a)) (hD : ν a ≤ #(D a))
    (code : D a → ZFSet.{u}) (inj : Function.Injective code) (V : GroundArena ℙ)
    (groundAction : ∀ (g : allowedRows I ν stage cutoffs hν hcut) x, V.admits x → V.admits (g • x))
    (groundPair : ∀ x y, V.admits x → V.admits y → V.admits (pairSetName (topCondition hν hcut) x y))
    (hFamily : V.admits (familyName (topCondition hν hcut) a code)) (F : Set ℙ)
    (generic : GenericOver
      (allObligations (concretePool hν hcut V) (topCondition hν hcut) a code) F) :
    ¬ ∃ z, InW V (Generated (blockFix I (allowedRows I ν stage cutoffs hν hcut))) F z ∧
      KYRankGraph.ChoiceFor (Name.val F (familyName (topCondition hν hcut) a code)) z := by
  let L := allowedRows I ν stage cutoffs hν hcut
  let H := blockFix I L
  let S := Generated H
  let W := concretePool hν hcut V
  let p₀ : ℙ := topCondition hν hcut
  let fam := familyName p₀ a code
  have hTop : ∀ q : ℙ, q ≤ p₀ := top_greatest hν hcut
  have hFix : ∀ g : Rows I, g • p₀ = p₀ := smul_top hν hcut
  have hTopF : p₀ ∈ F := by
    obtain ⟨q,hq⟩ := generic.nonempty
    exact generic.up hq (hTop q)
  have closed : ∀ ⦃x y⦄, x ∈ W → Name.Child y x → y ∈ W :=
    fun _ _ hx hy => admittedHS_child hx hy
  have inv : ∀ (g : L) ⦃x : Name ℙ⦄, x ∈ W → g • x ∈ W :=
    fun g x hx => (admittedHS_generated_smul_iff V H (fun _ => inferInstance)
      groundAction g x).mpr hx
  have ord : ∀ (g : L) (p q : ℙ), g • p ≤ g • q ↔ p ≤ q :=
    fun g p q => smul_extends_iff g.val p q
  have hW : PairClosed W p₀ := by
    intro x y hx hy
    exact ⟨groundPair x y hx.1 hy.1,pairSetName_hs (UniformSupportChoice.blockFix_antitone I L)
      p₀ (fun g => hFix g.val) hx.2 hy.2⟩
  have hTrans : TransitiveValues (values W F) := by
    intro x y hx hy
    obtain ⟨n,hn,hv⟩ := hy
    exact (inW_iff_image V S F x).mp (transitive (show InW V S F y from ⟨n,hn.1,hn.2,hv⟩) hx)
  have genFO : GenericOver (FirstOrder.obligations W W) F := generic.mono Set.subset_union_left
  have genA : GenericOver (Atomic.obligations W) F := genFO.mono Set.subset_union_left
  have hfam : fam ∈ W := ⟨hFamily,familyName_hs L p₀ hFix a code⟩
  rintro ⟨z,⟨f,hgf,hsf,hvf⟩,hChoice⟩
  subst z
  have hf : f ∈ W := ⟨hgf,hsf⟩
  have hSat : Sat (values W F) (totalF 0 1) (Name.val F ∘ pairEnv fam f) := by
    have hm := sat_totalF_of_choice hTrans (pairEnv (Name.val F fam) (Name.val F f)) 0 1
      (show Name.val F fam ∈ values W F from ⟨fam,hfam,rfl⟩)
      (show Name.val F f ∈ values W F from ⟨f,hf,rfl⟩) hChoice
    change Sat (values W F) (totalF 0 1) (fun j => Name.val F (pairEnv fam f j))
    rw [map_pairEnv]
    exact hm
  obtain ⟨p,hp,hpTotal⟩ := (truth_childClosed W F genFO closed _ _ (envIn_pair hfam hf)).mpr hSat
  obtain ⟨m,hm⟩ := KYGroundModel.symmetric_iff.mp ((Name.hs_iff _ _).mp hsf).1
  have hSm : obstruction W p₀ a code f m ∈ allObligations W p₀ a code :=
    Or.inr ⟨f,hf,m,rfl⟩
  have hDense := obstruction_dense W p₀ a code (hν a) hI hD f m
    (rowDecision_dense W closed p₀ hTop hW a code f hfam m hpTotal)
  obtain ⟨r,hr,_,hrO⟩ := generic.meet p hp _ hSm hDense
  obtain ⟨q,i,j,y,hy,hEq,hValue,hrq,hrs,hDist⟩ := hrO
  let zIndex := Name.check p₀ (natCode m)
  let rowI := rowName p₀ a m i code
  let rowJ := rowName p₀ a m j code
  obtain ⟨hIndex,_,hRows⟩ := family_children closed p₀ a code hfam m
  let g : L := ⟨rowSwapAt a m i j,rowSwapAt_allowed a m i j hν hcut⟩
  have hg : g ∈ H m := (blockFix_mem I L).mpr
    (fun b k hk => rowSwapAt_fixes_prefix a b (Nat.le_refl m) hk i j)
  have hgf' : g • f = f := hm g hg
  have hq' : g • q = swapAt q a m i j := (swapAt_eq_smul q a m i j).symm
  have hgIndex : g • zIndex = zIndex :=
    Name.smul_check g p₀ (hFix g.val) (natCode m)
  have hgRow : g • rowI = rowJ := by
    have hrow : (g.val : Rows I) a m i = j := by
      change rowSwapAt a m i j a m i = j
      rw [rowSwapAt_same,Equiv.swap_apply_left]
    change (g.val : Rows I) • rowName p₀ a m i code = _
    rw [smul_rowName _ _ (hFix g.val),hrow]
  have hEq' := ((atomic_equivariant ord g q y rowI).1).mpr hEq
  rw [hq',hgRow] at hEq'
  have hActEnv : actEnv g (tripleEnv f zIndex y) = tripleEnv f zIndex (g • y) := by
    change (fun s => g • tripleEnv f zIndex y s) = _
    rw [map_tripleEnv,hgf',hgIndex]
  have hValue' := (symmetry W inv ord (graphF 0 1 2) g q (tripleEnv f zIndex y)).mpr hValue
  rw [hq',hActEnv] at hValue'
  have hy' : g • y ∈ W := inv g hy
  have hValEq : Name.val F y = Name.val F rowI :=
    ((atomic_truth W F genA closed y rowI hy (hRows i)).1).mp ⟨r,hr,eqForce_mono hrq hEq⟩
  have hValEq' : Name.val F (g • y) = Name.val F rowJ :=
    ((atomic_truth W F genA closed (g • y) rowJ hy' (hRows j)).1).mp ⟨r,hr,eqForce_mono hrs hEq'⟩
  have valueGraph (t : Name ℙ) (ht : t ∈ W)
      (hV : Forces W (graphF 0 1 2) r (tripleEnv f zIndex t)) :
      ZFSet.pair (natCode m) (Name.val F t) ∈ Name.val F f := by
    have hv := (truth_childClosed W F genFO closed (graphF 0 1 2) (tripleEnv f zIndex t)
      (envIn_triple hf hIndex ht)).mp ⟨r,hr,hV⟩
    have he := (sat_graphF hTrans (Name.val F ∘ tripleEnv f zIndex t) 0 1 2
      (show Name.val F f ∈ values W F from ⟨f,hf,rfl⟩)
      (show Name.val F zIndex ∈ values W F from ⟨zIndex,hIndex,rfl⟩)
      (show Name.val F t ∈ values W F from ⟨t,ht,rfl⟩)).mp hv
    change ZFSet.pair (Name.val F zIndex) (Name.val F t) ∈ Name.val F f at he
    rwa [show Name.val F zIndex = natCode m from Name.val_check hTopF _] at he
  have hgi := valueGraph y hy (forces_mono W _ hrq _ hValue)
  have hgj := valueGraph (g • y) hy' (forces_mono W _ hrs _ hValue')
  rw [hValEq] at hgi
  rw [hValEq'] at hgj
  exact (row_values_ne_of_condition hTopF generic.directed inj hr hDist)
    (hChoice.2.2 _ _ _ hgi hgj)

/-- Usual ground-generic formulation: it is enough that the globalized
versions of the displayed obligations are ground eligible. The proof
derives their local meeting property. -/
theorem actual_noChoice_of_globalMeeting (hν : ∀ a, ℵ₀ ≤ ν a)
    (hcut : ∀ δ ∈ cutoffs, ∃ β, β < δ)
    (a : A) [DecidableEq (I a)] (hI : ν a ≤ #(I a)) (hD : ν a ≤ #(D a))
    (code : D a → ZFSet.{u}) (inj : Function.Injective code) (V : GroundArena ℙ)
    (groundAction : ∀ (g : allowedRows I ν stage cutoffs hν hcut) x, V.admits x → V.admits (g • x))
    (groundPair : ∀ x y, V.admits x → V.admits y → V.admits (pairSetName (topCondition hν hcut) x y))
    (hFamily : V.admits (familyName (topCondition hν hcut) a code))
    (F : Set ℙ) (groundSets : Set (Set ℙ)) (hn : F.Nonempty)
    (up : ∀ {q r}, q ∈ F → q ≤ r → r ∈ F)
    (dir : ∀ {q r}, q ∈ F → r ∈ F → ∃ s ∈ F, s ≤ q ∧ s ≤ r)
    (ground_dense : ∀ E ∈ allObligations (concretePool hν hcut V) (topCondition hν hcut) a code,
      ∀ p : ℙ, globalize E p ∈ groundSets)
    (meet : ∀ E ∈ groundSets, (∀ q : ℙ, ∃ r ≤ q, r ∈ E) → ∃ q ∈ F, q ∈ E) :
    ¬ ∃ z, InW V (Generated (blockFix I (allowedRows I ν stage cutoffs hν hcut))) F z ∧
      KYRankGraph.ChoiceFor (Name.val F (familyName (topCondition hν hcut) a code)) z :=
  actual_noChoice hν hcut a hI hD code inj V groundAction groundPair hFamily F
    (GenericOver.of_globalMeeting hn up dir ground_dense meet)

/-- The same no-choice theorem using only the ordinary first-order
obligations. Actual membership in the canonical block supplies a literal
row; atomic truth decides its exact graph-value pair on the given filter.
First-order truth supplies one forcing condition for single-valuedness.
The compatible-swap contradiction is syntactic, so an extra generic
meeting at the common extension is unnecessary. -/
theorem actual_noChoice_truthOnly (hν : ∀ a, ℵ₀ ≤ ν a) (hcut : ∀ δ ∈ cutoffs, ∃ β, β < δ)
    (a : A) [DecidableEq (I a)] (hI : ν a ≤ #(I a)) (hD : ν a ≤ #(D a))
    (code : D a → ZFSet.{u}) (inj : Function.Injective code) (V : GroundArena ℙ)
    (groundPair : ∀ x y, V.admits x → V.admits y → V.admits (pairSetName (topCondition hν hcut) x y))
    (hFamily : V.admits (familyName (topCondition hν hcut) a code)) (F : Set ℙ)
    (generic : GenericOver (FirstOrder.obligations (concretePool hν hcut V) (concretePool hν hcut V)) F) :
    ¬ ∃ z, InW V (Generated (blockFix I (allowedRows I ν stage cutoffs hν hcut))) F z ∧
      KYRankGraph.ChoiceFor (Name.val F (familyName (topCondition hν hcut) a code)) z := by
  let L := allowedRows I ν stage cutoffs hν hcut
  let H := blockFix I L
  let S := Generated H
  let W := concretePool hν hcut V
  let p₀ : ℙ := topCondition hν hcut
  let fam := familyName p₀ a code
  have hTop : ∀ q : ℙ, q ≤ p₀ := top_greatest hν hcut
  have hFix : ∀ g : Rows I, g • p₀ = p₀ := smul_top hν hcut
  have hTopF : p₀ ∈ F := by
    obtain ⟨q,hq⟩ := generic.nonempty
    exact generic.up hq (hTop q)
  have closed : ∀ ⦃x y⦄, x ∈ W → Name.Child y x → y ∈ W :=
    fun _ _ hx hy => admittedHS_child hx hy
  have hW : PairClosed W p₀ := by
    intro x y hx hy
    exact ⟨groundPair x y hx.1 hy.1,pairSetName_hs (UniformSupportChoice.blockFix_antitone I L)
      p₀ (fun g => hFix g.val) hx.2 hy.2⟩
  have hTrans : TransitiveValues (values W F) := by
    intro x y hx hy
    obtain ⟨n,hn,hv⟩ := hy
    exact (inW_iff_image V S F x).mp (transitive (show InW V S F y from ⟨n,hn.1,hn.2,hv⟩) hx)
  have genA : GenericOver (Atomic.obligations W) F := generic.mono Set.subset_union_left
  have hfam : fam ∈ W := ⟨hFamily,familyName_hs L p₀ hFix a code⟩
  rintro ⟨z,⟨f,hgf,hsf,hvf⟩,hChoice⟩
  subst z
  have hf : f ∈ W := ⟨hgf,hsf⟩
  let ρ : Fin 1 → Name ℙ := fun _ => f
  have hρ : EnvIn W ρ := fun _ => hf
  have hSat : Sat (values W F) (singleF 0) (Name.val F ∘ ρ) :=
    sat_singleF_of_functional hTrans _ 0 ⟨f,hf,rfl⟩ hChoice.2.2
  obtain ⟨p,hp,hpSingle⟩ := (truth_childClosed W F generic closed _ _ hρ).mpr hSat
  apply no_supported_row_choice hν hcut a hI hD code inj f p hsf
  · intro q hqp n i j hfi hfj
    obtain ⟨hi,_,hRows⟩ := family_children closed p₀ a code hfam n
    exact force_single_graph W p₀ hTop hW p f hpSingle q hqp _ _ _ hi (hRows i) (hRows j) hfi hfj
  · intro n
    have hBlock : ZFSet.pair (natCode n) (Name.val F (blockName p₀ a n code)) ∈ Name.val F fam :=
      (val_family_iff hTopF).mpr ⟨n,rfl⟩
    obtain ⟨y,hy,hyf⟩ := hChoice.2.1 _ _ hBlock
    obtain ⟨i,hei⟩ := (val_block_iff hTopF).mp hy
    obtain ⟨hi,_,hRows⟩ := family_children closed p₀ a code hfam n
    let k := kpairName p₀ (Name.check p₀ (natCode n)) (rowName p₀ a n i code)
    have hk := kpair_closed hW hi (hRows i)
    have hkv : Name.val F k ∈ Name.val F f := by
      rw [show Name.val F k = ZFSet.pair (natCode n) y from by
        dsimp only [k]
        rw [val_kpairName hTopF,Name.val_check hTopF,← hei]]
      exact hyf
    obtain ⟨q,hq,hqMem⟩ := ((atomic_truth W F genA closed k f hk hf).2.1).mpr hkv
    obtain ⟨r,_,hrp,hrq⟩ := generic.directed hp hq
    exact ⟨r,hrp,i,memForce_mono hrq hqMem⟩

#print axioms actual_noChoice_truthOnly

end Final

#print axioms actual_noChoice
#print axioms actual_noChoice_of_globalMeeting

end KYCohenNames.ChoiceTruth
