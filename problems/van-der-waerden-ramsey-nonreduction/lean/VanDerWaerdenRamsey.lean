import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Fin.Tuple
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Filipów–Kowitz–Kwela, Archive for Mathematical Logic 63 (2024),
Question 1.2: the van der Waerden ideal is not Katětov below the Ramsey ideal.
We include the finite-color Ramsey theorem used by the proof. -/

open Set
namespace VanDerWaerdenRamsey

def On (S : Set ℕ) (x : Fin k → ℕ) : Prop :=
  StrictMono x ∧ ∀ i, x i∈S

/-- Infinite Ramsey theorem for increasing k-tuples, with arbitrary finite colors. -/
theorem finite_color_ramsey (k : ℕ) {C : Type} [Finite C]
    (c : (Fin k → ℕ) → C) {S : Set ℕ} (hS : S.Infinite) :
    ∃ H⊆S, H.Infinite ∧ ∃ r : C, ∀ x, On H x → c x=r := by
  induction k generalizing S with
  | zero =>
    exact ⟨S,Subset.rfl,hS,c (fun i => Fin.elim0 i),
      fun x _ => congrArg c (Subsingleton.elim x _)⟩
  | succ k ih =>
    classical
    have step : ∀ U : Set ℕ, U.Infinite →
      ∃ (a : ℕ), a∈U ∧ ∃ V⊆U, V.Infinite ∧ (∀ n∈V,a<n) ∧
      ∃ r : C, ∀ x : Fin k→ℕ, On V x → c (Fin.cons a x)=r := by
      intro U hU
      obtain ⟨a,ha⟩ := hU.nonempty
      have htail : (U\Iic a).Infinite := hU.sdiff (finite_Iic a)
      obtain ⟨V,hV,hVi,r,hr⟩ := ih (fun x => c (Fin.cons a x)) htail
      exact ⟨a,ha,V,hV.trans sdiff_subset,hVi,fun n hn => lt_of_not_ge (hV hn).2,r,hr⟩
    let a (U : {T : Set ℕ // T.Infinite}) : ℕ := (step U.val U.property).choose
    let V (U : {T : Set ℕ // T.Infinite}) : {T : Set ℕ // T.Infinite} :=
      ⟨(step U.val U.property).choose_spec.2.choose,
        (step U.val U.property).choose_spec.2.choose_spec.2.1⟩
    let r (U : {T : Set ℕ // T.Infinite}) : C :=
      (step U.val U.property).choose_spec.2.choose_spec.2.2.2.choose
    have ha (U : {T : Set ℕ // T.Infinite}) : a U∈U.val :=
      (step U.val U.property).choose_spec.1
    have hv (U : {T : Set ℕ // T.Infinite}) : (V U).val⊆U.val :=
      (step U.val U.property).choose_spec.2.choose_spec.1
    have hav (U : {T : Set ℕ // T.Infinite}) : ∀ n∈(V U).val,a U<n :=
      (step U.val U.property).choose_spec.2.choose_spec.2.2.1
    have hr (U : {T : Set ℕ // T.Infinite}) : ∀ x : Fin k→ℕ,
        On (V U).val x → c (Fin.cons (a U) x)=r U :=
      (step U.val U.property).choose_spec.2.choose_spec.2.2.2.choose_spec
    let U : ℕ → {T : Set ℕ // T.Infinite} := Nat.rec ⟨S,hS⟩ (fun _ T => V T)
    have hUanti : Antitone (fun n => (U n).val) :=
      antitone_nat_of_succ_le (fun n => hv (U n))
    let b : ℕ→ℕ := fun n => a (U n)
    have hb : StrictMono b := strictMono_nat_of_lt_succ (fun n =>
      hav (U n) (a (U (n+1))) (ha (U (n+1))))
    have hbS (n : ℕ) : b n∈S := hUanti (Nat.zero_le n) (ha (U n))
    obtain ⟨v,hvInf⟩ := Finite.exists_infinite_fiber (fun n => r (U n))
    let I : Set ℕ := {i | r (U i)=v}
    let H := b '' I
    refine ⟨H,?_,?_,v,?_⟩
    · rintro _ ⟨n,_,rfl⟩
      exact hbS n
    · exact Set.Infinite.image hb.injective.injOn (infinite_coe_iff.mp hvInf)
    · intro x hx
      obtain ⟨i,hi,hei⟩ := hx.2 0
      have ht : On (V (U i)).val (Fin.tail x) := by
        constructor
        · exact hx.1.comp Fin.strictMono_succ
        · intro j
          obtain ⟨l,hl,hel⟩ := hx.2 j.succ
          have h0 : x 0 < x j.succ := hx.1 ((by change 0 < j.val+1; omega : (0 : Fin (k+1)) < j.succ))
          rw [← hei,← hel] at h0
          have hil : i+1≤l := Nat.succ_le_of_lt (hb.lt_iff_lt.mp h0)
          change x j.succ ∈ (U (i+1)).val
          rw [← hel]
          exact hUanti hil (ha (U l))
      have hh := hr (U i) (Fin.tail x) ht
      change c (Fin.cons (b i) (Fin.tail x)) = r (U i) at hh
      rw [hei,Fin.cons_self_tail] at hh
      exact hh.trans hi

/-- Every infinite set admits an increasing enumeration into it. -/
lemma infinite_seq {S : Set ℕ} (hS : S.Infinite) :
    ∃ b : ℕ→ℕ, StrictMono b ∧ ∀ n,b n∈S := by
  classical
  let step (n : ℕ) : ℕ := (hS.exists_gt n).choose
  have hstep (n : ℕ) : step n∈S ∧ n<step n := (hS.exists_gt n).choose_spec
  let b : ℕ→ℕ := Nat.rec hS.nonempty.choose (fun _ n => step n)
  exact ⟨b,strictMono_nat_of_lt_succ (fun n => (hstep (b n)).2),
    fun n => by cases n with | zero => exact hS.nonempty.choose_spec | succ n => exact (hstep (b n)).1⟩

def APFree (A : Set ℕ) : Prop :=
  ∀ a∈A, ∀ b∈A, ∀ c∈A, a+c=2*b → a=b ∧ b=c

lemma APFree.mono {A B : Set ℕ} (h : APFree B) (hAB : A⊆B) : APFree A :=
  fun a ha b hb c hc => h a (hAB ha) b (hAB hb) c (hAB hc)

lemma lacunary {A : Set ℕ} (hA : A.Infinite) :
    ∃ D⊆A, D.Infinite ∧ APFree D := by
  classical
  let step (n : ℕ) := (hA.exists_gt (2*n)).choose
  have hs (n : ℕ) : step n∈A ∧ 2*n<step n := (hA.exists_gt (2*n)).choose_spec
  let b : ℕ→ℕ := Nat.rec hA.nonempty.choose (fun _ n => step n)
  have hb (i : ℕ) : b i∈A := by
    cases i with
    | zero => exact hA.nonempty.choose_spec
    | succ i => exact (hs (b i)).1
  have hgap (i : ℕ) : 2*b i < b (i+1) := (hs (b i)).2
  have hmono : StrictMono b := strictMono_nat_of_lt_succ (fun i => by have := hgap i; omega)
  refine ⟨range b,by rintro _ ⟨i,rfl⟩; exact hb i,infinite_range_of_injective hmono.injective,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨l,rfl⟩ he
  by_cases hij : i<j
  · have h1 := hmono hij
    have hjl : j<l := hmono.lt_iff_lt.mp (by omega)
    have h2 := (hgap j).trans_le (hmono.monotone (Nat.succ_le_of_lt hjl))
    omega
  · by_cases hji : j < i
    · have h1 := hmono hji
      have h2 := (hgap j).trans_le (hmono.monotone (Nat.succ_le_of_lt hji))
      omega
    · have hh : i=j := by omega
      subst i
      exact ⟨rfl,by omega⟩

lemma unary_thin (g : ℕ→ℕ) {S : Set ℕ} (hS : S.Infinite) :
    ∃ H⊆S, H.Infinite ∧ APFree (g '' H) := by
  classical
  by_cases h : (g '' S).Infinite
  · obtain ⟨D,hD,hDi,hap⟩ := lacunary h
    let H := S∩g⁻¹' D
    have he : g '' H = D := by
      ext x
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact hi.2
      · intro hx
        obtain ⟨i,hi,rfl⟩ := hD hx
        exact ⟨i,⟨hi,hx⟩,rfl⟩
    have hHi : H.Infinite := by
      by_contra! hf
      exact hDi (he ▸ hf.image g)
    exact ⟨H,inter_subset_left,hHi,he.symm ▸ hap⟩
  · let F : Set ℕ := g '' S
    have hF : F.Finite := not_infinite.mp h
    let : Infinite S := hS.to_subtype
    let : Finite F := hF.to_subtype
    let u : S→F := fun x => ⟨g x.val,⟨x.val,x.property,rfl⟩⟩
    obtain ⟨r,hr⟩ := Finite.exists_infinite_fiber u
    let K := u⁻¹' {r}
    let H : Set ℕ := Subtype.val '' K
    have hHi : H.Infinite := Set.Infinite.image Subtype.val_injective.injOn (infinite_coe_iff.mp hr)
    refine ⟨H,by rintro _ ⟨x,_,rfl⟩; exact x.property,hHi,?_⟩
    have hsub : g '' H ⊆ {r.val} := by
      rintro y ⟨w,⟨x,hx,rfl⟩,rfl⟩
      exact congrArg Subtype.val (show u x=r from hx)
    have hsingle : APFree {r.val} := by
      intro a ha b hb c hc _
      exact ⟨ha.trans hb.symm,hb.trans hc.symm⟩
    exact hsingle.mono hsub

-- Finite bits record all two-edge equalities and all ordered three-edge
-- arithmetic-progression equations on a tuple of the given arity.
def EqualUniform (f : ℕ→ℕ→ℕ) (k : ℕ) (S : Set ℕ) : Prop :=
  ∀ x y : Fin k→ℕ, On S x → On S y → ∀ i j p q,
    (f (x i) (x j)=f (x p) (x q)) ↔ (f (y i) (y j)=f (y p) (y q))

def APUniform (f : ℕ→ℕ→ℕ) (k : ℕ) (S : Set ℕ) : Prop :=
  ∀ x y : Fin k→ℕ, On S x → On S y → ∀ i j p q r s,
    (f (x i) (x j)+f (x r) (x s)=2*f (x p) (x q)) ↔
    (f (y i) (y j)+f (y r) (y s)=2*f (y p) (y q))

lemma On.mono {S T : Set ℕ} {x : Fin k→ℕ} (h : On S x) (hST : S⊆T) : On T x :=
  ⟨h.1,fun i => hST (h.2 i)⟩

lemma EqualUniform.mono {f : ℕ→ℕ→ℕ} {k : ℕ} {S T : Set ℕ}
    (h : EqualUniform f k T) (hST : S⊆T) : EqualUniform f k S :=
  fun x y hx hy => h x y (hx.mono hST) (hy.mono hST)

lemma APUniform.mono {f : ℕ→ℕ→ℕ} {k : ℕ} {S T : Set ℕ}
    (h : APUniform f k T) (hST : S⊆T) : APUniform f k S :=
  fun x y hx hy => h x y (hx.mono hST) (hy.mono hST)

lemma homogenize (f : ℕ→ℕ→ℕ) (k : ℕ) {S : Set ℕ} (hS : S.Infinite) :
    ∃ H⊆S, H.Infinite ∧ EqualUniform f k H ∧ APUniform f k H := by
  let Color := (Fin k→Fin k→Fin k→Fin k→Bool) ×
    (Fin k→Fin k→Fin k→Fin k→Fin k→Fin k→Bool)
  let : Fintype (Fin k→Fin k→Fin k→Bool) := inferInstance
  let : Fintype Color := by dsimp [Color]; infer_instance
  let : Finite Color := inferInstance
  let c : (Fin k→ℕ) → Color := fun x =>
    (fun i j p q => decide (f (x i) (x j)=f (x p) (x q)),
    fun i j p q r s => decide (f (x i) (x j)+f (x r) (x s)=2*f (x p) (x q)))
  obtain ⟨H,hH,hHi,v,hv⟩ := finite_color_ramsey k c hS
  refine ⟨H,hH,hHi,?_,?_⟩
  · intro x y hx hy i j p q
    have he := (hv x hx).trans (hv y hy).symm
    have hh := congrArg (fun z : Color => z.1 i j p q) he
    change decide (f (x i) (x j)=f (x p) (x q)) =
      decide (f (y i) (y j)=f (y p) (y q)) at hh
    exact decide_eq_decide.mp hh
  · intro x y hx hy i j p q r s
    have he := (hv x hx).trans (hv y hy).symm
    have hh := congrArg (fun z : Color => z.2 i j p q r s) he
    change decide (f (x i) (x j)+f (x r) (x s)=2*f (x p) (x q)) =
      decide (f (y i) (y j)+f (y r) (y s)=2*f (y p) (y q)) at hh
    exact decide_eq_decide.mp hh

lemma tuple3_on {S : Set ℕ} {a b c : ℕ} (ha : a∈S) (hb : b∈S) (hc : c∈S)
    (hab : a<b) (hbc : b<c) : On S ![a,b,c] := by
  constructor
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [hab,hbc]
  · intro i
    fin_cases i <;> assumption

lemma tuple4_on {S : Set ℕ} {a b c d : ℕ} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
    (hab : a<b) (hbc : b<c) (hcd : c<d) : On S ![a,b,c,d] := by
  constructor
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [hab,hbc,hcd]
  · intro i
    fin_cases i <;> assumption

def LeftEq (f : ℕ→ℕ→ℕ) (S : Set ℕ) : Prop :=
  ∀ a∈S, ∀ b∈S, ∀ c∈S, a<b → b<c → f a b=f a c

def RightEq (f : ℕ→ℕ→ℕ) (S : Set ℕ) : Prop :=
  ∀ a∈S, ∀ b∈S, ∀ c∈S, a<b → b<c → f a c=f b c

lemma left_all_or_none {f : ℕ→ℕ→ℕ} {S : Set ℕ} (h : EqualUniform f 3 S) :
    LeftEq f S ∨ (∀ a∈S, ∀ b∈S, ∀ c∈S, a<b → b<c → f a b≠f a c) := by
  classical
  by_cases he : ∃ a∈S, ∃ b∈S, ∃ c∈S, a<b ∧ b<c ∧ f a b=f a c
  · obtain ⟨a,ha,b,hb,c,hc,hab,hbc,he⟩ := he
    left
    intro x hx y hy z hz hxy hyz
    exact (h ![a,b,c] ![x,y,z] (tuple3_on ha hb hc hab hbc)
      (tuple3_on hx hy hz hxy hyz) 0 1 0 2).mp he
  · right
    intro a ha b hb c hc hab hbc heq
    exact he ⟨a,ha,b,hb,c,hc,hab,hbc,heq⟩

lemma right_all_or_none {f : ℕ→ℕ→ℕ} {S : Set ℕ} (h : EqualUniform f 3 S) :
    RightEq f S ∨ (∀ a∈S, ∀ b∈S, ∀ c∈S, a<b → b<c → f a c≠f b c) := by
  classical
  by_cases he : ∃ a∈S, ∃ b∈S, ∃ c∈S, a<b ∧ b<c ∧ f a c=f b c
  · obtain ⟨a,ha,b,hb,c,hc,hab,hbc,he⟩ := he
    left
    intro x hx y hy z hz hxy hyz
    exact (h ![a,b,c] ![x,y,z] (tuple3_on ha hb hc hab hbc)
      (tuple3_on hx hy hz hxy hyz) 0 2 1 2).mp he
  · right
    intro a ha b hb c hc hab hbc heq
    exact he ⟨a,ha,b,hb,c,hc,hab,hbc,heq⟩

def pairImage (f : ℕ→ℕ→ℕ) (S : Set ℕ) : Set ℕ :=
  {v | ∃ a∈S, ∃ b∈S, a<b ∧ f a b=v}

lemma thin_left {f : ℕ→ℕ→ℕ} {S : Set ℕ} (hS : S.Infinite) (hL : LeftEq f S) :
    ∃ H⊆S, H.Infinite ∧ APFree (pairImage f H) := by
  classical
  let z (a : ℕ) := (hS.exists_gt a).choose
  have hz (a : ℕ) : z a∈S ∧ a<z a := (hS.exists_gt a).choose_spec
  let g : ℕ→ℕ := fun a => f a (z a)
  obtain ⟨H,hH,hHi,hap⟩ := unary_thin g hS
  refine ⟨H,hH,hHi,hap.mono ?_⟩
  rintro v ⟨a,ha,b,hb,hab,rfl⟩
  refine ⟨a,ha,?_⟩
  change f a (z a) = f a b
  rcases lt_trichotomy (z a) b with h | rfl | h
  · exact hL a (hH ha) (z a) (hz a).1 b (hH hb) (hz a).2 h
  · rfl
  · exact (hL a (hH ha) b (hH hb) (z a) (hz a).1 hab h).symm

lemma thin_right {f : ℕ→ℕ→ℕ} {S : Set ℕ} (hS : S.Infinite) (hR : RightEq f S) :
    ∃ H⊆S, H.Infinite ∧ APFree (pairImage f H) := by
  obtain ⟨m,hm⟩ := hS.nonempty
  let T := S\Iic m
  have hT : T.Infinite := hS.sdiff (finite_Iic m)
  obtain ⟨H,hH,hHi,hap⟩ := unary_thin (f m) hT
  refine ⟨H,hH.trans sdiff_subset,hHi,hap.mono ?_⟩
  rintro v ⟨a,ha,b,hb,hab,rfl⟩
  exact ⟨b,hb,hR m hm a (hH ha).1 b (hH hb).1 (lt_of_not_ge (hH ha).2) hab⟩

def PairInjective (f : ℕ→ℕ→ℕ) (S : Set ℕ) : Prop :=
  ∀ a∈S, ∀ b∈S, ∀ c∈S, ∀ d∈S, a<b → c<d → f a b=f c d → a=c ∧ b=d

lemma pairInjective_of_no_shared_eq {f : ℕ→ℕ→ℕ} {S : Set ℕ} (hS : S.Infinite)
    (h3 : EqualUniform f 3 S) (h4 : EqualUniform f 4 S)
    (hnL : ∀ a∈S, ∀ b∈S, ∀ c∈S, a<b → b<c → f a b≠f a c)
    (hnR : ∀ a∈S, ∀ b∈S, ∀ c∈S, a<b → b<c → f a c≠f b c) :
    PairInjective f S := by
  -- Choose five increasing elements for the disjoint-edge comparisons.
  obtain ⟨z,hz,hzm⟩ := infinite_seq hS
  have h01 : z 0<z 1 := hz (by decide)
  have h12 : z 1<z 2 := hz (by decide)
  have h23 : z 2<z 3 := hz (by decide)
  have h34 : z 3<z 4 := hz (by decide)
  have hs01 := hzm 0
  have hs12 := hzm 1
  have hs23 := hzm 2
  have hs34 := hzm 3
  have hs45 := hzm 4
  have hordered : ∀ a∈S, ∀ b∈S, ∀ c∈S, ∀ d∈S,
      a<b → c<d → a≤c → f a b=f c d → a=c ∧ b=d := by
    intro a ha b hb c hc d hd hab hcd hac he
    rcases eq_or_lt_of_le hac with rfl | hac
    · refine ⟨rfl,?_⟩
      rcases lt_trichotomy b d with h | h | h
      · exact False.elim (hnL a ha b hb d hd hab h he)
      · exact h
      · exact False.elim (hnL a ha d hd b hb hcd h he.symm)
    · exfalso
      rcases lt_trichotomy b c with hbc | rfl | hcb
      · have h1 := (h4 ![a,b,c,d] ![z 0,z 1,z 3,z 4]
          (tuple4_on ha hb hc hd hab hbc hcd)
          (tuple4_on hs01 hs12 hs34 hs45 h01 (h12.trans h23) h34) 0 1 2 3).mp he
        have h2 := (h4 ![a,b,c,d] ![z 0,z 2,z 3,z 4]
          (tuple4_on ha hb hc hd hab hbc hcd)
          (tuple4_on hs01 hs23 hs34 hs45 (h01.trans h12) h23 h34) 0 1 2 3).mp he
        exact hnL (z 0) hs01 (z 1) hs12 (z 2) hs23 h01 h12 (h1.trans h2.symm)
      · obtain ⟨e,heS,hde⟩ := hS.exists_gt d
        have h2 := (h3 ![a,b,d] ![a,b,e] (tuple3_on ha hb hd hab hcd)
          (tuple3_on ha hb heS hab (hcd.trans hde)) 0 1 1 2).mp he
        exact hnL b hb d hd e heS hcd hde (he.symm.trans h2)
      · rcases lt_trichotomy b d with hbd | rfl | hdb
        · have h1 := (h4 ![a,c,b,d] ![z 0,z 1,z 2,z 4]
            (tuple4_on ha hc hb hd hac hcb hbd)
            (tuple4_on hs01 hs12 hs23 hs45 h01 h12 (h23.trans h34)) 0 2 1 3).mp he
          have h2 := (h4 ![a,c,b,d] ![z 0,z 1,z 3,z 4]
            (tuple4_on ha hc hb hd hac hcb hbd)
            (tuple4_on hs01 hs12 hs34 hs45 h01 (h12.trans h23) h34) 0 2 1 3).mp he
          exact hnL (z 0) hs01 (z 2) hs23 (z 3) hs34 (h01.trans h12) h23 (h1.trans h2.symm)
        · exact hnR a ha c hc b hb hac hcb he
        · have h1 := (h4 ![a,c,d,b] ![z 0,z 1,z 2,z 3]
            (tuple4_on ha hc hd hb hac hcd hdb)
            (tuple4_on hs01 hs12 hs23 hs34 h01 h12 h23) 0 3 1 2).mp he
          have h2 := (h4 ![a,c,d,b] ![z 0,z 1,z 2,z 4]
            (tuple4_on ha hc hd hb hac hcd hdb)
            (tuple4_on hs01 hs12 hs23 hs45 h01 h12 (h23.trans h34)) 0 3 1 2).mp he
          exact hnL (z 0) hs01 (z 3) hs34 (z 4) hs45 (h01.trans (h12.trans h23)) h34 (h1.trans h2.symm)
  intro a ha b hb c hc d hd hab hcd he
  rcases le_total a c with h | h
  · exact hordered a ha b hb c hc d hd hab hcd h he
  · obtain ⟨h1,h2⟩ := hordered c hc d hd a ha b hb hcd hab h he.symm
    exact ⟨h1.symm,h2.symm⟩

-- The three-edge triangle obstruction has three possible middle edges.
lemma no_triangle_ap {f : ℕ→ℕ→ℕ} {S : Set ℕ} (hS : S.Infinite)
    (hI : PairInjective f S) (h3 : APUniform f 3 S)
    {a b c : ℕ} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hab : a<b) (hbc : b<c) :
    ¬ (f a c+f b c=2*f a b) ∧
    ¬ (f a b+f b c=2*f a c) ∧
    ¬ (f a b+f a c=2*f b c) := by
  obtain ⟨z,hz,hzm⟩ := infinite_seq hS
  have h01 : z 0<z 1 := hz (by decide)
  have h12 : z 1<z 2 := hz (by decide)
  have h23 : z 2<z 3 := hz (by decide)
  have h34 : z 3<z 4 := hz (by decide)
  have hneq : f (z 0) (z 3) ≠ f (z 0) (z 4) := by
    intro h
    exact h34.ne ((hI (z 0) (hzm 0) (z 3) (hzm 3) (z 0) (hzm 0) (z 4) (hzm 4)
      (h01.trans (h12.trans h23)) (h01.trans (h12.trans (h23.trans h34))) h).2)
  have ht := tuple3_on ha hb hc hab hbc
  have hom (i j p q r s : Fin 3) (he : f (![a,b,c] i) (![a,b,c] j)+
      f (![a,b,c] r) (![a,b,c] s)=2*f (![a,b,c] p) (![a,b,c] q))
      (u v w : ℕ) (hu : u<v) (hv : v<w) :
      f (![z u,z v,z w] i) (![z u,z v,z w] j)+
      f (![z u,z v,z w] r) (![z u,z v,z w] s)=
      2*f (![z u,z v,z w] p) (![z u,z v,z w] q) :=
    (h3 ![a,b,c] ![z u,z v,z w] ht (tuple3_on (hzm u) (hzm v) (hzm w) (hz hu) (hz hv))
      i j p q r s).mp he
  refine ⟨?_,?_,?_⟩
  · intro he
    have hh := hom 0 2 0 1 1 2 he
    have h123 := hh 0 1 2 (by decide) (by decide)
    have h124 := hh 0 1 3 (by decide) (by decide)
    have h134 := hh 0 2 3 (by decide) (by decide)
    have h234 := hh 1 2 3 (by decide) (by decide)
    have h125 := hh 0 1 4 (by decide) (by decide)
    have h135 := hh 0 2 4 (by decide) (by decide)
    have h235 := hh 1 2 4 (by decide) (by decide)
    change f (z 0) (z 2)+f (z 1) (z 2)=2*f (z 0) (z 1) at h123
    change f (z 0) (z 3)+f (z 1) (z 3)=2*f (z 0) (z 1) at h124
    change f (z 0) (z 3)+f (z 2) (z 3)=2*f (z 0) (z 2) at h134
    change f (z 1) (z 3)+f (z 2) (z 3)=2*f (z 1) (z 2) at h234
    change f (z 0) (z 4)+f (z 1) (z 4)=2*f (z 0) (z 1) at h125
    change f (z 0) (z 4)+f (z 2) (z 4)=2*f (z 0) (z 2) at h135
    change f (z 1) (z 4)+f (z 2) (z 4)=2*f (z 1) (z 2) at h235
    exact hneq (by omega)
  · intro he
    have hh := hom 0 1 0 2 1 2 he
    have h123 := hh 0 1 2 (by decide) (by decide)
    have h124 := hh 0 1 3 (by decide) (by decide)
    have h134 := hh 0 2 3 (by decide) (by decide)
    have h234 := hh 1 2 3 (by decide) (by decide)
    have h125 := hh 0 1 4 (by decide) (by decide)
    have h135 := hh 0 2 4 (by decide) (by decide)
    have h235 := hh 1 2 4 (by decide) (by decide)
    change f (z 0) (z 1)+f (z 1) (z 2)=2*f (z 0) (z 2) at h123
    change f (z 0) (z 1)+f (z 1) (z 3)=2*f (z 0) (z 3) at h124
    change f (z 0) (z 2)+f (z 2) (z 3)=2*f (z 0) (z 3) at h134
    change f (z 1) (z 2)+f (z 2) (z 3)=2*f (z 1) (z 3) at h234
    change f (z 0) (z 1)+f (z 1) (z 4)=2*f (z 0) (z 4) at h125
    change f (z 0) (z 2)+f (z 2) (z 4)=2*f (z 0) (z 4) at h135
    change f (z 1) (z 2)+f (z 2) (z 4)=2*f (z 1) (z 4) at h235
    exact hneq (by omega)
  · intro he
    have hh := hom 0 1 1 2 0 2 he
    have h123 := hh 0 1 2 (by decide) (by decide)
    have h124 := hh 0 1 3 (by decide) (by decide)
    have h134 := hh 0 2 3 (by decide) (by decide)
    have h234 := hh 1 2 3 (by decide) (by decide)
    have h125 := hh 0 1 4 (by decide) (by decide)
    have h135 := hh 0 2 4 (by decide) (by decide)
    have h235 := hh 1 2 4 (by decide) (by decide)
    change f (z 0) (z 1)+f (z 0) (z 2)=2*f (z 1) (z 2) at h123
    change f (z 0) (z 1)+f (z 0) (z 3)=2*f (z 1) (z 3) at h124
    change f (z 0) (z 2)+f (z 0) (z 3)=2*f (z 2) (z 3) at h134
    change f (z 1) (z 2)+f (z 1) (z 3)=2*f (z 2) (z 3) at h234
    change f (z 0) (z 1)+f (z 0) (z 4)=2*f (z 1) (z 4) at h125
    change f (z 0) (z 2)+f (z 0) (z 4)=2*f (z 2) (z 4) at h135
    change f (z 1) (z 2)+f (z 1) (z 4)=2*f (z 2) (z 4) at h235
    exact hneq (by omega)

-- Finite pattern classification; verified by kernel reduction, not any external
-- computation or unverified enumeration of infinite colorings.
abbrev Edge6 := {p : Fin 6 × Fin 6 // p.1<p.2}

def incident (e : Edge6) (v : Fin 6) : Prop := e.val.1=v ∨ e.val.2=v

instance (e : Edge6) (v : Fin 6) : Decidable (incident e v) :=
  inferInstanceAs (Decidable (e.val.1=v ∨ e.val.2=v))

def leaf (a b c : Edge6) : Prop :=
  ∃ v, (incident a v ∧ ¬incident b v ∧ ¬incident c v) ∨
    (incident b v ∧ ¬incident a v ∧ ¬incident c v) ∨
    (incident c v ∧ ¬incident a v ∧ ¬incident b v)

def triangle (a b c : Edge6) : Prop :=
  ∃ i j k : Fin 6, i<j ∧ j<k ∧
    ((a.val=(i,j) ∧ b.val=(i,k) ∧ c.val=(j,k)) ∨
    (a.val=(i,j) ∧ b.val=(j,k) ∧ c.val=(i,k)) ∨
    (a.val=(i,k) ∧ b.val=(i,j) ∧ c.val=(j,k)) ∨
    (a.val=(i,k) ∧ b.val=(j,k) ∧ c.val=(i,j)) ∨
    (a.val=(j,k) ∧ b.val=(i,j) ∧ c.val=(i,k)) ∨
    (a.val=(j,k) ∧ b.val=(i,k) ∧ c.val=(i,j)))

instance (a b c : Edge6) : Decidable (leaf a b c) := by unfold leaf; infer_instance
instance (a b c : Edge6) : Decidable (triangle a b c) := by unfold triangle; infer_instance

def goodPattern (p : Edge6 × Edge6 × Edge6) : Prop :=
  p.1≠p.2.1 → p.1≠p.2.2 → p.2.1≠p.2.2 → leaf p.1 p.2.1 p.2.2 ∨ triangle p.1 p.2.1 p.2.2

instance (p : Edge6 × Edge6 × Edge6) : Decidable (goodPattern p) := by unfold goodPattern; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma classifyPattern : ∀ p : Edge6 × Edge6 × Edge6, goodPattern p := by decide

def edgeVal (f : ℕ→ℕ→ℕ) (x : Fin 6→ℕ) (e : Edge6) : ℕ :=
  f (x e.val.1) (x e.val.2)

lemma no_pattern_ap {f : ℕ→ℕ→ℕ} {S : Set ℕ} (hS : S.Infinite)
    (hI : PairInjective f S) (h3 : APUniform f 3 S) (h6 : APUniform f 6 S)
    {x : Fin 6→ℕ} (hx : On S x) (a b c : Edge6)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ¬ (edgeVal f x a+edgeVal f x c=2*edgeVal f x b) := by
  intro hAp
  rcases classifyPattern (a,b,c) hab hac hbc with hl | ht
  · obtain ⟨v,hv⟩ := hl
    obtain ⟨z,hz,hzm⟩ := infinite_seq hS
    let p : Fin 6→ℕ := fun i => z (2*i.val)
    let q : Fin 6→ℕ := fun i => z (2*i.val + if i=v then 1 else 0)
    have hp : On S p := ⟨fun i j hij => hz (by have h : i.val<j.val := hij; omega),fun _ => hzm _⟩
    have hq : On S q := by
      refine ⟨?_,fun _ => hzm _⟩
      intro i j hij
      apply hz
      have h : i.val<j.val := hij
      split_ifs <;> omega
    have hapP : edgeVal f p a+edgeVal f p c=2*edgeVal f p b :=
      (h6 x p hx hp a.val.1 a.val.2 b.val.1 b.val.2 c.val.1 c.val.2).mp hAp
    have hapQ : edgeVal f q a+edgeVal f q c=2*edgeVal f q b :=
      (h6 x q hx hq a.val.1 a.val.2 b.val.1 b.val.2 c.val.1 c.val.2).mp hAp
    have hsame (e : Edge6) (he : ¬ incident e v) : edgeVal f p e=edgeVal f q e := by
      have hs : e.val.1≠v ∧ e.val.2≠v := not_or.mp he
      simp [edgeVal,p,q,hs.1,hs.2]
    have hdiff (e : Edge6) (he : incident e v) : edgeVal f p e≠edgeVal f q e := by
      intro h
      obtain ⟨h1,h2⟩ := hI (p e.val.1) (hp.2 _) (p e.val.2) (hp.2 _)
        (q e.val.1) (hq.2 _) (q e.val.2) (hq.2 _)
        (hp.1 e.property) (hq.1 e.property) h
      have hdiffV : p v≠q v := by
        intro heq
        have hh := hz.injective heq
        change 2*v.val = 2*v.val + (if v=v then 1 else 0) at hh
        simp at hh
      rcases he with h' | h'
      · exact hdiffV (h' ▸ h1)
      · exact hdiffV (h' ▸ h2)
    rcases hv with ⟨ha,hb,hc⟩ | ⟨hb,ha,hc⟩ | ⟨hc,ha,hb⟩
    · rw [← hsame b hb,← hsame c hc] at hapQ
      exact hdiff a ha (by omega)
    · rw [← hsame a ha,← hsame c hc] at hapQ
      exact hdiff b hb (by omega)
    · rw [← hsame a ha,← hsame b hb] at hapQ
      exact hdiff c hc (by omega)
  · obtain ⟨i,j,k,hij,hjk,hcases⟩ := ht
    have hNo := no_triangle_ap hS hI h3 (hx.2 i) (hx.2 j) (hx.2 k) (hx.1 hij) (hx.1 hjk)
    unfold edgeVal at hAp
    rcases hcases with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;>
      rw [h1,h2,h3] at hAp
    · exact hNo.2.1 (by simpa [add_comm] using hAp)
    · exact hNo.2.2 (by simpa [add_comm] using hAp)
    · exact hNo.1 (by simpa [add_comm] using hAp)
    · exact hNo.2.2 (by simpa [add_comm] using hAp)
    · exact hNo.1 (by simpa [add_comm] using hAp)
    · exact hNo.2.1 (by simpa [add_comm] using hAp)

lemma tuple6_cover {S : Set ℕ} (hS : S.Infinite) (T : Finset ℕ)
    (hT : (T : Set ℕ)⊆S) (hc : T.card≤6) :
    ∃ x : Fin 6→ℕ, On S x ∧ (T : Set ℕ)⊆range x := by
  classical
  have hD : (S\(T:Set ℕ)).Infinite := hS.sdiff T.finite_toSet
  obtain ⟨D,hDS,hDf,hDc⟩ := hD.exists_subset_ncard_eq (6-T.card)
  let Df := hDf.toFinset
  have hDc' : Df.card=6-T.card := (ncard_eq_toFinset_card D hDf).symm.trans hDc
  have hdis : Disjoint T Df := Finset.disjoint_left.mpr (fun i hi hdi =>
    (hDS (hDf.mem_toFinset.mp hdi)).2 hi)
  let U := T∪Df
  have hUcard : U.card=6 := by
    change (T∪Df).card=6
    rw [Finset.card_union_of_disjoint hdis,hDc']
    omega
  let x := U.orderEmbOfFin hUcard
  refine ⟨x,⟨x.strictMono,?_⟩,?_⟩
  · intro i
    rcases Finset.mem_union.mp (U.orderEmbOfFin_mem hUcard i) with hi | hi
    · exact hT hi
    · exact (hDS (hDf.mem_toFinset.mp hi)).1
  · rw [Finset.range_orderEmbOfFin]
    exact Finset.coe_subset.mpr Finset.subset_union_left

lemma injective_pattern_APFree {f : ℕ→ℕ→ℕ} {S : Set ℕ} (hS : S.Infinite)
    (hI : PairInjective f S) (h3 : APUniform f 3 S) (h6 : APUniform f 6 S) :
    APFree (pairImage f S) := by
  rintro u ⟨a,ha,b,hb,hab,rfl⟩ v ⟨c,hc,d,hd,hcd,rfl⟩ w ⟨e,he,g,hg,heg,rfl⟩ hAP
  by_contra! hnt
  have hne1 : f a b≠f c d := by intro h; exact hnt h (by omega)
  have hne2 : f a b≠f e g := by intro h; exact hnt (by omega) (by omega)
  have hne3 : f c d≠f e g := by intro h; exact hnt (by omega) h
  let T : Finset ℕ := {a,b,c,d,e,g}
  have hT : (T : Set ℕ)⊆S := by
    intro x hx
    change x∈T at hx
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have hcard : T.card≤6 := by
    calc
      _ ≤ ({b,c,d,e,g}:Finset ℕ).card+1 := Finset.card_insert_le ..
      _ ≤ ({c,d,e,g}:Finset ℕ).card+2 := by have := Finset.card_insert_le b ({c,d,e,g}:Finset ℕ); omega
      _ ≤ ({d,e,g}:Finset ℕ).card+3 := by have := Finset.card_insert_le c ({d,e,g}:Finset ℕ); omega
      _ ≤ ({e,g}:Finset ℕ).card+4 := by have := Finset.card_insert_le d ({e,g}:Finset ℕ); omega
      _ ≤ ({g}:Finset ℕ).card+5 := by have := Finset.card_insert_le e ({g}:Finset ℕ); omega
      _ = 6 := by simp
  obtain ⟨x,hx,hX⟩ := tuple6_cover hS T hT hcard
  obtain ⟨i,hi⟩ := hX (show a∈T by simp [T])
  obtain ⟨j,hj⟩ := hX (show b∈T by simp [T])
  obtain ⟨p,hp⟩ := hX (show c∈T by simp [T])
  obtain ⟨q,hq⟩ := hX (show d∈T by simp [T])
  obtain ⟨r,hr⟩ := hX (show e∈T by simp [T])
  obtain ⟨s,hs⟩ := hX (show g∈T by simp [T])
  let A : Edge6 := ⟨(i,j),hx.1.lt_iff_lt.mp (hi.symm ▸ hj.symm ▸ hab)⟩
  let B : Edge6 := ⟨(p,q),hx.1.lt_iff_lt.mp (hp.symm ▸ hq.symm ▸ hcd)⟩
  let C : Edge6 := ⟨(r,s),hx.1.lt_iff_lt.mp (hr.symm ▸ hs.symm ▸ heg)⟩
  have hA : edgeVal f x A=f a b := by simp [edgeVal,A,hi,hj]
  have hB : edgeVal f x B=f c d := by simp [edgeVal,B,hp,hq]
  have hC : edgeVal f x C=f e g := by simp [edgeVal,C,hr,hs]
  apply no_pattern_ap hS hI h3 h6 hx A B C
  · intro hh
    exact hne1 (hA.symm.trans ((congrArg (edgeVal f x) hh).trans hB))
  · intro hh
    exact hne2 (hA.symm.trans ((congrArg (edgeVal f x) hh).trans hC))
  · intro hh
    exact hne3 (hB.symm.trans ((congrArg (edgeVal f x) hh).trans hC))
  · rw [hA,hB,hC]
    exact hAP

/-- Strong form: every coloring of ordered distinct pairs into ℕ has an
infinite set whose pair-image contains no nontrivial three-term progression. -/
theorem infinite_APFree_pair_image (f : ℕ→ℕ→ℕ) :
    ∃ H : Set ℕ, H.Infinite ∧ APFree (pairImage f H) := by
  obtain ⟨S3,_,h3i,h3eq,h3ap⟩ := homogenize f 3 (infinite_univ (α:=ℕ))
  obtain ⟨S4,h43,h4i,h4eq,_⟩ := homogenize f 4 h3i
  have h3eq' := h3eq.mono h43
  rcases left_all_or_none h3eq' with hL|hnL
  · obtain ⟨H,_,hHi,hap⟩ := thin_left h4i hL
    exact ⟨H,hHi,hap⟩
  · rcases right_all_or_none h3eq' with hR|hnR
    · obtain ⟨H,_,hHi,hap⟩ := thin_right h4i hR
      exact ⟨H,hHi,hap⟩
    · have hI := pairInjective_of_no_shared_eq h4i h3eq' h4eq hnL hnR
      obtain ⟨S6,h64,h6i,_,h6ap⟩ := homogenize f 6 h4i
      refine ⟨S6,h6i,injective_pattern_APFree h6i ?_ (h3ap.mono (h64.trans h43)) h6ap⟩
      intro a ha b hb c hc d hd
      exact hI a (h64 ha) b (h64 hb) c (h64 hc) d (h64 hd)

/-- An unordered two-element subset of ℕ, via its unique increasing pair. -/
abbrev NatPair := {p : ℕ×ℕ // p.1<p.2}

def vanDerWaerdenIdeal : Set (Set ℕ) :=
  {A | ¬∀ k : ℕ, ∃ a d : ℕ, 0<d ∧ ∀ i<k, a+i*d∈A}

def ramseyIdeal : Set (Set NatPair) :=
  {A | ¬∃ H : Set ℕ, H.Infinite ∧ ∀ p : NatPair,
    p.val.1∈H → p.val.2∈H → p∈A}

def differentialIdeal : Set (Set ℕ) :=
  {A | ¬∃ H : Set ℕ, H.Infinite ∧ ∀ p : NatPair,
    p.val.1∈H → p.val.2∈H → p.val.2-p.val.1∈A}

def KatetovLE {α β : Type} (I : Set (Set α)) (J : Set (Set β)) : Prop :=
  ∃ f : β→α, ∀ A∈I, f⁻¹' A∈J

lemma APFree_mem_W {A : Set ℕ} (h : APFree A) : A∈vanDerWaerdenIdeal := by
  intro ha
  obtain ⟨a,d,hd,hAP⟩ := ha 3
  have h0 : a∈A := by simpa using hAP 0 (by decide)
  have h1 : a+d∈A := by simpa using hAP 1 (by decide)
  have h2 : a+2*d∈A := hAP 2 (by decide)
  have hh := h a h0 (a+d) h1 (a+2*d) h2 (by omega)
  omega

/-- The literal increasing-pair presentation of the main image theorem. -/
theorem pair_image_APFree (f : NatPair→ℕ) :
    ∃ H : Set ℕ, H.Infinite ∧ ∃ A : Set ℕ, APFree A ∧
      ∀ p : NatPair, p.val.1∈H → p.val.2∈H → f p∈A := by
  let g : ℕ→ℕ→ℕ := fun a b => if h : a<b then f ⟨(a,b),h⟩ else 0
  obtain ⟨H,hHi,hAP⟩ := infinite_APFree_pair_image g
  refine ⟨H,hHi,pairImage g H,hAP,?_⟩
  rintro ⟨⟨a,b⟩,hab⟩ ha hb
  exact ⟨a,ha,b,hb,hab,by simp [g,hab]⟩

/-- Negative answer to the Ramsey branch of AML Question 1.2 / JSL Question 7.8. -/
theorem question1_2_ramsey : ¬ KatetovLE vanDerWaerdenIdeal ramseyIdeal := by
  rintro ⟨f,hf⟩
  obtain ⟨H,hHi,A,hA,hcov⟩ := pair_image_APFree f
  exact hf A (APFree_mem_W hA) ⟨H,hHi,hcov⟩

/-- The positive difference map witnesses D ≤_K R, as in the source. -/
lemma differential_below_ramsey : KatetovLE differentialIdeal ramseyIdeal := by
  refine ⟨fun p => p.val.2-p.val.1,?_⟩
  rintro A hA ⟨H,hHi,hcov⟩
  exact hA ⟨H,hHi,hcov⟩

lemma KatetovLE.trans {α β γ : Type} {I : Set (Set α)} {J : Set (Set β)}
    {K : Set (Set γ)} : KatetovLE I J → KatetovLE J K → KatetovLE I K := by
  rintro ⟨f,hf⟩ ⟨g,hg⟩
  exact ⟨f∘g,fun A hA => hg (f⁻¹' A) (hf A hA)⟩

/-- Negative answer to the differential branch of JSL Question 7.8. -/
theorem question7_8_differential : ¬ KatetovLE vanDerWaerdenIdeal differentialIdeal :=
  fun h => question1_2_ramsey (h.trans differential_below_ramsey)

/-- The literal carrier [ℕ]^2 of two-element finite sets. -/
abbrev TwoSet := {S : Finset ℕ // S.card=2}

def toTwoSet (p : NatPair) : TwoSet :=
  ⟨{p.val.1,p.val.2},Finset.card_pair p.property.ne⟩

lemma toTwoSet_bijective : Function.Bijective toTwoSet := by
  constructor
  · rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩ h
    have he : ({a,b}:Finset ℕ)={c,d} := congrArg Subtype.val h
    have ha : a=c ∨ a=d := by
      have hm : a∈({c,d}:Finset ℕ) := he ▸ Finset.mem_insert_self _ _
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
    have hb : b=c ∨ b=d := by
      have hm : b∈({c,d}:Finset ℕ) := he ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
    apply Subtype.ext
    apply Prod.ext <;> rcases ha with ha|ha <;> rcases hb with hb|hb <;> dsimp at * <;> omega
  · rintro ⟨S,hS⟩
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hS
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨⟨(a,b),h⟩,rfl⟩
    · exact ⟨⟨(b,a),h⟩,Subtype.ext (Finset.pair_comm b a)⟩

noncomputable def pairEquiv : NatPair ≃ TwoSet := Equiv.ofBijective toTwoSet toTwoSet_bijective

def ramseyIdealTwoSet : Set (Set TwoSet) :=
  {A | ¬∃ H : Set ℕ, H.Infinite ∧ ∀ p : TwoSet, (p.val:Set ℕ)⊆H → p∈A}

/-- The original question, on the exact unordered two-element-set carrier. -/
theorem question1_2_literal : ¬ KatetovLE vanDerWaerdenIdeal ramseyIdealTwoSet := by
  rintro ⟨f,hf⟩
  obtain ⟨H,hHi,A,hA,hcov⟩ := pair_image_APFree (f∘pairEquiv)
  apply hf A (APFree_mem_W hA)
  refine ⟨H,hHi,fun p hp => ?_⟩
  let q := pairEquiv.symm p
  have he : toTwoSet q=p := pairEquiv.apply_symm_apply p
  have hq1 : q.val.1∈H := hp (by rw [← he]; change q.val.1∈({q.val.1,q.val.2}:Finset ℕ); simp)
  have hq2 : q.val.2∈H := hp (by rw [← he]; change q.val.2∈({q.val.1,q.val.2}:Finset ℕ); simp)
  have hm := hcov q hq1 hq2
  change f (toTwoSet q)∈A at hm
  rwa [he] at hm

#print axioms question1_2_literal
#print axioms question1_2_ramsey
#print axioms question7_8_differential
#print axioms finite_color_ramsey
#print axioms classifyPattern
#print axioms pair_image_APFree

end VanDerWaerdenRamsey
