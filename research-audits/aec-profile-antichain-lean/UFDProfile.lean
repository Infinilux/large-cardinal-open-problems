module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.ModelTheory.Substructures
public import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic

@[expose] public section
open Set Cardinal
namespace UFDProfile
universe u
variable {R I M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

def uf_div (A : Submodule R M) (r : R) (a : M) : Prop :=
  ∃ x ∈ A, r • x = a
def uf_prof (q : I → R) (A : Submodule R M) (a : M) : Set I :=
  {i | uf_div A (q i) a}
def uf_strong (p : R) (q : I → R) (S : Set (Set I)) (A B : Submodule R M) : Prop :=
  A ≤ B ∧ ∀ a ∈ A, uf_prof q A a = uf_prof q B a ∧
    (uf_prof q A a ∈ S → uf_div B p a → uf_div A p a)

theorem uf_div_mono {A B : Submodule R M} (h : A ≤ B) {r : R} {a : M}
    (h' : uf_div A r a) : uf_div B r a :=
  h'.elim fun x ⟨hx,e⟩ => ⟨x,h hx,e⟩

theorem uf_of_reflect {p : R} {q : I → R} {S : Set (Set I)} {A B : Submodule R M}
    (h : A ≤ B) (k : ∀ a ∈ A, ∀ r, uf_div B r a → uf_div A r a) :
    uf_strong p q S A B :=
  ⟨h,fun a ha => ⟨Subset.antisymm (fun _ => uf_div_mono h) (fun _ => k a ha _),fun _ => k a ha p⟩⟩

/-- 线性同构及实际子模限制下的整除剖面保持不变。 -/
theorem uf_iso {N : Type u} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (p : R) (q : I → R) (S : Set (Set I)) (A B : Submodule R M) :
    uf_strong p q S (A.map e.toLinearMap) (B.map e.toLinearMap) ↔ uf_strong p q S A B := by
  have H (C : Submodule R M) (r : R) (a : M) :
      uf_div (C.map e.toLinearMap) r (e a) ↔ uf_div C r a := by
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
      exact ⟨x,hx,e.injective (by simpa using h)⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨e x,⟨x,hx,rfl⟩,by simp⟩
  have P (C : Submodule R M) (a : M) :
      uf_prof q (C.map e.toLinearMap) (e a) = uf_prof q C a := by
    ext i; exact H C (q i) a
  constructor
  · intro h
    refine ⟨fun a ha => ?_,fun a ha => ?_⟩
    · obtain ⟨b,hb,hbe⟩ := h.1 (show e a ∈ A.map e.toLinearMap from ⟨a,ha,rfl⟩)
      exact (e.injective hbe) ▸ hb
    · simpa only [P,H] using h.2 (e a) ⟨a,ha,rfl⟩
  · intro h
    refine ⟨Submodule.map_mono h.1,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    change uf_prof q (A.map e.toLinearMap) (e a) = uf_prof q (B.map e.toLinearMap) (e a) ∧ _
    simpa only [P,H,LinearEquiv.coe_coe] using h.2 a ha

theorem uf_restrict {p : R} {q : I → R} {S : Set (Set I)} {A B : Submodule R M} (hAB : A ≤ B) :
    uf_strong p q S A B ↔ uf_strong p q S (A.comap B.subtype) (⊤ : Submodule R B) := by
  have H (C : Submodule R M) (hc : C ≤ B) (r : R) (a : B) :
      uf_div (C.comap B.subtype) r a ↔ uf_div C r a := by
    constructor
    · rintro ⟨b,hb,e⟩; exact ⟨b,hb,congrArg Subtype.val e⟩
    · rintro ⟨b,hb,e⟩; exact ⟨⟨b,hc hb⟩,hb,Subtype.ext e⟩
  have P (C : Submodule R M) (hc : C ≤ B) (a : B) :
      uf_prof q (C.comap B.subtype) a = uf_prof q C a := by
    ext i; exact H C hc (q i) a
  have ht : B.comap B.subtype = (⊤ : Submodule R B) := by ext a; exact ⟨fun _ => trivial,fun _ => a.2⟩
  rw [← ht]
  constructor
  · intro h
    refine ⟨Submodule.comap_mono hAB,fun a ha => ?_⟩
    simpa only [P A hAB,P B le_rfl,H A hAB,H B le_rfl] using h.2 a ha
  · intro h
    refine ⟨hAB,fun a ha => ?_⟩
    have hh := h.2 ⟨a,hAB ha⟩ ha
    simpa only [P A hAB,P B le_rfl,H A hAB,H B le_rfl] using hh

/-- 每个整除方程选择见证，再在 |R| 个实际运算下闭包。 -/
theorem uf_ls_top (X : Set M) : ∃ A : Submodule R M, X ⊆ A ∧ #A ≤ max (#R) (max #X ℵ₀) ∧
    ∀ r a, a ∈ A → uf_div (⊤ : Submodule R M) r a → uf_div A r a := by
  classical
  let L : FirstOrder.Language.{u,0} := ⟨fun _ => R × Bool,fun _ => Empty⟩
  have hEx (r : R) (a : M) : ∃ x : M, (∃ y : M, r • y = a) → r • x = a := by
    by_cases h : ∃ y : M, r • y = a
    · obtain ⟨x,hx⟩ := h; exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun hh => False.elim (h hh)⟩
  choose w hw using hEx
  let : L.Structure M := ⟨fun {n} r x => match n with
    | 0 => 0
    | 1 => if r.2 then r.1 • x 0 else w r.1 (x 0)
    | 2 => x 0 + x 1
    | _+3 => 0,fun {_} r => r.elim⟩
  let C := FirstOrder.Language.Substructure.closure L X
  let A : Submodule R M :=
    { carrier := C
      zero_mem' := C.fun_mem (n:=0) ((0,false) : L.Functions 0) (fun i => i.elim0) (fun i => i.elim0)
      add_mem' := fun ha hb => C.fun_mem (n:=2) ((0,false) : L.Functions 2) ![_,_]
        (by intro i; fin_cases i <;> assumption)
      smul_mem' := fun r _ ha => C.fun_mem (n:=1) ((r,true) : L.Functions 1) ![_]
        (by intro i; fin_cases i; exact ha) }
  refine ⟨A,FirstOrder.Language.Substructure.subset_closure,?_,?_⟩
  · let c := max (#R) (max #X ℵ₀)
    have hR : #R ≤ c := le_max_left _ _
    have hX : #X ≤ c := (le_max_left _ _).trans (le_max_right _ _)
    have hω : ℵ₀ ≤ c := (le_max_right _ _).trans (le_max_right _ _)
    have hL : #(Σ i, L.Functions i) ≤ c := by
      change #(Σ _ : ℕ,R × Bool) ≤ c
      rw [mk_congr (Equiv.sigmaEquivProd _ _),mk_prod,mk_prod,mk_nat,mk_bool,lift_uzero,lift_uzero,lift_aleph0,lift_two]
      calc
        _ ≤ c * (c * c) := mul_le_mul' hω (mul_le_mul' hR ((natCast_le_aleph0 (n:=2)).trans hω))
        _ = c := by rw [mul_eq_self hω,mul_eq_self hω]
    have h := FirstOrder.Language.Substructure.lift_card_closure_le (L:=L) (s:=X)
    rw [lift_id,lift_id,lift_id] at h
    change #C ≤ c
    exact h.trans (max_le hω ((add_le_add hX hL).trans_eq (add_eq_left hω le_rfl)))
  · rintro r a ha ⟨x,_,hx⟩
    exact ⟨w r a,C.fun_mem (n:=1) ((r,false) : L.Functions 1) ![a] (by intro i; fin_cases i; exact ha),
      hw r a ⟨x,hx⟩⟩

theorem uf_small (p : R) (q : I → R) (S : Set (Set I)) (B : Submodule R M) (X : Set M)
    (hXB : X ⊆ B) : ∃ A : Submodule R M, X ⊆ A ∧ #A ≤ max (#R) (max #X ℵ₀) ∧ uf_strong p q S A B := by
  let Y : Set B := Subtype.val ⁻¹' X
  obtain ⟨C,hC,hcard,hdiv⟩ := uf_ls_top (R:=R) Y
  let A := C.map B.subtype
  have hYX : #Y = #X := mk_congr
    { toFun := fun y => ⟨y.1.1,y.2⟩
      invFun := fun x => ⟨⟨x.1,hXB x.2⟩,x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨A,fun x hx => ⟨⟨x,hXB hx⟩,hC hx,rfl⟩,?_,?_⟩
  · rw [← mk_congr (C.equivMapOfInjective B.subtype Subtype.val_injective).toEquiv,← hYX]
    exact hcard
  · have hAB : A ≤ B := fun _ ⟨y,_,hy⟩ => hy ▸ y.2
    apply uf_of_reflect hAB
    rintro _ ⟨a,ha,rfl⟩ r ⟨b,hb,h⟩
    obtain ⟨x,hx,e⟩ := hdiv r a ha ⟨⟨b,hb⟩,trivial,Subtype.ext h⟩
    exact ⟨x,⟨x,hx,rfl⟩,congrArg Subtype.val e⟩

/-- 任意 R-模上的 AEC：LS 数不超过 max(|R|,ℵ₀)，强关系包含所有逐式整除反射嵌入。 -/
structure UFDAEC (R : Type u) [CommRing R] where
  r : {M : Type u} → [AddCommGroup M] → [Module R M] → Submodule R M → Submodule R M → Prop
  sub {M : Type u} [AddCommGroup M] [Module R M] {A B : Submodule R M} : r A B → A ≤ B
  refl {M : Type u} [AddCommGroup M] [Module R M] (A : Submodule R M) : r A A
  trans {M : Type u} [AddCommGroup M] [Module R M] {A B C : Submodule R M} : r A B → r B C → r A C
  iso {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (A B : Submodule R M) : r (A.map e.toLinearMap) (B.map e.toLinearMap) ↔ r A B
  restrict {M : Type u} [AddCommGroup M] [Module R M] {A B : Submodule R M} : A ≤ B →
    (r A B ↔ r (A.comap B.subtype) (⊤ : Submodule R B))
  coh {M : Type u} [AddCommGroup M] [Module R M] {A B C : Submodule R M} :
    r A C → A ≤ B → r B C → r A B
  union {M J : Type u} [AddCommGroup M] [Module R M] [Nonempty J] (A : J → Submodule R M) :
    (∀ i j, ∃ k, r (A i) (A k) ∧ r (A j) (A k)) →
      (∀ i, r (A i) (⨆ j,A j)) ∧ ∀ C, (∀ i, r (A i) C) → r (⨆ i,A i) C
  small {M : Type u} [AddCommGroup M] [Module R M] (B : Submodule R M) (X : Set M) :
    X ⊆ B → ∃ A : Submodule R M, X ⊆ A ∧ #A ≤ max (#R) (max #X ℵ₀) ∧ r A B
  div_reflect {M : Type u} [AddCommGroup M] [Module R M] {A B : Submodule R M} : A ≤ B →
    (∀ a ∈ A, ∀ s, uf_div B s a → uf_div A s a) → r A B

def uf_aec (p : R) (q : I → R) (S : Set (Set I)) : UFDAEC R where
  r := uf_strong p q S
  sub h := h.1
  refl _ := ⟨le_rfl,fun _ _ => ⟨rfl,fun _ h => h⟩⟩
  trans h k := ⟨h.1.trans k.1,fun a ha => by
    obtain ⟨e,H⟩ := h.2 a ha; obtain ⟨f,K⟩ := k.2 a (h.1 ha)
    exact ⟨e.trans f,fun hs hc => H hs (K (e ▸ hs) hc)⟩⟩
  iso e := uf_iso e p q S
  restrict := uf_restrict
  coh h hab hbc := ⟨hab,fun a ha => by
    obtain ⟨e,H⟩ := h.2 a ha
    exact ⟨Subset.antisymm (fun _ => uf_div_mono hab) (fun _ hd => e ▸ uf_div_mono hbc.1 hd),
      fun hs hb => H hs (uf_div_mono hbc.1 hb)⟩⟩
  union A h := by
    have d : Directed (· ≤ ·) A := fun i j => by
      obtain ⟨k,hi,hj⟩ := h i j; exact ⟨k,hi.1,hj.1⟩
    have F : ∀ i, uf_strong p q S (A i) (⨆ j,A j) := by
      intro i; refine ⟨le_iSup A i,fun a ha => ⟨?_,?_⟩⟩
      · apply Subset.antisymm (fun _ => uf_div_mono (le_iSup A i))
        rintro r ⟨x,hx,e⟩
        obtain ⟨j,hj⟩ := (Submodule.mem_iSup_of_directed A d).mp hx
        obtain ⟨k,hik,hjk⟩ := h i j
        exact (hik.2 a ha).1 ▸ (show r ∈ uf_prof q (A k) a from ⟨x,hjk.1 hj,e⟩)
      · rintro hs ⟨x,hx,e⟩
        obtain ⟨j,hj⟩ := (Submodule.mem_iSup_of_directed A d).mp hx
        obtain ⟨k,hik,hjk⟩ := h i j
        exact (hik.2 a ha).2 hs ⟨x,hjk.1 hj,e⟩
    refine ⟨F,fun C hc => ⟨iSup_le fun i => (hc i).1,?_⟩⟩
    intro a ha; obtain ⟨i,hi⟩ := (Submodule.mem_iSup_of_directed A d).mp ha
    obtain ⟨e,H⟩ := hc i |>.2 a hi
    have f := (F i |>.2 a hi).1
    exact ⟨f.symm.trans e,fun hs hp => uf_div_mono (le_iSup A i) (H (f.symm ▸ hs) hp)⟩
  small := uf_small p q S
  div_reflect := uf_of_reflect

/-- 普通纯子模：有限线性方程组有环境解即有子模解。 -/
def uf_pure (A B : Submodule R M) : Prop :=
  A ≤ B ∧ ∀ (m n : ℕ) (C : Fin m → Fin n → R) (a : Fin m → M), (∀ i, a i ∈ A) →
    (∃ x : Fin n → M, (∀ j, x j ∈ B) ∧ ∀ i, ∑ j, C i j • x j = a i) →
    ∃ x : Fin n → M, (∀ j, x j ∈ A) ∧ ∀ i, ∑ j, C i j • x j = a i

theorem uf_contains_pure (T : UFDAEC R) {A B : Submodule R M} (h : uf_pure A B) : T.r A B := by
  apply T.div_reflect h.1
  rintro a ha r ⟨x,hx,e⟩
  obtain ⟨y,hy,eq⟩ := h.2 1 1 (fun _ _ => r) (fun _ => a) (fun _ => ha)
    ⟨fun _ => x,fun _ => hx,fun _ => by simpa using e⟩
  exact ⟨y 0,hy 0,by simpa using eq 0⟩

def uf_le (A B : UFDAEC R) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M] (C D : Submodule R M), B.r C D → A.r C D


section Fraction
variable [IsDomain R]
local notation "K" => FractionRing R
local notation "ιR" => algebraMap R K

def uf_den (q : I → R) (D : Set I) : Submonoid R := Submonoid.closure (q '' D)

/-- R[1/q : q∈D] 在分式域内的子模，使用分母乘法方程表示。 -/
def uf_loc (q : I → R) (D : Set I) : Submodule R K where
  carrier := {x | ∃ a b : R, b ∈ uf_den q D ∧ b ≠ 0 ∧ b • x = ιR a}
  zero_mem' := ⟨0,1,(uf_den q D).one_mem,one_ne_zero,by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,hb,hbn,hx⟩ ⟨c,d,hd,hdn,hy⟩
    refine ⟨d*a+b*c,b*d,(uf_den q D).mul_mem hb hd,mul_ne_zero hbn hdn,?_⟩
    simp only [Algebra.smul_def,map_mul,map_add] at hx hy ⊢
    linear_combination (ιR d)*hx + (ιR b)*hy
  smul_mem' := by
    rintro r x ⟨a,b,hb,hbn,hx⟩
    refine ⟨r*a,b,hb,hbn,?_⟩
    simp only [Algebra.smul_def,map_mul] at hx ⊢
    linear_combination (ιR r)*hx

def uf_extend (p : R) (A : Submodule R K) : Submodule R K where
  carrier := {x | p • x ∈ A}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; change p • (x+y) ∈ A; rw [smul_add]; exact A.add_mem hx hy
  smul_mem' := by intro r x hx; change p • (r • x) ∈ A; rw [smul_comm p r]; exact A.smul_mem r hx

omit [IsDomain R] in
theorem uf_extend_le (p : R) (A : Submodule R K) : A ≤ uf_extend p A := fun _ ha => A.smul_mem p ha

omit [IsDomain R] in
theorem uf_den_avoid {q : I → R} {D : Set I} {r : R} (hr : Prime r)
    (h : ∀ i ∈ D, ¬ r ∣ q i) {b : R} (hb : b ∈ uf_den q D) : ¬r ∣ b := by
  induction hb using Submonoid.closure_induction with
  | mem z hz => obtain ⟨i,hi,rfl⟩ := hz; exact h i hi
  | one => exact hr.not_dvd_one
  | mul x y _ _ hx hy => exact fun h => (hr.dvd_or_dvd h).elim hx hy

/-- 非 PID 的关键：交叉相乘再用素性，而不是使用 Bézout。 -/
theorem uf_div_num {q : I → R} {D : Set I} {r p a b : R} (hr : Prime r)
    (hrp : ¬r ∣ p) (hd : ∀ i ∈ D, ¬r ∣ q i) {x y : K}
    (hx : b • x = ιR a) (hy : p • y ∈ uf_loc q D) (e : r • y = x) : r ∣ a := by
  obtain ⟨c,d,hdD,_,hy⟩ := hy
  have he : r*c*b = p*a*d := by
    apply IsFractionRing.injective R K
    simp only [Algebra.smul_def,map_mul] at hx hy e ⊢
    calc
      _ = (ιR r)*(ιR d*((ιR p)*y))*(ιR b) := by rw [hy]
      _ = (ιR p)*((ιR b)*((ιR r)*y))*(ιR d) := by ring
      _ = _ := by rw [e,hx]
  have h : r ∣ p*a*d := he ▸ (dvd_mul_right r c).mul_right b
  exact ((hr.dvd_or_dvd h).resolve_right (uf_den_avoid hr hd hdD) |> hr.dvd_or_dvd).resolve_left hrp

theorem uf_div_from_num {q : I → R} {D : Set I} {r a b : R} {x : K}
    (hb : b ∈ uf_den q D) (hn : b ≠ 0) (hx : b • x = ιR a) (h : r ∣ a) :
    uf_div (uf_loc q D) r x := by
  obtain ⟨c,rfl⟩ := h
  have hbn : ιR b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hn
  refine ⟨ιR c / ιR b,⟨c,b,hb,hn,by rw [Algebra.smul_def]; field_simp⟩,?_⟩
  apply mul_left_cancel₀ hbn
  simp only [Algebra.smul_def,map_mul] at hx ⊢
  rw [hx]; field_simp

theorem uf_loc_inverted {q : I → R} {D : Set I} {i : I} (hqi : Prime (q i)) (hi : i ∈ D)
    {x : K} (hx : x ∈ uf_loc q D) : uf_div (uf_loc q D) (q i) x := by
  obtain ⟨a,b,hb,hbn,he⟩ := hx
  have hn : ιR (q i) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hqi.ne_zero
  refine ⟨x / ιR (q i),⟨a,b*q i,(uf_den q D).mul_mem hb (Submonoid.subset_closure ⟨i,hi,rfl⟩),
    mul_ne_zero hbn hqi.ne_zero,?_⟩,by rw [Algebra.smul_def]; field_simp⟩
  simp only [Algebra.smul_def,map_mul] at he ⊢
  field_simp
  rw [← he]

theorem uf_extend_all {p : R} (hp : Prime p) (A : Submodule R K) {x : K} (hx : x ∈ A) :
    uf_div (uf_extend p A) p x := by
  have hn : ιR p ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hp.ne_zero
  have e : p • (x / ιR p) = x := by rw [Algebra.smul_def]; field_simp
  exact ⟨x / ιR p,show p • (x / ιR p) ∈ A by rwa [e],e⟩

theorem uf_profile_same {p : R} {q : I → R} (hp : Prime p)
    (hq : ∀ i, Prime (q i)) (hI : Function.Injective (fun i => Associates.mk (q i)))
    (hqp : ∀ i, ¬Associated (q i) p) {D : Set I} {x : K} (hx : x ∈ uf_loc q D) :
    uf_prof q (uf_loc q D) x = uf_prof q (uf_extend p (uf_loc q D)) x := by
  refine Subset.antisymm (fun _ => uf_div_mono (uf_extend_le p _)) ?_
  rintro i ⟨y,hy,e⟩
  by_cases hi : i ∈ D
  · exact uf_loc_inverted (hq i) hi hx
  · obtain ⟨a,b,hb,hbn,hx⟩ := hx
    have hD (j : I) (hj : j ∈ D) : ¬q i ∣ q j := fun h =>
      hi ((hI (Associates.mk_eq_mk_iff_associated.mpr ((hq i).associated_of_dvd (hq j) h))).symm ▸ hj)
    exact uf_div_from_num hb hbn hx (uf_div_num (hq i)
      (fun h => hqp i ((hq i).associated_of_dvd hp h)) hD hx hy e)

theorem uf_loc_one (q : I → R) (D : Set I) : (1:K) ∈ uf_loc q D :=
  ⟨1,1,(uf_den q D).one_mem,one_ne_zero,by simp⟩

theorem uf_one_profile {q : I → R} (hq : ∀ i, Prime (q i))
    (hI : Function.Injective (fun i => Associates.mk (q i))) (D : Set I) :
    uf_prof q (uf_loc q D) (1:K) = D := by
  ext i; constructor
  · rintro ⟨y,hy,e⟩
    by_contra hi
    have hd (j : I) (hj : j ∈ D) : ¬q i ∣ q j := fun h =>
      hi ((hI (Associates.mk_eq_mk_iff_associated.mpr ((hq i).associated_of_dvd (hq j) h))).symm ▸ hj)
    exact (hq i).not_dvd_one (uf_div_num (p:=1) (hq i) (hq i).not_dvd_one hd
      (x:=(1:K)) (b:=1) (a:=1) (by simp) (by simpa using hy) e)
  · intro hi; exact uf_loc_inverted (hq i) hi (uf_loc_one q D)

theorem uf_one_not_p {p : R} {q : I → R} (hp : Prime p) (hq : ∀ i, Prime (q i))
    (hqp : ∀ i, ¬Associated (q i) p) (D : Set I) : ¬uf_div (uf_loc q D) p (1:K) := by
  rintro ⟨y,hy,e⟩
  exact hp.not_dvd_one (uf_div_num (p:=1) hp hp.not_dvd_one
    (fun i _ h => hqp i (hp.associated_of_dvd (hq i) h).symm)
    (x:=(1:K)) (b:=1) (a:=1) (by simp) (by simpa using hy) e)

variable [UniqueFactorizationMonoid R]

/-- 非零分子只有有限多个互不伴素因子，不需要选择正规化代表。 -/
theorem uf_finite_divisors {q : I → R} (hq : ∀ i, Prime (q i))
    (hI : Function.Injective (fun i => Associates.mk (q i))) {a : R} (ha : a ≠ 0) :
    {i | q i ∣ a}.Finite := by
  obtain ⟨s,hs,he⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha
  classical
  apply ((s.toFinset.finite_toSet.image Associates.mk).preimage hI.injOn).subset
  intro i hi
  obtain ⟨b,hb,h⟩ := (hq i).exists_mem_multiset_dvd (hi.trans he.symm.dvd)
  exact ⟨b,by simpa using hb,(Associates.mk_eq_mk_iff_associated.mpr ((hq i).associated_of_dvd (hs b hb) h)).symm⟩

theorem uf_loc_witness {p : R} {q : I → R} (hp : Prime p) (hq : ∀ i, Prime (q i))
    (hI : Function.Injective (fun i => Associates.mk (q i))) (hqp : ∀ i, ¬Associated (q i) p)
    {F : Set (Set I)} (hsep : ∀ D ∈ F, ∀ E ∈ F, E ≠ D → (E \ D).Infinite)
    {D : Set I} (hD : D ∈ F) {S : Set (Set I)} (hS : S ⊆ F) :
    uf_strong p q S (uf_loc q D) (uf_extend p (uf_loc q D)) ↔ D ∉ S := by
  constructor
  · intro h hs
    exact uf_one_not_p hp hq hqp D ((h.2 1 (uf_loc_one q D)).2
      (by rwa [uf_one_profile hq hI]) (uf_extend_all hp _ (uf_loc_one q D)))
  · intro hn
    refine ⟨uf_extend_le p _,fun x hx => ⟨uf_profile_same hp hq hI hqp hx,?_⟩⟩
    intro hSx _
    by_cases h0 : x = 0
    · exact ⟨0,(uf_loc q D).zero_mem,by simp [h0]⟩
    · exfalso
      let E := uf_prof q (uf_loc q D) x
      have hE : E ≠ D := fun e => hn (e ▸ hSx)
      obtain ⟨a,b,hb,hbn,hx⟩ := hx
      have ha : a ≠ 0 := by
        intro ha; rw [ha, map_zero,Algebra.smul_def,mul_eq_zero] at hx
        exact hx.elim ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hbn) h0
      have hfin : (E \ D).Finite := (uf_finite_divisors hq hI ha).subset (by
        rintro i ⟨⟨y,hy,e⟩,hi⟩
        exact uf_div_num (p:=1) (hq i) (hq i).not_dvd_one
          (fun j hj h => hi ((hI (Associates.mk_eq_mk_iff_associated.mpr
            ((hq i).associated_of_dvd (hq j) h))).symm ▸ hj))
          hx (by simpa using hy) e)
      exact hsep D hD E (hS hSx) hE hfin

end Fraction

theorem uf_block_embed (I : Type u) [Infinite I] : Nonempty ((I × Bool × ℕ) ↪ I) := by
  have hω : ℵ₀ ≤ #I := aleph0_le_mk I
  have hcard : #(I × Bool × ℕ) ≤ #I := by
    simp only [mk_prod,mk_bool,mk_nat,lift_id,lift_uzero,lift_aleph0,lift_two,lift_mul]
    calc
      _ ≤ #I * (#I * #I) := mul_le_mul' le_rfl (mul_le_mul' ((natCast_le_aleph0 (n:=2)).trans hω) hω)
      _ = #I := by rw [mul_eq_self hω,mul_eq_self hω]
  exact (Cardinal.le_def _ _).mp hcard

/-- κ 个素元指标中选 κ 对可数无限块，得到 2^κ 个双向无限差的剖面。 -/
theorem uf_family (I : Type u) [Infinite I] : ∃ f : (I → Bool) → Set I,
    Function.Injective f ∧ ∀ x y, x ≠ y → (f x \ f y).Infinite := by
  obtain ⟨e⟩ := uf_block_embed I
  let f (x : I → Bool) : Set I := range fun t : I × ℕ => e (t.1,x t.1,t.2)
  have H (x y : I → Bool) (h : x ≠ y) : (f x \ f y).Infinite := by
    obtain ⟨n,hn⟩ := Function.ne_iff.mp h
    have hI : Function.Injective (fun k : ℕ => e (n,x n,k)) :=
      fun a b h => congrArg (fun t : I × Bool × ℕ => t.2.2) (e.injective h)
    apply (infinite_range_of_injective hI).mono
    rintro _ ⟨k,rfl⟩
    refine ⟨⟨(n,k),rfl⟩,?_⟩
    rintro ⟨⟨m,l⟩,hm⟩
    have eq := e.injective hm
    have hnm : m = n := congrArg Prod.fst eq
    subst m
    exact hn (congrArg (fun t : I × Bool × ℕ => t.2.1) eq).symm
  exact ⟨f,fun x y h => by
    by_contra hxy
    have K := H x y hxy
    rw [h,Set.sdiff_self] at K; exact K Set.finite_empty,H⟩

variable [IsDomain R] [UniqueFactorizationMonoid R]

theorem uf_order {p : R} {q : I → R} (hp : Prime p) (hq : ∀ i, Prime (q i))
    (hI : Function.Injective (fun i => Associates.mk (q i))) (hqp : ∀ i, ¬Associated (q i) p)
    {f : (I → Bool) → Set I} (hf : Function.Injective f)
    (hsep : ∀ x y, x ≠ y → (f x \ f y).Infinite) (S T : Set (I → Bool)) :
    uf_le (uf_aec p q (f '' S)) (uf_aec p q (f '' T)) ↔ S ⊆ T := by
  have W (U : Set (I → Bool)) (x : I → Bool) :
      uf_strong p q (f '' U) (uf_loc q (f x)) (uf_extend p (uf_loc q (f x))) ↔ x ∉ U := by
    rw [uf_loc_witness hp hq hI hqp (F:=range f)
      (by rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h; exact hsep b a (fun e => h (congrArg f e)))
      (mem_range_self x) (image_subset_range _ _)]
    exact not_congr (by simp [hf.eq_iff])
  constructor
  · intro h x hx
    by_contra hxt
    exact (W S x).mp (h _ _ _ ((W T x).mpr hxt)) hx
  · intro h M _ _ A B hab
    change uf_strong p q (f '' T) A B at hab
    change uf_strong p q (f '' S) A B
    exact ⟨hab.1,fun a ha => ⟨(hab.2 a ha).1,fun hs => (hab.2 a ha).2 (image_mono h hs)⟩⟩

/-- 原纸稿 UFD 推广的终点：κ 个互不伴素元产生 P(2^κ) 的反包含序嵌入。 -/
theorem uf_powerset [Infinite I] {p : R} {q : I → R} (hp : Prime p) (hq : ∀ i, Prime (q i))
    (hI : Function.Injective (fun i => Associates.mk (q i))) (hqp : ∀ i, ¬Associated (q i) p) :
    ∃ H : Set (I → Bool) → UFDAEC R, Function.Injective H ∧
      ∀ S T, uf_le (H S) (H T) ↔ S ⊆ T := by
  obtain ⟨f,hf,hsep⟩ := uf_family I
  let H (S : Set (I → Bool)) := uf_aec p q (f '' S)
  have F S T := uf_order hp hq hI hqp hf hsep S T
  refine ⟨H,fun S T h => ?_,F⟩
  apply Subset.antisymm
  · apply (F S T).mp; intro M _ _ A B hab; change (H S).r A B; rw [h]; exact hab
  · apply (F T S).mp; intro M _ _ A B hab; change (H T).r A B; rw [← h]; exact hab

/-- 每对标签选一个，得到双指数基数的反链。 -/
theorem uf_antichain [Infinite I] {p : R} {q : I → R} (hp : Prime p) (hq : ∀ i, Prime (q i))
    (hI : Function.Injective (fun i => Associates.mk (q i))) (hqp : ∀ i, ¬Associated (q i) p) :
    ∃ H : Set (I → Bool) → UFDAEC R, Function.Injective H ∧
      (∀ S T, uf_le (H S) (H T) ↔ S = T) ∧
      #(range H) = Cardinal.lift.{u+1} ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #I)) := by
  classical
  obtain ⟨f,hf,F⟩ := uf_powerset hp hq hI hqp
  let X := I → Bool
  have hX : #X = (2 : Cardinal.{u}) ^ #I := by simp [X]
  have hω : ℵ₀ ≤ #X := by rw [hX]; exact (aleph0_le_mk I).trans (Cardinal.cantor _).le
  have hc : #(Bool × X) ≤ #X := by
    simp only [mk_prod,mk_bool,lift_two,lift_uzero]
    exact (mul_le_mul' ((natCast_le_aleph0 (n:=2)).trans hω) le_rfl).trans_eq (mul_eq_self hω)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hc
  let P (S : Set X) : Set X := range fun x : X => e (if x ∈ S then true else false,x)
  have H (S T : Set X) : P S ⊆ P T ↔ S = T := by
    constructor
    · intro h; ext x
      obtain ⟨y,hy⟩ := h (mem_range_self x)
      have eq := e.injective hy
      have e₁ : y = x := congrArg Prod.snd eq
      subst y
      have e₂ := congrArg Prod.fst eq
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp_all
    · rintro rfl; exact Subset.rfl
  let K := f ∘ P
  have hK : Function.Injective K := fun S T h => (H S T).mp (by rw [hf h])
  refine ⟨K,hK,fun S T => (F _ _).trans (H S T),?_⟩
  have h := Cardinal.mk_range_eq_of_injective hK
  rw [lift_id'.{u,u+1},Cardinal.mk_set,hX] at h
  exact h


omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- 从任意无限个互不伴素元中保留 p，剩余仍有同样多的可用素元。 -/
theorem uf_reserve_prime [Infinite I] (q : I → R) (hq : ∀ i, Prime (q i))
    (hI : Function.Injective (fun i => Associates.mk (q i))) :
    ∃ (p : R) (r : I → R), Prime p ∧ (∀ i, Prime (r i)) ∧
      Function.Injective (fun i => Associates.mk (r i)) ∧ ∀ i, ¬Associated (r i) p := by
  obtain ⟨e⟩ := uf_block_embed I
  obtain ⟨j⟩ : Nonempty I := inferInstance
  let p := q (e (j,true,0))
  let r (i : I) := q (e (i,false,0))
  refine ⟨p,r,hq _,fun _ => hq _,fun i k h => ?_,fun i h => ?_⟩
  · exact congrArg Prod.fst (e.injective (hI h))
  · have e' := e.injective (hI (Associates.mk_eq_mk_iff_associated.mpr h))
    exact Bool.false_ne_true (congrArg (fun t : I × Bool × ℕ => t.2.1) e')

/-- 仅假设有 κ 个互不伴的素元：同原纸稿的 UFD 双指数反链结论。 -/
theorem uf_general_antichain [Infinite I] (q : I → R) (hq : ∀ i, Prime (q i))
    (hI : Function.Injective (fun i => Associates.mk (q i))) :
    ∃ H : Set (I → Bool) → UFDAEC R, Function.Injective H ∧
      (∀ S T, uf_le (H S) (H T) ↔ S = T) ∧
      #(range H) = Cardinal.lift.{u+1} ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #I)) := by
  obtain ⟨p,r,hp,hr,hri,hrp⟩ := uf_reserve_prime q hq hI
  exact uf_antichain hp hr hri hrp

theorem uf_general_powerset [Infinite I] (q : I → R) (hq : ∀ i, Prime (q i))
    (hI : Function.Injective (fun i => Associates.mk (q i))) :
    ∃ H : Set (I → Bool) → UFDAEC R, Function.Injective H ∧
      ∀ S T, uf_le (H S) (H T) ↔ S ⊆ T := by
  obtain ⟨p,r,hp,hr,hri,hrp⟩ := uf_reserve_prime q hq hI
  exact uf_powerset hp hr hri hrp

end UFDProfile
