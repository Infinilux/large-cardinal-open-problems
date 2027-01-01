module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Int.GCD
public import Mathlib.ModelTheory.Substructures
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Algebra.Group.ULift
import Mathlib.Tactic

@[expose] public section
open Set Cardinal
namespace AECProfile
universe u v
variable {M : Type u} [AddCommGroup M]

def ae_div (A : AddSubgroup M) (q : ℕ) (a : M) : Prop :=
  ∃ x ∈ A, q • x = a

def ae_profile (p : ℕ) (A : AddSubgroup M) (a : M) : Set ℕ :=
  {q | q.Prime ∧ q ≠ p ∧ ae_div A q a}

/-- 固定除 p 外的整个整除剖面，仅在指定剖面反射 p 整除性。 -/
def ae_strong (p : ℕ) (S : Set (Set ℕ)) (A B : AddSubgroup M) : Prop :=
  A ≤ B ∧ ∀ a ∈ A, ae_profile p A a = ae_profile p B a ∧
    (ae_profile p A a ∈ S → ae_div B p a → ae_div A p a)

theorem ae_div_mono {A B : AddSubgroup M} (h : A ≤ B) {q : ℕ} {a : M}
    (hx : ae_div A q a) : ae_div B q a :=
  hx.elim fun x ⟨ha,hq⟩ => ⟨x,h ha,hq⟩

theorem ae_prof_mono {A B : AddSubgroup M} (h : A ≤ B) (p : ℕ) (a : M) :
    ae_profile p A a ⊆ ae_profile p B a :=
  fun _ ⟨hq,hp,hd⟩ => ⟨hq,hp,ae_div_mono h hd⟩

theorem ae_refl (p : ℕ) (S : Set (Set ℕ)) (A : AddSubgroup M) : ae_strong p S A A :=
  ⟨le_rfl,fun _ _ => ⟨rfl,fun _ h => h⟩⟩

theorem ae_trans {p : ℕ} {S : Set (Set ℕ)} {A B C : AddSubgroup M}
    (h : ae_strong p S A B) (k : ae_strong p S B C) : ae_strong p S A C := by
  refine ⟨h.1.trans k.1,fun a ha => ?_⟩
  obtain ⟨e,H⟩ := h.2 a ha
  obtain ⟨f,K⟩ := k.2 a (h.1 ha)
  exact ⟨e.trans f,fun hs hc => H hs (K (e ▸ hs) hc)⟩

theorem ae_coherent {p : ℕ} {S : Set (Set ℕ)} {A B C : AddSubgroup M}
    (h : ae_strong p S A C) (hab : A ≤ B) (hbc : B ≤ C) : ae_strong p S A B := by
  refine ⟨hab,fun a ha => ?_⟩
  obtain ⟨e,H⟩ := h.2 a ha
  exact ⟨Subset.antisymm (ae_prof_mono hab p a) (e ▸ ae_prof_mono hbc p a),
    fun hs hb => H hs (ae_div_mono hbc hb)⟩

/-- 普通纯子群至少反射每个单一整除方程，故必为此关系的强子群。 -/
theorem ae_of_div_reflect {p : ℕ} {S : Set (Set ℕ)} {A B : AddSubgroup M}
    (h : A ≤ B) (k : ∀ a ∈ A, ∀ q, ae_div B q a → ae_div A q a) :
    ae_strong p S A B :=
  ⟨h,fun a ha => ⟨Subset.antisymm (ae_prof_mono h p a) (fun _ ⟨hq,hp,hd⟩ =>
    ⟨hq,hp,k a ha _ hd⟩),fun _ => k a ha p⟩⟩

theorem ae_iso {N : Type v} [AddCommGroup N] (e : M ≃+ N) (p : ℕ) (S : Set (Set ℕ))
    (A B : AddSubgroup M) :
    ae_strong p S (AddSubgroup.map e.toAddMonoidHom A) (AddSubgroup.map e.toAddMonoidHom B) ↔ ae_strong p S A B := by
  have H (C : AddSubgroup M) (q : ℕ) (a : M) :
      ae_div (C.map e.toAddMonoidHom) q (e a) ↔ ae_div C q a := by
    constructor
    · rintro ⟨x,⟨y,hy,rfl⟩,hx⟩
      exact ⟨y,hy,e.injective (by simpa using hx)⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨e y,⟨y,hy,rfl⟩,by simp⟩
  have K (C : AddSubgroup M) (a : M) :
      ae_profile p (C.map e.toAddMonoidHom) (e a) = ae_profile p C a := by
    ext q; change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    rw [H]
  constructor
  · intro h
    refine ⟨fun a ha => ?_,fun a ha => ?_⟩
    · obtain ⟨b,hb,hbe⟩ := h.1 (show e a ∈ AddSubgroup.map e.toAddMonoidHom A from ⟨a,ha,rfl⟩)
      exact (e.injective hbe) ▸ hb
    · obtain ⟨h₁,h₂⟩ := h.2 (e a) ⟨a,ha,rfl⟩
      simpa only [K,H] using And.intro h₁ h₂
  · intro h
    refine ⟨AddSubgroup.map_mono h.1,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    change ae_profile p (AddSubgroup.map e.toAddMonoidHom A) (e a) =
      ae_profile p (AddSubgroup.map e.toAddMonoidHom B) (e a) ∧
      (ae_profile p (AddSubgroup.map e.toAddMonoidHom A) (e a) ∈ S →
       ae_div (AddSubgroup.map e.toAddMonoidHom B) p (e a) →
       ae_div (AddSubgroup.map e.toAddMonoidHom A) p (e a))
    simpa only [K,H] using h.2 a ha

/-- 任意非空定向强链的并及光滑性，不需要统一整除见证。 -/
theorem ae_union {ι : Type v} [Nonempty ι] {p : ℕ} {S : Set (Set ℕ)}
    (A : ι → AddSubgroup M)
    (h : ∀ i j, ∃ k, ae_strong p S (A i) (A k) ∧ ae_strong p S (A j) (A k)) :
    (∀ i, ae_strong p S (A i) (⨆ j,A j)) ∧
      ∀ C, (∀ i, ae_strong p S (A i) C) → ae_strong p S (⨆ i,A i) C := by
  have d : Directed (· ≤ ·) A := fun i j => by
    obtain ⟨k,hk,hj⟩ := h i j
    exact ⟨k,hk.1,hj.1⟩
  have H (i : ι) (a : M) (ha : a ∈ A i) (q : ℕ) (hq : q.Prime) :
      q ≠ p → ae_div (⨆ j,A j) q a → ae_div (A i) q a := by
    rintro hp ⟨x,hx,e⟩
    obtain ⟨j,hx⟩ := AddSubgroup.mem_iSup_of_directed d |>.mp hx
    obtain ⟨k,hik,hjk⟩ := h i j
    have kq : q ∈ ae_profile p (A k) a := ⟨hq,hp,⟨x,hjk.1 hx,e⟩⟩
    rw [← (hik.2 a ha).1] at kq
    exact kq.2.2
  have F : ∀ i, ae_strong p S (A i) (⨆ j,A j) := by
    intro i
    refine ⟨le_iSup A i,fun a ha => ⟨?_,?_⟩⟩
    · exact Subset.antisymm (ae_prof_mono (le_iSup A i) p a)
        (fun _ ⟨hq,hp,hd⟩ => ⟨hq,hp,H i a ha _ hq hp hd⟩)
    · intro hs
      rintro ⟨x,hx,e⟩
      obtain ⟨j,hx⟩ := AddSubgroup.mem_iSup_of_directed d |>.mp hx
      obtain ⟨k,hik,hjk⟩ := h i j
      exact (hik.2 a ha).2 hs ⟨x,hjk.1 hx,e⟩
  refine ⟨F,fun C hc => ⟨iSup_le fun i => (hc i).1,?_⟩⟩
  intro a ha
  obtain ⟨i,hi⟩ := AddSubgroup.mem_iSup_of_directed d |>.mp ha
  obtain ⟨e,H⟩ := hc i |>.2 a hi
  have f := (F i |>.2 a hi).1
  exact ⟨f.symm.trans e,fun hs hp => ae_div_mono (le_iSup A i) (H (f.symm ▸ hs) hp)⟩

/-- 对每个整除方程选取一个见证，以可数函数语言闭包得到 LS 小子群。 -/
theorem ae_small (X : Set M) :
    ∃ A : AddSubgroup M, X ⊆ A ∧ #A ≤ max #X ℵ₀ ∧
      ∀ q a, a ∈ A → ae_div (⊤ : AddSubgroup M) q a → ae_div A q a := by
  classical
  let L : FirstOrder.Language := ⟨fun _ => ℕ,fun _ => Empty⟩
  have Hex (q : ℕ) (a : M) : ∃ x : M, (∃ y : M, q • y = a) → q • x = a := by
    by_cases h : ∃ y : M, q • y = a
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun hh => False.elim (h hh)⟩
  choose w hw using Hex
  let : L.Structure M := ⟨fun {n} q x => match n with
    | 0 => 0
    | 1 => if q = 0 then -x 0 else w (q-1) (x 0)
    | 2 => x 0 + x 1
    | _+3 => 0,fun {_} r => r.elim⟩
  let C := FirstOrder.Language.Substructure.closure L X
  let A : AddSubgroup M :=
    { carrier := C
      zero_mem' := C.fun_mem (n:=0) (0 : L.Functions 0) (fun i => i.elim0) (fun i => i.elim0)
      add_mem' := fun ha hb => by
        exact C.fun_mem (n:=2) (0 : L.Functions 2) ![_,_] (by intro i; fin_cases i <;> assumption)
      neg_mem' := fun ha => by
        exact C.fun_mem (n:=1) (0 : L.Functions 1) ![_] (by intro i; fin_cases i; assumption) }
  refine ⟨A,FirstOrder.Language.Substructure.subset_closure,?_,?_⟩
  · change #C ≤ max #X ℵ₀
    have h := FirstOrder.Language.Substructure.lift_card_closure_le (L:=L) (s:=X)
    have hL : #(Σ i, L.Functions i) = ℵ₀ := by
      change #(Σ _ : ℕ,ℕ) = ℵ₀
      rw [mk_congr (Equiv.sigmaEquivProd _ _),mk_prod,mk_nat,lift_id,aleph0_mul_aleph0]
    rw [hL] at h
    have e : max ℵ₀ (#X + ℵ₀) = max #X ℵ₀ := by
      rw [add_comm,add_eq_max le_rfl,← max_assoc,max_self,max_comm]
    rw [lift_uzero,lift_uzero,lift_aleph0,e] at h
    exact h
  · rintro q a ha ⟨x,_,hx⟩
    have W : w q a ∈ C := by
      have h := C.fun_mem (n:=1) (q+1 : L.Functions 1) ![a] (by intro i; fin_cases i; exact ha)
      change (if q+1 = 0 then -a else w (q+1-1) a) ∈ C at h
      simpa using h
    exact ⟨w q a,W,hw q a ⟨x,hx⟩⟩

/-- 有理数局部化：既约分母的所有素因子均在 D 中。 -/
def ae_loc (D : Set ℕ) : AddSubgroup ℚ where
  carrier := {a | ∀ q : ℕ, q.Prime → q ∣ a.den → q ∈ D}
  zero_mem' := by intro q hq hd; exfalso; exact hq.ne_one (by simpa using hd)
  add_mem' := by
    intro a b ha hb q hq hd
    exact (hq.dvd_mul.mp (hd.trans (Rat.add_den_dvd a b))).elim (ha q hq) (hb q hq)
  neg_mem' := by intro a ha q hq hd; exact ha q hq (by simpa using hd)

def ae_extend (p : ℕ) (A : AddSubgroup ℚ) : AddSubgroup ℚ :=
  { carrier := {a | p • a ∈ A}
    zero_mem' := by simp
    add_mem' := by intro a b ha hb; change p • (a+b) ∈ A; rw [smul_add]; exact A.add_mem ha hb
    neg_mem' := by intro a ha; change p • -a ∈ A; rw [smul_neg]; exact A.neg_mem ha }

theorem ae_loc_div_all {D : Set ℕ} {a : ℚ} (ha : a ∈ ae_loc D) {q : ℕ}
    (hq : q.Prime) (hd : q ∈ D) : ae_div (ae_loc D) q a := by
  have hn : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  refine ⟨a/(q:ℚ),?_,by rw [nsmul_eq_mul]; field_simp⟩
  have hh : (a / (q:ℚ)).den ∣ a.den * q := by
    rw [div_eq_mul_inv]
    exact (Rat.mul_den_dvd a (q:ℚ)⁻¹).trans (by
      rw [Rat.den_inv_of_ne_zero hn]; simp)
  intro r hr hrd
  rcases hr.dvd_mul.mp (hrd.trans hh) with h | h
  · exact ha r hr h
  · exact ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm ▸ hd

theorem ae_loc_div_necessary {D : Set ℕ} {a : ℚ} {q : ℕ} (hq : q.Prime)
    (hD : q ∉ D) (h : ae_div (ae_loc D) q a) : q ∣ a.num.natAbs := by
  obtain ⟨b,hb,hbq⟩ := h
  have hden : ¬q ∣ b.den := fun hd => hD (hb q hq hd)
  have he : a = Rat.divInt ((q:ℤ)*b.num) (b.den:ℤ) := by
    rw [← hbq,nsmul_eq_mul,Rat.divInt_eq_div,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,mul_div_assoc,Rat.num_div_den]
  obtain ⟨c,h₁,h₂⟩ := Rat.num_den_mk (show (b.den:ℤ) ≠ 0 by exact_mod_cast b.den_nz) he
  have h₃ := congrArg Int.natAbs h₁
  have h₄ := congrArg Int.natAbs h₂
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h₃ h₄
  have h : q ∣ c.natAbs * a.num.natAbs := h₃ ▸ dvd_mul_right q b.num.natAbs
  exact (hq.dvd_mul.mp h).resolve_left (fun hc => hden (h₄.symm ▸ hc.mul_right a.den))

theorem ae_extend_le (p : ℕ) (A : AddSubgroup ℚ) : A ≤ ae_extend p A :=
  fun _ ha => A.nsmul_mem ha p

theorem ae_extend_all {p : ℕ} (hp : p.Prime) (A : AddSubgroup ℚ) {a : ℚ}
    (ha : a ∈ A) : ae_div (ae_extend p A) p a := by
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h : p • (a/(p:ℚ)) = a := by rw [nsmul_eq_mul]; field_simp
  exact ⟨a/(p:ℚ),show p • (a/(p:ℚ)) ∈ A by rwa [h],h⟩

/-- Bézout：添入 p 分根不会改变其余素数的整除性。 -/
theorem ae_extend_profile {p : ℕ} (hp : p.Prime) (A : AddSubgroup ℚ) {a : ℚ}
    (ha : a ∈ A) : ae_profile p A a = ae_profile p (ae_extend p A) a := by
  refine Subset.antisymm (ae_prof_mono (ae_extend_le p A) p a) ?_
  rintro q ⟨hq,hne,b,hb,hbq⟩
  have hc : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm)
  have hb' : p • b ∈ A := hb
  refine ⟨hq,hne,((p.gcdA q) • (p • b) + (p.gcdB q) • a), A.add_mem
    (A.zsmul_mem hb' _) (A.zsmul_mem ha _),?_⟩
  have e := Nat.gcd_eq_gcd_ab p q
  rw [hc.gcd_eq_one] at e
  have e' : (p:ℚ)*(p.gcdA q:ℤ) + (q:ℚ)*(p.gcdB q:ℤ) = 1 := by exact_mod_cast e.symm
  simp only [nsmul_eq_mul,zsmul_eq_mul] at hbq ⊢
  calc
    _ = (p*(p.gcdA q:ℤ) + q*(p.gcdB q:ℤ) : ℚ) * (q*b) := by rw [← hbq]; ring
    _ = a := by rw [e',one_mul,hbq]

theorem ae_loc_one_profile {p : ℕ} {D : Set ℕ} (hD : D ⊆ {q | q.Prime ∧ q ≠ p}) :
    ae_profile p (ae_loc D) (1:ℚ) = D := by
  have h₁ : (1:ℚ) ∈ ae_loc D := by intro q hq hd; exfalso; exact hq.ne_one (by simpa using hd)
  ext q
  constructor
  · intro ⟨hq,hne,hd⟩
    by_contra h
    have := ae_loc_div_necessary hq h hd
    simp [hq.ne_one] at this
  · intro hd
    exact ⟨(hD hd).1,(hD hd).2,ae_loc_div_all h₁ (hD hd).1 hd⟩

theorem ae_loc_one_not_div {p : ℕ} (hp : p.Prime) {D : Set ℕ}
    (hD : D ⊆ {q | q.Prime ∧ q ≠ p}) : ¬ ae_div (ae_loc D) p (1:ℚ) := by
  intro h
  have hc := ae_loc_div_necessary hp (fun hd => (hD hd).2 rfl) h
  simp [hp.ne_one] at hc

theorem ae_loc_witness {p : ℕ} (hp : p.Prime) {F : Set (Set ℕ)}
    (hF : ∀ D ∈ F, D ⊆ {q | q.Prime ∧ q ≠ p})
    (hsep : ∀ D ∈ F, ∀ E ∈ F, E ≠ D → (E \ D).Infinite)
    {D : Set ℕ} (hD : D ∈ F) {S : Set (Set ℕ)} (hS : S ⊆ F) :
    ae_strong p S (ae_loc D) (ae_extend p (ae_loc D)) ↔ D ∉ S := by
  constructor
  · intro h hs
    have h₁ : (1:ℚ) ∈ ae_loc D := by intro q hq hd; exfalso; exact hq.ne_one (by simpa using hd)
    exact ae_loc_one_not_div hp (hF D hD) ((h.2 1 h₁).2
      (by rwa [ae_loc_one_profile (hF D hD)]) (ae_extend_all hp _ h₁))
  · intro hn
    refine ⟨ae_extend_le p _,fun a ha => ⟨ae_extend_profile hp _ ha,?_⟩⟩
    intro hsa _
    by_cases ha0 : a = 0
    · exact ⟨0,(ae_loc D).zero_mem,by simp [ha0]⟩
    · exfalso
      let E := ae_profile p (ae_loc D) a
      have he : E ≠ D := fun e => hn (e ▸ hsa)
      have hfin : (E \ D).Finite := by
        apply (Set.finite_Iic a.num.natAbs).subset
        rintro q ⟨⟨hq,_,hd⟩,hne⟩
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa [Rat.num_ne_zero] using ha0))
          (ae_loc_div_necessary hq hne hd)
      exact (hsep D hD E (hS hsa) he) hfin

/-- 在给定环境 B 内得到反射所有整除方程的 LS 小纯子群。 -/
theorem ae_small_pure_in (B : AddSubgroup M) (X : Set M) (hXB : X ⊆ B) :
    ∃ A : AddSubgroup M, X ⊆ A ∧ #A ≤ max #X ℵ₀ ∧ A ≤ B ∧
      ∀ a ∈ A, ∀ q, ae_div B q a → ae_div A q a := by
  let Y : Set B := Subtype.val ⁻¹' X
  obtain ⟨C,hC,hcard,hdiv⟩ := ae_small Y
  let A := AddSubgroup.map B.subtype C
  have hYX : #Y = #X := mk_congr
    { toFun := fun y => ⟨y.1.1,y.2⟩
      invFun := fun x => ⟨⟨x.1,hXB x.2⟩,x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨A,fun x hx => ⟨⟨x,hXB hx⟩,hC hx,rfl⟩,?_,?_⟩
  · rw [← mk_congr (C.equivMapOfInjective B.subtype Subtype.val_injective).toEquiv,← hYX]
    exact hcard
  · have hAB : A ≤ B := fun _ ⟨y,_,hy⟩ => hy ▸ y.2
    refine ⟨hAB,?_⟩
    rintro _ ⟨a,ha,rfl⟩ q ⟨b,hb,h⟩
    obtain ⟨x,hx,e⟩ := hdiv q a ha ⟨⟨b,hb⟩,trivial,Subtype.ext h⟩
    exact ⟨x,⟨x,hx,rfl⟩,congrArg Subtype.val e⟩

theorem ae_small_in (p : ℕ) (S : Set (Set ℕ)) (B : AddSubgroup M) (X : Set M)
    (hXB : X ⊆ B) : ∃ A : AddSubgroup M, X ⊆ A ∧ #A ≤ max #X ℵ₀ ∧ ae_strong p S A B := by
  obtain ⟨A,h₁,h₂,h₃,h₄⟩ := ae_small_pure_in B X hXB
  exact ⟨A,h₁,h₂,ae_of_div_reflect h₃ h₄⟩

/-- 强嵌入只依赖对子群 A⊆B，而不依赖承载二者的更大环境。 -/
theorem ae_restrict {p : ℕ} {S : Set (Set ℕ)} {A B : AddSubgroup M} (hAB : A ≤ B) :
    ae_strong p S A B ↔ ae_strong p S (AddSubgroup.comap B.subtype A) (⊤ : AddSubgroup B) := by
  have H (C : AddSubgroup M) (hc : C ≤ B) (q : ℕ) (a : B) :
      ae_div (AddSubgroup.comap B.subtype C) q a ↔ ae_div C q a := by
    constructor
    · rintro ⟨b,hb,e⟩; exact ⟨b,hb,congrArg Subtype.val e⟩
    · rintro ⟨b,hb,e⟩; exact ⟨⟨b,hc hb⟩,hb,Subtype.ext e⟩
  have P (C : AddSubgroup M) (hc : C ≤ B) (a : B) :
      ae_profile p (AddSubgroup.comap B.subtype C) a = ae_profile p C a := by
    ext q; change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _); rw [H C hc]
  have ht : AddSubgroup.comap B.subtype B = (⊤ : AddSubgroup B) := by
    ext a; exact ⟨fun _ => trivial,fun _ => a.2⟩
  rw [← ht]
  constructor
  · intro h
    refine ⟨AddSubgroup.comap_mono hAB,fun a ha => ?_⟩
    simpa only [P A hAB,P B le_rfl,H A hAB,H B le_rfl] using h.2 a ha
  · intro h
    refine ⟨hAB,fun a ha => ?_⟩
    have hh := h.2 ⟨a,hAB ha⟩ ha
    simpa only [P A hAB,P B le_rfl,H A hAB,H B le_rfl] using hh

/-- 连续统个剖面：每个二进制坐标选一个无限素数块；不同剖面的差均无限。 -/
theorem ae_family (p : ℕ) : ∃ f : (ℕ → Bool) → Set ℕ,
    Function.Injective f ∧ (∀ x, f x ⊆ {q | q.Prime ∧ q ≠ p}) ∧
    ∀ x y, x ≠ y → (f x \ f y).Infinite := by
  let P : Set ℕ := {q | q.Prime ∧ q ≠ p}
  have hP : P.Infinite := by
    convert Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton p) using 1
    ext q; rfl
  let _ : Infinite P := hP.to_subtype
  let e : ℕ × Bool × ℕ → ℕ := fun t => (Infinite.natEmbedding P (Encodable.encode t)).1
  have he : Function.Injective e := fun a b h =>
    Encodable.encode_injective ((Infinite.natEmbedding P).injective (Subtype.ext h))
  let f (x : ℕ → Bool) : Set ℕ := Set.range fun t : ℕ × ℕ => e (t.1,x t.1,t.2)
  have H (x y : ℕ → Bool) (h : x ≠ y) : (f x \ f y).Infinite := by
    obtain ⟨n,hn⟩ := Function.ne_iff.mp h
    have hI : Function.Injective (fun k : ℕ => e (n,x n,k)) :=
      fun a b h => congrArg (fun t : ℕ × Bool × ℕ => t.2.2) (he h)
    apply (Set.infinite_range_of_injective hI).mono
    rintro _ ⟨k,rfl⟩
    refine ⟨⟨(n,k),rfl⟩,?_⟩
    rintro ⟨⟨m,l⟩,hm⟩
    have eq := he hm
    have hnm := congrArg Prod.fst eq
    change m = n at hnm
    subst m
    exact hn (congrArg (fun t : ℕ × Bool × ℕ => t.2.1) eq).symm
  refine ⟨f,fun x y h => ?_,fun x q hq => ?_,H⟩
  · by_contra hne
    have K := H x y hne
    rw [h,Set.sdiff_self] at K; exact K Set.finite_empty
  · obtain ⟨⟨n,k⟩,rfl⟩ := hq; exact (Infinite.natEmbedding P (Encodable.encode (n,x n,k))).2

/-- AEC 的强子群关系，连同同构与环境限制不变性、相干性、定向并/光滑性及 LS 界。
    本结构只讨论全部交换群上、含有普通纯嵌入的强关系。纯性在交换群中即整除反射。 -/
structure AECLower where
  r : {M : Type u} → [AddCommGroup M] → AddSubgroup M → AddSubgroup M → Prop
  sub {M : Type u} [AddCommGroup M] {A B : AddSubgroup M} : r A B → A ≤ B
  refl {M : Type u} [AddCommGroup M] (A : AddSubgroup M) : r A A
  trans {M : Type u} [AddCommGroup M] {A B C : AddSubgroup M} : r A B → r B C → r A C
  iso {M N : Type u} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) (A B : AddSubgroup M) :
    r (AddSubgroup.map e.toAddMonoidHom A) (AddSubgroup.map e.toAddMonoidHom B) ↔ r A B
  restrict {M : Type u} [AddCommGroup M] {A B : AddSubgroup M} : A ≤ B →
    (r A B ↔ r (AddSubgroup.comap B.subtype A) (⊤ : AddSubgroup B))
  coh {M : Type u} [AddCommGroup M] {A B C : AddSubgroup M} : r A C → A ≤ B → r B C → r A B
  union {M ι : Type u} [AddCommGroup M] [Nonempty ι] (A : ι → AddSubgroup M) :
    (∀ i j, ∃ k, r (A i) (A k) ∧ r (A j) (A k)) →
      (∀ i, r (A i) (⨆ j,A j)) ∧ ∀ C, (∀ i, r (A i) C) → r (⨆ i,A i) C
  small {M : Type u} [AddCommGroup M] (B : AddSubgroup M) (X : Set M) :
    X ⊆ B → ∃ A : AddSubgroup M, X ⊆ A ∧ #A ≤ max #X ℵ₀ ∧ r A B
  pure {M : Type u} [AddCommGroup M] {A B : AddSubgroup M} : A ≤ B →
    (∀ a ∈ A, ∀ q, ae_div B q a → ae_div A q a) → r A B

def ae_aec (p : ℕ) (S : Set (Set ℕ)) : AECLower.{u} where
  r := ae_strong p S
  sub h := h.1
  refl := ae_refl p S
  trans := ae_trans
  iso e := ae_iso e p S
  restrict := ae_restrict
  coh h hAB hBC := ae_coherent h hAB hBC.1
  union := ae_union
  small := ae_small_in p S
  pure := ae_of_div_reflect

/-- 源文献的反包含次序。 -/
def ae_le (R T : AECLower.{u}) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] (A B : AddSubgroup M), T.r A B → R.r A B

theorem ae_order {p : ℕ} (hp : p.Prime) {f : (ℕ → Bool) → Set ℕ}
    (hf : Function.Injective f) (hF : ∀ x, f x ⊆ {q | q.Prime ∧ q ≠ p})
    (hsep : ∀ x y, x ≠ y → (f x \ f y).Infinite) (S T : Set (ℕ → Bool)) :
    ae_le (ae_aec.{u} p (f '' S)) (ae_aec.{u} p (f '' T)) ↔ S ⊆ T := by
  have W (U : Set (ℕ → Bool)) (x : ℕ → Bool) :
      ae_strong p (f '' U) (ae_loc (f x)) (ae_extend p (ae_loc (f x))) ↔ x ∉ U := by
    rw [ae_loc_witness hp (F:=Set.range f) (by rintro _ ⟨a,rfl⟩; exact hF a)
      (by rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h; exact hsep b a (fun e => h (congrArg f e)))
      (Set.mem_range_self x) (Set.image_subset_range _ _)]
    exact not_congr (by simp [hf.eq_iff])
  constructor
  · intro h x hx
    by_contra hxt
    let e : ℚ ≃+ ULift.{u} ℚ := AddEquiv.ulift.symm
    have K (U : Set (ℕ → Bool)) :
        (ae_aec.{u} p (f '' U)).r (AddSubgroup.map e.toAddMonoidHom (ae_loc (f x)))
          (AddSubgroup.map e.toAddMonoidHom (ae_extend p (ae_loc (f x)))) ↔ x ∉ U :=
      by
      change ae_strong p (f '' U) _ _ ↔ x ∉ U
      exact (ae_iso e p (f '' U) _ _).trans (W U x)
    exact (K S).mp (h _ _ _ ((K T).mpr hxt)) hx
  · intro h M inst A B hab
    change ae_strong p (f '' T) A B at hab
    change ae_strong p (f '' S) A B
    exact ⟨hab.1,fun a ha => ⟨(hab.2 a ha).1,fun hs => (hab.2 a ha).2 (Set.image_mono h hs)⟩⟩

/-- Q5.2 的结构性终点：纯嵌入之下整个连续统幂集的序嵌入。 -/
theorem ae_powerset :
    ∃ K : Set (ℕ → Bool) → AECLower.{u}, Function.Injective K ∧
      ∀ S T, ae_le (K S) (K T) ↔ S ⊆ T := by
  obtain ⟨f,hf,hF,hsep⟩ := ae_family 2
  let K (S : Set (ℕ → Bool)) : AECLower.{u} := ae_aec 2 (f '' S)
  have H S T := ae_order.{u} Nat.prime_two hf hF hsep S T
  refine ⟨K,fun S T h => ?_,H⟩
  apply Subset.antisymm
  · apply (H S T).mp
    intro M inst A B hab; change (K S).r A B; rw [h]; exact hab
  · apply (H T S).mp
    intro M inst A B hab; change (K T).r A B; rw [← h]; exact hab

/-- 每对序列（同无限尾、不同首位）恰选一条，形成双指数大小反链。 -/
def ae_pick (S : Set (ℕ → Bool)) : Set (ℕ → Bool) :=
  {x | x 0 = true ↔ (fun n => x (n+1)) ∈ S}

theorem ae_pick_le {S T : Set (ℕ → Bool)} : ae_pick S ⊆ ae_pick T ↔ S = T := by
  constructor
  · intro h; ext x
    constructor
    · intro hs
      let y : ℕ → Bool := fun n => Nat.casesOn n true x
      have hy : y ∈ ae_pick S := by simpa [ae_pick,y] using hs
      simpa [ae_pick,y] using h hy
    · intro ht
      by_contra hns
      let y : ℕ → Bool := fun n => Nat.casesOn n false x
      have hy : y ∈ ae_pick S := by simpa [ae_pick,y] using hns
      exact (show x ∉ T by simpa [ae_pick,y] using h hy) ht
  · rintro rfl; exact Subset.rfl

theorem ae_max_antichain :
    ∃ K : Set (ℕ → Bool) → AECLower.{u}, Function.Injective K ∧
      (∀ S T, ae_le (K S) (K T) ↔ S = T) ∧
      #(Set.range K) = Cardinal.lift ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ ℵ₀)) := by
  obtain ⟨f,hf,H⟩ := ae_powerset.{u}
  let K := f ∘ ae_pick
  have hK : Function.Injective K := fun S T h => ae_pick_le.mp (by rw [hf h])
  refine ⟨K,hK,fun S T => (H _ _).trans ae_pick_le,?_⟩
  have e := Cardinal.mk_range_eq_of_injective hK
  rw [lift_uzero,Cardinal.mk_set,Cardinal.mk_arrow,mk_bool,mk_nat,lift_id,lift_id] at e
  exact e

/-- 取良序的真初段，得到连续统长的严格递增链。 -/
theorem ae_large_chain :
    ∃ K : (ℕ → Bool) → AECLower.{u}, Function.Injective K ∧
      (∀ x y, ae_le (K x) (K y) ↔ x = y ∨ WellOrderingRel x y) ∧
      #(Set.range K) = Cardinal.lift ((2 : Cardinal.{0}) ^ ℵ₀) := by
  obtain ⟨f,hf,H⟩ := ae_powerset.{u}
  let I (x : ℕ → Bool) : Set (ℕ → Bool) := {y | WellOrderingRel y x}
  have hI (x y : ℕ → Bool) : I x ⊆ I y ↔ x = y ∨ WellOrderingRel x y := by
    constructor
    · intro h
      rcases trichotomous_of WellOrderingRel x y with hxy | hxy | hyx
      · exact Or.inr hxy
      · exact Or.inl hxy
      · exact False.elim ((irrefl y : ¬ WellOrderingRel y y) (h hyx))
    · rintro (rfl | h) z hz
      · exact hz
      · exact IsTrans.trans z x y hz h
  let K := f ∘ I
  have hK (x y : ℕ → Bool) : ae_le (K x) (K y) ↔ x = y ∨ WellOrderingRel x y :=
    (H _ _).trans (hI x y)
  have hK' : Function.Injective K := by
    intro x y h
    have h₁ : I x = I y := hf h
    rcases (hI x y).mp (h₁ ▸ Subset.rfl) with e | e
    · exact e
    · exact False.elim ((irrefl x : ¬ WellOrderingRel x x) (show x ∈ I x by rw [h₁]; exact e))
  refine ⟨K,hK',hK,?_⟩
  have e := Cardinal.mk_range_eq_of_injective hK'
  rw [lift_uzero,Cardinal.mk_arrow,mk_bool,mk_nat,lift_id,lift_id] at e
  exact e

end AECProfile
