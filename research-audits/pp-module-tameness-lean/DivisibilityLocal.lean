module

public import DivisibilityInstability
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Tactic

@[expose] public section
open PPModule DivisibilityInstability
open scoped BigOperators
open Cardinal Set
namespace DivisibilityLocal
universe u
variable {I : Type u}

/-- 固定强扩张 A⊂B 中一个实际元素所实现的类型。 -/
def dl_realize {A B : ModuleCat.{u} ℤ} (f : A →ₗ[ℤ] B) (hf : di_strong f) (b : B) : di_types A :=
  Quotient.mk _ ⟨B,f,hf,b⟩

abbrev dl_realized {A B : ModuleCat.{u} ℤ} (f : A →ₗ[ℤ] B) (hf : di_strong f) :=
  Set.range (dl_realize f hf)

theorem dl_div_sub {M : Type u} [AddCommGroup M] {n : ℕ} {x y : M}
    (hx : di_div n x) (hy : di_div n y) : di_div n (x-y) := by
  obtain ⟨a,ha⟩ := hx; obtain ⟨b,hb⟩ := hy
  exact ⟨a-b,by rw [nsmul_sub,ha,hb]⟩

theorem dl_div_add {M : Type u} [AddCommGroup M] {n : ℕ} {x y : M}
    (hx : di_div n x) (hy : di_div n y) : di_div n (x+y) := by
  obtain ⟨a,ha⟩ := hx; obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,by rw [nsmul_add,ha,hb]⟩

/-- 对固定 n,k，满足 n|(kb+f(a)) 的参数 a 要么没有，要么是一个固定子群的陪集。 -/
theorem dl_coset {A B : ModuleCat.{u} ℤ} (f : A →ₗ[ℤ] B) (b : B) (n : ℕ) (k : ℤ) :
    ∃ c : Option A, ∀ a, di_div n (k • b + f a) ↔
      ∃ a₀, c=some a₀ ∧ di_div n (f (a-a₀)) := by
  classical
  by_cases h : ∃ a₀, di_div n (k • b + f a₀)
  · obtain ⟨a₀,ha₀⟩ := h
    refine ⟨some a₀,fun a => ⟨fun ha => ?_,?_⟩⟩
    · refine ⟨a₀,rfl,?_⟩
      have H := dl_div_sub ha ha₀
      rwa [show k • b+f a-(k • b+f a₀)=f (a-a₀) by rw [map_sub]; abel] at H
    · rintro ⟨a₁,h₁,h₁'⟩; have E : a₀=a₁ := Option.some.inj h₁; subst a₁
      have H := dl_div_add ha₀ h₁'
      rwa [show k • b+f a₀+f (a-a₀)=k • b+f a by rw [map_sub]; abel] at H
  · exact ⟨none,fun a => ⟨fun ha => (h ⟨a,ha⟩).elim,by rintro ⟨_,h,_⟩; contradiction⟩⟩

noncomputable abbrev dl_coeff (A : ModuleCat.{u} ℤ) : ((A ⊕ Unit) →₀ ℤ) →ₗ[ℤ] ℤ × A :=
  Finsupp.linearCombination ℤ (Sum.elim (fun a => (0,a)) (fun _ => (1,0)))

theorem dl_eval_coeff {A B : ModuleCat.{u} ℤ} (f : A →ₗ[ℤ] B) (hf : di_strong f)
    (b : B) (d : (A ⊕ Unit) →₀ ℤ) :
    pp_lin (di_over_point ⟨B,f,hf,b⟩) d = (dl_coeff A d).1 • b + f (dl_coeff A d).2 := by
  let E : ℤ × A →ₗ[ℤ] B :=
    { toFun := fun p => p.1 • b + f p.2
      map_add' := by intro p q; simp [map_add,add_zsmul]; abel
      map_smul' r p := by
        change (r*p.1) • b+f (r • p.2) = B.isModule.smul r (p.1 • b+f p.2)
        rw [int_smul_eq_zsmul B.isModule]
        simp [mul_zsmul,zsmul_add,map_zsmul] }
  have H : pp_lin (di_over_point ⟨B,f,hf,b⟩) = E.comp (dl_coeff A) := by
    apply Finsupp.lhom_ext; intro i r
    change Finsupp.linearCombination ℤ (Sum.elim f (fun _ => b)) (Finsupp.single i r) = E (dl_coeff A (Finsupp.single i r))
    rw [Finsupp.linearCombination_single,dl_coeff,Finsupp.linearCombination_single]
    cases i with
    | inl a => simp [E,map_zsmul]; exact int_smul_eq_zsmul B.isModule r _
    | inr a => simp [E,zsmul_zero]; exact int_smul_eq_zsmul B.isModule r _
  exact LinearMap.congr_fun H d

theorem dl_zero_div {M : Type u} [AddCommGroup M] (x : M) : di_div 0 x ↔ x=0 := by
  simp [di_div,eq_comm]

/-- 相同的所有陪集测试，给出相同的真实 Galois 类型。 -/
theorem dl_same_type {A B : ModuleCat.{u} ℤ} (f : A →ₗ[ℤ] B) (hf : di_strong f) (b c : B)
    (h : ∀ n : ℕ, ∀ k : ℤ, ∀ a : A, di_div n (k • b+f a) ↔ di_div n (k • c+f a)) :
    dl_realize f hf b = dl_realize f hf c := by
  let P := di_over_point ⟨B,f,hf,b⟩
  let Q := di_over_point ⟨B,f,hf,c⟩
  have H (d : (A ⊕ Unit) →₀ ℤ) (n : ℕ) : di_div n (pp_lin P d) ↔ di_div n (pp_lin Q d) := by
    dsimp [P,Q]
    rw [dl_eval_coeff,dl_eval_coeff]
    exact h n (dl_coeff A d).1 (dl_coeff A d).2
  have hk : pp_ker P Q := fun d => by simpa [dl_zero_div] using H d 0
  apply Quotient.sound
  apply di_code_iff.mpr
  ext (d|⟨n,d⟩)
  · exact hk d
  · exact and_congr_right fun _ => and_congr (di_ker_inf hk d) (H d n)

/-- 局部上界：在一个环境中，每个 (n,k) 测试只需要一个参数或空标志。 -/
theorem dl_upper {A B : ModuleCat.{u} ℤ} [Infinite A] (f : A →ₗ[ℤ] B) (hf : di_strong f) :
    #(dl_realized f hf) ≤ lift.{u+1} (#A ^ ℵ₀) := by
  classical
  choose b hb using fun x : dl_realized f hf => x.property
  choose c hc using fun (x : dl_realized f hf) (p : ℕ × ℤ) => dl_coset f (b x) p.1 p.2
  have hinj : Function.Injective c := by
    intro x y E
    apply Subtype.ext
    rw [← hb x,← hb y]
    apply dl_same_type f hf _ _
    intro n k a
    rw [hc x (n,k) a,hc y (n,k) a,E]
  have H := lift_mk_le_lift_mk_of_injective hinj
  have hA : ℵ₀ ≤ #A := aleph0_le_mk A
  have hC : #((ℕ × ℤ) → Option A) = #A ^ ℵ₀ := by
    rw [mk_arrow,mk_option,mk_prod,mk_int,mk_nat]
    simp [add_one_eq hA]
  rw [lift_id'.{u,u+1},hC] at H
  exact H


/-- 两两不同的素数，使用已有的素数枚举。 -/
noncomputable abbrev dl_p (n : ℕ) := Nat.nth Nat.Prime n
theorem dl_p_prime (n : ℕ) : Nat.Prime (dl_p n) :=
  Nat.nth_mem_of_infinite (Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime) n
theorem dl_p_inj : Function.Injective dl_p :=
  Nat.nth_injective (Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime)
instance (n : ℕ) : Fact (Nat.Prime (dl_p n)) := ⟨dl_p_prime n⟩
instance (n : ℕ) : NeZero (dl_p n) := ⟨(dl_p_prime n).ne_zero⟩

abbrev LocalBase (I : Type u) := Π₀ v : ℕ × I, ZMod (dl_p v.1)
abbrev LocalFree (I : Type u) := LocalBase I × (((ℕ → I) →₀ ℤ) × (((ℕ → I) × ℕ) →₀ ℤ))

noncomputable abbrev dl_a (n : ℕ) (i : I) : LocalBase I := by
  classical exact DFinsupp.single (n,i) 1
noncomputable abbrev dl_t0 (η : ℕ → I) : LocalFree I := (0,(Finsupp.single η 1,0))
noncomputable abbrev dl_y0 (η : ℕ → I) (n : ℕ) : LocalFree I := (0,(0,Finsupp.single (η,n) 1))

/-- 同一个呈示中包含所有 η 的生成元；每个关系有独立的 y 坐标。 -/
noncomputable abbrev dl_relator (v : (ℕ → I) × ℕ) : LocalFree I :=
  (-dl_a v.2 (v.1 v.2),(-Finsupp.single v.1 1,(dl_p v.2 : ℤ) • Finsupp.single v 1))
noncomputable abbrev dl_relmap (I : Type u) : (((ℕ → I) × ℕ) →₀ ℤ) →ₗ[ℤ] LocalFree I :=
  Finsupp.linearCombination ℤ dl_relator
noncomputable abbrev dl_rel (I : Type u) : Submodule ℤ (LocalFree I) := LinearMap.range (dl_relmap I)
noncomputable abbrev dl_B (I : Type u) : ModuleCat.{u} ℤ := ModuleCat.of ℤ (LocalFree I ⧸ dl_rel I)
noncomputable abbrev dl_A (I : Type u) : LocalBase I →ₗ[ℤ] dl_B I :=
  (dl_rel I).mkQ.comp (LinearMap.inl ℤ (LocalBase I) _)
noncomputable abbrev dl_t (η : ℕ → I) : dl_B I := (dl_rel I).mkQ (dl_t0 η)

theorem dl_relmap_y (d : ((ℕ → I) × ℕ) →₀ ℤ) (v : (ℕ → I) × ℕ) :
    (dl_relmap I d).2.2 v = (dl_p v.2 : ℤ)*d v := by
  let pr : LocalFree I →ₗ[ℤ] ℤ :=
    (Finsupp.lapply v).comp ((LinearMap.snd ℤ _ _).comp (LinearMap.snd ℤ _ _))
  have H : pr.comp (dl_relmap I) = (dl_p v.2 : ℤ) • Finsupp.lapply v := by
    apply Finsupp.lhom_ext
    intro i r
    classical
    by_cases h : i=v
    · subst i; simp [pr,dl_relmap,dl_relator,mul_comm r (dl_p v.2 : ℤ)]
    · simp [pr,dl_relmap,dl_relator,Finsupp.single_eq_of_ne (Ne.symm h)]
  exact LinearMap.congr_fun H d

theorem dl_A_inj : Function.Injective (dl_A I) := by
  apply LinearMap.ker_eq_bot.mp
  ext a; simp only [LinearMap.mem_ker,Submodule.mem_bot]
  change Submodule.Quotient.mk (a,(0,0)) = (0:dl_B I) ↔ a=0
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨d,hd⟩
    have H (v : (ℕ → I) × ℕ) := congrArg (fun w : LocalFree I => w.2.2 v) hd
    have hd0 : d=0 := by
      ext v
      have H' := H v
      rw [dl_relmap_y] at H'
      exact (mul_eq_zero.mp H').resolve_left (by exact_mod_cast (dl_p_prime v.2).ne_zero)
    have E := congrArg Prod.fst hd
    simpa [hd0] using E.symm
  · rintro rfl; exact (dl_rel I).zero_mem

theorem dl_base_torsion (x : LocalBase I) : ¬di_inf x := by
  classical
  let m := ∏ v ∈ x.support, dl_p v.1
  have hm : 0<m := Finset.prod_pos (fun v _ => (dl_p_prime v.1).pos)
  intro h
  apply h m hm
  ext v
  change (m • x) v=0
  rw [DFinsupp.smul_apply,nsmul_eq_mul]
  by_cases hn : v∈x.support
  · have H : dl_p v.1 ∣ m := Finset.dvd_prod_of_mem (fun v : ℕ × I => dl_p v.1) hn
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr H,zero_mul]
  · rw [DFinsupp.notMem_support_iff.mp hn,mul_zero]

theorem dl_A_strong : di_strong (M := ModuleCat.of ℤ (LocalBase I)) (dl_A I) :=
  ⟨dl_A_inj,fun x h => (dl_base_torsion x h).elim⟩

/-- t_η 映到 1；每个 y_{η,n} 映到 1/p_n，故 t_η+a_{n,i} 都有无限阶。 -/
noncomputable abbrev dl_rank_free (I : Type u) : LocalFree I →ₗ[ℤ] ℚ :=
  ((Finsupp.linearCombination ℤ (fun _ : ℕ → I => (1:ℚ))).coprod
    (Finsupp.linearCombination ℤ (fun v : (ℕ → I) × ℕ => (dl_p v.2 : ℚ)⁻¹))).comp
      (LinearMap.snd ℤ (LocalBase I) _)
theorem dl_rank_zero (I : Type u) : dl_rel I ≤ LinearMap.ker (dl_rank_free I) := by
  have H : (dl_rank_free I).comp (dl_relmap I)=0 := by
    apply Finsupp.lhom_ext; intro v r
    have hp : (dl_p v.2 : ℚ) ≠ 0 := by exact_mod_cast (dl_p_prime v.2).ne_zero
    simp [dl_rank_free,dl_relmap,dl_relator,hp,zsmul_eq_mul]
  rintro _ ⟨d,rfl⟩
  exact LinearMap.congr_fun H d
noncomputable abbrev dl_rank (I : Type u) : dl_B I →ₗ[ℤ] ℚ :=
  (dl_rel I).liftQ (dl_rank_free I) (dl_rank_zero I)

theorem dl_t_inf (η : ℕ → I) (a : LocalBase I) : di_inf (dl_t η + dl_A I a) := by
  intro n hn h
  have H := congrArg (dl_rank I) h
  rw [map_nsmul,map_zero,map_add] at H
  have ht : dl_rank I (dl_t η)=1 := by simp [dl_rank,dl_t,dl_t0,dl_rank_free]
  have ha : dl_rank I (dl_A I a)=0 := by simp [dl_rank,dl_A,dl_rank_free]
  rw [ht,ha,add_zero,Nat.smul_one_eq_cast] at H
  exact hn.ne' (by exact_mod_cast H)

theorem dl_member (η : ℕ → I) (n : ℕ) :
    di_div (dl_p n) (dl_t η + dl_A I (dl_a n (η n))) := by
  refine ⟨(dl_rel I).mkQ (dl_y0 η n),?_⟩
  rw [← map_nsmul]
  change (dl_rel I).mkQ _ = (dl_rel I).mkQ (dl_t0 η) + (dl_rel I).mkQ (dl_a n (η n),(0,0))
  rw [← map_add]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  apply (Submodule.Quotient.eq' _).mpr
  exact ⟨Finsupp.single (η,n) (-1),by simp [dl_relmap,dl_relator,dl_t0,dl_y0,Nat.cast_smul_eq_nsmul ℤ]⟩

/-- 选定 (n,a) 的投影，令 t_ξ ↦ -[ξ(n)=a]。
    其余素数的关系由乘逆元求解而非额外假定。 -/
noncomputable abbrev dl_testT (n : ℕ) (a : I) (η : ℕ → I) : ZMod (dl_p n) := by
  classical exact if η n=a then -1 else 0
noncomputable abbrev dl_testY (n : ℕ) (a : I) (v : (ℕ → I) × ℕ) : ZMod (dl_p n) := by
  classical exact if v.2=n then 0 else dl_testT n a v.1 / (dl_p v.2 : ZMod (dl_p n))
noncomputable abbrev dl_testA (n : ℕ) (a : I) : LocalBase I →ₗ[ℤ] ZMod (dl_p n) :=
  DFinsupp.lapply (n,a)
noncomputable abbrev dl_test_free (n : ℕ) (a : I) : LocalFree I →ₗ[ℤ] ZMod (dl_p n) :=
  (dl_testA n a).coprod ((Finsupp.linearCombination ℤ (dl_testT n a)).coprod
    (Finsupp.linearCombination ℤ (dl_testY n a)))

theorem dl_prime_cast_ne {k n : ℕ} (h : k≠n) : (dl_p k : ZMod (dl_p n)) ≠ 0 := by
  intro E
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp E
  rcases (Nat.dvd_prime (dl_p_prime k)).mp hd with h1|h2
  · exact (dl_p_prime n).ne_one h1
  · exact h (dl_p_inj h2.symm)

theorem dl_test_rel_zero (n : ℕ) (a : I) : dl_rel I ≤ LinearMap.ker (dl_test_free n a) := by
  classical
  have H : (dl_test_free n a).comp (dl_relmap I)=0 := by
    apply Finsupp.lhom_ext
    rintro ⟨η,k⟩ r
    by_cases hk : k=n
    · subst k
      have hp : (dl_p n : ZMod (dl_p n))=0 := ZMod.natCast_self _
      by_cases he : η n=a
      · subst a; simp [dl_test_free,dl_testA,dl_relmap,dl_relator,dl_a,dl_testT,dl_testY]
      · have E : (n,a) ≠ (n,η n) := fun E => he (congrArg Prod.snd E).symm
        simp [dl_test_free,dl_testA,dl_relmap,dl_relator,dl_a,dl_testT,dl_testY,he,DFinsupp.single_eq_of_ne E]
    · have hp := dl_prime_cast_ne hk
      have E : (n,a) ≠ (k,η k) := fun E => hk (congrArg Prod.fst E).symm
      simp [dl_test_free,dl_testA,dl_relmap,dl_relator,dl_a,dl_testT,dl_testY,hk,DFinsupp.single_eq_of_ne E,div_eq_mul_inv,zsmul_eq_mul,hp]
  rintro _ ⟨d,rfl⟩; exact LinearMap.congr_fun H d

theorem dl_nonmember (η : ℕ → I) (n : ℕ) (a : I) (h : η n≠a) :
    ¬di_div (dl_p n) (dl_t η + dl_A I (dl_a n a)) := by
  rintro ⟨y,hy⟩
  classical
  let f := (dl_rel I).liftQ (dl_test_free n a) (dl_test_rel_zero n a)
  have H := congrArg f hy
  rw [map_nsmul,map_add] at H
  have ht : f (dl_t η)=0 := by simp [f,dl_t,dl_t0,dl_test_free,dl_testA,dl_testT,h]
  have ha : f (dl_A I (dl_a n a))=1 := by simp [f,dl_A,dl_a,dl_test_free,dl_testA]
  rw [ht,ha,zero_add,nsmul_eq_mul,ZMod.natCast_self,zero_mul] at H
  exact zero_ne_one H

theorem dl_distinct (η ξ : ℕ → I)
    (h : dl_realize (A := ModuleCat.of ℤ (LocalBase I)) (B := dl_B I) (dl_A I) (dl_A_strong (I:=I)) (dl_t η) = dl_realize (A := ModuleCat.of ℤ (LocalBase I)) (B := dl_B I) (dl_A I) (dl_A_strong (I:=I)) (dl_t ξ)) : η=ξ := by
  funext n
  let d : (LocalBase I ⊕ Unit) →₀ ℤ :=
    Finsupp.single (Sum.inr ()) 1 + Finsupp.single (Sum.inl (dl_a n (η n))) 1
  have E := di_type_profile (Quotient.exact h) d (dl_p n) (dl_p_prime n).pos
  have he : pp_lin (di_over_point (A:=ModuleCat.of ℤ (LocalBase I)) ⟨dl_B I,dl_A I,dl_A_strong (I:=I),dl_t η⟩) d =
      dl_t η + dl_A I (dl_a n (η n)) := by
    change Finsupp.linearCombination ℤ (Sum.elim (dl_A I) (fun _ => dl_t η)) d = _
    dsimp [d]; rw [map_add,Finsupp.linearCombination_single,Finsupp.linearCombination_single]; simp
  have hx : pp_lin (di_over_point (A:=ModuleCat.of ℤ (LocalBase I)) ⟨dl_B I,dl_A I,dl_A_strong (I:=I),dl_t ξ⟩) d =
      dl_t ξ + dl_A I (dl_a n (η n)) := by
    change Finsupp.linearCombination ℤ (Sum.elim (dl_A I) (fun _ => dl_t ξ)) d = _
    dsimp [d]; rw [map_add,Finsupp.linearCombination_single,Finsupp.linearCombination_single]; simp
  rw [he,hx] at E
  by_contra H
  exact dl_nonmember ξ n (η n) (Ne.symm H) ((E.2 (dl_t_inf η _)).mp (dl_member η n))


/-- 底模的大小精确是 λ：用坐标的自然数代表嵌入普通有限支撑函数。 -/
theorem dl_base_card [Infinite I] : #(LocalBase I) = #I := by
  classical
  have hI : ℵ₀ ≤ #I := aleph0_le_mk I
  let e : ((ℕ × I) →₀ ℕ) ≃ Π₀ _ : ℕ × I, ℕ := finsuppEquivDFinsupp
  let g : LocalBase I → ((ℕ × I) →₀ ℕ) :=
    fun x => e.symm (DFinsupp.mapRange (fun v a => ZMod.val a) (fun _ => ZMod.val_zero) x)
  have hg : Function.Injective g :=
    e.symm.injective.comp ((DFinsupp.mapRange_injective _ _).mpr fun v => ZMod.val_injective (dl_p v.1))
  have H : #((ℕ × I) →₀ ℕ) = #I := by
    rw [mk_finsupp_lift_of_infinite,mk_prod,mk_nat]
    simp [aleph0_mul_eq hI]
  apply le_antisymm
  · exact (mk_le_of_injective hg).trans_eq H
  · refine mk_le_of_injective (f := dl_a 0) ?_
    intro i j h
    by_contra hn
    have E := congrArg (fun x : LocalBase I => x (0,i)) h
    have E' : (0,i) ≠ (0,j) := fun h => hn (congrArg Prod.snd h)
    simp [dl_a,DFinsupp.single_eq_of_ne E'] at E

noncomputable abbrev dl_family (η : ℕ → I) :
    dl_realized (A := ModuleCat.of ℤ (LocalBase I)) (B := dl_B I) (dl_A I) (dl_A_strong (I:=I)) :=
  ⟨dl_realize (dl_A I) dl_A_strong (dl_t η),⟨dl_t η,rfl⟩⟩

theorem dl_family_inj : Function.Injective (dl_family (I:=I)) :=
  fun η ξ h => dl_distinct η ξ (congrArg Subtype.val h)

/-- 每个无限 λ 都有大小 λ 的一个底模及其同一个强扩张，实现恰 λ^ℵ₀ 个 1-类型。 -/
theorem dl_exact_local [Infinite I] :
    #(dl_realized (A := ModuleCat.of ℤ (LocalBase I)) (B := dl_B I) (dl_A I) (dl_A_strong (I:=I))) =
      lift.{u+1} (#I ^ ℵ₀) := by
  have hA : #(LocalBase I)=#I := dl_base_card
  let : Infinite (LocalBase I) := infinite_iff.mpr ((aleph0_le_mk I).trans_eq hA.symm)
  apply le_antisymm
  · have H := dl_upper (A:=ModuleCat.of ℤ (LocalBase I)) (B:=dl_B I) (dl_A I) dl_A_strong
    simpa only [hA] using H
  · have H := lift_mk_le_lift_mk_of_injective (dl_family_inj (I:=I))
    rw [lift_id'.{u,u+1},mk_arrow,mk_nat] at H
    simpa using H

end DivisibilityLocal
