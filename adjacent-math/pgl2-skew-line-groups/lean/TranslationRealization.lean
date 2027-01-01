/- Favacchio, Problem 3.18，FiniteAbelianRealization.md 的平移子群完整参数化。 -/
module
public import KleinFourObstruction
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Matrix Set Function
open scoped MatrixGroups
namespace Sk

variable {K : Type*} [Field K] {ι : Type*}

/-- 平方零 Jordan 块 J 的标准形中，aI+bJ 的真实矩阵。 -/
@[expose] public def tr_mat (a b : K) : Mat K := !![a,b;0,a]

private theorem tr_sub (a b c d : K) :
    tr_mat a b-tr_mat c d = tr_mat (a-c) (b-d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tr_mat]

private theorem tr_det (a b : K) : (tr_mat a b).det = a*a := by
  simp [tr_mat,Matrix.det_fin_two_of]

private theorem tr_scalar (a b c : K) :
    tr_mat a b * Matrix.scalar (Fin 2) c = tr_mat (a*c) (b*c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tr_mat, Matrix.scalar_apply, Matrix.mul_diagonal]

/-- 直接复用 Mathlib 的 upperRightHom，投影到真实 PGL₂。 -/
@[expose] public def tr_hom : Multiplicative K →* PGL(2,K) :=
  ProjGenLinGroup.mk.comp GeneralLinearGroup.upperRightHom.toMonoidHom

public theorem tr_hom_injective : Injective (tr_hom (K := K)) := by
  intro x y h
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h
  have he := congrArg (fun m : GL (Fin 2) K => (m : Mat K)) hu
  change tr_mat 1 x.toAdd * Matrix.scalar (Fin 2) (u:K) = tr_mat 1 y.toAdd at he
  rw [tr_scalar,one_mul] at he
  have h1 := congrArg (fun m : Mat K => m 0 0) he
  have h2 := congrArg (fun m : Mat K => m 0 1) he
  simp [tr_mat] at h1 h2
  rw [h1] at h2
  simpa using h2

/-- 全部差斜率及其真正的加法生成子群。 -/
@[expose] public def tr_slopes (a b : ι → K) : Set K :=
  {t | ∃ i j : ι, i ≠ j ∧ t = (b i-b j)/(a i-a j)}

@[expose] public def tr_image (H : AddSubgroup K) : Subgroup (PGL(2,K)) :=
  H.toSubgroup.map tr_hom

private theorem tr_image_mem {H : AddSubgroup K} {t : K} :
    tr_hom (Multiplicative.ofAdd t) ∈ tr_image H ↔ t ∈ H := by
  constructor
  · rintro ⟨u,hu,he⟩
    have h := tr_hom_injective he
    subst u
    exact hu
  · intro h
    exact ⟨Multiplicative.ofAdd t,h,rfl⟩

private theorem tr_image_le {H L : AddSubgroup K} :
    tr_image H ≤ tr_image L ↔ H ≤ L := by
  constructor
  · intro h t ht
    exact tr_image_mem.mp (h (tr_image_mem.mpr ht))
  · intro h g
    rintro ⟨t,ht,rfl⟩
    exact ⟨t,h ht,rfl⟩

private theorem tr_diff_class {A : GL (Fin 2) K} {a b : K}
    (ha : a ≠ 0) (h : (A : Mat K) = tr_mat a b) :
    ProjGenLinGroup.mk A = tr_hom (Multiplicative.ofAdd (b/a)) := by
  symm
  apply ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨Units.mk0 a ha, Units.ext ?_⟩
  change tr_mat 1 (b/a) * Matrix.scalar (Fin 2) a = (A : Mat K)
  rw [tr_scalar,one_mul,div_mul_cancel₀ _ ha,h]

/-- 模型中可逆性恰是 a 坐标互异，b 无额外限制。 -/
public theorem tr_invertible_iff (M : ι → Mat K) (a b : ι → K)
    (hm : ∀ i, M i = tr_mat (a i) (b i)) :
    (∀ i j, i ≠ j → (M i-M j).det ≠ 0) ↔ Injective a := by
  constructor
  · intro h i j e
    by_contra hn
    have hh := h i j hn
    rw [hm,hm,tr_sub,tr_det,e,sub_self,zero_mul] at hh
    exact hh rfl
  · intro h i j e
    rw [hm,hm,tr_sub,tr_det]
    exact mul_ne_zero (sub_ne_zero.mpr fun hh => e (h hh))
      (sub_ne_zero.mpr fun hh => e (h hh))

/-- 整个实际差矩阵生成群等于所有斜率的加法生成群的射影像。 -/
public theorem tr_group_eq (M : ι → Mat K)
    (h : ∀ i j, i ≠ j → (M i-M j).det ≠ 0) (a b : ι → K)
    (hm : ∀ i, M i = tr_mat (a i) (b i)) :
    sk_group M h = tr_image (AddSubgroup.closure (tr_slopes a b)) := by
  have hi := (tr_invertible_iff M a b hm).mp h
  have hc (i j : ι) (e : i ≠ j) :
      ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero (M i-M j) (h i j e)) =
        tr_hom (Multiplicative.ofAdd ((b i-b j)/(a i-a j))) := by
    apply tr_diff_class (sub_ne_zero.mpr fun hh => e (hi hh))
    change M i-M j = _
    rw [hm,hm,tr_sub]
  rw [sk_group,tr_image,AddSubgroup.toSubgroup_closure, MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨i,j,e,rfl⟩
    exact ⟨Multiplicative.ofAdd ((b i-b j)/(a i-a j)),⟨i,j,e,rfl⟩,(hc i j e).symm⟩
  · rintro ⟨t,⟨i,j,e,ht⟩,rfl⟩
    refine ⟨i,j,e,?_⟩
    rw [hc _ _ e]
    exact congrArg tr_hom ht

/-- 给定平移群 H，恰由斜率生成 H 时实现整个 H。 -/
public theorem tr_exact_realization (M : ι → Mat K)
    (h : ∀ i j, i ≠ j → (M i-M j).det ≠ 0) (a b : ι → K)
    (hm : ∀ i, M i = tr_mat (a i) (b i)) (H : AddSubgroup K) :
    sk_group M h = tr_image H ↔ AddSubgroup.closure (tr_slopes a b) = H := by
  rw [tr_group_eq M h a b hm,le_antisymm_iff,le_antisymm_iff,tr_image_le,tr_image_le]

/-- 反向也不假设矩阵已是三角形：差矩阵群落在 H 时，
由与零锚点的差的射影类恢复每个矩阵的真实标量倍平移形。
再用斜率条件得到充分性。 -/
public theorem tr_containment_iff (M : ι → Mat K)
    (h : ∀ i j, i ≠ j → (M i-M j).det ≠ 0) (i₀ : ι) (h₀ : M i₀ = 0)
    (H : AddSubgroup K) :
    sk_group M h ≤ tr_image H ↔ ∃ a b : ι → K,
      (∀ i, M i = tr_mat (a i) (b i)) ∧ Injective a ∧ tr_slopes a b ⊆ H := by
  constructor
  · intro hg
    have hrepr (i : ι) : ∃ a b : K, M i = tr_mat a b := by
      by_cases e : i = i₀
      · exact ⟨0,0,by rw [e,h₀]; ext r s; fin_cases r <;> fin_cases s <;> simp [tr_mat]⟩
      let A := GeneralLinearGroup.mkOfDetNeZero (M i-M i₀) (h i i₀ e)
      have hA : ProjGenLinGroup.mk A ∈ sk_group M h :=
        Subgroup.subset_closure ⟨i,i₀,e,rfl⟩
      obtain ⟨t,ht,he⟩ := hg hA
      obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
      have he' := congrArg (fun g : GL (Fin 2) K => (g : Mat K)) hu
      change tr_mat 1 t.toAdd * Matrix.scalar (Fin 2) (u:K) = M i-M i₀ at he'
      rw [h₀,sub_zero,tr_scalar,one_mul] at he'
      exact ⟨u,t.toAdd*u,he'.symm⟩
    choose a b hab using hrepr
    have hI := (tr_invertible_iff M a b hab).mp h
    rw [tr_group_eq M h a b hab,tr_image_le] at hg
    exact ⟨a,b,hab,hI,AddSubgroup.subset_closure.trans hg⟩
  · rintro ⟨a,b,hm,_,hs⟩
    rw [tr_group_eq M h a b hm,tr_image_le]
    exact (AddSubgroup.closure_le H).mpr hs

section Candidates

variable (a b : ι → K) (H : AddSubgroup K)
  (i₀ i₁ : ι) (hI : Injective a)
  (ha₀ : a i₀ = 0) (hb₀ : b i₀ = 0) (ha₁ : a i₁ = 1) (hb₁ : b i₁ = 0)
  (hS : tr_slopes a b ⊆ H)

include hS in
private theorem tr_slope_mem (i j : ι) (e : i ≠ j) :
    (b i-b j)/(a i-a j) ∈ H := hS ⟨i,j,e,rfl⟩

include i₀ i₁ hI ha₀ hb₀ ha₁ hb₁ hS in
/-- 非轴点由其与 0、1 的两个非零不同斜率 u、v 唯一恢复。 -/
public theorem tr_nonaxis (i : ι) (hi : b i ≠ 0) :
    ∃ u ∈ H, ∃ v ∈ H, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
      a i = v/(v-u) ∧ b i = u*v/(v-u) := by
  have e₀ : i ≠ i₀ := fun e => hi (e.symm ▸ hb₀)
  have e₁ : i ≠ i₁ := fun e => hi (e.symm ▸ hb₁)
  have ha : a i ≠ 0 := fun e => e₀ (hI (e.trans ha₀.symm))
  have hb : a i-1 ≠ 0 := sub_ne_zero.mpr fun e => e₁ (hI (e.trans ha₁.symm))
  let u := b i/a i
  let v := b i/(a i-1)
  have hu : u ∈ H := by
    simpa only [hb₀,ha₀,sub_zero] using tr_slope_mem a b H hS i i₀ e₀
  have hv : v ∈ H := by
    simpa only [hb₁,ha₁,sub_zero] using tr_slope_mem a b H hS i i₁ e₁
  have huv : u ≠ v := by
    intro e
    change b i/a i = b i/(a i-1) at e
    rw [div_eq_div_iff ha hb] at e
    apply hi
    linear_combination -e
  refine ⟨u,hu,v,hv,div_ne_zero hi ha,div_ne_zero hi hb,huv, ?_, ?_⟩
  · rw [eq_div_iff (sub_ne_zero.mpr huv.symm)]
    dsimp [u,v]; field_simp; ring
  · rw [eq_div_iff (sub_ne_zero.mpr huv.symm)]
    dsimp [u,v]; field_simp; ring

include hI hS in
/-- 固定一个非轴锚点 (A,B) 后，轴点由唯一斜率 w=B/(A−a) 恢复。 -/
public theorem tr_axis (k i : ι) (hk : b k ≠ 0) (hi : b i = 0) :
    ∃ w ∈ H, w ≠ 0 ∧ a i = a k-b k/w := by
  have e : k ≠ i := fun e => hk (e.symm ▸ hi)
  have hd : a k-a i ≠ 0 := sub_ne_zero.mpr fun h => e (hI h)
  let w := b k/(a k-a i)
  have hw : w ∈ H := by
    simpa only [hi,sub_zero] using tr_slope_mem a b H hS k i e
  refine ⟨w,hw,div_ne_zero hk hd,?_⟩
  dsimp [w]
  field_simp
  ring

/-- 有限图的顶点就是这些候选坐标；允许边由原斜率条件决定。 -/
@[expose] public def tr_candidates (H : AddSubgroup K) (A B : K) : Set (K × K) :=
  ((fun p : K × K => (p.2/(p.2-p.1), p.1*p.2/(p.2-p.1))) ''
    {p | p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2}) ∪
  ((fun w : K => (A-B/w,0)) '' {w | w ∈ H ∧ w ≠ 0})

public theorem tr_candidates_finite (hf : (H : Set K).Finite) (A B : K) :
    (tr_candidates H A B).Finite := by
  unfold tr_candidates
  apply Set.Finite.union
  · have hz : {p : K × K | p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2}.Finite :=
      (hf.prod hf).subset (fun _ hp => ⟨hp.1,hp.2.1⟩)
    exact hz.image _
  · have hz : {w : K | w ∈ H ∧ w ≠ 0}.Finite := hf.subset (fun _ hw => hw.1)
    exact hz.image _

include i₀ i₁ hI ha₀ hb₀ ha₁ hb₁ hS in
public theorem tr_candidates_complete (k : ι) (hk : b k ≠ 0) :
    ∀ i, (a i,b i) ∈ tr_candidates H (a k) (b k) := by
  intro i
  by_cases hi : b i = 0
  · obtain ⟨w,hw,hwn,ha⟩ := tr_axis a b H hI hS k i hk hi
    exact Or.inr ⟨w,⟨hw,hwn⟩,Prod.ext ha.symm hi.symm⟩
  · obtain ⟨u,hu,v,hv,hun,hvn,huv,ha,hb⟩ :=
      tr_nonaxis a b H i₀ i₁ hI ha₀ hb₀ ha₁ hb₁ hS i hi
    exact Or.inl ⟨(u,v),⟨hu,hv,hun,hvn,huv⟩,Prod.ext ha.symm hb.symm⟩

end Candidates

section PrimeField

variable (a b : ι → K) (F : Subfield K)
  (i₀ i₁ : ι) (hI : Injective a)
  (ha₀ : a i₀ = 0) (hb₀ : b i₀ = 0) (ha₁ : a i₁ = 1) (hb₁ : b i₁ = 0)

include i₀ i₁ hI ha₀ hb₀ ha₁ hb₁ in
/-- 斜率在子域且有非轴锚点时，全部坐标已在该子域。 -/
public theorem tr_subfield_coords (hS : tr_slopes a b ⊆ F.toAddSubgroup)
    (k : ι) (hk : b k ≠ 0) : ∀ i, a i ∈ F ∧ b i ∈ F := by
  have nonaxis (i : ι) (h : b i ≠ 0) : a i ∈ F ∧ b i ∈ F := by
    obtain ⟨u,hu,v,hv,_,_,_,ha,hb⟩ :=
      tr_nonaxis a b F.toAddSubgroup i₀ i₁ hI ha₀ hb₀ ha₁ hb₁ hS i h
    exact ⟨ha ▸ F.div_mem hv (F.sub_mem hv hu),
      hb ▸ F.div_mem (F.mul_mem hu hv) (F.sub_mem hv hu)⟩
  intro i
  by_cases hi : b i = 0
  · obtain ⟨w,hw,_,ha⟩ := tr_axis a b F.toAddSubgroup hI hS k i hk hi
    have h := nonaxis k hk
    exact ⟨ha ▸ F.sub_mem h.1 (F.div_mem h.2 hw),hi.symm ▸ F.zero_mem⟩
  · exact nonaxis i hi

private theorem tr_subfield_slopes (h : ∀ i, a i ∈ F ∧ b i ∈ F) :
    tr_slopes a b ⊆ F.toAddSubgroup := by
  rintro _ ⟨i,j,_,rfl⟩
  exact F.div_mem (F.sub_mem (h i).2 (h j).2) (F.sub_mem (h i).1 (h j).1)

include i₀ hI ha₀ hb₀ in
/-- 素数阶子域的任意非零斜率生成整个加法群。 -/
private theorem tr_prime_generate (hp : (Nat.card F).Prime)
    (hS : tr_slopes a b ⊆ F.toAddSubgroup) (k : ι) (hk : b k ≠ 0) :
    AddSubgroup.closure (tr_slopes a b) = F.toAddSubgroup := by
  let L := AddSubgroup.closure (tr_slopes a b)
  have hl : L ≤ F.toAddSubgroup := (AddSubgroup.closure_le _).mpr hS
  let T := L.comap F.subtype.toAddMonoidHom
  have e : k ≠ i₀ := fun e => hk (e.symm ▸ hb₀)
  have ha : a k ≠ 0 := fun h => e (hI (h.trans ha₀.symm))
  have hmem : b k/a k ∈ L := AddSubgroup.subset_closure
    ⟨k,i₀,e,by rw [hb₀,ha₀,sub_zero,sub_zero]⟩
  let u : F := ⟨b k/a k,hl hmem⟩
  have hu : u ∈ T := hmem
  have hT : T ≠ ⊥ := by
    intro h
    have hz : u = 0 := AddSubgroup.mem_bot.mp (h ▸ hu)
    exact div_ne_zero hk ha (congrArg Subtype.val hz)
  let : Fact (Nat.card F).Prime := ⟨hp⟩
  have ht := T.eq_bot_or_eq_top_of_prime_card.resolve_left hT
  exact le_antisymm hl (fun x hx => show (⟨x,hx⟩ : F) ∈ T from by rw [ht]; trivial)

include i₀ i₁ hI ha₀ hb₀ ha₁ hb₁ in
/-- 素数阶子域的精确实现判据：全坐标都在该子域且至少一个非轴点。 -/
public theorem tr_prime_field (hp : (Nat.card F).Prime) :
    AddSubgroup.closure (tr_slopes a b) = F.toAddSubgroup ↔
      (∀ i, a i ∈ F ∧ b i ∈ F) ∧ ∃ k, b k ≠ 0 := by
  constructor
  · intro h
    have hS : tr_slopes a b ⊆ F.toAddSubgroup := h ▸ AddSubgroup.subset_closure
    have hn : ∃ k, b k ≠ 0 := by
      by_contra! hh
      have hL : AddSubgroup.closure (tr_slopes a b) ≤ ⊥ := (AddSubgroup.closure_le _).mpr (by
        rintro _ ⟨i,j,_,rfl⟩
        simp [hh i,hh j])
      rw [h] at hL
      exact one_ne_zero (AddSubgroup.mem_bot.mp (hL F.one_mem))
    obtain ⟨k,hk⟩ := hn
    exact ⟨tr_subfield_coords a b F i₀ i₁ hI ha₀ hb₀ ha₁ hb₁ hS k hk, k,hk⟩
  · rintro ⟨h,k,hk⟩
    exact tr_prime_generate a b F i₀ hI ha₀ hb₀ hp (tr_subfield_slopes a b F h) k hk

include i₀ i₁ hI ha₀ hb₀ ha₁ hb₁ in
/-- 有限标签数至多为素数域的基数；二元子域甚至不能非平凡实现。 -/
public theorem tr_prime_bound (hp : (Nat.card F).Prime)
    (h : AddSubgroup.closure (tr_slopes a b) = F.toAddSubgroup) :
    Nat.card ι ≤ Nat.card F ∧ Nat.card F ≠ 2 := by
  obtain ⟨hc,k,hk⟩ := (tr_prime_field a b F i₀ i₁ hI ha₀ hb₀ ha₁ hb₁ hp).mp h
  let : Finite F := Nat.finite_of_card_ne_zero hp.ne_zero
  refine ⟨Nat.card_le_card_of_injective (fun i => (⟨a i,(hc i).1⟩ : F))
    (fun _ _ e => hI (congrArg Subtype.val e)), ?_⟩
  intro h2
  have hS : tr_slopes a b ⊆ F.toAddSubgroup := h ▸ AddSubgroup.subset_closure
  obtain ⟨u,hu,v,hv,hun,hvn,huv,_,_⟩ :=
    tr_nonaxis a b F.toAddSubgroup i₀ i₁ hI ha₀ hb₀ ha₁ hb₁ hS k hk
  obtain ⟨w,_,hw⟩ := (Nat.card_eq_two_iff' (0:F)).mp h2
  have e₁ : (⟨u,hu⟩ : F) = w := hw _ (fun e => hun (congrArg Subtype.val e))
  have e₂ : (⟨v,hv⟩ : F) = w := hw _ (fun e => hvn (congrArg Subtype.val e))
  exact huv (congrArg Subtype.val (e₁.trans e₂.symm))

end PrimeField

/-- 任意非零平方零矩阵都有由 (Jv,v) 构成的实际可逆基变换，
故标准 Jordan 块并非对平移群的一项额外限制。 -/
public theorem tr_jordan (J : Mat K) (hn : J ≠ 0) (hs : J*J = 0) :
    ∃ P : GL (Fin 2) K, J*(P:Mat K) = (P:Mat K)*tr_mat 0 1 := by
  have h₀₀ := congrArg (fun A : Mat K => A 0 0) hs
  have h₁₀ := congrArg (fun A : Mat K => A 1 0) hs
  have h₀₁ := congrArg (fun A : Mat K => A 0 1) hs
  have h₁₁ := congrArg (fun A : Mat K => A 1 1) hs
  simp [Matrix.mul_apply,Fin.sum_univ_two] at h₀₀ h₁₀ h₀₁ h₁₁
  by_cases h : J 1 0 ≠ 0
  · let P : Mat K := !![J 0 0,1;J 1 0,0]
    have hp : P.det ≠ 0 := by simp [P,Matrix.det_fin_two_of,h]
    refine ⟨GeneralLinearGroup.mkOfDetNeZero P hp,?_⟩
    change J*P = P*tr_mat 0 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P,tr_mat,Matrix.mul_apply,Fin.sum_univ_two,h₀₀,h₁₀]
  · have h' : J 0 1 ≠ 0 := by
      intro hh
      push Not at h
      have j₀ : J 0 0 = 0 := by
        simpa [h,hh] using h₀₀
      have j₁ : J 1 1 = 0 := by
        simpa [h,hh] using h₁₁
      apply hn
      ext i j; fin_cases i <;> fin_cases j <;> simp [h,hh,j₀,j₁]
    let P : Mat K := !![J 0 1,0;J 1 1,1]
    have hp : P.det ≠ 0 := by simp [P,Matrix.det_fin_two_of,h']
    refine ⟨GeneralLinearGroup.mkOfDetNeZero P hp,?_⟩
    change J*P = P*tr_mat 0 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P,tr_mat,Matrix.mul_apply,Fin.sum_univ_two,h₀₁,h₁₁]

/-- 同一基变换同时化简整个 aI+bJ 家族，不需要逐项选择基。 -/
public theorem tr_jordan_family (J : Mat K) (hn : J ≠ 0) (hs : J*J = 0) :
    ∃ P : GL (Fin 2) K, ∀ a b : K,
      a • (1 : Mat K)+b • J = (P:Mat K)*tr_mat a b*(↑P⁻¹ : Mat K) := by
  obtain ⟨P,hP⟩ := tr_jordan J hn hs
  have he (a b : K) : tr_mat a b = a • (1 : Mat K)+b • tr_mat 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [tr_mat]
  refine ⟨P,fun a b => ?_⟩
  have hh : (a • (1 : Mat K)+b • J)*(P:Mat K) = (P:Mat K)*tr_mat a b := by
    rw [he a b]
    simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,hP]
  rw [← hh,Matrix.mul_assoc]
  simp

/-- 有限候选图上的团刻画：包含归一化锚点及非轴锚点的顶点集，
其全部差矩阵实现 H，当且仅当属于候选集、任意两点满足斜率边且斜率生成 H。 -/
public theorem tr_clique_realization (H : AddSubgroup K) (S : Set (K × K))
    (A B : K) (hb : B ≠ 0) (h₀ : (0,0) ∈ S) (h₁ : (1,0) ∈ S) (hA : (A,B) ∈ S) :
    (∃ h : ∀ p q : S, p ≠ q →
        (tr_mat p.val.1 p.val.2-tr_mat q.val.1 q.val.2).det ≠ 0,
      sk_group (fun p : S => tr_mat p.val.1 p.val.2) h = tr_image H) ↔
    S ⊆ tr_candidates H A B ∧
      S.Pairwise (fun p q => p.1 ≠ q.1 ∧ (p.2-q.2)/(p.1-q.1) ∈ H) ∧
      AddSubgroup.closure (tr_slopes (fun p : S => p.val.1) (fun p : S => p.val.2)) = H := by
  let a : S → K := fun p => p.val.1
  let b : S → K := fun p => p.val.2
  let M : S → Mat K := fun p => tr_mat (a p) (b p)
  have hm : ∀ p, M p = tr_mat (a p) (b p) := fun _ => rfl
  let i₀ : S := ⟨(0,0),h₀⟩
  let i₁ : S := ⟨(1,0),h₁⟩
  let k : S := ⟨(A,B),hA⟩
  constructor
  · rintro ⟨h,hg⟩
    have hI := (tr_invertible_iff M a b hm).mp h
    have hc := (tr_exact_realization M h a b hm H).mp hg
    have hS : tr_slopes a b ⊆ H := hc ▸ AddSubgroup.subset_closure
    have hcomp := tr_candidates_complete a b H i₀ i₁ hI rfl rfl rfl rfl hS k hb
    refine ⟨fun p hp => hcomp ⟨p,hp⟩, ?_, hc⟩
    intro p hp q hq e
    have e' : (⟨p,hp⟩ : S) ≠ ⟨q,hq⟩ := fun h => e (congrArg Subtype.val h)
    exact ⟨fun h => e' (hI h),hS ⟨⟨p,hp⟩,⟨q,hq⟩,e',rfl⟩⟩
  · rintro ⟨_,he,hc⟩
    have hI : Injective a := by
      intro p q h
      by_contra! e
      exact (he p.property q.property (fun h => e (Subtype.ext h))).1 h
    let h := (tr_invertible_iff M a b hm).mpr hI
    exact ⟨h,(tr_exact_realization M h a b hm H).mpr hc⟩

end Sk
