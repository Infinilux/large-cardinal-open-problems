module
public import DependenceFiniteCompleteness
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.Sum.Order
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Order.Birkhoff
@[expose] public section

/-! # 精确 Kripke 团队完备性判据
偏序的全部上闭集构成普通核心，团队允许任意世界子集而不限于上闭集。 -/
namespace DependenceRepresentation
variable {W Z : Type} [PartialOrder W] [PartialOrder Z]

abbrev Up (W : Type) [LE W] := (UpperSet W)ᵒᵈ

def up_imp (a b : Up W) : Up W :=
  ⟨{x | ∀ y,x≤y → y∈a.carrier → y∈b.carrier},
    by intro x y h hx z hz; exact hx z (h.trans hz)⟩

instance : HeytingAlgebra (Up W) := HeytingAlgebra.ofHImp up_imp (by
  intro a b c
  constructor
  · intro h x hx
    change x∈a.carrier ∧ x∈b.carrier at hx
    exact h hx.1 x le_rfl hx.2
  · intro h x hx y hxy hy
    exact h ⟨a.upper' hxy hx,hy⟩)

def upclose (s : Set W) : Up W :=
  ⟨{y | ∃ x∈s,x≤y},by rintro y z h ⟨x,hx,k⟩; exact ⟨x,hx,k.trans h⟩⟩

theorem subset_close (s : Set W) : s⊆(upclose s).carrier := fun x h => ⟨x,h,le_rfl⟩

theorem close_le (s : Set W) (a : Up W) : upclose s≤a ↔ s⊆a.carrier :=
  ⟨fun h _ hx => h (subset_close s hx),fun h _ ⟨_,hx,k⟩ => a.upper' k (h hx)⟩

theorem close_up (a : Up W) : upclose a.carrier=a := by
  apply le_antisymm
  · exact (close_le _ _).mpr Set.Subset.rfl
  · exact subset_close _

theorem close_union (s t : Set W) : upclose (s∪t)=upclose s⊔upclose t := by
  apply UpperSet.ext; ext x
  change (∃ y,y∈s∪t ∧ y≤x) ↔ (∃ y∈s,y≤x) ∨ (∃ y∈t,y≤x)
  grind

def supports (v : Nat→Up W) : DepF → Set W → Prop
  | .var n,s => s⊆(v n).carrier
  | .bot,s => s=∅
  | .top,_ => True
  | .inf a b,s => supports v a s ∧ supports v b s
  | .disj a b,s => supports v a s ∨ supports v b s
  | .ten a b,s => ∃ t u : Set W,t∪u=s ∧ supports v a t ∧ supports v b u
  | .imp a b,s => ∀ t⊆(upclose s).carrier,supports v a t → supports v b t

/-- 上闭集核心的规范依赖代数恰给出真正的 Kripke 团队支持关系。 -/
theorem team_eval (v : Nat→Up W) (p : DepF) (s : Set W) :
    supports v p s ↔ upclose s ∈ (p.eval (canonical (Up W)).toMinimalAlg v).val := by
  induction p generalizing s with
  | var n =>
    change s⊆(v n).carrier ↔ upclose s ∈ (principal (v n)).val
    rw [principal_mem,close_le]
  | bot =>
    change (s=∅) ↔ upclose s ∈ (principal ⊥).val
    rw [principal_mem,close_le]
    exact ⟨fun h => h ▸ Set.empty_subset _,fun h => Set.eq_empty_iff_forall_notMem.mpr fun x hx => h hx⟩
  | top =>
    change True ↔ upclose s ∈ (principal ⊤).val
    simp [principal_mem]
  | inf a b h k =>
    change (supports v a s ∧ supports v b s) ↔ _ ∧ _
    exact and_congr (h s) (k s)
  | disj a b h k =>
    change (supports v a s ∨ supports v b s) ↔ _ ∨ _
    exact or_congr (h s) (k s)
  | ten a b h k =>
    let A := a.eval (canonical (Up W)).toMinimalAlg v
    let B := b.eval (canonical (Up W)).toMinimalAlg v
    change (∃ t u : Set W,t∪u=s ∧ supports v a t ∧ supports v b u) ↔
      ∃ x∈A.val,∃ y∈B.val,upclose s≤x⊔y
    constructor
    · rintro ⟨t,u,rfl,ht,hu⟩
      exact ⟨upclose t,(h t).mp ht,upclose u,(k u).mp hu,by rw [close_union]⟩
    · rintro ⟨x,hx,y,hy,hs⟩
      refine ⟨s∩x.carrier,s∩y.carrier,?_,(h _).mpr (fg_lower A ?_ hx),(k _).mpr (fg_lower B ?_ hy)⟩
      · have t := (close_le _ _).mp hs
        ext z
        change (z∈s ∧ z∈x.carrier) ∨ (z∈s ∧ z∈y.carrier) ↔ z∈s
        exact ⟨fun h => h.elim And.left And.left,fun h => (t h).elim (fun e => .inl ⟨h,e⟩) (fun e => .inr ⟨h,e⟩)⟩
      · exact (close_le _ _).mpr Set.inter_subset_right
      · exact (close_le _ _).mpr Set.inter_subset_right
  | imp a b h k =>
    let A := a.eval (canonical (Up W)).toMinimalAlg v
    let B := b.eval (canonical (Up W)).toMinimalAlg v
    change (∀ t⊆(upclose s).carrier,supports v a t → supports v b t) ↔
      ∀ x∈A.val,upclose s⊓x∈B.val
    constructor
    · intro H x hx
      let y := upclose s⊓x
      have hy : y∈A.val := fg_lower A inf_le_right hx
      have he := (h y.carrier).mpr (by rw [close_up]; exact hy)
      have he' := (k y.carrier).mp (H y.carrier inf_le_left he)
      rwa [close_up] at he'
    · intro H t ht ha
      have hy := H (upclose t) ((h t).mp ha)
      have e : upclose t≤upclose s := (close_le _ _).mpr ht
      rw [inf_eq_right.mpr e] at hy
      exact (k t).mpr hy

/-- 标准公式平坦：一支团队支持标准公式 iff 其中每个世界普通强迫该公式。 -/
theorem flat (v : Nat→Up W) (p : StdF) (s : Set W) :
    supports v p.dep s ↔ s⊆(p.eval v).carrier := by
  rw [team_eval,std_core]
  change upclose s∈(principal (p.eval v)).val ↔ _
  rw [principal_mem,close_le]

/-- 同一套已证明的标准解析亦是实际团队语义的析取范式。 -/
theorem team_res (v : Nat→Up W) (p : DepF) (s : Set W) :
    supports v p s ↔ ∃ q∈res p,supports v q.dep s := by
  rw [team_eval,res_eval]
  change upclose s∈(join (((res p).map (StdF.eval v)).map principal)).val ↔ _
  rw [join_principal _ (by simpa using res_ne_all p)]
  change upclose s∈down ((res p).map (StdF.eval v)) ↔ _
  simp only [down,Set.mem_ofPred_eq,List.mem_map,flat]
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,h⟩
    exact ⟨q,hq,(close_le _ _).mp h⟩
  · rintro ⟨q,hq,h⟩
    exact ⟨q.eval v,⟨q,hq,rfl⟩,(close_le _ _).mpr h⟩


-- 普通逐点直觉主义强迫，蕴涵检查全部可达的更大世界。
def force (v : Nat→Up W) : StdF→W→Prop
  | .var n,x => x∈(v n).carrier
  | .bot,_ => False
  | .top,_ => True
  | .inf a b,x => force v a x ∧ force v b x
  | .sup a b,x => force v a x ∨ force v b x
  | .imp a b,x => ∀ y,x≤y → force v a y → force v b y

theorem force_eval (v : Nat→Up W) (p : StdF) (x : W) :
    force v p x ↔ x∈(p.eval v).carrier := by
  induction p generalizing x with
  | var | bot | top => rfl
  | inf a b h k => exact and_congr (h x) (k x)
  | sup a b h k => exact or_congr (h x) (k x)
  | imp a b h k =>
    change (∀ y,x≤y → force v a y → force v b y) ↔
      ∀ y,x≤y → y∈(a.eval v).carrier → y∈(b.eval v).carrier
    simp only [h,k]

theorem flat_force (v : Nat→Up W) (p : StdF) (s : Set W) :
    supports v p.dep s ↔ ∀ x∈s,force v p x := by
  rw [flat]; simp only [force_eval]; rfl

def k_models (Λ : Set StdF) (W : Type) [PartialOrder W] : Prop :=
  ∀ p∈Λ,∀ v : Nat→Up W,∀ x,force v p x

def t_models (Λ : Set StdF) (W : Type) [PartialOrder W] : Prop :=
  ∀ p∈Λ,∀ v : Nat→Up W,∀ s,supports v p.dep s

theorem frame_models_iff (Λ : Set StdF) : t_models Λ W ↔ k_models Λ W := by
  constructor
  · intro h p hp v x; exact (flat_force v p {x}).mp (h p hp v {x}) x (by simp)
  · intro h p hp v s; exact (flat_force v p s).mpr (fun x _ => h p hp v x)

theorem up_models_iff (Λ : Set StdF) : k_models Λ W ↔ models Λ (Up W) := by
  simp only [k_models,models,force_eval]
  refine ⟨fun h p hp v => ?_,fun h p hp v x => ?_⟩
  · apply top_unique; intro x _; exact h p hp v x
  · rw [h p hp v]; trivial

-- 不交并的赋值可自由拼接，普通逐点强迫在分量内不变。
def left_val (v : Nat→Up (W⊕Z)) (n : Nat) : Up W :=
  ⟨{x | Sum.inl x∈(v n).carrier},by intro x y h hx; exact (v n).upper' (Sum.inl_le_inl_iff.mpr h) hx⟩
def right_val (v : Nat→Up (W⊕Z)) (n : Nat) : Up Z :=
  ⟨{x | Sum.inr x∈(v n).carrier},by intro x y h hx; exact (v n).upper' (Sum.inr_le_inr_iff.mpr h) hx⟩
def merge_val (v : Nat→Up W) (w : Nat→Up Z) (n : Nat) : Up (W⊕Z) :=
  ⟨{z | Sum.elim (fun x => x∈(v n).carrier) (fun y => y∈(w n).carrier) z},by
    intro x y h hx
    cases h with
    | inl h => exact (v n).upper' h hx
    | inr h => exact (w n).upper' h hx⟩

theorem left_force (v : Nat→Up (W⊕Z)) (p : StdF) (x : W) :
    force v p (.inl x) ↔ force (left_val v) p x := by
  induction p generalizing x with
  | var | bot | top => rfl
  | inf a b h k => exact and_congr (h x) (k x)
  | sup a b h k => exact or_congr (h x) (k x)
  | imp a b h k => simp [force,Sum.forall,h,k]

theorem right_force (v : Nat→Up (W⊕Z)) (p : StdF) (x : Z) :
    force v p (.inr x) ↔ force (right_val v) p x := by
  induction p generalizing x with
  | var | bot | top => rfl
  | inf a b h k => exact and_congr (h x) (k x)
  | sup a b h k => exact or_congr (h x) (k x)
  | imp a b h k => simp [force,Sum.forall,h,k]

theorem left_merge (v : Nat→Up W) (w : Nat→Up Z) : left_val (merge_val v w)=v := by
  funext n; apply UpperSet.ext; rfl
theorem right_merge (v : Nat→Up W) (w : Nat→Up Z) : right_val (merge_val v w)=w := by
  funext n; apply UpperSet.ext; rfl

theorem models_sum (Λ : Set StdF) (h : k_models Λ W) (k : k_models Λ Z) :
    k_models Λ (W⊕Z) := by
  intro p hp v x
  cases x with
  | inl x => exact (left_force v p x).mpr (h p hp (left_val v) x)
  | inr x => exact (right_force v p x).mpr (k p hp (right_val v) x)

structure KFrame where
  W : Type
  [order : PartialOrder W]
  [ne : Nonempty W]
attribute [instance] KFrame.order KFrame.ne

def k_valid (b : Bool) (Λ : Set StdF) (p : StdF) : Prop :=
  ∀ M : KFrame,(b=true → Finite M.W) → k_models Λ M.W → ∀ (v : Nat→Up M.W) (x : M.W),force v p x

def t_valid (b : Bool) (Λ : Set StdF) (p : DepF) : Prop :=
  ∀ M : KFrame,(b=true → Finite M.W) → t_models Λ M.W → ∀ (v : Nat→Up M.W) (s : Set M.W),supports v p s

/-- 有限个可各自反驳的标准公式，在一个实际不交并框架的同一赋值下各有反例世界。
非空列表保证不额外假设公理集存在 Kripke 模型。 -/
theorem refute_frames (b : Bool) (Λ : Set StdF) (l : List StdF) (hn : l≠[])
    (h : ∀ p∈l,¬k_valid b Λ p) :
    ∃ M : KFrame,(b=true → Finite M.W) ∧ k_models Λ M.W ∧
      ∃ v : Nat→Up M.W,∀ p∈l,∃ x,¬force v p x := by
  classical
  induction l with
  | nil => contradiction
  | cons p l ih =>
    have e := h p (by simp)
    unfold k_valid at e; push Not at e
    obtain ⟨A,ha,ma,v,x,hx⟩ := e
    by_cases hl : l=[]
    · subst l; exact ⟨A,ha,ma,v,by simpa using Exists.intro x hx⟩
    · obtain ⟨B,hb,mb,w,hw⟩ := ih hl (fun q hq => h q (by simp [hq]))
      refine ⟨⟨A.W⊕B.W⟩,?_,models_sum Λ ma mb,merge_val v w,?_⟩
      · intro z; let := ha z; let := hb z; infer_instance
      · intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · refine ⟨.inl x,fun h' => hx ?_⟩
          simpa only [left_force,left_merge] using h'
        · obtain ⟨y,hy⟩ := hw q hq
          refine ⟨.inr y,fun h' => hy ?_⟩
          simpa only [right_force,right_merge] using h'

/-- 团队有效性恰为某个标准解析在同一类普通框架上有效。 -/
theorem team_valid_iff (b : Bool) (Λ : Set StdF) (p : DepF) :
    t_valid b Λ p ↔ ∃ q∈res p,k_valid b Λ q := by
  classical
  constructor
  · intro h; by_contra e
    push Not at e
    obtain ⟨M,hm,m,v,k⟩ := refute_frames b Λ (res p) (res_ne_all p) e
    obtain ⟨q,hq,h'⟩ := (team_res v p Set.univ).mp (h M hm ((frame_models_iff Λ).mpr m) v Set.univ)
    obtain ⟨x,hx⟩ := k q hq
    exact hx ((flat_force v q Set.univ).mp h' x (by simp))
  · rintro ⟨q,hq,h⟩ M hm m v s
    apply (team_res v p s).mpr
    exact ⟨q,hq,(flat_force v q s).mpr (fun x _ => h M hm ((frame_models_iff Λ).mp m) v x)⟩

theorem std_team_valid (b : Bool) (Λ : Set StdF) (p : StdF) :
    t_valid b Λ p.dep ↔ k_valid b Λ p := by
  constructor
  · intro h M hm m v x
    exact (flat_force v p {x}).mp (h M hm ((frame_models_iff Λ).mpr m) v {x}) x (by simp)
  · intro h M hm m v s
    exact (flat_force v p s).mpr (fun x _ => h M hm ((frame_models_iff Λ).mp m) v x)

/-- Quadrellaro §5：普通（或限定有限）偏序团队语义完备 iff
相应的普通 Kripke 框架语义对标准逻辑完备。 -/
theorem kripke_completeness (b : Bool) (Λ : Set StdF) :
    (∀ p : DepF,t_valid b Λ p ↔ valid false Λ p) ↔
    (∀ q : StdF,k_valid b Λ q ↔ s_valid false Λ q) := by
  constructor
  · intro h q
    have e : valid false Λ q.dep ↔ valid_core false Λ q.dep := by rw [valid_iff,valid_core_iff]
    rw [← std_team_valid b Λ q,← standard_valid false Λ q,← e]
    exact h q.dep
  · intro h p
    rw [team_valid_iff,valid_iff]
    simp only [h]


-- 有限 Birkhoff 表示：取核心的并不可约元之反序作为真正有限 Kripke 偏序。
def lower_up_iso (W : Type) [PartialOrder W] : LowerSet W ≃o Up Wᵒᵈ where
  toFun a := ⟨a.carrier,a.lower'⟩
  invFun a := ⟨a.carrier,a.upper'⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_rel_iff' := Iff.rfl

theorem eval_iso {H K : Type} [HeytingAlgebra H] [HeytingAlgebra K] (e : H≃o K)
    (v : Nat→H) (p : StdF) : e (p.eval v) = p.eval (fun n => e (v n)) := by
  induction p <;> simp [StdF.eval, *,map_himp]

theorem models_iso {H K : Type} [HeytingAlgebra H] [HeytingAlgebra K]
    (e : H≃o K) (Λ : Set StdF) (h : models Λ H) : models Λ K := by
  intro p hp v
  have k := eval_iso e (fun n => e.symm (v n)) p
  simp [h p hp] at k
  exact k.symm

theorem up_finite (W : Type) [PartialOrder W] [Finite W] : Finite (Up W) :=
  Finite.of_injective (fun a : Up W => a.carrier) (fun _ _ h => UpperSet.ext h)

/-- 普通有限偏序框架与普通有限 Heyting 代数给出相同的有效式。
单点代数无反例；其他有限代数用 Mathlib Birkhoff 表示得到真正有限偏序。 -/
theorem finite_standard_kripke (Λ : Set StdF) (p : StdF) :
    k_valid true Λ p ↔ s_valid true Λ p := by
  constructor
  · intro h M hm m v
    classical
    let := hm rfl
    let := Fintype.ofFinite M.H
    let W₀ := {a : M.H // SupIrred a}ᵒᵈ
    let E : M.H≃o Up W₀ := OrderIso.lowerSetSupIrred.trans (lower_up_iso _)
    have m' : k_models Λ W₀ := (up_models_iff Λ).mpr (models_iso E Λ m)
    have t : p.eval (fun n => E (v n)) = ⊤ := by
      apply top_unique
      intro x _
      by_cases ne : Nonempty W₀
      · let := ne
        exact (force_eval _ _ _).mp (h ⟨W₀⟩ (fun _ => inferInstance) m' (fun n => E (v n)) x)
      · exact (ne ⟨x⟩).elim
    apply E.injective
    rw [eval_iso,t,map_top]
  · intro h M hm m v x
    let := hm rfl
    have e := h ⟨Up M.W⟩ (fun _ => up_finite M.W) ((up_models_iff Λ).mp m) v
    rw [force_eval,e]; trivial

/-- 有限团队框架完备、有限依赖代数完备与标准普通逻辑 FMP 的三方判据。 -/
theorem finite_team_fmp (Λ : Set StdF) :
    (∀ p : DepF,t_valid true Λ p ↔ valid false Λ p) ↔
    (∀ q : StdF,s_valid true Λ q ↔ s_valid false Λ q) := by
  rw [kripke_completeness]
  simp only [finite_standard_kripke]

theorem finite_frame_algebra_iff (Λ : Set StdF) (p : DepF) :
    t_valid true Λ p ↔ valid_core true Λ p := by
  rw [team_valid_iff,valid_core_iff]
  simp only [finite_standard_kripke]

end DependenceRepresentation
