module
public import Mathlib.Topology.Order
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.GDelta.Basic
@[expose] public section

/-! # Words-on-Trees 的精确拓扑边界
二叉树节点以逆序的有限方向列表示，不给语义添加任何方向谓词。 -/
namespace WoTBoundary
open Set Topology
variable {A : Type}

abbrev Branch := Nat→Bool
abbrev Word (A : Type) := Nat→A
abbrev Tree (A : Type) := List Bool→A

def pref (b : Branch) : Nat→List Bool
  | 0 => []
  | n+1 => b n :: pref b n

@[simp] theorem pref_len (b : Branch) (n : Nat) : (pref b n).length=n := by
  induction n <;> simp [pref, *]

def word (t : Tree A) (b : Branch) : Word A := fun n => t (pref b n)
def all_branches (W : Set (Word A)) : Set (Tree A) := {t | ∀ b,word t b∈W}
def some_branch (W : Set (Word A)) : Set (Tree A) := {t | ∃ b,word t b∈W}
def homogeneous (w : Word A) : Tree A := fun s => w s.length

@[simp] theorem word_hom (w : Word A) (b : Branch) : word (homogeneous w) b=w := by
  funext n; simp [word,homogeneous]

variable [TopologicalSpace A]

theorem cont_homogeneous : Continuous (homogeneous : Word A→Tree A) :=
  continuous_pi fun s => continuous_apply s.length

theorem pref_open (n : Nat) (s : List Bool) : IsOpen {b : Branch | pref b n=s} := by
  induction n generalizing s with
  | zero =>
    cases s <;> simp [pref]
  | succ n ih =>
    cases s with
    | nil => simp [pref]
    | cons a l =>
      have e : {b : Branch | pref b (n+1)=a::l} =
          ((fun b : Branch => b n) ⁻¹' {a}) ∩ {b : Branch | pref b n=l} := by
        ext b; simp [pref]
      rw [e]
      exact ((isOpen_discrete _).preimage (continuous_apply n)).inter (ih l)

-- 联合连续性：固定第 n 个字母时，按实际有限方向前缀分割输入。
theorem cont_word : Continuous (fun (x : Tree A×Branch) => word x.1 x.2) := by
  apply continuous_pi
  intro n
  rw [continuous_def]
  intro U hU
  have e : (fun x : Tree A×Branch => word x.1 x.2 n) ⁻¹' U =
      ⋃ s : List Bool, (fun x : Tree A×Branch => x.1 s) ⁻¹' U ∩
        Prod.snd ⁻¹' {b : Branch | pref b n=s} := by
    ext x; simp [word]
  rw [e]
  exact isOpen_iUnion fun s => (hU.preimage ((continuous_apply s).comp continuous_fst)).inter
    ((pref_open n s).preimage continuous_snd)

omit [TopologicalSpace A] in
theorem preimage_all (W : Set (Word A)) : homogeneous ⁻¹' all_branches W = W := by
  ext w; change (∀ b : Branch,word (homogeneous w) b∈W) ↔ w∈W
  simp

omit [TopologicalSpace A] in
theorem preimage_some (W : Set (Word A)) : homogeneous ⁻¹' some_branch W = W := by
  ext w; change (∃ b : Branch,word (homogeneous w) b∈W) ↔ w∈W
  simp

omit [TopologicalSpace A] in
theorem some_compl (W : Set (Word A)) : some_branch Wᶜ = (all_branches W)ᶜ := by
  classical
  ext t; simp [some_branch,all_branches]

omit [TopologicalSpace A] in
theorem all_compl (W : Set (Word A)) : all_branches Wᶜ = (some_branch W)ᶜ := by
  ext t; simp [some_branch,all_branches]

omit [TopologicalSpace A] in
theorem all_iInter (f : Nat→Set (Word A)) : all_branches (⋂ i,f i) = ⋂ i,all_branches (f i) := by
  ext t; simp only [all_branches,mem_ofPred_eq,mem_iInter]; exact forall_comm

omit [TopologicalSpace A] in
theorem some_iUnion (f : Nat→Set (Word A)) : some_branch (⋃ i,f i) = ⋃ i,some_branch (f i) := by
  ext t; simp only [some_branch,mem_ofPred_eq,mem_iUnion]; exact exists_comm

-- 紧的方向 Cantor 空间使全分支量化保持开性；不要求字语言正则。
theorem all_open (W : Set (Word A)) (h : IsOpen W) : IsOpen (all_branches W) := by
  have e : (all_branches W)ᶜ = Prod.fst '' ((fun x : Tree A×Branch => word x.1 x.2) ⁻¹' Wᶜ) := by
    rw [← some_compl]
    ext t
    constructor
    · rintro ⟨b,hb⟩; exact ⟨(t,b),hb,rfl⟩
    · rintro ⟨⟨_,b⟩,hb,rfl⟩; exact ⟨b,hb⟩
  rw [← isClosed_compl_iff,e]
  exact isClosedMap_fst_of_compactSpace _ (h.isClosed_compl.preimage cont_word)

theorem all_open_iff (W : Set (Word A)) : IsOpen (all_branches W) ↔ IsOpen W :=
  ⟨fun h => by simpa only [preimage_all] using h.preimage cont_homogeneous,all_open W⟩

theorem some_closed_iff (W : Set (Word A)) : IsClosed (some_branch W) ↔ IsClosed W := by
  rw [← isOpen_compl_iff,← all_compl,all_open_iff,isOpen_compl_iff]

theorem all_gdelta (W : Set (Word A)) (h : IsGδ W) : IsGδ (all_branches W) := by
  obtain ⟨f,hf,rfl⟩ := h.eq_iInter_nat
  rw [all_iInter]
  exact IsGδ.iInter_of_isOpen (fun i => all_open _ (hf i))

/-- Fσ 使用其等价的补集 Gδ 定义，Δ²₀ 同时具备两个性质。 -/
def FSigma {X : Type} [TopologicalSpace X] (s : Set X) := IsGδ sᶜ

theorem some_fsigma (W : Set (Word A)) (h : FSigma W) : FSigma (some_branch W) := by
  unfold FSigma at *
  rw [← all_compl]
  exact all_gdelta _ h

/-- 原纸稿式(6)：任意字语言的二阶 Borel 配对判据。 -/
theorem paired_delta (W : Set (Word A)) :
    (IsGδ W ∧ FSigma W) ↔ (IsGδ (all_branches W) ∧ FSigma (some_branch W)) := by
  constructor
  · exact fun h => ⟨all_gdelta W h.1,some_fsigma W h.2⟩
  · rintro ⟨h,k⟩
    refine ⟨?_,?_⟩
    · simpa only [preimage_all] using h.preimage cont_homogeneous
    · unfold FSigma at *
      simpa only [preimage_compl,preimage_some] using k.preimage cont_homogeneous


abbrev Matrix := (Nat×Nat)→Bool
def row (n : Nat) : Set Matrix := {x | ∃ k,x (n,k)=true}
def rows : Set Matrix := {x | ∀ n,∃ k,x (n,k)=true}

theorem row_open (n : Nat) : IsOpen (row n) := by
  have e : row n = ⋃ k : Nat,(fun x : Matrix => x (n,k)) ⁻¹' {true} := by
    ext x; simp [row]
  rw [e]
  exact isOpen_iUnion fun k => (isOpen_discrete _).preimage (continuous_apply (n,k))

theorem row_dense (n : Nat) : Dense (row n) := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨x,hx⟩
  obtain ⟨I,hI⟩ := exists_finset_piecewise_mem_of_mem_nhds (ho.mem_nhds hx) (fun _ => true)
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  have e : (n,k)∉I := fun h => hk (Finset.mem_image_of_mem Prod.snd h)
  exact ⟨I.piecewise x (fun _ => true),hI,⟨k,by simp [Finset.piecewise,e]⟩⟩

theorem rows_eq : rows = ⋂ n,row n := by ext x; simp [rows,row]
theorem rows_gdelta : IsGδ rows := by rw [rows_eq]; exact IsGδ.iInter_of_isOpen row_open
theorem rows_dense : Dense rows := by rw [rows_eq]; exact dense_iInter_of_isOpen row_open row_dense

theorem rows_compl_dense : Dense rowsᶜ := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨x,hx⟩
  obtain ⟨I,hI⟩ := exists_finset_piecewise_mem_of_mem_nhds (ho.mem_nhds hx) (fun _ => false)
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (I.image Prod.fst)
  refine ⟨I.piecewise x (fun _ => false),hI,?_⟩
  intro h
  obtain ⟨k,hk⟩ := h n
  have e : (n,k)∉I := fun h => hn (Finset.mem_image_of_mem Prod.fst h)
  simp [Finset.piecewise,e] at hk

/-- 行行含一的矩阵集合不是 Fσ：它及其补集均稠密，若两者均 Gδ 则违反 Baire。 -/
theorem rows_not_fsigma : ¬FSigma rows := by
  intro h
  obtain ⟨x,hx,hnx⟩ := (rows_dense.inter_of_Gδ rows_gdelta h rows_compl_dense).nonempty
  exact hnx hx

-- 0 表示 #，1 表示 a，2 表示 b；义务 W=G(¬a)∨Fb。
abbrev Alphabet := Fin 3
def obligation : Set (Word Alphabet) := {w | (∀ n,w n≠1) ∨ ∃ n,w n=2}

theorem event_open (a : Alphabet) : IsOpen {w : Word Alphabet | ∃ n,w n=a} := by
  have e : {w : Word Alphabet | ∃ n,w n=a} = ⋃ n : Nat,(fun w : Word Alphabet => w n) ⁻¹' {a} := by
    ext w; simp
  rw [e]
  exact isOpen_iUnion fun n => (isOpen_discrete _).preimage (continuous_apply n)

theorem avoid_gdelta (a : Alphabet) : IsGδ {w : Word Alphabet | ∀ n,w n≠a} := by
  have e : {w : Word Alphabet | ∀ n,w n≠a} = ⋂ n : Nat,(fun w : Word Alphabet => w n) ⁻¹' ({a}ᶜ) := by
    ext w; simp
  rw [e]
  exact IsGδ.iInter_of_isOpen (fun n => (isOpen_discrete _).preimage (continuous_apply n))

theorem obligation_delta : IsGδ obligation ∧ FSigma obligation := by
  have e : obligation = {w | ∀ n,w n≠(1 : Alphabet)} ∪ {w | ∃ n,w n=2} := rfl
  have k : obligationᶜ = {w | ∃ n,w n=(1 : Alphabet)} ∩ {w | ∀ n,w n≠2} := by
    ext w; simp [obligation]
  refine ⟨?_,?_⟩
  · rw [e]; exact (avoid_gdelta 1).union (event_open 2).isGδ
  · unfold FSigma; rw [k]; exact (event_open 1).isGδ.inter (avoid_gdelta 2)

-- 第一处分叉位与离开主干后的深度；逆序节点便于直接按深度递归。
def fork : List Bool→Option (Nat×Nat)
  | [] => none
  | d::l => match fork l with
      | some (n,k) => some (n,k+1)
      | none => if d then some (l.length,0) else none

def matrix_tree (x : Matrix) (s : List Bool) : Alphabet :=
  match fork s with
  | none => 0
  | some (_,0) => 1
  | some (n,k+1) => if x (n,k) then 2 else 0

theorem cont_matrix : Continuous matrix_tree := by
  apply continuous_pi
  intro s
  cases h : fork s with
  | none => simpa [matrix_tree,h] using (continuous_const (y := (0 : Alphabet)) : Continuous (fun _ : Matrix => (0 : Alphabet)))
  | some p =>
    obtain ⟨n,k⟩ := p
    cases k with
    | zero => simpa [matrix_tree,h] using (continuous_const (y := (1 : Alphabet)) : Continuous (fun _ : Matrix => (1 : Alphabet)))
    | succ k =>
      exact (show Continuous (fun d : Bool => if d then (2 : Alphabet) else 0) from continuous_of_discreteTopology).comp
        (continuous_apply (n,k)) |> fun H => by simpa [matrix_tree,h,Function.comp_def] using H

theorem fork_none (b : Branch) (n : Nat) (h : ∀ j<n,b j=false) :
    fork (pref b n)=none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [pref,fork,ih (fun j hj => h j (by omega)),h n (by omega)]

theorem fork_later (b : Branch) (n : Nat) (h : ∀ j<n,b j=false) (k : b n=true) (m : Nat) :
    fork (pref b (n+1+m))=some (n,m) := by
  induction m with
  | zero => simp [pref,fork,fork_none b n h,k]
  | succ m ih =>
    change fork (pref b (n+1+m+1))=some (n,m+1)
    simp [pref,fork,ih]

/-- 全支语言精确拉回到行行有一，而非只得到一个硬性子集。 -/
theorem matrix_preimage : matrix_tree ⁻¹' all_branches obligation = rows := by
  classical
  ext x
  change (∀ b : Branch,(∀ n,word (matrix_tree x) b n≠1) ∨ ∃ n,word (matrix_tree x) b n=2) ↔
    ∀ n,∃ k,x (n,k)=true
  constructor
  · intro H n
    let b : Branch := fun j => decide (j=n)
    have h : ∀ j<n,b j=false := by intro j hj; simp [b,ne_of_lt hj]
    have k : b n=true := by simp [b]
    rcases H b with H|⟨m,H⟩
    · exact False.elim (H (n+1) (by simp [word,matrix_tree,fork_later b n h k 0]))
    · by_cases hm : m≤n
      · have e := fork_none b m (fun j hj => h j (hj.trans_le hm))
        simp [word,matrix_tree,e] at H
      · obtain ⟨i,rfl⟩ : ∃ i,m=n+1+i := ⟨m-(n+1),by omega⟩
        cases i with
        | zero => simp [word,matrix_tree,fork_later b n h k 0] at H
        | succ i =>
          exact ⟨i,by simpa [word,matrix_tree,fork_later b n h k (i+1)] using H⟩
  · intro H b
    by_cases e : ∃ n,b n=true
    · let n := Nat.find e
      have h : ∀ j<n,b j=false := by
        intro j hj
        have k := Nat.find_min e hj
        cases hb : b j <;> simp_all
      have k : b n=true := Nat.find_spec e
      obtain ⟨i,hi⟩ := H n
      exact .inr ⟨n+1+(i+1),by simp [word,matrix_tree,fork_later b n h k (i+1),hi]⟩
    · left
      push Not at e
      intro n
      simp [word,matrix_tree,fork_none b n (fun j _ => by simpa using e j)]

theorem obligation_not_fsigma : ¬FSigma (all_branches obligation) := by
  intro h
  unfold FSigma at h
  have e := h.preimage cont_matrix
  rw [preimage_compl,matrix_preimage] at e
  exact rows_not_fsigma e


-- 正则性不作为假设：三状态弱 Büchi 自动机识别上述具体义务语言。
-- 状态0未遇 a 或 b，状态1遇 a 而未遇 b，状态2已遇 b。接受状态为0与2。
def delta (q a : Fin 3) : Fin 3 :=
  if q=2 ∨ a=2 then 2 else if a=1 then 1 else q

def run (w : Word Alphabet) : Nat→Fin 3
  | 0 => 0
  | n+1 => delta (run w n) (w n)

theorem delta_mono (q a : Fin 3) : q≤delta q a := by
  fin_cases q <;> fin_cases a <;> decide

theorem delta_good (q a : Fin 3) : delta q a=2 ↔ q=2 ∨ a=2 := by
  fin_cases q <;> fin_cases a <;> decide

theorem run_good (w : Word Alphabet) (n : Nat) : run w n=2 ↔ ∃ j<n,w j=2 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run,delta_good,ih]
    constructor
    · rintro (⟨j,h,e⟩|e)
      · exact ⟨j,by omega,e⟩
      · exact ⟨n,by omega,e⟩
    · rintro ⟨j,h,e⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with k|rfl
      · exact .inl ⟨j,k,e⟩
      · exact .inr e

theorem run_noa (w : Word Alphabet) (ha : ∀ n,w n≠1) (n : Nat) : run w n≠1 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run,delta]
    split
    · decide
    · simp [ha n,ih]

theorem run_bad_forever (w : Word Alphabet) (hb : ∀ n,w n≠2) (n : Nat) (ha : w n=1) :
    ∀ m≥n+1,run w m=1 := by
  have ng (j : Nat) : run w j≠2 := fun h => by
    obtain ⟨k,_,e⟩ := (run_good w j).mp h
    exact hb k e
  have hn : run w (n+1)=1 := by simp [run,delta,ng n,ha]
  have mono : Monotone (run w) := monotone_nat_of_le_succ fun j => delta_mono _ _
  intro m h
  have hm : (1 : Fin 3)≤run w m := hn ▸ mono h
  have e : (run w m).val≠2 := fun e => ng m (Fin.ext e)
  apply Fin.ext; change (1 : Nat)≤(run w m).val at hm
  omega

def buchi (w : Word Alphabet) : Prop := ∀ n,∃ m≥n,run w m≠1

theorem obligation_weak_automaton :
    (∀ q a, q≤delta q a) ∧ ∀ w : Word Alphabet,w∈obligation ↔ buchi w := by
  refine ⟨delta_mono,fun w => ?_⟩
  constructor
  · intro h n
    rcases h with ha|⟨k,hk⟩
    · exact ⟨n,le_rfl,run_noa w ha n⟩
    · refine ⟨max n (k+1),le_max_left _ _,?_⟩
      have e := (run_good w _).mpr ⟨k,(Nat.lt_succ_self _).trans_le (le_max_right n (k+1)),hk⟩
      rw [e]; decide
  · intro h
    by_cases e : ∃ k,w k=2
    · exact .inr e
    · by_cases k : ∃ n,w n=1
      · obtain ⟨n,hn⟩ := k
        obtain ⟨m,hm,h'⟩ := h (n+1)
        exact (h' (run_bad_forever w (fun j hj => e ⟨j,hj⟩) n hn m hm)).elim
      · exact .inl (fun n hn => k ⟨n,hn⟩)

/-- 一条实际三状态确定性弱 Büchi 语言是义务级，却有非 Fσ 的全分支提升。 -/
theorem strict_obligation_lift :
    IsGδ obligation ∧ FSigma obligation ∧
      (∀ q a,q≤delta q a) ∧ (∀ w,w∈obligation ↔ buchi w) ∧
      IsGδ (all_branches obligation) ∧ ¬FSigma (all_branches obligation) :=
  ⟨obligation_delta.1,obligation_delta.2,obligation_weak_automaton.1,obligation_weak_automaton.2,
    all_gdelta _ obligation_delta.1,obligation_not_fsigma⟩


-- 两字母严格分层的原稿见证：始终读1，以及无限次读1。
def safe : Set Branch := {w | ∀ n,w n=true}
def recurrent : Set Branch := {w | ∀ n,∃ k≥n,w k=true}
def occurs_after (n : Nat) : Set Branch := {w | ∃ k≥n,w k=true}

theorem safe_level : IsGδ safe ∧ FSigma safe ∧ ¬IsOpen safe := by
  have e : safe = ⋂ n : Nat,(fun w : Branch => w n) ⁻¹' {true} := by ext w; simp [safe]
  refine ⟨?_,?_,?_⟩
  · rw [e]; exact IsGδ.iInter_of_isOpen fun n => (isOpen_discrete _).preimage (continuous_apply n)
  · have h : IsClosed safe := by
      rw [e]; exact isClosed_iInter fun n => isClosed_singleton.preimage (continuous_apply n)
    exact h.isOpen_compl.isGδ
  · intro h
    have k : (fun _ => true) ∈ safe := fun _ => rfl
    obtain ⟨I,hI⟩ := exists_finset_piecewise_mem_of_mem_nhds (h.mem_nhds k) (fun _ => false)
    obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset I
    have e := hI n
    simp [Finset.piecewise,hn] at e

theorem occurs_open (n : Nat) : IsOpen (occurs_after n) := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨k,hk,h⟩
  have e : IsOpen ((fun w : Branch => w k) ⁻¹' {true}) := (isOpen_discrete _).preimage (continuous_apply k)
  exact Filter.mem_of_superset (e.mem_nhds h) (fun z hz => ⟨k,hk,hz⟩)

theorem occurs_dense (n : Nat) : Dense (occurs_after n) := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨x,hx⟩
  obtain ⟨I,hI⟩ := exists_finset_piecewise_mem_of_mem_nhds (ho.mem_nhds hx) (fun _ => true)
  let k := max n (I.sup id+1)
  have e : k∉I := fun h => (not_le_of_gt (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right n _))) (Finset.le_sup (f:=id) h)
  exact ⟨_,hI,⟨k,le_max_left _ _,by simp [Finset.piecewise,e]⟩⟩

theorem recurrent_level : IsGδ recurrent ∧ ¬FSigma recurrent := by
  have e : recurrent = ⋂ n,occurs_after n := by ext x; simp [recurrent,occurs_after]
  have hg : IsGδ recurrent := by rw [e]; exact IsGδ.iInter_of_isOpen occurs_open
  have hd : Dense recurrent := by rw [e]; exact dense_iInter_of_isOpen occurs_open occurs_dense
  have hn : Dense recurrentᶜ := by
    rw [dense_iff_inter_open]
    rintro U ho ⟨x,hx⟩
    obtain ⟨I,hI⟩ := exists_finset_piecewise_mem_of_mem_nhds (ho.mem_nhds hx) (fun _ => false)
    refine ⟨_,hI,fun h => ?_⟩
    obtain ⟨k,hk,he⟩ := h (I.sup id+1)
    have e : k∉I := fun h => (not_le_of_gt (lt_of_lt_of_le (Nat.lt_succ_self _) hk)) (Finset.le_sup (f:=id) h)
    simp [Finset.piecewise,e] at he
  refine ⟨hg,fun h => ?_⟩
  obtain ⟨x,hx,h'x⟩ := (hd.inter_of_Gδ hg h hn).nonempty
  exact h'x hx

/-- 复现级的实际二状态 Büchi 运行：每步状态就是刚读入的字母。 -/
def recurrence_run (w : Branch) : Nat→Bool
  | 0 => false
  | n+1 => w n

theorem recurrence_buchi (w : Branch) :
    w∈recurrent ↔ ∀ n,∃ m≥n,recurrence_run w m=true := by
  constructor
  · intro h n
    obtain ⟨k,hk,e⟩ := h n
    exact ⟨k+1,by omega,e⟩
  · intro h n
    obtain ⟨m,hm,e⟩ := h (n+1)
    cases m with
    | zero => simp [recurrence_run] at e
    | succ m => exact ⟨m,by omega,e⟩


-- 安全见证由真实二状态弱自动机识别，失败状态永不返回。
def safety_run (w : Branch) (n : Nat) : Bool := (List.range n).all w

theorem safety_weak_automaton (w : Branch) :
    (∀ n,safety_run w (n+1)= (safety_run w n && w n)) ∧
    (w∈safe ↔ ∀ n,∃ m≥n,safety_run w m=true) := by
  refine ⟨fun n => by simp [safety_run,List.range_succ,List.all_append],?_⟩
  simp only [safe,mem_ofPred_eq,safety_run,List.all_eq_true,List.mem_range]
  exact ⟨fun h n => ⟨n,le_rfl,fun j _ => h j⟩,fun h j => by
    obtain ⟨m,hm,k⟩ := h (j+1); exact k j (by omega)⟩

end WoTBoundary
