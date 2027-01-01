module

public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Order.Hom.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

@[expose] public section
open Set Order Ordinal
namespace SingularPerfect
universe u
abbrev pt_Level (κ : Ordinal.{u}) := Iio κ
abbrev pt_Branch (κ : Ordinal.{u}) := pt_Level κ → Bool

/-- 前缀节点用长度和任意全函数代表；成员关系必须与长度以后的位无关。 -/
def pt_Agree {κ : Ordinal.{u}} (l : pt_Level κ) (x y : pt_Branch κ) : Prop :=
  ∀ i < l, x i = y i
private theorem pt_Agree.symm {κ : Ordinal.{u}} {l : pt_Level κ} {x y : pt_Branch κ}
    (h : pt_Agree l x y) : pt_Agree l y x := fun i hi => (h i hi).symm
private theorem pt_Agree.trans {κ : Ordinal.{u}} {l : pt_Level κ} {x y z : pt_Branch κ}
    (h : pt_Agree l x y) (h' : pt_Agree l y z) : pt_Agree l x z :=
  fun i hi => (h i hi).trans (h' i hi)
private theorem pt_Agree.mono {κ : Ordinal.{u}} {j l : pt_Level κ} {x y : pt_Branch κ}
    (h : pt_Agree l x y) (hj : j ≤ l) : pt_Agree j x y := fun i hi => h i (hi.trans_le hj)

/-- 以等前缀不变的谓词严格表示初始段树；包含为实际树序。 -/
structure pt_Tree (κ : Ordinal.{u}) where
  nodes : Set (pt_Level κ × pt_Branch κ)
  congr : ∀ {l f g}, pt_Agree l f g → ((l,f) ∈ nodes ↔ (l,g) ∈ nodes)

instance {κ : Ordinal.{u}} : SetLike (pt_Tree κ) (pt_Level κ × pt_Branch κ) where
  coe p := p.nodes
  coe_injective p q hp := by cases p; cases q; congr

instance {κ : Ordinal.{u}} : PartialOrder (pt_Tree κ) := .ofSetLike (pt_Tree κ)

/-- 截断函数是普通初始段的零延拓；任意代表都给出完全相同的节点。 -/
theorem pt_mem_iff_truncate {κ} (p : pt_Tree κ) (l : pt_Level κ) (f : pt_Branch κ) :
    (l,f) ∈ p ↔ (l,fun i => if i < l then f i else false) ∈ p :=
  p.congr (fun i hi => by simp [hi])

def pt_split {κ : Ordinal.{u}} (p : pt_Tree κ) (l : pt_Level κ) (f : pt_Branch κ) : Prop :=
  ∃ a b : pt_Level κ, l < a ∧ l < b ∧
    ∃ x y : pt_Branch κ, (a,x) ∈ p ∧ (b,y) ∈ p ∧ pt_Agree l x f ∧ pt_Agree l y f ∧ x l ≠ y l

/-- 闭二叉完美树：向下闭、处处有分裂延伸、极限闭、各节点的分裂位置闭。 -/
structure pt_Perfect {κ : Ordinal.{u}} (p : pt_Tree κ) : Prop where
  nonempty : ∃ l f, (l,f) ∈ p
  down : ∀ {l m f}, l ≤ m → (m,f) ∈ p → (l,f) ∈ p
  splitExt : ∀ l f, (l,f) ∈ p → ∃ m g, l ≤ m ∧ (m,g) ∈ p ∧ pt_Agree l g f ∧ pt_split p m g
  limClosed : ∀ l f, IsSuccLimit l.val → (∀ i < l, (i,f) ∈ p) → (l,f) ∈ p
  splitClosed : ∀ l f, (l,f) ∈ p → ∀ j < l, IsSuccLimit j.val →
    (∀ i < j, ∃ k, i < k ∧ k < j ∧ pt_split p k f) → pt_split p j f
private theorem pt_split_congr {κ : Ordinal.{u}} {p : pt_Tree κ}
    {l : pt_Level κ} {f g : pt_Branch κ} (h : pt_Agree l f g) (hs : pt_split p l f) :
    pt_split p l g := by
  obtain ⟨a,b,ha,hb,x,y,hx,hy,hxf,hyf,hne⟩ := hs
  exact ⟨a,b,ha,hb,x,y,hx,hy,hxf.trans h,hyf.trans h,hne⟩
private theorem pt_next {κ : Ordinal.{u}} (hκ : IsSuccLimit κ) (p : pt_Tree κ)
    (hp : pt_Perfect p) {l : pt_Level κ} {f : pt_Branch κ} (hf : (l,f) ∈ p) :
    ∃ g, ((⟨l.val+1, hκ.isSuccPrelimit.succ_lt l.property⟩ : pt_Level κ),g) ∈ p ∧ pt_Agree l g f := by
  obtain ⟨m,g,hm,hmg,hgf,⟨a,b,ha,hb,x,y,hx,hy,hxg,hyg,hne⟩⟩ := hp.splitExt l f hf
  exact ⟨x,hp.down (show l.val+1 ≤ a.val from add_one_le_iff.mpr (show l.val < a.val from hm.trans_lt ha)) hx,(hxg.mono hm).trans hgf⟩

/-- 递归选位构造实在的全分支，避免将可延拓性作为额外假设。 -/
private theorem pt_extend {κ : Ordinal.{u}} (hκ : IsSuccLimit κ) (p : pt_Tree κ)
    (hp : pt_Perfect p) {l : pt_Level κ} {f : pt_Branch κ} (hf : (l,f) ∈ p) :
    ∃ g, pt_Agree l g f ∧ ∀ m, (m,g) ∈ p := by
  classical
  let pre (i : pt_Level κ) (b : ∀ j < i, Bool) : pt_Branch κ :=
    fun j => if h : j < i then b j h else false
  let step (i : pt_Level κ) (b : ∀ j < i, Bool) : Bool :=
    if i < l then f i
    else if h : (i,pre i b) ∈ p then (Classical.choose (pt_next hκ p hp h)) i else false
  let g : pt_Branch κ := wellFounded_lt.fix step
  have he (i : pt_Level κ) : g i = step i (fun j _ => g j) := WellFounded.fix_eq _ _ i
  have hgf : pt_Agree l g f := fun i hi => by rw [he]; simp [step,hi]
  refine ⟨g,hgf,fun m => wellFounded_lt.induction (C := fun m : pt_Level κ => (m,g) ∈ p) m ?_⟩
  intro m ih
  by_cases hm : m ≤ l
  · exact (p.congr (hgf.mono hm)).mpr (hp.down hm hf)
  have hlm : l < m := lt_of_not_ge hm
  rcases Ordinal.zero_or_succ_or_isSuccLimit m.val with hm0 | ⟨j,hj⟩ | hlim
  · exact (not_lt_of_ge (show m.val ≤ l.val by rw [hm0]; exact bot_le)) hlm |>.elim
  · have hjm : j < m.val := by rw [← hj]; exact lt_succ _
    let i : pt_Level κ := ⟨j,hjm.trans m.property⟩
    have him : i < m := hjm
    have hli : l ≤ i := by
      change l.val ≤ j
      exact lt_succ_iff.mp (show l.val < succ j by rw [hj]; exact hlm)
    let b := pre i (fun j _ => g j)
    have hbg : pt_Agree i b g := fun j hj => by simp [b,pre,hj]
    have hbp : (i,b) ∈ p := (p.congr hbg).mpr (ih i him)
    let t := Classical.choose (pt_next hκ p hp hbp)
    have ht := Classical.choose_spec (pt_next hκ p hp hbp)
    have hlen : (⟨i.val+1,hκ.isSuccPrelimit.succ_lt i.property⟩ : pt_Level κ) = m :=
      Subtype.ext (by simpa [succ_eq_add_one] using hj)
    have hgi : g i = t i := by rw [he]; simp [step,not_lt_of_ge hli,b,hbp,t]
    have hgt : pt_Agree m g t := fun j hjm => by
      rcases lt_or_ge j i with hji | hij
      · exact (hbg j hji).symm.trans (ht.2 j hji).symm
      · have hjle : j ≤ i := by
          change j.val ≤ i.val
          apply lt_succ_iff.mp
          rw [succ_eq_add_one,show i.val+1 = m.val from congrArg Subtype.val hlen]
          exact hjm
        have : j = i := le_antisymm hjle hij
        exact this ▸ hgi
    exact (p.congr hgt).mpr (hlen ▸ ht.1)
  · exact hp.limClosed m g hlim (fun i hi => ih i hi)

section Projection
variable {κ θ : Ordinal.{u}}
variable (C : pt_Level θ → pt_Level κ) (hC : StrictMono C)
variable (hco : ∀ l : pt_Level κ, ∃ j, l ≤ C j)
variable (hcont : ∀ j : pt_Level θ, IsSuccLimit j.val →
  ∀ l < C j, ∃ i < j, l < C i)

/-- 只有 C 所采样的位置可以分裂。 -/
def pt_Sampled (p : pt_Tree κ) : Prop :=
  ∀ l f, (l,f) ∈ p → pt_split p l f → ∃ j, C j = l
private theorem pt_agree_of_samples {p : pt_Tree κ} (hp : pt_Perfect p) (hs : pt_Sampled C p)
    {l m : pt_Level κ} {f g : pt_Branch κ} (hfm : (l,f) ∈ p) (hgm : (m,g) ∈ p) (hlm : l ≤ m)
    (ha : ∀ i, C i < l → f (C i) = g (C i)) : pt_Agree l f g := by
  classical
  by_contra hn
  let A := {i : pt_Level κ | i < l ∧ f i ≠ g i}
  have hA : A.Nonempty := by
    by_contra hh
    exact hn (fun i hi => by by_contra hne; exact hh ⟨i,hi,hne⟩)
  let i := wellFounded_lt.min A hA
  have hi : i ∈ A := WellFounded.min_mem _ _ _
  have hag : pt_Agree i f g := fun j hj => by
    by_contra hne
    exact (wellFounded_lt.not_lt_min A ⟨hj.trans hi.1,hne⟩) hj
  have hsplit : pt_split p i f := ⟨l,m,hi.1,hi.1.trans_le hlm,f,g,hfm,hgm,fun _ _ => rfl,hag.symm,hi.2⟩
  obtain ⟨j,hj⟩ := hs i f (hp.down hi.1.le hfm) hsplit
  exact hi.2 (hj ▸ ha j (hj.symm ▸ hi.1))

/-- 在采样层，投影记录恰好此前的 C 位。 -/
def pt_project (p : pt_Tree κ) : pt_Tree θ where
  nodes := {q | ∃ f, (C q.1,f) ∈ p ∧ pt_Agree q.1 (f ∘ C) q.2}
  congr := by
    intro j f g h
    exact ⟨fun ⟨x,hx,hxf⟩ => ⟨x,hx,hxf.trans h⟩,fun ⟨x,hx,hxg⟩ => ⟨x,hx,hxg.trans h.symm⟩⟩
include hC in
private theorem pt_project_split_back {p : pt_Tree κ} (hp : pt_Perfect p) (hs : pt_Sampled C p)
    {j : pt_Level θ} {f : pt_Branch κ} (hf : (C j,f) ∈ p)
    (h : pt_split (pt_project C p) j (f ∘ C)) :
    pt_split p (C j) f := by
  obtain ⟨a,b,ha,hb,x,y,hx,hy,hxf,hyf,hne⟩ := h
  obtain ⟨r,hr,hrx⟩ := hx
  obtain ⟨s,hs',hsy⟩ := hy
  have hrf : pt_Agree (C j) r f := pt_agree_of_samples C hp hs (hp.down (hC.monotone ha.le) hr) hf le_rfl (by
    -- 比较 r 的 C j 截段与 f。
    intro i hi
    exact (hrx i ((hC.lt_iff_lt.mp hi).trans ha)).trans (hxf i (hC.lt_iff_lt.mp hi)))
  have hsf : pt_Agree (C j) s f := pt_agree_of_samples C hp hs (hp.down (hC.monotone hb.le) hs') hf le_rfl
    (fun i hi => (hsy i ((hC.lt_iff_lt.mp hi).trans hb)).trans (hyf i (hC.lt_iff_lt.mp hi)))
  exact ⟨C a,C b,hC ha,hC hb,r,s,hr,hs',hrf,hsf,fun he => hne
    ((hrx j ha).symm.trans (he.trans (hsy j hb)))⟩
include hC hco in
private theorem pt_project_split_forward {p : pt_Tree κ} (hp : pt_Perfect p) (hκ : IsSuccLimit κ)
    {j : pt_Level θ} {f : pt_Branch κ} (h : pt_split p (C j) f) :
    pt_split (pt_project C p) j (f ∘ C) := by
  obtain ⟨a,b,ha,hb,x,y,hx,hy,hxf,hyf,hne⟩ := h
  obtain ⟨k,hk⟩ := hco a
  obtain ⟨l,hl⟩ := hco b
  obtain ⟨r,hrx,hr⟩ := pt_extend hκ p hp hx
  obtain ⟨s,hsy,hs⟩ := pt_extend hκ p hp hy
  refine ⟨k,l,hC.lt_iff_lt.mp (ha.trans_le hk),hC.lt_iff_lt.mp (hb.trans_le hl),
    r ∘ C,s ∘ C,⟨r,hr _,fun _ _ => rfl⟩,⟨s,hs _,fun _ _ => rfl⟩,?_,?_,?_⟩
  · intro i hi; exact (hrx _ ((hC hi).trans ha)).trans (hxf _ (hC hi))
  · intro i hi; exact (hsy _ ((hC hi).trans hb)).trans (hyf _ (hC hi))
  · exact fun he => hne ((hrx _ ha).symm.trans (he.trans (hsy _ hb)))
include hC hcont in
/-- 采样序列在极限指标处连续，故对应物理层也是极限。 -/
private theorem pt_sample_limit {j : pt_Level θ} (hj : IsSuccLimit j.val) :
    IsSuccLimit (C j).val := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨?_,isSuccPrelimit_iff_forall_lt_nonempty_Ioo.mpr ?_⟩
  · have h0 : (0 : Ordinal) < j.val := bot_lt_iff_ne_bot.mpr (Ordinal.isSuccLimit_iff.mp hj).1
    have h := hC (show (⟨0,h0.trans j.property⟩ : pt_Level θ) < j from h0)
    exact ((show 0 ≤ (C ⟨0,h0.trans j.property⟩).val from bot_le).trans_lt (show (C _).val < (C j).val from h)).ne'
  · intro a ha
    obtain ⟨i,hi,hai⟩ := hcont j hj ⟨a,ha.trans (C j).property⟩ ha
    exact ⟨(C i).val,hai,hC hi⟩
include hC hco hcont in
theorem pt_project_perfect {p : pt_Tree κ} (hp : pt_Perfect p) (hs : pt_Sampled C p)
    (hκ : IsSuccLimit κ) : pt_Perfect (pt_project C p) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨l,f,hf⟩ := hp.nonempty
    obtain ⟨g,_,hg⟩ := pt_extend hκ p hp hf
    obtain ⟨j,hj⟩ := hco l
    exact ⟨j,g ∘ C,⟨g,hg _,fun _ _ => rfl⟩⟩
  · intro i j f hij ⟨g,hg,hgf⟩
    exact ⟨g,hp.down (hC.monotone hij) hg,hgf.mono hij⟩
  · intro j f ⟨g,hg,hgf⟩
    obtain ⟨l,r,hl,hr,hrg,hrsplit⟩ := hp.splitExt (C j) g hg
    obtain ⟨i,rfl⟩ := hs l r hr hrsplit
    exact ⟨i,r ∘ C,hC.le_iff_le.mp hl,⟨r,hr,fun _ _ => rfl⟩,
      fun a ha => (hrg _ (hC ha)).trans (hgf a ha),
      pt_project_split_forward C hC hco hp hκ hrsplit⟩
  · intro j f hj h
    classical
    choose r hr hrf using fun i : Iio j => h i.val i.property
    have hag {a b : Iio j} (hab : a ≤ b) : pt_Agree (C a.val) (r a) (r b) :=
      pt_agree_of_samples C hp hs (hr a) (hr b) (hC.monotone hab)
        fun i hi => (hrf a i (hC.lt_iff_lt.mp hi)).trans ((hrf b i ((hC.lt_iff_lt.mp hi).trans_le hab)).symm)
    have hex (l : pt_Level κ) (hl : l < C j) : ∃ i : Iio j, l < C i.val := by
      obtain ⟨i,hi,hli⟩ := hcont j hj l hl
      exact ⟨⟨i,hi⟩,hli⟩
    let g (l : pt_Level κ) := if hl : l < C j then r (Classical.choose (hex l hl)) l else false
    have hrg (i : Iio j) : pt_Agree (C i.val) (r i) g := by
      intro l hl
      have hlj := hl.trans (hC i.property)
      rw [show g l = r (Classical.choose (hex l hlj)) l from by simp [g,hlj]]
      let k := Classical.choose (hex l hlj)
      rcases le_total i k with hik | hki
      · exact hag hik l hl
      · exact (hag hki l (Classical.choose_spec (hex l hlj))).symm
    have hg : (C j,g) ∈ p := hp.limClosed _ _ (pt_sample_limit C hC hcont hj) fun l hl => by
      obtain ⟨i,hi⟩ := hex l hl
      exact (p.congr ((hrg i).mono hi.le)).mp (hp.down hi.le (hr i))
    refine ⟨g,hg,fun i hi => ?_⟩
    obtain ⟨k,hk⟩ := hex (C i) (hC hi)
    exact (hrg k (C i) hk).symm.trans (hrf k i (hC.lt_iff_lt.mp hk))
  · intro j f ⟨g,hg,hgf⟩ i hij hi hsplit
    have hspl : ∀ a < i, ∃ b, a < b ∧ b < i ∧ pt_split p (C b) g := by
      intro a ha
      obtain ⟨b,hab,hbi,hsb⟩ := hsplit a ha
      have hsg := pt_split_congr (pt_Agree.symm (hgf.mono (hbi.le.trans hij.le))) hsb
      exact ⟨b,hab,hbi,pt_project_split_back C hC hp hs (hp.down (hC.monotone (hbi.le.trans hij.le)) hg) hsg⟩
    have hphys : pt_split p (C i) g := hp.splitClosed (C j) g hg (C i) (hC hij)
      (pt_sample_limit C hC hcont hi) fun l hl => by
        obtain ⟨a,hai,hla⟩ := hcont i hi l hl
        obtain ⟨b,hab,hbi,hb⟩ := hspl a hai
        exact ⟨C b,hla.trans (hC hab),hC hbi,hb⟩
    exact pt_split_congr (hgf.mono hij.le) (pt_project_split_forward C hC hco hp hκ hphys)

variable (hθ : IsSuccLimit θ)

def pt_succ {κ : Ordinal.{u}} (hκ : IsSuccLimit κ) (j : pt_Level κ) : pt_Level κ :=
  ⟨succ j.val, hκ.isSuccPrelimit.succ_lt j.property⟩
private theorem pt_lt_succ {κ : Ordinal.{u}} (hκ : IsSuccLimit κ) (j : pt_Level κ) :
    j < pt_succ hκ j := lt_succ j.val
private theorem pt_lt_succ_iff {κ : Ordinal.{u}} (hκ : IsSuccLimit κ) {i j : pt_Level κ} :
    i < pt_succ hκ j ↔ i ≤ j := show i.val < succ j.val ↔ i.val ≤ j.val from lt_succ_iff
private theorem pt_successor_test {T : pt_Tree θ} (hT : pt_Perfect T) (j : pt_Level θ) (f : pt_Branch θ) :
    (j,f) ∈ T ↔ ∀ i < j, (pt_succ hθ i,f) ∈ T := by
  refine ⟨fun h i hi => hT.down (show succ i.val ≤ j.val from succ_le_of_lt hi) h,fun h => ?_⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit j.val with hz | ⟨i,hi⟩ | hl
  · obtain ⟨m,g,hmg⟩ := hT.nonempty
    have hjm : j ≤ m := by change j.val ≤ m.val; rw [hz]; exact bot_le
    have ha : pt_Agree j g f := fun k hk => False.elim (not_lt_of_ge (show 0 ≤ k.val from bot_le)
      (show k.val < 0 by rw [← hz]; exact hk))
    exact (T.congr ha).mp (hT.down hjm hmg)
  · let k : pt_Level θ := ⟨i,(lt_succ i).trans (hi ▸ j.property)⟩
    have hk : k < j := show i < j.val by rw [← hi]; exact lt_succ i
    have he : pt_succ hθ k = j := Subtype.ext hi
    exact he ▸ h k hk
  · exact hT.limClosed j f hl fun i hi => hT.down (pt_lt_succ hθ i).le (h i hi)
include hC in
/-- 逆提升：物理节点仍在 p 中，且每个已读采样位的投影前缀都在 T 中。 -/
def pt_lift (p : pt_Tree κ) (T : pt_Tree θ) : pt_Tree κ where
  nodes := {q | q ∈ p ∧ ∀ i, C i < q.1 → (pt_succ hθ i,q.2 ∘ C) ∈ T}
  congr := by
    intro l f g h
    have he (i) (hi : C i < l) : pt_Agree (pt_succ hθ i) (f ∘ C) (g ∘ C) :=
      fun j hj => h _ ((hC.monotone ((pt_lt_succ_iff hθ).mp hj)).trans_lt hi)
    exact ⟨fun ⟨hf,hT⟩ => ⟨(p.congr h).mp hf,fun i hi => (T.congr (he i hi)).mp (hT i hi)⟩,
      fun ⟨hg,hT⟩ => ⟨(p.congr h).mpr hg,fun i hi => (T.congr (he i hi)).mpr (hT i hi)⟩⟩
private theorem pt_lift_sample {p : pt_Tree κ} {T : pt_Tree θ} (hT : pt_Perfect T)
    {j : pt_Level θ} {f : pt_Branch κ} :
    (C j,f) ∈ pt_lift C hC hθ p T ↔ (C j,f) ∈ p ∧ (j,f ∘ C) ∈ T := by
  change ((C j,f) ∈ p ∧ ∀ i, C i < C j → _) ↔ _
  rw [pt_successor_test hθ hT]
  simp only [hC.lt_iff_lt]
include hC hco in
private theorem pt_first_sample (l : pt_Level κ) : ∃ j, l ≤ C j ∧ ∀ i, i < j ↔ C i < l := by
  classical
  let A := {j | l ≤ C j}
  have hn : A.Nonempty := let ⟨j,hj⟩ := hco l; ⟨j,hj⟩
  let j := wellFounded_lt.min A hn
  have hj : l ≤ C j := show j ∈ A from WellFounded.min_mem wellFounded_lt A hn
  refine ⟨j,hj,fun i => ⟨fun hi => lt_of_not_ge fun hh => (wellFounded_lt.not_lt_min A hh) hi,?_⟩⟩
  exact fun hi => lt_of_not_ge fun hij => hi.not_ge (hj.trans (hC.monotone hij))
include hC in
private theorem pt_lift_split_back {p : pt_Tree κ} (hp : pt_Perfect p) (hs : pt_Sampled C p)
    {T : pt_Tree θ} (hT : pt_Perfect T) (hTp : T ≤ pt_project C p)
    {j f} (hf : (C j,f) ∈ p) (h : pt_split T j (f ∘ C)) :
    pt_split (pt_lift C hC hθ p T) (C j) f := by
  obtain ⟨a,b,ha,hb,x,y,hx,hy,hxf,hyf,hne⟩ := h
  obtain ⟨r,hr,hrx⟩ := hTp hx
  obtain ⟨s,hs',hsy⟩ := hTp hy
  have hrf : pt_Agree (C j) r f := pt_agree_of_samples C hp hs
    (hp.down (hC.monotone ha.le) hr) hf le_rfl fun i hi =>
      (hrx i ((hC.lt_iff_lt.mp hi).trans ha)).trans (hxf i (hC.lt_iff_lt.mp hi))
  have hsf : pt_Agree (C j) s f := pt_agree_of_samples C hp hs
    (hp.down (hC.monotone hb.le) hs') hf le_rfl fun i hi =>
      (hsy i ((hC.lt_iff_lt.mp hi).trans hb)).trans (hyf i (hC.lt_iff_lt.mp hi))
  exact ⟨C a,C b,hC ha,hC hb,r,s,
    (pt_lift_sample C hC hθ hT).mpr ⟨hr,(T.congr hrx).mpr hx⟩,
    (pt_lift_sample C hC hθ hT).mpr ⟨hs',(T.congr hsy).mpr hy⟩,hrf,hsf,
    fun he => hne ((hrx j ha).symm.trans (he.trans (hsy j hb)))⟩
private theorem pt_lift_split_forward {p : pt_Tree κ} {T : pt_Tree θ} {j f}
    (h : pt_split (pt_lift C hC hθ p T) (C j) f) : pt_split T j (f ∘ C) := by
  obtain ⟨a,b,ha,hb,x,y,hx,hy,hxf,hyf,hne⟩ := h
  exact ⟨pt_succ hθ j,pt_succ hθ j,pt_lt_succ hθ j,pt_lt_succ hθ j,x ∘ C,y ∘ C,
    hx.2 j ha,hy.2 j hb,fun i hi => hxf _ (hC hi),fun i hi => hyf _ (hC hi),hne⟩
include hC hco in
theorem pt_lift_perfect {p : pt_Tree κ} (hp : pt_Perfect p) (hs : pt_Sampled C p)
    {T : pt_Tree θ} (hT : pt_Perfect T) (hTp : T ≤ pt_project C p) :
    pt_Perfect (pt_lift C hC hθ p T) := by
  let R := pt_lift C hC hθ p T
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨j,f,hf⟩ := hT.nonempty
    obtain ⟨g,hg,hgf⟩ := hTp hf
    exact ⟨C j,g,(pt_lift_sample C hC hθ hT).mpr ⟨hg,(T.congr hgf).mpr hf⟩⟩
  · intro l m f hlm hm
    exact ⟨hp.down hlm hm.1,fun i hi => hm.2 i (hi.trans_le hlm)⟩
  · intro l f hf
    obtain ⟨j,hj,hji⟩ := pt_first_sample C hC hco l
    have hTf : (j,f ∘ C) ∈ T := (pt_successor_test hθ hT _ _).mpr
      fun i hi => hf.2 i ((hji i).mp hi)
    obtain ⟨m,g,hjm,hg,hgf,hsg⟩ := hT.splitExt j (f ∘ C) hTf
    obtain ⟨r,hr,hrg⟩ := hTp hg
    have hrf : pt_Agree l r f := pt_agree_of_samples C hp hs
      (hp.down (hj.trans (hC.monotone hjm)) hr) hf.1 le_rfl fun i hi =>
        (hrg i (((hji i).mpr hi).trans_le hjm)).trans (hgf i ((hji i).mpr hi))
    refine ⟨C m,r,hj.trans (hC.monotone hjm),(pt_lift_sample C hC hθ hT).mpr
      ⟨hr,(T.congr hrg).mpr hg⟩,hrf,?_⟩
    exact pt_lift_split_back C hC hθ hp hs hT hTp hr (pt_split_congr hrg.symm hsg)
  · intro l f hl h
    refine ⟨hp.limClosed l f hl (fun i hi => (h i hi).1),fun j hj => ?_⟩
    exact (h ⟨succ (C j).val,(hl.isSuccPrelimit.succ_lt hj).trans l.property⟩
      (hl.isSuccPrelimit.succ_lt hj)).2 j (lt_succ (C j).val)
  · intro l f hf δ hδ hlim h
    have hp_split {i} (hi : pt_split R i f) : pt_split p i f := by
      obtain ⟨a,b,ha,hb,x,y,hx,hy,hxf,hyf,hne⟩ := hi
      exact ⟨a,b,ha,hb,x,y,hx.1,hy.1,hxf,hyf,hne⟩
    have hps : pt_split p δ f := hp.splitClosed l f hf.1 δ hδ hlim fun i hi =>
      let ⟨k,hik,hk,hs⟩ := h i hi; ⟨k,hik,hk,hp_split hs⟩
    have hfd : (δ,f) ∈ p := hp.down hδ.le hf.1
    obtain ⟨j,hj⟩ := hs δ f hfd hps
    have hSc (a : pt_Level θ) (ha : a < j) : ∃ b, a < b ∧ b < j ∧ pt_split T b (f ∘ C) := by
      obtain ⟨k,hak,hk,hsplit⟩ := h (C a) (hj ▸ hC ha)
      obtain ⟨b,hb⟩ := hs k f (hp.down (hk.le.trans hδ.le) hf.1) (hp_split hsplit)
      exact ⟨b,hC.lt_iff_lt.mp (hb.symm ▸ hak),hC.lt_iff_lt.mp (hj.symm ▸ hb.symm ▸ hk),
        pt_lift_split_forward C hC hθ (hb.symm ▸ hsplit)⟩
    have hj0 : j.val ≠ 0 := by
      have h0 : (0 : Ordinal) < δ.val := bot_lt_iff_ne_bot.mpr (Ordinal.isSuccLimit_iff.mp hlim).1
      obtain ⟨k,_,hk,hks⟩ := h ⟨0,h0.trans δ.property⟩ h0
      obtain ⟨b,hb⟩ := hs k f (hp.down (hk.le.trans hδ.le) hf.1) (hp_split hks)
      intro hz
      have hh : b < j := hC.lt_iff_lt.mp (hj.symm ▸ hb.symm ▸ hk)
      exact (not_lt_of_ge (show j.val ≤ b.val by rw [hz]; exact bot_le)) hh
    have hjlim : IsSuccLimit j.val := Ordinal.isSuccLimit_iff.mpr ⟨hj0,
      isSuccPrelimit_iff_forall_lt_nonempty_Ioo.mpr fun a ha =>
        let ⟨b,hab,hbj,_⟩ := hSc ⟨a,ha.trans j.property⟩ ha; ⟨b.val,hab,hbj⟩⟩
    have hTs := hT.splitClosed (pt_succ hθ j) (f ∘ C) (hf.2 j (hj ▸ hδ))
      j (pt_lt_succ hθ j) hjlim hSc
    exact hj ▸ pt_lift_split_back C hC hθ hp hs hT hTp (hj.symm ▸ hfd) hTs

theorem pt_project_mono {p q : pt_Tree κ} (h : p ≤ q) :
    pt_project C p ≤ pt_project C q := fun _ ⟨f,hf,hproj⟩ => ⟨f,h hf,hproj⟩

theorem pt_lift_mono {p : pt_Tree κ} {T U : pt_Tree θ} (h : T ≤ U) :
    pt_lift C hC hθ p T ≤ pt_lift C hC hθ p U := fun _ hx => ⟨hx.1,fun i hi => h (hx.2 i hi)⟩

theorem pt_project_lift {p : pt_Tree κ} {T : pt_Tree θ} (hT : pt_Perfect T)
    (h : T ≤ pt_project C p) : pt_project C (pt_lift C hC hθ p T) = T := by
  apply SetLike.ext
  rintro ⟨j,f⟩
  refine ⟨fun ⟨g,hg,hgf⟩ => (T.congr hgf).mp ((pt_lift_sample C hC hθ hT).mp hg).2,?_⟩
  intro hf
  obtain ⟨g,hg,hgf⟩ := h hf
  exact ⟨g,(pt_lift_sample C hC hθ hT).mpr ⟨hg,(T.congr hgf).mpr hf⟩,hgf⟩
include hC hco hcont in
theorem pt_lift_project {p q : pt_Tree κ} (hp : pt_Perfect p) (hs : pt_Sampled C p)
    (hq : pt_Perfect q) (hqp : q ≤ p) (hκ : IsSuccLimit κ) :
    pt_lift C hC hθ p (pt_project C q) = q := by
  have hqs : pt_Sampled C q := fun l f hf hsplit => by
    obtain ⟨a,b,ha,hb,x,y,hx,hy,hxf,hyf,hne⟩ := hsplit
    exact hs l f (hqp hf) ⟨a,b,ha,hb,x,y,hqp hx,hqp hy,hxf,hyf,hne⟩
  apply SetLike.ext
  rintro ⟨l,f⟩
  constructor
  · intro hf
    obtain ⟨j,hj,hji⟩ := pt_first_sample C hC hco l
    have hT := pt_project_perfect C hC hco hcont hq hqs hκ
    have hTf : (j,f ∘ C) ∈ pt_project C q := (pt_successor_test hθ hT _ _).mpr
      fun i hi => hf.2 i ((hji i).mp hi)
    obtain ⟨g,hg,hgf⟩ := hTf
    have ha : pt_Agree l g f := pt_agree_of_samples C hp hs (hp.down hj (hqp hg)) hf.1 le_rfl
      fun i hi => hgf i ((hji i).mpr hi)
    exact (q.congr ha).mp (hq.down hj hg)
  · intro hf
    obtain ⟨g,hgf,hg⟩ := pt_extend hκ q hq hf
    exact ⟨hqp hf,fun i hi => ⟨g,hg _,fun j hj => hgf _ ((hC.monotone ((pt_lt_succ_iff hθ).mp hj)).trans_lt hi)⟩⟩

/-- 实际的完美子树锥，序关系就是包含。 -/
def pt_Cone {κ : Ordinal.{u}} (p : pt_Tree κ) := {q : pt_Tree κ // pt_Perfect q ∧ q ≤ p}

instance {κ : Ordinal.{u}} {p : pt_Tree κ} : PartialOrder (pt_Cone p) :=
  inferInstanceAs (PartialOrder {q : pt_Tree κ // pt_Perfect q ∧ q ≤ p})
include hC hco hcont in
/-- Džamonja 奇异长度完美树的整个锥与正则采样树锥序同构。 -/
def pt_coneIso (hκ : IsSuccLimit κ) (p : pt_Tree κ) (hp : pt_Perfect p) (hs : pt_Sampled C p) :
    pt_Cone p ≃o pt_Cone (pt_project C p) where
  toFun q := ⟨pt_project C q.val, pt_project_perfect C hC hco hcont q.property.1
    (fun l f hf hs' => by
      obtain ⟨a,b,ha,hb,x,y,hx,hy,hxf,hyf,hne⟩ := hs'
      exact hs l f (q.property.2 hf) ⟨a,b,ha,hb,x,y,q.property.2 hx,q.property.2 hy,hxf,hyf,hne⟩) hκ,
    pt_project_mono C q.property.2⟩
  invFun T := ⟨pt_lift C hC hθ p T.val,pt_lift_perfect C hC hco hθ hp hs T.property.1 T.property.2,
    fun _ hx => hx.1⟩
  left_inv q := Subtype.ext (pt_lift_project C hC hco hcont hθ hp hs q.property.1 q.property.2 hκ)
  right_inv T := Subtype.ext (pt_project_lift C hC hθ T.property.1 T.property.2)
  map_rel_iff' := by
    intro q r
    constructor
    · intro h
      change pt_project C q.val ≤ pt_project C r.val at h
      have hl := pt_lift_mono C hC hθ (p := p) h
      rw [pt_lift_project C hC hco hcont hθ hp hs q.property.1 q.property.2 hκ,
        pt_lift_project C hC hco hcont hθ hp hs r.property.1 r.property.2 hκ] at hl
      exact hl
    · exact pt_project_mono C

end Projection
end SingularPerfect
