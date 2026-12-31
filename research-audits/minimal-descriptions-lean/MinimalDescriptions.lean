import Std

namespace CoverFMP

abbrev Block (W : Type) := W → Prop
abbrev Cover (W : Type) := Block W → Prop

def sub {W : Type} (A B : Block W) : Prop := ∀ x,A x → B x

def is_cover {W : Type} (C : Cover W) : Prop := ∀ x,∃ B,C B ∧ B x

def md {W : Type} (C : Cover W) (x : W) (B : Block W) : Prop :=
  C B ∧ B x ∧ ∀ D,C D → D x → sub D B → sub B D

def has_md {W : Type} (C : Cover W) : Prop := ∀ x,∃ B,md C x B

def lower {W : Type} (C : Cover W) (P : Block W) (x : W) : Prop :=
  ∃ B,C B ∧ B x ∧ sub B P

def m_union {W : Type} (C : Cover W) (x y : W) : Prop :=
  ∃ B,md C x B ∧ B y

/-- b=true 对应 C_*，b=false 对应 C_#；两种上近似均为实际集合运算。 -/
def upper {W : Type} (b : Bool) (C : Cover W) (P : Block W) (y : W) : Prop :=
  (b=true ∧ lower C P y) ∨
    ∃ x,P x ∧ (b=true → ¬lower C P x) ∧ m_union C x y

/-- 论文中的分离公式，直接定义其语义。 -/
def formula {W : Type} (b : Bool) (C : Cover W) (P Q : Block W) (x : W) : Prop :=
  P x ∧ ¬lower C P x ∧ lower C Q x →
    lower C (fun y => Q y ∧ upper b C P y) x

/-- 对有限论域按块的基数强归纳，在给定块内下降到全局极小块。 -/
theorem md_below_finite {W : Type} (V : List W) (hV : V.Nodup) (hmem : ∀ x : W,x∈V)
    (C : Cover W) (x : W) (B : Block W)
    (hC : C B) (hx : B x) : ∃ D,md C x D ∧ sub D B := by
  classical
  let count (D : Block W) := (V.filter fun y => decide (D y)).length
  have aux (m : Nat) : ∀ A : Block W,count A=m → C A → A x →
      ∃ D,md C x D ∧ sub D A := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro A hm ha hx'
      by_cases hmin : ∀ D,C D → D x → sub D A → sub A D
      · exact ⟨A,⟨ha,hx',hmin⟩,fun _ h => h⟩
      · have hbad : ∃ E,C E ∧ E x ∧ sub E A ∧ ¬sub A E := by
          apply Classical.byContradiction
          intro hn
          apply hmin
          intro D hD hDx hDA
          exact Classical.byContradiction (fun he => hn ⟨D,hD,hDx,hDA,he⟩)
        obtain ⟨E,hE,hEx,hEA,hAE⟩ := hbad
        have hs : ∃ y,A y ∧ ¬E y := by
          by_cases h : ∃ y,A y ∧ ¬E y
          · exact h
          · exact False.elim (hAE (fun y hy => Classical.byContradiction fun he => h ⟨y,hy,he⟩))
        obtain ⟨y,hy,hy'⟩ := hs
        have hlt : count E<count A := by
          let L := V.filter fun z => decide (E z)
          let R := V.filter fun z => decide (A z)
          have hn : (y::L).Nodup := List.nodup_cons.mpr
            ⟨fun h => hy' (decide_eq_true_eq.mp (List.mem_filter.mp h).2),
              List.filter_sublist.nodup hV⟩
          have hsub : y::L ⊆ R := by
            intro z hz
            rcases List.mem_cons.mp hz with rfl|hz
            · exact List.mem_filter.mpr ⟨hmem _,decide_eq_true_eq.mpr hy⟩
            · exact List.mem_filter.mpr ⟨hmem _,decide_eq_true_eq.mpr
                (hEA z (decide_eq_true_eq.mp (List.mem_filter.mp hz).2))⟩
          have hh := hn.length_le_of_subset hsub
          change count E+1≤count A at hh
          omega
        obtain ⟨D,hD,hDE⟩ := ih (count E) (by omega) E rfl hE hEx
        exact ⟨D,hD,fun z hz => hEA z (hDE z hz)⟩
  exact aux (count B) B rfl hC hx

theorem finite_valid {W : Type} (V : List W) (hV : V.Nodup) (hm : ∀ x : W,x∈V)
    (b : Bool) (C : Cover W) (P Q : Block W) (x : W) : formula b C P Q x := by
  rintro ⟨hp,hn,hq⟩
  obtain ⟨B,hB,hBx,hBQ⟩ := hq
  obtain ⟨D,hD,hDB⟩ := md_below_finite V hV hm C x B hB hBx
  exact ⟨D,hD.1,hD.2.1,fun y hy =>
    ⟨hBQ y (hDB y hy),.inr ⟨x,hp,fun _ => hn,D,hD,hy⟩⟩⟩

/-- 反模型论域：两个特别点 x,z 及可数列 y_n。 -/
inductive W where
  | x | z | y (n : Nat)
  deriving DecidableEq

open W

def dblock : Block W := fun u => u=x ∨ u=z
def bblock (n : Nat) : Block W := fun u => u=x ∨ ∃ j,n≤j ∧ u=y j
def single (a : W) : Block W := fun u => u=a

def c_inf (B : Block W) : Prop :=
  B=dblock ∨ (∃ n,B=bblock n) ∨ B=single z ∨ ∃ n,B=single (y n)

theorem c_inf_cover : is_cover c_inf := by
  intro u
  cases u
  · exact ⟨dblock,.inl rfl,.inl rfl⟩
  · exact ⟨single z,.inr (.inr (.inl rfl)),rfl⟩
  · rename_i n
    exact ⟨single (y n),.inr (.inr (.inr ⟨n,rfl⟩)),rfl⟩

theorem md_single {a : W} (h : c_inf (single a)) : md c_inf a (single a) :=
  ⟨h,rfl,fun _B _ hB _ _u hu => hu.symm ▸ hB⟩

theorem md_x_d : md c_inf x dblock := by
  refine ⟨.inl rfl,.inl rfl,?_⟩
  intro B hB hx hs
  rcases hB with rfl|⟨n,rfl⟩|rfl|⟨n,rfl⟩
  · exact fun _ h => h
  · have hh := hs (y n) (.inr ⟨n,Nat.le_refl _,rfl⟩)
    simp [dblock] at hh
  · contradiction
  · contradiction

theorem md_x_exact {B : Block W} (h : md c_inf x B) : B=dblock := by
  rcases h.1 with rfl|⟨n,rfl⟩|rfl|⟨n,rfl⟩
  · rfl
  · have hs : sub (bblock (n+1)) (bblock n) := by
      intro u hu
      rcases hu with h|⟨j,hj,he⟩
      · exact .inl h
      · exact .inr ⟨j,by omega,he⟩
    have hh := h.2.2 (bblock (n+1)) (.inr (.inl ⟨n+1,rfl⟩)) (.inl rfl) hs
      (y n) (.inr ⟨n,Nat.le_refl _,rfl⟩)
    rcases hh with h|⟨j,hj,he⟩
    · contradiction
    · have he' := W.y.inj he; omega
  · exact False.elim (by have hx := h.2.1; contradiction)
  · exact False.elim (by have hx := h.2.1; contradiction)

theorem c_inf_md : has_md c_inf := by
  intro u
  cases u
  · exact ⟨dblock,md_x_d⟩
  · exact ⟨single z,md_single (.inr (.inr (.inl rfl)))⟩
  · rename_i n
    exact ⟨single (y n),md_single (.inr (.inr (.inr ⟨n,rfl⟩)))⟩

def p_inf : Block W := fun u => u=x
def q_inf : Block W := fun u => u≠z

theorem lower_p_empty (u : W) : ¬lower c_inf p_inf u := by
  rintro ⟨B,hB,hu,hs⟩
  rcases hB with rfl|⟨n,rfl⟩|rfl|⟨n,rfl⟩
  · have h := hs z (.inr rfl); contradiction
  · have h := hs (y n) (.inr ⟨n,Nat.le_refl _,rfl⟩); contradiction
  · have h := hs z rfl; contradiction
  · have h := hs (y n) rfl; contradiction

theorem upper_p_eq (b : Bool) (u : W) : upper b c_inf p_inf u ↔ dblock u := by
  constructor
  · rintro (⟨_,he⟩|⟨a,ha,_,B,hB,hu⟩)
    · exact False.elim (lower_p_empty u he)
    · have he : a=x := ha
      subst a
      rw [md_x_exact hB] at hu
      exact hu
  · intro hu
    exact .inr ⟨x,rfl,fun _ => lower_p_empty x,dblock,md_x_d,hu⟩

/-- 同一反模型同时否定两个系统的有限模型性质。 -/
theorem infinite_failure (b : Bool) : ¬formula b c_inf p_inf q_inf x := by
  intro h
  have hq : lower c_inf q_inf x := by
    refine ⟨bblock 0,.inr (.inl ⟨0,rfl⟩),.inl rfl,?_⟩
    intro u hu he
    subst u
    rcases hu with h|⟨j,_,h⟩ <;> contradiction
  obtain ⟨B,hB,hBx,hs⟩ := h ⟨rfl,lower_p_empty x,hq⟩
  apply lower_p_empty x
  refine ⟨B,hB,hBx,?_⟩
  intro u hu
  have hh := hs u hu
  rcases (upper_p_eq b u).mp hh.2 with h|h
  · exact h
  · exact False.elim (hh.1 h)

/-- 原问题的最终命题：有限覆盖模型均满足 (1)，而具有极小描述
的覆盖模型并不都满足它。适用于两个原语义。 -/
theorem no_fmp :
    (∀ {X : Type} (V : List X),V.Nodup → (∀ x : X,x∈V) →
      ∀ b (C : Cover X) P Q x,formula b C P Q x) ∧
    ∃ C : Cover W, is_cover C ∧ has_md C ∧ ∀ b,¬formula b C p_inf q_inf x :=
  ⟨fun V hV hm b C P Q x => finite_valid V hV hm b C P Q x, c_inf,c_inf_cover,c_inf_md,infinite_failure⟩

#print axioms no_fmp
end CoverFMP
