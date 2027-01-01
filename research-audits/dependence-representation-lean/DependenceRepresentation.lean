module
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Basic
@[expose] public section

/-! # 对称团队张量的任意核心代数表示
非空有限生成下闭集；所有构造运算均直接定义于集合，经典选择只用于证明。 -/
namespace DependenceRepresentation
variable {H D X Y : Type}
def cross (f : X → Y → H) (a : List X) (b : List Y) := a.flatMap (fun x => b.map (f x))
theorem mem_cross (f : X → Y → H) (a : List X) (b : List Y) (z : H) :
    z ∈ cross f a b ↔ ∃ x ∈ a, ∃ y ∈ b, f x y = z := by simp [cross]
theorem cross_ne (f : X → Y → H) {a : List X} {b : List Y} (ha : a≠[]) (hb : b≠[]) :
    cross f a b ≠ [] := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ha
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hb
  intro e
  have h := (mem_cross f a b (f x y)).mpr ⟨x,hx,y,hy,rfl⟩
  rw [e] at h; exact List.not_mem_nil h
def down [LE H] (l : List H) : Set H := {x | ∃ a ∈ l,x≤a}
abbrev FG (H : Type) [LE H] := {s : Set H // ∃ l : List H,l≠[] ∧ s=down l}
def resGen [HeytingAlgebra H] : List H → List H → List H
  | [],_ => [⊤]
  | a::l,b => cross (·⊓·) (b.map (a⇨·)) (resGen l b)
private theorem res_ne [HeytingAlgebra H] (a : List H) {b : List H} (hb : b≠[]) :
    resGen a b≠[] := by
  induction a with
  | nil => simp [resGen]
  | cons a l ih => exact cross_ne _ (by simpa) ih
private theorem down_cross [LE H] (op : X → Y → H) (a : List X) (b : List Y) (z : H) :
    z∈down (cross op a b) ↔ ∃ x∈a,∃ y∈b,z≤op x y := by
  simp only [down,Set.mem_ofPred_eq,mem_cross]; grind
private theorem res_mem [HeytingAlgebra H] (a b : List H) (z : H) :
    z∈down (resGen a b) ↔ ∀ x∈a,∃ y∈b,z⊓x≤y := by
  induction a with
  | nil => simp [resGen,down]
  | cons x a ih =>
    simp only [resGen,down_cross,List.mem_map,le_inf_iff,List.forall_mem_cons]
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,v,hv,h₁,h₂⟩
      exact ⟨⟨y,hy,le_himp_iff.mp h₁⟩,ih.mp ⟨v,hv,h₂⟩⟩
    · rintro ⟨⟨y,hy,h⟩,k⟩
      obtain ⟨v,hv,e⟩ := ih.mpr k
      exact ⟨_,⟨y,hy,rfl⟩,v,hv,le_himp_iff.mpr h,e⟩
section FG
variable [HeytingAlgebra H]
def principal (a : H) : FG H := ⟨down [a],[a],by simp,rfl⟩
theorem fg_lower (a : FG H) {x y : H} (h : x≤y) (hy : y∈a.val) : x∈a.val := by
  obtain ⟨l,_,e⟩ := a.property
  rw [e] at hy ⊢
  obtain ⟨z,hz,k⟩ := hy; exact ⟨z,hz,h.trans k⟩
private theorem fg_bot (a : FG H) : (⊥ : H)∈a.val := by
  obtain ⟨l,hn,e⟩ := a.property
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
  rw [e]; exact ⟨x,hx,bot_le⟩
instance : Max (FG H) := ⟨fun a b => ⟨a.val∪b.val,by
  obtain ⟨l,hl,e⟩ := a.property; obtain ⟨m,hm,f⟩ := b.property
  refine ⟨l++m,by simp [hl],?_⟩
  rw [e,f]; ext x; simp [down]; grind⟩⟩
instance : Min (FG H) := ⟨fun a b => ⟨a.val∩b.val,by
  obtain ⟨l,hl,e⟩ := a.property; obtain ⟨m,hm,f⟩ := b.property
  refine ⟨cross (·⊓·) l m,cross_ne _ hl hm,?_⟩
  rw [e,f]; ext x; simp only [Set.mem_inter_iff,down_cross,le_inf_iff]
  change (∃ a∈l,x≤a) ∧ (∃ b∈m,x≤b) ↔ _
  grind⟩⟩
instance : DistribLattice (FG H) := Function.Injective.distribLattice
  Subtype.val Subtype.val_injective Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)
instance : BoundedOrder (FG H) where
  top := principal ⊤
  bot := principal ⊥
  le_top := fun a x _ => ⟨⊤,by simp,le_top⟩
  bot_le := fun a x h => by
    obtain ⟨z,hz,e⟩ := h; have k : z=⊥ := by simpa using hz
    subst z; exact fg_lower a e (fg_bot a)
def resid (a b : FG H) : FG H := ⟨{z | ∀ x∈a.val,z⊓x∈b.val},by
  obtain ⟨l,hl,e⟩ := a.property; obtain ⟨m,hm,f⟩ := b.property
  refine ⟨resGen l m,res_ne l hm,?_⟩
  ext z; rw [res_mem]
  constructor
  · intro h x hx
    have t := h x (by rw [e]; exact ⟨x,hx,le_rfl⟩)
    rw [f] at t; exact t
  · intro h x hx
    rw [e] at hx; obtain ⟨y,hy,k⟩ := hx
    obtain ⟨w,hw,r⟩ := h y hy
    rw [f]; exact ⟨w,hw,(inf_le_inf_left _ k).trans r⟩⟩
instance : HeytingAlgebra (FG H) := HeytingAlgebra.ofHImp resid (by
  intro a b c
  constructor
  · intro h x hx
    simpa only [inf_idem] using (h hx.1) x hx.2
  · intro h x hx y hy
    exact h ⟨fg_lower a inf_le_left hx,fg_lower b inf_le_right hy⟩)
def tensor (a b : FG H) : FG H := ⟨{z | ∃ x∈a.val,∃ y∈b.val,z≤x⊔y},by
  obtain ⟨l,hl,e⟩ := a.property; obtain ⟨m,hm,f⟩ := b.property
  refine ⟨cross (·⊔·) l m,cross_ne _ hl hm,?_⟩
  ext z; rw [down_cross]
  constructor
  · rintro ⟨x,hx,y,hy,h⟩; rw [e] at hx; rw [f] at hy
    obtain ⟨a,ha,r⟩ := hx; obtain ⟨b,hb,s⟩ := hy
    exact ⟨a,ha,b,hb,h.trans (sup_le_sup r s)⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨x,by rw [e]; exact ⟨x,hx,le_rfl⟩,y,by rw [f]; exact ⟨y,hy,le_rfl⟩,h⟩⟩
theorem principal_mem (a z : H) : z∈(principal a).val ↔ z≤a := by
  simp [principal,down]
theorem principal_le {a b : H} : principal a ≤ principal b ↔ a≤b :=
  ⟨fun h => (principal_mem b a).mp (h ((principal_mem a a).mpr le_rfl)),
   fun h x k => (principal_mem b x).mpr (((principal_mem a x).mp k).trans h)⟩
theorem principal_inf (a b : H) : principal (a⊓b) = principal a ⊓ principal b := by
  apply Subtype.ext; ext x
  change x∈(principal (a⊓b)).val ↔ x∈(principal a).val ∧ x∈(principal b).val
  simp [principal_mem,le_inf_iff]
theorem principal_imp (a b : H) : principal (a⇨b) = principal a ⇨ principal b := by
  apply Subtype.ext; ext x
  change x∈(principal (a⇨b)).val ↔ ∀ y∈(principal a).val,x⊓y∈(principal b).val
  simp only [principal_mem,le_himp_iff]
  exact ⟨fun h y hy => (inf_le_inf_left _ hy).trans h,fun h => h a le_rfl⟩
theorem principal_tensor (a b : H) : tensor (principal a) (principal b) = principal (a⊔b) := by
  apply Subtype.ext; ext z
  change (∃ x∈(principal a).val,∃ y∈(principal b).val,z≤x⊔y) ↔ z∈(principal (a⊔b)).val
  simp only [principal_mem]
  exact ⟨fun ⟨x,hx,y,hy,h⟩ => h.trans (sup_le_sup hx hy),fun h => ⟨a,le_rfl,b,le_rfl,h⟩⟩
theorem principal_split (a : H) (x y : FG H) :
    principal a ⇨ (x⊔y) = (principal a ⇨ x)⊔(principal a ⇨ y) := by
  have eval (z : H) (c : FG H) : z∈(principal a ⇨ c).val ↔ z⊓a∈c.val := by
    change (∀ t∈(principal a).val,z⊓t∈c.val) ↔ _
    simp only [principal_mem]
    exact ⟨fun h => h a le_rfl,fun h t ht => fg_lower c (inf_le_inf_left _ ht) h⟩
  apply Subtype.ext; ext z
  change z∈(principal a ⇨ (x⊔y)).val ↔ z∈(principal a ⇨ x).val ∨ z∈(principal a ⇨ y).val
  rw [eval,eval,eval]; rfl
theorem tensor_comm (x y : FG H) : tensor x y = tensor y x := by
  apply Subtype.ext; ext z
  change (∃ a∈x.val,∃ b∈y.val,z≤a⊔b) ↔ ∃ b∈y.val,∃ a∈x.val,z≤b⊔a
  constructor <;> rintro ⟨a,ha,b,hb,h⟩ <;> exact ⟨b,hb,a,ha,by rwa [sup_comm]⟩
theorem tensor_dist (a b c : FG H) : tensor a (b⊔c) = tensor a b ⊔ tensor a c := by
  apply Subtype.ext; ext z
  -- 使用实际集合定义而非假设张量的单调性。
  change (∃ x∈a.val,∃ y,(y∈b.val ∨ y∈c.val) ∧ z≤x⊔y) ↔
    (∃ x∈a.val,∃ y∈b.val,z≤x⊔y) ∨ (∃ x∈a.val,∃ y∈c.val,z≤x⊔y)
  grind
theorem tensor_mon (a b c d : FG H) :
    (a⇨c)⊓(b⇨d) ≤ tensor a b ⇨ tensor c d := by
  intro x hx z hz
  obtain ⟨u,hu,v,hv,k⟩ := hz
  exact ⟨x⊓u,hx.1 u hu,x⊓v,hx.2 v hv,
    (inf_le_inf_left _ k).trans (by rw [inf_sup_left])⟩
theorem connected (a b : FG H) (h : a⊔b=⊤) : a=⊤ ∨ b=⊤ := by
  have e : (⊤ : H) ∈ (a⊔b).val := by rw [h]; exact (principal_mem _ _).mpr le_rfl
  rcases e with e|e
  · exact Or.inl (top_le_iff.mp fun x _ => fg_lower a le_top e)
  · exact Or.inr (top_le_iff.mp fun x _ => fg_lower b le_top e)
end FG

def join [SemilatticeSup D] [OrderBot D] (l : List D) : D := l.foldr (·⊔·) ⊥
@[simp] theorem join_nil [SemilatticeSup D] [OrderBot D] : join ([] : List D) = ⊥ := rfl
@[simp] theorem join_cons [SemilatticeSup D] [OrderBot D] (x : D) (l : List D) :
    join (x::l) = x⊔join l := rfl
theorem join_append [SemilatticeSup D] [OrderBot D] (a b : List D) :
    join (a++b) = join a⊔join b := by
  induction a <;> simp [*, sup_assoc]
private theorem join_le [SemilatticeSup D] [OrderBot D] (l : List D) (x : D) :
    join l ≤ x ↔ ∀ y∈l,y≤x := by induction l <;> simp [sup_le_iff, *]
private theorem join_ge [SemilatticeSup D] [OrderBot D] {l : List D} {x : D} (h : x ∈ l) :
    x≤join l := (join_le l (join l)).mp le_rfl x h
private theorem join_map [SemilatticeSup D] [OrderBot D] (f : D→D)
    (h : ∀ x y,f (x⊔y)=f x⊔f y) (l : List D) (hn : l≠[]) :
    join (l.map f) = f (join l) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      change f a⊔join ((b::l).map f) = f (a⊔join (b::l))
      exact (congrArg (f a⊔·) (ih (by simp))).trans (h a _).symm
private theorem join_cross [SemilatticeSup D] [OrderBot D] (op : D→D→D)
    (h : ∀ x y z, op (x⊔y) z = op x z⊔op y z) (k : ∀ x y z, op x (y⊔z) = op x y⊔op x z)
    (a b : List D) (ha : a≠[]) (hb : b≠[]) :
    join (cross op a b) = op (join a) (join b) := by
  have e (l : List D) : join (cross op l b) = join (l.map (fun x => join (b.map (op x)))) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      change join (b.map (op x) ++ cross op l b) = _
      rw [join_append,ih,List.map_cons,join_cons]
  have f (x : D) := join_map (op x) (k x) b hb
  rw [e]
  simp only [f]; exact join_map (fun x => op x (join b)) (fun x y => h x y _) a ha
theorem map_cross (f : H→D) (op : H→H→H) (o : D→D→D)
    (h : ∀ a b,f (op a b)=o (f a) (f b)) (a b : List H) :
    (cross op a b).map f = cross o (a.map f) (b.map f) := by
  simp [cross,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,h]

-- 生成性使用含核心的最小运算闭包，不预设每个元素已有有限析取范式。
inductive Gen [HeytingAlgebra D] (i : H→D) (t : D→D→D) : D→Prop where
  | atom (a : H) : Gen i t (i a)
  | sup {a b} : Gen i t a → Gen i t b → Gen i t (a⊔b)
  | inf {a b} : Gen i t a → Gen i t b → Gen i t (a⊓b)
  | imp {a b} : Gen i t a → Gen i t b → Gen i t (a⇨b)
  | ten {a b} : Gen i t a → Gen i t b → Gen i t (t a b)
structure MinimalAlg where
  H : Type
  D : Type
  [ha : HeytingAlgebra H]
  [da : HeytingAlgebra D]
  core : H ↪o D
  top_map : core ⊤ = ⊤
  bot_map : core ⊥ = ⊥
  inf_map : ∀ a b, core (a⊓b) = core a⊓core b
  imp_map : ∀ a b, core (a⇨b) = core a⇨core b
  ten : D→D→D
  ten_map : ∀ a b, core (a⊔b) = ten (core a) (core b)
  split : ∀ a : H, ∀ x y : D, core a ⇨ (x⊔y) = (core a⇨x)⊔(core a⇨y)
  dist : ∀ x y z,ten x (y⊔z) = ten x y⊔ten x z
  mon : ∀ a b c d,(a⇨c)⊓(b⇨d) ≤ ten a b⇨ten c d
structure SymAlg extends MinimalAlg where
  comm : ∀ x y,ten x y = ten y x
structure Alg extends SymAlg where
  wc : ∀ (x y : D), x⊔y=⊤ → x=⊤ ∨ y=⊤
  gen : ∀ x,Gen (fun a => core a) ten x
attribute [instance] MinimalAlg.ha MinimalAlg.da

def jCore (A : SymAlg) (l : List A.H) := join (l.map A.core)
private theorem cross_core (A : SymAlg) (op : A.H→A.H→A.H) (o : A.D→A.D→A.D)
    (h : ∀ a b,A.core (op a b)=o (A.core a) (A.core b))
    (e : ∀ x y z,o (x⊔y) z=o x z⊔o y z) (f : ∀ x y z,o x (y⊔z)=o x y⊔o x z)
    (a b : List A.H) (ha : a≠[]) (hb : b≠[]) :
    jCore A (cross op a b) = o (jCore A a) (jCore A b) := by
  unfold jCore; rw [map_cross A.core op o h]
  exact join_cross o e f _ _ (by simpa) (by simpa)
theorem jInf (A : SymAlg) (a b : List A.H) (ha : a≠[]) (hb : b≠[]) :
    jCore A (cross (·⊓·) a b) = jCore A a⊓jCore A b :=
  cross_core A _ _ A.inf_map inf_sup_right inf_sup_left a b ha hb
theorem jTen (A : SymAlg) (a b : List A.H) (ha : a≠[]) (hb : b≠[]) :
    jCore A (cross (·⊔·) a b) = A.ten (jCore A a) (jCore A b) :=
  cross_core A _ _ A.ten_map
    (fun x y z => by rw [A.comm (x⊔y),A.dist,A.comm z x,A.comm z y]) A.dist a b ha hb
theorem jRes (A : SymAlg) (l m : List A.H) (hm : m≠[]) :
    jCore A (resGen l m) = jCore A l ⇨ jCore A m := by
  induction l with
  | nil => simp [resGen,jCore,A.top_map,bot_himp]
  | cons a l ih =>
    rw [resGen,jInf A _ _ (by simpa) (res_ne l hm),ih]
    have e : jCore A (m.map (a⇨·)) = A.core a ⇨ jCore A m := by
      unfold jCore; rw [List.map_map]
      have eq : (List.map (A.core ∘ (a⇨·)) m) = (m.map A.core).map (A.core a⇨·) := by
        simp [List.map_map,Function.comp_def,A.imp_map]
      rw [eq]; exact join_map _ (A.split a) _ (by simpa)
    rw [e]; simp [jCore,sup_himp_distrib]
/-- 生成性推出真正的非空有限核心析取范式。 -/
theorem normal (A : Alg) (x : A.D) : ∃ l : List A.H,l≠[] ∧ x=jCore A.toSymAlg l := by
  induction A.gen x with
  | atom a => exact ⟨[a],by simp,by simp [jCore]⟩
  | sup _ _ ih jh =>
    obtain ⟨l,hl,rfl⟩ := ih; obtain ⟨m,hm,rfl⟩ := jh
    exact ⟨l++m,by simp [hl],by simp [jCore,join_append]⟩
  | inf _ _ ih jh | ten _ _ ih jh =>
    obtain ⟨l,hl,rfl⟩ := ih; obtain ⟨m,hm,rfl⟩ := jh
    first
    | exact ⟨cross (·⊓·) l m,cross_ne _ hl hm,(jInf A.toSymAlg l m hl hm).symm⟩
    | exact ⟨cross (·⊔·) l m,cross_ne _ hl hm,(jTen A.toSymAlg l m hl hm).symm⟩
  | imp _ _ ih jh =>
    obtain ⟨l,hl,rfl⟩ := ih; obtain ⟨m,hm,rfl⟩ := jh
    exact ⟨resGen l m,res_ne l hm,(jRes A.toSymAlg l m hm).symm⟩
private theorem prime (A : Alg) (a : A.H) (x y : A.D) :
    A.core a ≤ x⊔y ↔ A.core a≤x ∨ A.core a≤y := by
  constructor
  · intro h
    have e := himp_eq_top_iff.mpr h
    rw [A.split] at e
    exact (A.wc _ _ e).imp himp_eq_top_iff.mp himp_eq_top_iff.mp
  · exact fun h => h.elim (fun h => h.trans le_sup_left) (fun h => h.trans le_sup_right)
theorem below_join (A : Alg) (a : A.H) (l : List A.H) (hn : l≠[]) :
    A.core a ≤ jCore A.toSymAlg l ↔ a∈down l := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    cases l with
    | nil => simp [jCore,down,A.core.le_iff_le]
    | cons c l =>
      change A.core a ≤ A.core b ⊔ jCore A.toSymAlg (c::l) ↔ _
      rw [prime,ih (by simp),A.core.le_iff_le]
      simp [down]
def rho (A : Alg) (x : A.D) : FG A.H := ⟨{a | A.core a≤x},by
  obtain ⟨l,hn,rfl⟩ := normal A x
  exact ⟨l,hn,Set.ext (fun a => below_join A a l hn)⟩⟩
theorem rho_order (A : Alg) (x y : A.D) : rho A x≤rho A y ↔ x≤y := by
  refine ⟨?_,fun h a ha => ha.trans h⟩
  intro h
  obtain ⟨l,hn,rfl⟩ := normal A x
  apply (join_le _ _).mpr
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact h ((below_join A a l hn).mpr ⟨a,ha,le_rfl⟩)
theorem rho_surj (A : Alg) : Function.Surjective (rho A) := by
  rintro ⟨s,l,hn,rfl⟩
  exact ⟨jCore A.toSymAlg l,Subtype.ext (Set.ext fun a => below_join A a l hn)⟩
noncomputable def repr (A : Alg) : A.D ≃o FG A.H :=
  { Equiv.ofBijective (rho A) ⟨fun x y e => le_antisymm ((rho_order A x y).mp e.le)
      ((rho_order A y x).mp e.ge),rho_surj A⟩ with map_rel_iff' := rho_order A _ _ }
private theorem rho_core (A : Alg) (a : A.H) : rho A (A.core a) = principal a := by
  apply Subtype.ext; ext z
  change A.core z≤A.core a ↔ z∈(principal a).val
  rw [principal_mem,A.core.le_iff_le]
private theorem tensor_gen [HeytingAlgebra H] (l m : List H) (hl : l≠[]) (hm : m≠[]) :
    tensor (⟨down l,l,hl,rfl⟩ : FG H) ⟨down m,m,hm,rfl⟩ =
      ⟨down (cross (·⊔·) l m),cross (·⊔·) l m,cross_ne _ hl hm,rfl⟩ := by
  apply Subtype.ext; ext z; rw [down_cross]
  change (∃ x∈down l,∃ y∈down m,z≤x⊔y) ↔ _
  constructor
  · rintro ⟨x,⟨a,ha,r⟩,y,⟨b,hb,s⟩,h⟩
    exact ⟨a,ha,b,hb,h.trans (sup_le_sup r s)⟩
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨a,⟨a,ha,le_rfl⟩,b,⟨b,hb,le_rfl⟩,h⟩
private theorem rho_gen (A : Alg) (l : List A.H) (hn : l≠[]) :
    rho A (jCore A.toSymAlg l) = ⟨down l,l,hn,rfl⟩ := Subtype.ext (Set.ext fun a => below_join A a l hn)
private theorem rho_ten (A : Alg) (x y : A.D) : rho A (A.ten x y) = tensor (rho A x) (rho A y) := by
  obtain ⟨l,hl,rfl⟩ := normal A x; obtain ⟨m,hm,rfl⟩ := normal A y
  rw [←jTen A.toSymAlg l m hl hm,rho_gen A _ (cross_ne _ hl hm),rho_gen A l hl,rho_gen A m hm,tensor_gen l m hl hm]
theorem join_principal [HeytingAlgebra H] (l : List H) (hn : l≠[]) :
    join (l.map principal) = (⟨down l,l,hn,rfl⟩ : FG H) := by
  apply le_antisymm
  · apply (join_le _ _).mpr
    rintro x hx; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact fun z hz => ⟨a,ha,(principal_mem a z).mp hz⟩
  · rintro z ⟨a,ha,h⟩
    have e : principal a ≤ join (l.map principal) := join_ge (List.mem_map_of_mem ha)
    exact e ((principal_mem a z).mpr h)
theorem gen_principal [HeytingAlgebra H] (t : FG H→FG H→FG H) (l : List H) :
    Gen (principal : H→FG H) t (join (l.map principal)) := by
  induction l with
  | nil => exact .atom ⊥
  | cons a l ih => exact .sup (.atom a) ih
abbrev canonical (H : Type) [HeytingAlgebra H] : Alg where
  H := H
  D := FG H
  core := ⟨⟨principal,fun a b e => le_antisymm (principal_le.mp e.le) (principal_le.mp e.ge)⟩,
    fun {_ _} => principal_le⟩
  top_map := rfl
  bot_map := rfl
  inf_map := principal_inf
  imp_map := principal_imp
  ten := tensor
  ten_map := fun a b => (principal_tensor a b).symm
  split := principal_split
  comm := tensor_comm
  dist := tensor_dist
  mon := tensor_mon
  wc := connected
  gen := by rintro ⟨s,l,hn,rfl⟩; rw [←join_principal l hn]; exact gen_principal tensor l

/-- 任意核心的表示：保持全体 Heyting 运算与对称张量，并将核心送为主下闭集。 -/
theorem representation (A : Alg) : ∃ e : A.D ≃o FG A.H,
    (∀ a,e (A.core a)=principal a) ∧ (∀ x y,e (x⇨y)=e x⇨e y) ∧
    ∀ x y,e (A.ten x y)=tensor (e x) (e y) :=
  ⟨repr A,rho_core A,fun x y => map_himp (repr A) x y,rho_ten A⟩
/-- 构造所得代数有限当且仅当核心有限；无限核心同样真实实现。 -/
theorem canonical_finite (H : Type) [HeytingAlgebra H] :
    Finite (canonical H).D ↔ Finite H := by
  change Finite (FG H) ↔ Finite H
  constructor
  · intro h; exact Finite.of_injective (principal : H→FG H)
      (fun a b e => le_antisymm (principal_le.mp e.le) (principal_le.mp e.ge))
  · intro h; have : Finite H := h; exact inferInstanceAs (Finite (FG H))

section Morphisms
variable {K : Type} [HeytingAlgebra H] [HeytingAlgebra K]
-- 核心同态延拓：取整个下闭集的像再向下闭合，不依赖某组选定生成元。
def fg_map (f : HeytingHom H K) (x : FG H) : FG K := ⟨{z | ∃ a∈x.val,z≤f a},by
  obtain ⟨l,hn,e⟩ := x.property
  refine ⟨l.map f,by simpa,?_⟩
  ext z; simp only [Set.mem_ofPred_eq,down,List.mem_map]
  constructor
  · rintro ⟨a,ha,h⟩; rw [e] at ha
    obtain ⟨b,hb,r⟩ := ha
    exact ⟨f b,⟨b,hb,rfl⟩,h.trans (OrderHomClass.monotone f r)⟩
  · rintro ⟨b,⟨a,ha,rfl⟩,h⟩
    exact ⟨a,by rw [e]; exact ⟨a,ha,le_rfl⟩,h⟩⟩
theorem fg_map_principal (f : HeytingHom H K) (a : H) :
    fg_map f (principal a) = principal (f a) := by
  apply Subtype.ext; ext z
  change (∃ b∈(principal a).val,z≤f b) ↔ z∈(principal (f a)).val
  simp only [principal_mem]
  exact ⟨fun ⟨b,h,k⟩ => k.trans (OrderHomClass.monotone f h),fun h => ⟨a,le_rfl,h⟩⟩
theorem fg_map_sup (f : HeytingHom H K) (x y : FG H) :
    fg_map f (x⊔y)=fg_map f x⊔fg_map f y := by
  apply Subtype.ext; ext z
  change (∃ a,(a∈x.val∨a∈y.val) ∧ z≤f a) ↔
    (∃ a∈x.val,z≤f a) ∨ (∃ a∈y.val,z≤f a)
  grind
private theorem fg_j (f : HeytingHom H K) (l : List H) :
    fg_map f (jCore (canonical H).toSymAlg l) = jCore (canonical K).toSymAlg (l.map f) := by
  change fg_map f (join (l.map principal)) = join ((l.map f).map principal)
  induction l with
  | nil => change fg_map f (principal ⊥) = principal ⊥; rw [fg_map_principal,map_bot]
  | cons a l ih => simp only [List.map_cons,join_cons,fg_map_sup,fg_map_principal,ih]
private theorem map_res (f : HeytingHom H K) (l m : List H) :
    (resGen l m).map f = resGen (l.map f) (m.map f) := by
  induction l with
  | nil => simp [resGen]
  | cons a l ih =>
    simp only [resGen,List.map_cons]
    rw [map_cross f (·⊓·) (·⊓·) (map_inf f),ih]
    simp [List.map_map,Function.comp_def,map_himp]
def fgHom (f : HeytingHom H K) : HeytingHom (FG H) (FG K) where
  toFun := fg_map f
  map_sup' := fg_map_sup f
  map_bot' := by change fg_map f (principal ⊥) = principal ⊥; rw [fg_map_principal,map_bot]
  map_inf' := by
    intro x y
    obtain ⟨l,hl,rfl⟩ := normal (canonical H) x; obtain ⟨m,hm,rfl⟩ := normal (canonical H) y
    rw [←jInf (canonical H).toSymAlg l m hl hm,fg_j,map_cross f _ _ (map_inf f),fg_j,fg_j,
      jInf (canonical K).toSymAlg _ _ (by simpa) (by simpa)]
  map_himp' := by
    intro x y
    obtain ⟨l,hl,rfl⟩ := normal (canonical H) x; obtain ⟨m,hm,rfl⟩ := normal (canonical H) y
    rw [←jRes (canonical H).toSymAlg l m hm,fg_j,map_res,fg_j,fg_j,jRes (canonical K).toSymAlg _ _ (by simpa)]
theorem fg_hom_tensor (f : HeytingHom H K) (x y : FG H) :
    fgHom f (tensor x y) = tensor (fgHom f x) (fgHom f y) := by
  change fg_map f (tensor x y) = tensor (fg_map f x) (fg_map f y)
  obtain ⟨l,hl,rfl⟩ := normal (canonical H) x; obtain ⟨m,hm,rfl⟩ := normal (canonical H) y
  change fg_map f ((canonical H).ten (jCore (canonical H).toSymAlg l) (jCore (canonical H).toSymAlg m)) =
    (canonical K).ten (fg_map f (jCore (canonical H).toSymAlg l)) (fg_map f (jCore (canonical H).toSymAlg m))
  rw [←jTen (canonical H).toSymAlg l m hl hm,fg_j,map_cross f _ _ (map_sup f),fg_j,fg_j,
      jTen (canonical K).toSymAlg _ _ (by simpa) (by simpa)]
/-- 每个核心 Heyting 同态恰有一个保持张量的依赖代数延拓。 -/
theorem hom_extension (f : HeytingHom H K) :
    ∃! g : HeytingHom (FG H) (FG K),
      (∀ a,g (principal a)=principal (f a)) ∧ ∀ x y,g (tensor x y)=tensor (g x) (g y) := by
  refine ⟨fgHom f,⟨fg_map_principal f,fg_hom_tensor f⟩,fun g h => ?_⟩
  ext x : 1
  obtain ⟨l,hn,rfl⟩ := normal (canonical H) x
  clear hn
  change g (join (l.map principal)) = fg_map f (join (l.map principal))
  induction l with
  | nil => change g ⊥ = fg_map f (principal ⊥); rw [map_bot,fg_map_principal,map_bot]; rfl
  | cons a l ih =>
    simp only [List.map_cons,join_cons,map_sup,fg_map_sup,h.1,fg_map_principal,ih]
end Morphisms
end DependenceRepresentation
