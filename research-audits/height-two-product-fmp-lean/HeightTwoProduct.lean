module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Logic.Relation
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Choose

@[expose] public section

/-! # 高度二的积模态逻辑可失去积有限模型性

按 `ShapirovskySliusarevHeightTwoProductFMP.md` 的锯齿公式证明。 -/
namespace HeightTwoProduct
variable {ι κ α : Type}
structure Frame (ι : Type) where
  W : Type
  ne : Nonempty W
  r : ι → W → W → Prop

inductive Form (ι α : Type) where
  | bot
  | atom : α → Form ι α
  | neg : Form ι α → Form ι α
  | conj : Form ι α → Form ι α → Form ι α | imp : Form ι α → Form ι α → Form ι α
  | dia : ι → Form ι α → Form ι α | box : ι → Form ι α → Form ι α

def mf_sat (A : Frame ι) (v : α → A.W → Prop) (x : A.W) : Form ι α → Prop
  | .bot => False
  | .atom p => v p x
  | .neg p => ¬ mf_sat A v x p
  | .conj p q => mf_sat A v x p ∧ mf_sat A v x q
  | .imp p q => mf_sat A v x p → mf_sat A v x q
  | .dia i p => ∃ y, A.r i x y ∧ mf_sat A v y p
  | .box i p => ∀ y, A.r i x y → mf_sat A v y p

def mf_valid (A : Frame ι) (p : Form ι α) : Prop := ∀ v x, mf_sat A v x p

def mf_rename (f : ι → κ) : Form ι α → Form κ α
  | .bot => .bot
  | .atom p => .atom p
  | .neg p => .neg (mf_rename f p)
  | .conj p q => .conj (mf_rename f p) (mf_rename f q)
  | .imp p q => .imp (mf_rename f p) (mf_rename f q)
  | .dia i p => .dia (f i) (mf_rename f p)
  | .box i p => .box (f i) (mf_rename f p)

abbrev fr_prod (A : Frame ι) (B : Frame κ) : Frame (ι ⊕ κ) where
  W := A.W × B.W
  ne := A.ne.elim fun x => B.ne.elim fun y => ⟨(x, y)⟩
  r
    | .inl i, x, y => A.r i x.1 y.1 ∧ x.2 = y.2
    | .inr j, x, y => B.r j x.2 y.2 ∧ x.1 = y.1

def fr_log_prod (X : Frame ι) (Y : Frame κ) (p : Form (ι ⊕ κ) ℕ) : Prop :=
  ∀ (A : Frame ι) (B : Frame κ),
    (∀ q : Form ι ℕ, mf_valid X q → mf_valid A q) →
    (∀ q : Form κ ℕ, mf_valid Y q → mf_valid B q) → mf_valid (fr_prod A B) p

-- 乘积中的横、竖量词分别只改变自己的坐标。
theorem pr_sat_dia (A : Frame ι) (B : Frame κ) (v : α → (fr_prod A B).W → Prop)
    (a : A.W) (b : B.W) (j : ι ⊕ κ) (p : Form (ι ⊕ κ) α) :
    mf_sat (fr_prod A B) v (a,b) (.dia j p) ↔ match j with
      | .inl i => ∃ c, A.r i a c ∧ mf_sat (fr_prod A B) v (c,b) p
      | .inr i => ∃ d, B.r i b d ∧ mf_sat (fr_prod A B) v (a,d) p := by
  cases j
  · exact ⟨by rintro ⟨⟨c,d⟩,⟨h,rfl⟩,hp⟩; exact ⟨c,h,hp⟩,
      fun ⟨c,h,hp⟩ => ⟨(c,b),⟨h,rfl⟩,hp⟩⟩
  · exact ⟨by rintro ⟨⟨c,d⟩,⟨h,rfl⟩,hp⟩; exact ⟨d,h,hp⟩,
      fun ⟨d,h,hp⟩ => ⟨(a,d),⟨h,rfl⟩,hp⟩⟩
theorem pr_sat_box (A : Frame ι) (B : Frame κ) (v : α → (fr_prod A B).W → Prop)
    (a : A.W) (b : B.W) (j : ι ⊕ κ) (p : Form (ι ⊕ κ) α) :
    mf_sat (fr_prod A B) v (a,b) (.box j p) ↔ match j with
      | .inl i => ∀ c, A.r i a c → mf_sat (fr_prod A B) v (c,b) p
      | .inr i => ∀ d, B.r i b d → mf_sat (fr_prod A B) v (a,d) p := by
  cases j
  · exact ⟨fun h c e => h (c,b) ⟨e,rfl⟩, by rintro h ⟨c,d⟩ ⟨e,rfl⟩; exact h c e⟩
  · exact ⟨fun h d e => h (a,d) ⟨e,rfl⟩, by rintro h ⟨c,d⟩ ⟨e,rfl⟩; exact h d e⟩
private theorem pr_hsat (A : Frame ι) (B : Frame κ) (v : α → (fr_prod A B).W → Prop)
    (b : B.W) (p : Form ι α) (a : A.W) :
    mf_sat (fr_prod A B) v (a,b) (mf_rename Sum.inl p) ↔
      mf_sat A (fun n x => v n (x,b)) a p := by
  induction p generalizing a <;>
    simp only [mf_rename, pr_sat_dia, pr_sat_box, mf_sat, *]

def fr_fun (A : Frame ι) (i : ι) := ∀ a b c, A.r i a b → A.r i a c → b = c
private theorem fr_fun_iff (A : Frame ι) (i : ι) :
    mf_valid A (.imp (.dia i (.atom (0 : ℕ))) (.box i (.atom 0))) ↔ fr_fun A i := by
  constructor
  · intro h a b c e f
    exact (h (fun _ z => z = b) a ⟨b,e,rfl⟩ c f).symm
  · rintro h v a ⟨b,e,hb⟩ c f
    simpa [← h a b c e f] using hb

inductive H where | s | l | r

def hx_rel : H → (ℤ ⊕ ℤ) → (ℤ ⊕ ℤ) → Prop
  | .s, .inl _, .inl _ => True
  | .l, .inl i, .inr j => j = i
  | .r, .inl i, .inr j => j = i + 1
  | _, _, _ => False

abbrev hx_X : Frame H := ⟨ℤ ⊕ ℤ, ⟨.inl 0⟩, hx_rel⟩
def vz_T (a b : Option ℤ) : Prop := a = b ∨ a = none
abbrev vz_Z : Frame Unit := ⟨Option ℤ, ⟨none⟩, fun _ => vz_T⟩

def hx_close (A : Frame H) :=
  ∀ a u d, A.r .s a u → A.r .r u d → ∃ w, A.r .s a w ∧ A.r .l w d
private theorem hx_close_iff (A : Frame H) :
    mf_valid A (.imp (.dia .s (.dia .r (.atom (0 : ℕ)))) (.dia .s (.dia .l (.atom 0)))) ↔
      hx_close A := by
  constructor
  · intro h a u d s r
    obtain ⟨w,hw,z,hz,e⟩ := h (fun _ z => z = d) a ⟨u,s,d,r,rfl⟩
    exact ⟨w,hw,e ▸ hz⟩
  · rintro h v a ⟨u,s,d,r,hp⟩
    obtain ⟨w,hw,l⟩ := h a u d s r
    exact ⟨w,hw,d,l,hp⟩

private theorem hx_Xfun : fr_fun hx_X .l ∧ fr_fun hx_X .r := by
  constructor <;> intro a b c <;> cases a <;> cases b <;> cases c <;>
    simp_all [hx_X, hx_rel]
private theorem hx_Xclose : hx_close hx_X := by
  rintro (a|a) (u|u) (d|d) s r <;> try contradiction
  exact ⟨.inl d,trivial,rfl⟩

private theorem hx_core (A : Frame H) (B : Frame Unit)
    (h : ∀ p, fr_log_prod hx_X vz_Z p → mf_valid (fr_prod A B) p) :
    fr_fun A .l ∧ fr_fun A .r ∧ hx_close A := by
  have pull (p : Form H ℕ) (hp : mf_valid hx_X p) : mf_valid A p := by
    intro v a
    obtain ⟨b⟩ := B.ne
    exact (pr_hsat A B (fun n x => v n x.1) b p a).mp <|
      h (mf_rename Sum.inl p) (fun C D hC _ w x =>
        (pr_hsat C D w x.2 p x.1).mpr (hC p hp _ _)) _ (a,b)
  exact ⟨(fr_fun_iff A _).mp (pull _ ((fr_fun_iff hx_X _).mpr hx_Xfun.1)),
    (fr_fun_iff A _).mp (pull _ ((fr_fun_iff hx_X _).mpr hx_Xfun.2)),
    (hx_close_iff A).mp (pull _ ((hx_close_iff hx_X).mpr hx_Xclose))⟩

/-- 锯齿公式：每一行产生一次严格增加，并在所有可及列保持包含。 -/
def pr_saw : Form (H ⊕ Unit) ℕ :=
  let p := Form.atom 0
  .conj (.dia (.inl .s) (.neg .bot))
    (.conj (.box (.inl .s) (.dia (.inr ()) (.conj (.dia (.inl .l) (.neg p)) (.dia (.inl .r) p))))
      (.box (.inl .s) (.box (.inr ()) (.imp (.dia (.inl .l) p) (.dia (.inl .r) p)))))
private theorem pr_sat_saw (A : Frame H) (B : Frame Unit)
    (v : ℕ → (fr_prod A B).W → Prop) (a : A.W) (b : B.W) :
    mf_sat (fr_prod A B) v (a,b) pr_saw ↔
      (∃ u, A.r .s a u) ∧
      (∀ u, A.r .s a u → ∃ y, B.r () b y ∧
        (∃ c, A.r .l u c ∧ ¬ v 0 (c,y)) ∧ (∃ d, A.r .r u d ∧ v 0 (d,y))) ∧
      (∀ u, A.r .s a u → ∀ y, B.r () b y →
        (∃ c, A.r .l u c ∧ v 0 (c,y)) → (∃ d, A.r .r u d ∧ v 0 (d,y))) := by
  rw [pr_saw]
  simp only [mf_sat.eq_1, mf_sat.eq_2, mf_sat.eq_3, mf_sat.eq_4, mf_sat.eq_5,
    pr_sat_dia, pr_sat_box, not_false_eq_true, and_true]
private theorem pr_Xsat : ∃ (v : ℕ → (fr_prod hx_X vz_Z).W → Prop), ∃ x,
    mf_sat (fr_prod hx_X vz_Z) v x pr_saw := by
  let v : ℕ → (fr_prod hx_X vz_Z).W → Prop := fun _ x =>
    match x with | (.inr i, some j) => j < i | _ => False
  refine ⟨v, (.inl 0, none), ?_⟩
  apply (pr_sat_saw _ _ _ _ _).2
  refine ⟨⟨.inl 0, trivial⟩, ?_, ?_⟩
  · rintro (i|i) h <;> try contradiction
    exact ⟨some i, Or.inr rfl, ⟨⟨.inr i,rfl, lt_irrefl _⟩,
      ⟨.inr (i+1),rfl,by change i < i+1; omega⟩⟩⟩
  · rintro (i|i) h b _ ⟨(c|c),l,hp⟩ <;> try contradiction
    change c = i at l
    subst c
    refine ⟨.inr (i+1), rfl, ?_⟩
    cases b with
    | none => exact hp
    | some j => change j < i + 1; change j < i at hp; omega

/-- 逐行沿锯齿追踪，所得列的真值集合严格递增。 -/
theorem pr_infinite (A : Frame H) (B : Frame Unit)
    (h : ∀ p, fr_log_prod hx_X vz_Z p → mf_valid (fr_prod A B) p)
    (v : ℕ → (fr_prod A B).W → Prop) (a : A.W) (b : B.W)
    (hs : mf_sat (fr_prod A B) v (a,b) pr_saw) :
    Infinite A.W ∧ Infinite {y | B.r () b y} := by
  obtain ⟨f,g,k⟩ := hx_core A B h
  obtain ⟨here, up, across⟩ := (pr_sat_saw A B v a b).1 hs
  let P (c : A.W) : Set {y | B.r () b y} := {y | v 0 (c,y)}
  let L : Set A.W := {c | ∃ u, A.r .s a u ∧ A.r .l u c}
  have step (u : A.W) (hu : A.r .s a u) :
      ∃ c d, A.r .l u c ∧ A.r .r u d ∧ P c ⊂ P d := by
    obtain ⟨y,t,⟨c,l,hn⟩,d,r,hp⟩ := up u hu
    refine ⟨c,d,l,r,Set.ssubset_iff_exists.mpr ⟨?_,⟨y,t⟩,hp,hn⟩⟩
    intro z hz
    obtain ⟨e,re,he⟩ := across u hu z z.property ⟨c,l,hz⟩
    exact (g u d e r re).symm ▸ he
  have next (c : L) : ∃ d : L, P c ⊂ P d := by
    obtain ⟨u,hu,l⟩ := c.property
    obtain ⟨e,d,l',r,lt⟩ := step u hu
    obtain ⟨w,hw,lw⟩ := k a u d hu r
    exact ⟨⟨d,w,hw,lw⟩, (f u c e l l').symm ▸ lt⟩
  obtain ⟨u,hu⟩ := here
  obtain ⟨c,_,l,_,_⟩ := step u hu
  choose F hF using next
  let t (n : ℕ) : L := F^[n] ⟨c,u,hu,l⟩
  have ht : StrictMono (fun n => P (t n)) := strictMono_nat_of_lt_succ fun n => by
    simpa only [t, Function.iterate_succ_apply'] using hF (t n)
  have hP := Infinite.of_injective _ ht.injective
  exact ⟨Infinite.of_injective (fun n => (t n).val) (fun _ _ e => ht.injective (congrArg P e)),
    not_finite_iff_infinite.mp fun _ => hP.not_finite inferInstance⟩

def pr_fmp (X : Frame ι) (Y : Frame κ) : Prop :=
  ∃ C : Frame ι → Frame κ → Prop,
    (∀ A B, C A B → Finite A.W ∧ Finite B.W) ∧
    ∀ p, fr_log_prod X Y p ↔ ∀ A B, C A B → mf_valid (fr_prod A B) p
theorem pr_no_fmp : ¬ pr_fmp hx_X vz_Z := by
  rintro ⟨C,hfin,hchar⟩
  have h := (hchar (.neg pr_saw)).mpr fun A B hc =>
    fun v ⟨a,b⟩ hs =>
      (pr_infinite A B (fun p hp => (hchar p).mp hp A B hc) v a b hs).1.not_finite
        (hfin A B hc).1
  obtain ⟨v,x,hx⟩ := pr_Xsat
  exact h hx_X vz_Z (fun _ h => h) (fun _ h => h) v x hx

def fr_reach (A : Frame ι) : A.W → A.W → Prop :=
  Relation.ReflTransGen fun a b => ∃ i, A.r i a b
def fr_strict (A : Frame ι) (x y : A.W) := fr_reach A x y ∧ ¬ fr_reach A y x
def fr_height_two (A : Frame ι) :=
  (∃ x y, fr_strict A x y) ∧ ¬ ∃ x y z, fr_strict A x y ∧ fr_strict A y z

-- 横向只有行簇到终点的严格边；竖向只有根到叶的严格边。
private theorem hx_sink (i : ℤ) {x : hx_X.W} (h : fr_reach hx_X (.inr i) x) :
    x = .inr i := by
  induction h with
  | refl => rfl
  | @tail y z _ e ih =>
    subst y
    obtain ⟨m,e⟩ := e
    cases m <;> cases z <;> contradiction
private theorem hx_height : fr_height_two hx_X := by
  refine ⟨⟨.inl 0,.inr 0,.single ⟨.l,rfl⟩,fun h => Sum.inl_ne_inr (hx_sink _ h)⟩,?_⟩
  rintro ⟨a,(i|i),c,h,k⟩
  · cases a with
    | inl j => exact h.2 (.single ⟨.s,trivial⟩)
    | inr j => exact Sum.inl_ne_inr (hx_sink _ h.1)
  · exact k.2 ((hx_sink _ k.1) ▸ .refl)
private theorem vz_reach (a b : vz_Z.W) : fr_reach vz_Z a b ↔ vz_T a b := by
  refine ⟨fun h => ?_, fun h => .single ⟨(),h⟩⟩
  induction h with
  | refl => exact Or.inl rfl
  | tail _ e ih =>
    rcases ih with rfl | h
    · exact e.choose_spec
    · exact Or.inr h
theorem vz_single_cluster {a b : vz_Z.W}
    (h : fr_reach vz_Z a b) (k : fr_reach vz_Z b a) : a = b := by
  simp only [vz_reach, vz_T] at h k
  rcases h with rfl | h
  · rfl
  · rcases k with rfl | k
    · rfl
    · exact h.trans k.symm
private theorem vz_height : fr_height_two vz_Z := by
  refine ⟨⟨none,some 0,.single ⟨(),Or.inr rfl⟩,?_⟩,?_⟩
  · simp [vz_reach,vz_T]
  · rintro ⟨a,b,c,⟨h,h'⟩,⟨k,k'⟩⟩
    simp only [vz_reach,vz_T] at h h' k k'
    grind

/-- 有限变元公式在所有赋值下只有有限多种语义。 -/
def mf_tab (A : Frame ι) : Prop :=
  ∀ n, Finite (Set.range (fun p : Form ι (Fin n) => fun v x => mf_sat A v x p))

private theorem mf_finite_profile (A B : Frame ι) [Finite B.W] {n : ℕ}
    (f : (Fin n → A.W → Prop) → A.W → B.W) (V : Fin n → B.W → Prop)
    (a : ∀ v x p, v p x ↔ V p (f v x))
    (r : ∀ v i x z, B.r i (f v x) z ↔ ∃ y, A.r i x y ∧ f v y = z) :
    Finite (Set.range (fun p : Form ι (Fin n) => fun v x => mf_sat A v x p)) := by
  have e (p) (v) (x) : mf_sat A v x p ↔ mf_sat B V (f v x) p := by
    induction p generalizing x with
    | dia i p ih =>
      simp only [mf_sat, r, ih]
      constructor
      · rintro ⟨y,h,hp⟩; exact ⟨f v y,⟨y,h,rfl⟩,hp⟩
      · rintro ⟨_,⟨y,h,rfl⟩,hp⟩; exact ⟨y,h,hp⟩
    | box i p ih =>
      simp only [mf_sat, r, ih]
      constructor
      · rintro h _ ⟨y,hy,rfl⟩; exact h y hy
      · intro h y hy; exact h (f v y) ⟨y,hy,rfl⟩
    | atom p => exact a v x p
    | _ => simp [mf_sat, *]
  apply Set.finite_coe_iff.mpr ((Set.finite_range (fun g : Set B.W => fun v x => f v x ∈ g)).subset ?_)
  rintro _ ⟨p,rfl⟩
  exact ⟨{z | mf_sat B V z p}, funext fun v => funext fun x => propext (e p v x).symm⟩

private abbrev Vec (n : ℕ) := Set (Fin n)
private abbrev Tri (n : ℕ) := Vec n × Vec n × Vec n
private abbrev hx_type (n : ℕ) : Frame H where
  W := (Tri n × Set (Tri n)) ⊕ Vec n
  ne := ⟨.inr ∅⟩
  r
    | .s,.inl (_,S),.inl (t,U) => t ∈ S ∧ U = S
    | .l,.inl (t,_),.inr a => a = t.2.1
    | .r,.inl (t,_),.inr a => a = t.2.2
    | _,_,_ => False
private theorem hx_tab : mf_tab hx_X := by
  intro n
  let t (v : Fin n → hx_X.W → Prop) (i : ℤ) : Tri n :=
    ({p | v p (.inl i)},{p | v p (.inr i)},{p | v p (.inr (i+1))})
  let f (v : Fin n → hx_X.W → Prop) : hx_X.W → (hx_type n).W
    | .inl i => .inl (t v i,Set.range (t v))
    | .inr i => .inr {p | v p (.inr i)}
  let V (p : Fin n) : (hx_type n).W → Prop
    | .inl (q,_) => p ∈ q.1
    | .inr q => p ∈ q
  have : Finite (hx_type n).W := inferInstanceAs (Finite ((Tri n × Set (Tri n)) ⊕ Vec n))
  refine mf_finite_profile hx_X (hx_type n) f V (fun v x p => by cases x <;> rfl) ?_
  rintro v i (a|a) (⟨q,S⟩|z) <;> cases i <;>
    simp [hx_type,hx_X,hx_rel,f,Set.mem_range,Sum.exists,exists_and_right,eq_comm] <;> rfl

private abbrev vz_type (n : ℕ) : Frame Unit where
  W := (Vec n × Set (Vec n)) ⊕ Vec n
  ne := ⟨.inr ∅⟩
  r _ x y := x = y ∨ match x,y with
    | .inl (_,S),.inr a => a ∈ S
    | _,_ => False
private theorem vz_tab : mf_tab vz_Z := by
  intro n
  let f (v : Fin n → vz_Z.W → Prop) : vz_Z.W → (vz_type n).W
    | none => .inl ({p | v p none}, Set.range fun i : ℤ => {p | v p (some i)})
    | some i => .inr {p | v p (some i)}
  let V (p : Fin n) : (vz_type n).W → Prop
    | .inl (q,_) => p ∈ q
    | .inr q => p ∈ q
  have : Finite (vz_type n).W := inferInstanceAs (Finite ((Vec n × Set (Vec n)) ⊕ Vec n))
  refine mf_finite_profile vz_Z (vz_type n) f V (fun v x p => by cases x <;> rfl) ?_
  rintro v u (a|a) (z|z) <;> cases u <;>
    simp [vz_type,vz_Z,vz_T,f,Set.mem_range,Option.exists,eq_comm]

/-- 两因子高度恰为二且局部可表，竖向簇为单点，但没有积有限模型性。 -/
theorem pr_height_two_no_fmp :
    fr_height_two hx_X ∧ fr_height_two vz_Z ∧
      (∀ a b, fr_reach vz_Z a b → fr_reach vz_Z b a → a = b) ∧
      mf_tab hx_X ∧ mf_tab vz_Z ∧ ¬ pr_fmp hx_X vz_Z :=
  ⟨hx_height,vz_height,fun _ _ => vz_single_cluster,hx_tab,vz_tab,pr_no_fmp⟩
end HeightTwoProduct
