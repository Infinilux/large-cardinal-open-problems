import AbelianVariableRetractCheck
import AbelianTorsionSectionCheck

namespace AbelianQuotient
open AbelianRingRetract AbelianTaggedEpimorphism AbelianVariableRetract
universe u v
variable {I : Type u} {X : I → Type v} [DecidableEq I] [DecidableEq (Sigma X)]

private theorem ns_res_iff (m : Int) {f g : Vec Int (Sigma X)} {a b : Vec Int I}
    (ha : TaggedGraph f a) (hb : TaggedGraph g b) :
    VarKernel (fun _ => m) (f.sub g) ↔ remVec m a = remVec m b := by
  constructor
  · intro h
    ext i
    change a.coeff i % m = b.coeff i % m
    obtain ⟨k,hk⟩ := h i _ (block_sub (ha i) (hb i))
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [hk,Int.mul_emod_right])
  · intro h i z hz
    have h₁ := congrArg (fun q : Vec Int I => q.coeff i) h
    change a.coeff i % m = b.coeff i % m at h₁
    have h₂ := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h₁
    rw [sum_unique hz (block_sub (ha i) (hb i))]
    exact Int.dvd_of_emod_eq_zero h₂

/-- 原向量按常模同余核取商；等价关系是分块余数相同。 -/
def ns_res_setoid (m : Int) : Setoid (Vec Int (Sigma X)) where
  r f g := VarKernel (fun _ => m) (f.sub g)
  iseqv := {
    refl := fun f => by
      obtain ⟨a,ha⟩ := taggedGraph_total f
      exact (ns_res_iff m ha ha).mpr rfl
    symm := fun {f g} h => by
      obtain ⟨a,ha⟩ := taggedGraph_total f
      obtain ⟨b,hb⟩ := taggedGraph_total g
      exact (ns_res_iff m hb ha).mpr ((ns_res_iff m ha hb).mp h).symm
    trans := fun {f g h} hfg hgh => by
      obtain ⟨a,ha⟩ := taggedGraph_total f
      obtain ⟨b,hb⟩ := taggedGraph_total g
      obtain ⟨c,hc⟩ := taggedGraph_total h
      exact (ns_res_iff m ha hc).mpr (((ns_res_iff m ha hb).mp hfg).trans
        ((ns_res_iff m hb hc).mp hgh)) }

/-- 取商后由唯一分块余数给出图关系；不使用全体类的代表选择。 -/
def ns_res_graph (m : Int) (q : Quotient (ns_res_setoid (X := X) m)) (b : Vec Int I) : Prop :=
  ∃ f a, Quotient.mk (ns_res_setoid (X := X) m) f = q ∧ TaggedGraph f a ∧ remVec m a = b

/-- 常模商与有限支持标准余数向量之间的全域单值双射图。
    m = 2 时余数坐标即 0/1；满射只调用已有的有限支持提升。 -/
theorem ns_res_quotient (m : Int) (H : ∀ i, Nonempty (X i)) :
    (∀ q, ∃ b, ns_res_graph (X := X) m q b) ∧
    (∀ q b c, ns_res_graph (X := X) m q b → ns_res_graph (X := X) m q c → b = c) ∧
    (∀ q q' b, ns_res_graph (X := X) m q b → ns_res_graph (X := X) m q' b → q = q') ∧
    ∀ b, (∃ q, ns_res_graph (X := X) m q b) ↔ remVec m b = b := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q
    induction q using Quotient.ind with
    | _ f =>
      obtain ⟨a,ha⟩ := taggedGraph_total f
      exact ⟨remVec m a,f,a,rfl,ha,rfl⟩
  · rintro q b c ⟨f,a,hf,ha,rfl⟩ ⟨g,d,hg,hd,rfl⟩
    exact (ns_res_iff m ha hd).mp (Quotient.exact (hf.trans hg.symm))
  · rintro q q' b ⟨f,a,rfl,ha,hb⟩ ⟨g,d,rfl,hd,he⟩
    exact Quotient.sound ((ns_res_iff m ha hd).mpr (hb.trans he.symm))
  · intro b
    constructor
    · rintro ⟨_,_,a,_,_,rfl⟩
      ext i
      exact Int.emod_emod _ _
    · intro hb
      obtain ⟨f,hf⟩ := taggedGraph_surjective H b
      exact ⟨Quotient.mk (ns_res_setoid m) f,f,b,rfl,hf,hb⟩

/-- 该对应保加法：先加代表，再按坐标约化就是商上的和。 -/
theorem ns_res_add (m : Int) {f g : Vec Int (Sigma X)} {a b : Vec Int I}
    (ha : ns_res_graph m (Quotient.mk (ns_res_setoid m) f) a)
    (hb : ns_res_graph m (Quotient.mk (ns_res_setoid m) g) b) :
    ns_res_graph m (Quotient.mk (ns_res_setoid m) (f.add g)) (remVec m (a.add b)) := by
  obtain ⟨x,hx⟩ := taggedGraph_total f
  obtain ⟨y,hy⟩ := taggedGraph_total g
  obtain ⟨f',x',hf',hx',rfl⟩ := ha
  obtain ⟨g',y',hg',hy',rfl⟩ := hb
  have hx₀ := (ns_res_iff m hx' hx).mp (Quotient.exact hf')
  have hy₀ := (ns_res_iff m hy' hy).mp (Quotient.exact hg')
  rw [hx₀,hy₀]
  refine ⟨f.add g,x.add y,rfl,taggedGraph_add hx hy,?_⟩
  ext i
  change (x.coeff i + y.coeff i) % m = (x.coeff i % m + y.coeff i % m) % m
  exact Int.add_emod _ _ _

omit [DecidableEq I] in
/-- 二次情形中，标准余数向量的坐标精确地为零或一。 -/
theorem ns_res_binary (b : Vec Int I) :
    remVec 2 b = b ↔ ∀ i, b.coeff i = 0 ∨ b.coeff i = 1 := by
  constructor
  · intro h i
    have h := congrArg (fun v : Vec Int I => v.coeff i) h
    change b.coeff i % 2 = b.coeff i at h
    have hl := Int.emod_nonneg (b.coeff i) (by decide : (2 : Int) ≠ 0)
    have hu := Int.emod_lt_of_pos (b.coeff i) (by decide : 0 < (2 : Int))
    omega
  · intro h
    ext i
    change b.coeff i % 2 = b.coeff i
    rcases h i with h | h <;> rw [h] <;> decide

/-- 商上的实际加法；分块余数相等在加法下保持。 -/
def ns_quot_add (m : Int) (p q : Quotient (ns_res_setoid (X := X) m)) :
    Quotient (ns_res_setoid (X := X) m) :=
  Quotient.liftOn₂ p q (fun f g => Quotient.mk _ (f.add g)) (by
    intro f g f' g' hf hg
    obtain ⟨a,ha⟩ := taggedGraph_total f
    obtain ⟨b,hb⟩ := taggedGraph_total g
    obtain ⟨a',ha'⟩ := taggedGraph_total f'
    obtain ⟨b',hb'⟩ := taggedGraph_total g'
    have e := (ns_res_iff m ha ha').mp hf
    have d := (ns_res_iff m hb hb').mp hg
    refine Quotient.sound ((ns_res_iff m (taggedGraph_add ha hb) (taggedGraph_add ha' hb')).mpr ?_)
    ext i
    have ei := congrArg (fun v : Vec Int I => v.coeff i) e
    have di := congrArg (fun v : Vec Int I => v.coeff i) d
    change a.coeff i % m = a'.coeff i % m at ei
    change b.coeff i % m = b'.coeff i % m at di
    change (a.coeff i + b.coeff i) % m = (a'.coeff i + b'.coeff i) % m
    rw [Int.add_emod (a.coeff i),Int.add_emod (a'.coeff i),ei,di])

/-- 模二时任意商元素与自身相加为零。 -/
theorem ns_quot_char_two (q : Quotient (ns_res_setoid (X := X) 2)) :
    ns_quot_add 2 q q = Quotient.mk (ns_res_setoid 2) Vec.zero := by
  induction q using Quotient.ind with
  | _ f =>
    change Quotient.mk (ns_res_setoid 2) (f.add f) = Quotient.mk (ns_res_setoid 2) Vec.zero
    obtain ⟨a,ha⟩ := taggedGraph_total f
    refine Quotient.sound ((ns_res_iff 2 (taggedGraph_add ha ha) taggedGraph_zero).mpr ?_)
    ext i
    change (a.coeff i + a.coeff i) % 2 = 0
    omega

/-- 第 7 节的固定指数推论：一个同余商横截集给出原非空块族的多重选择。
    支持是由横截集上标准生成元的唯一代表定义的，不预选块内点。 -/
theorem ns_transversal_multiple_choice {m : Int} (hm : 2 ≤ m)
    (H : ∀ i, Nonempty (X i)) (T : Vec Int (Sigma X) → Prop)
    (hT : ∀ q : Quotient (ns_res_setoid (X := X) m),
      ∃ f, T f ∧ Quotient.mk (ns_res_setoid m) f = q ∧
        ∀ g, T g → Quotient.mk (ns_res_setoid m) g = q → g = f) :
    ∃ C : ∀ i, X i → Prop, ∀ i,
      (∃ l : List (Sigma X), ∀ x, C i x → (⟨i,x⟩ : Sigma X) ∈ l) ∧ ∃ x, C i x := by
  let C := fun (i : I) (x : X i) =>
    ∃ f, T f ∧ ns_res_graph m (Quotient.mk (ns_res_setoid m) f) (Vec.unit i) ∧
      f.coeff ⟨i,x⟩ ≠ 0
  refine ⟨C, fun i => ?_⟩
  obtain ⟨_,hu,hi,hs⟩ := ns_res_quotient m H
  have hm' : (0 : Int) < m := by omega
  have hfix : remVec m (Vec.unit i) = Vec.unit i := by
    ext j
    change (if j = i then (1 : Int) else 0) % m = (if j = i then 1 else 0)
    split <;> simp [Int.emod_eq_of_lt (by decide : (0 : Int) ≤ 1) (show 1 < m by omega)]
  obtain ⟨q,hq⟩ := (hs (Vec.unit i)).mpr hfix
  obtain ⟨f,hf,he,hone⟩ := hT q
  have hgf : ns_res_graph m (Quotient.mk (ns_res_setoid m) f) (Vec.unit i) := he.symm ▸ hq
  obtain ⟨l,hl⟩ := f.finite
  constructor
  · refine ⟨l, fun x ⟨g,hg,hgg,hx⟩ => ?_⟩
    have eq := hone g hg (hi _ _ _ hgg hq)
    exact hl ⟨i,x⟩ (eq ▸ hx)
  · obtain ⟨a,ha⟩ := taggedGraph_total f
    have hu0 := hu _ _ _ ⟨f,a,rfl,ha,rfl⟩ hgf
    have hr := congrArg (fun v : Vec Int I => v.coeff i) hu0
    have hm1 : a.coeff i % m = 1 := by simpa [remVec,Vec.unit] using hr
    obtain ⟨L,_,hc,hL⟩ := ha i
    have hx : ∃ x, blockRestrict i f x ≠ 0 := by
      apply (AbelianTorsionSection.block_support_nonempty _ L hc m ?_).1
      change val (blockRestrict i f) L % m = 1
      rw [hL,hm1]
    obtain ⟨⟨j,x⟩,hn⟩ := hx
    by_cases eq : j = i
    · subst j
      exact ⟨x,f,hf,hgf,by simpa [blockRestrict] using hn⟩
    · exact False.elim (hn (by simp [blockRestrict,eq]))

/-- 整数倍在实际同余商上下降，不需为商类选代表。 -/
def ns_quot_scale (m k : Int) (q : Quotient (ns_res_setoid (X := X) m)) :
    Quotient (ns_res_setoid (X := X) m) :=
  Quotient.liftOn q (fun f => Quotient.mk _ (f.scale k)) (by
    intro f g h
    apply Quotient.sound
    change VarKernel (fun _ => m) ((f.scale k).sub (g.scale k))
    rw [← Vec.scale_sub]
    exact var_scale k h)

/-- 所有商类均被 m 消去，故第 7 节只需对指数整除 m 的商假设横截集。 -/
theorem ns_quot_kill (m : Int) (q : Quotient (ns_res_setoid (X := X) m)) :
    ns_quot_scale m m q = Quotient.mk (ns_res_setoid m) Vec.zero := by
  induction q using Quotient.ind with
  | _ f =>
    obtain ⟨a,ha⟩ := taggedGraph_total f
    refine Quotient.sound ((ns_res_iff m (taggedGraph_scale m ha) taggedGraph_zero).mpr ?_)
    ext i
    change (m * a.coeff i) % m = 0
    exact Int.mul_emod_right m _

/-- 某块非空时，它的标准生成元被 k 消去恰好当 m 整除 k。 -/
theorem ns_quot_generator_order (m k : Int) (i : I) (x : X i) :
    ns_quot_scale m k (Quotient.mk (ns_res_setoid m) (unit i x)) =
      Quotient.mk (ns_res_setoid m) Vec.zero ↔ m ∣ k := by
  let h := ns_res_iff m (taggedGraph_scale k (taggedGraph_unit i x)) taggedGraph_zero
  constructor
  · intro e
    have q := h.mp (Quotient.exact e)
    have r := congrArg (fun v : Vec Int I => v.coeff i) q
    apply Int.dvd_of_emod_eq_zero
    simpa [remVec,Vec.unit,Vec.scale,Vec.zero] using r
  · intro d
    refine Quotient.sound (h.mpr ?_)
    ext j
    change (k * (if j = i then 1 else 0)) % m = 0
    by_cases e : j = i <;> simp [e,Int.emod_eq_zero_of_dvd d]

end AbelianQuotient
