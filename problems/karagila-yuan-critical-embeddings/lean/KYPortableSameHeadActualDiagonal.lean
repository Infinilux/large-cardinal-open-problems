import KYPortableSameHeadActiveBound

/-! Membership and pair-endness also make the explicit Easton action
table absolute. The target's literal action, facts about high support,
and the ground image of head moves now give the paired diagonal law. -/

set_option Elab.async false
set_option maxHeartbeats 2150000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation InternalSeed KYGroundModel ZFSyntax
open PortableEaston
open scoped Classical
attribute [local instance] memOrder

noncomputable section
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (j : EndExtension R S)
local notation "e" => j.map

theorem end_pair_components (z : A) {x y : B} (h : e z=pair S N x y) :
    ∃ a b, e a=x ∧ e b=y := by
  have hp : S (upair S N x y) (e z) := h.symm ▸ (mem_upair S N _ _ _).mpr (.inr rfl)
  obtain ⟨c,_,hc⟩ := j.lift_member _ _ hp
  obtain ⟨a,_,ha⟩ := j.lift_member c x (hc.symm ▸ (mem_upair S N x y x).mpr (.inl rfl))
  obtain ⟨b,_,hb⟩ := j.lift_member c y (hc.symm ▸ (mem_upair S N x y y).mpr (.inr rfl))
  exact ⟨a,b,ha,hb⟩

theorem end_tuple_map (a n i d b : A) :
    e (PortableCohen.tuple R M a n i d b)=PortableCohen.tuple S N (e a) (e n) (e i) (e d) (e b) := by
  simp only [PortableCohen.tuple,j.pair_map R S M N]

theorem end_tuple_components (z : A) {a n i d b : B} (h : e z=PortableCohen.tuple S N a n i d b) :
    ∃ a' n' i' d' b', e a'=a ∧ e n'=n ∧ e i'=i ∧ e d'=d ∧ e b'=b := by
  obtain ⟨a',r₁,ea,e₁⟩ := end_pair_components R S N j z h
  obtain ⟨n',r₂,en,e₂⟩ := end_pair_components R S N j r₁ e₁
  obtain ⟨i',r₃,ei,e₃⟩ := end_pair_components R S N j r₂ e₂
  obtain ⟨d',b',ed,eb⟩ := end_pair_components R S N j r₃ e₃
  exact ⟨a',n',i',d',b',ea,en,ei,ed,eb⟩

theorem end_tuple_member (u : A) {a n i d b : B} (h : S (PortableCohen.tuple S N a n i d b) (e u)) :
    ∃ a' n' i' d' b', e a'=a ∧ e n'=n ∧ e i'=i ∧ e d'=d ∧ e b'=b ∧
      R (PortableCohen.tuple R M a' n' i' d' b') u := by
  obtain ⟨z,_,hz⟩ := j.lift_member _ _ h
  obtain ⟨a,n,i,d,b,rfl,rfl,rfl,rfl,rfl⟩ := end_tuple_components R S N j z hz
  exact ⟨a,n,i,d,b,rfl,rfl,rfl,rfl,rfl,(j.mem_iff _ _).mp ((end_tuple_map R S M N j _ _ _ _ _).symm ▸ h)⟩

theorem end_rowValue_iff (g z a n i k : A) :
    RowValue S N (e g) (e z) (e a) (e n) (e i) (e k) ↔ RowValue R M g z a n i k := by
  have mem (r : A) : S (PortableCohen.tuple S N (e a) (e n) (e i) (e r) (e z)) (e g) ↔
      R (PortableCohen.tuple R M a n i r z) g := by
    rw [← end_tuple_map R S M N j, j.mem_iff]
  have ex : (∃ r, S (PortableCohen.tuple S N (e a) (e n) (e i) r (e z)) (e g)) ↔
      ∃ r, R (PortableCohen.tuple R M a n i r z) g := by
    constructor
    · rintro ⟨r,hr⟩
      obtain ⟨_,_,_,r',_,_,_,_,rfl,_,_⟩ := end_tuple_member R S M N j g hr
      exact ⟨r',(mem r').mp hr⟩
    · rintro ⟨r,hr⟩
      exact ⟨e r,(mem r).mpr hr⟩
  exact (mem k).or ((j.map.injective.eq_iff).and (not_congr ex))

theorem end_rowValue_output (g z a n i : A) (k : B)
    (h : RowValue S N (e g) (e z) (e a) (e n) (e i) k) :
    ∃ r, e r=k ∧ RowValue R M g z a n i r := by
  rcases h with ht|⟨hk,hn⟩
  · obtain ⟨_,_,_,r,_,_,_,_,rfl,_,_⟩ := end_tuple_member R S M N j g ht
    exact ⟨r,rfl,(end_rowValue_iff R S M N j g z a n i r).mp (.inl ht)⟩
  · subst k
    exact ⟨i,rfl,(end_rowValue_iff R S M N j g z a n i i).mp (.inr ⟨rfl,hn⟩)⟩

theorem end_Move_exact (g z x : A) (y : B) :
    Move S N (e g) (e z) (e x) y ↔ ∃ t, e t=y ∧ Move R M g z x t := by
  constructor
  · rintro ⟨a,n,i,k,d,b,hx,rfl,hm⟩
    obtain ⟨a,n,i,d,b,rfl,rfl,rfl,rfl,rfl⟩ := end_tuple_components R S N j x hx
    obtain ⟨k,rfl,hm'⟩ := end_rowValue_output R S M N j g z a n i k hm
    refine ⟨PortableCohen.tuple R M a n k d b,end_tuple_map R S M N j _ _ _ _ _,a,n,i,k,d,b,?_,rfl,hm'⟩
    exact j.map.injective (hx.trans (end_tuple_map R S M N j _ _ _ _ _).symm)
  · rintro ⟨t,rfl,a,n,i,k,d,b,rfl,rfl,hm⟩
    exact ⟨e a,e n,e i,e k,e d,e b,end_tuple_map R S M N j _ _ _ _ _,
      end_tuple_map R S M N j _ _ _ _ _,(end_rowValue_iff R S M N j _ _ _ _ _ _).mpr hm⟩

theorem end_conditionImage_iff (g z p q : A) :
    ConditionImage S N (e g) (e z) (e p) (e q) ↔ ConditionImage R M g z p q := by
  constructor
  · intro h y
    constructor
    · intro hy
      obtain ⟨x,hx,hm⟩ := (h (e y)).mp ((j.mem_iff _ _).mpr hy)
      obtain ⟨x,hx₀,rfl⟩ := j.lift_member _ _ hx
      obtain ⟨t,ht,hm'⟩ := (end_Move_exact R S M N j g z x (e y)).mp hm
      exact ⟨x,hx₀,j.map.injective ht ▸ hm'⟩
    · rintro ⟨x,hx,hm⟩
      exact (j.mem_iff _ _).mp ((h (e y)).mpr
        ⟨e x,(j.mem_iff _ _).mpr hx,(end_Move_exact R S M N j g z x (e y)).mpr ⟨y,rfl,hm⟩⟩)
  · intro h y
    constructor
    · intro hy
      obtain ⟨y,hy₀,rfl⟩ := j.lift_member _ _ hy
      obtain ⟨x,hx,hm⟩ := (h y).mp hy₀
      exact ⟨e x,(j.mem_iff _ _).mpr hx,(end_Move_exact R S M N j g z x (e y)).mpr ⟨y,rfl,hm⟩⟩
    · rintro ⟨x,hx,hm⟩
      obtain ⟨x,hx₀,rfl⟩ := j.lift_member _ _ hx
      obtain ⟨y,rfl,hm'⟩ := (end_Move_exact R S M N j g z x y).mp hm
      exact (j.mem_iff _ _).mpr ((h y).mpr ⟨x,hx₀,hm'⟩)

theorem actual_ground_image_diagonal
    (J : B → A) (ele : InternalSeed.Elementary S R J)
    (P G Act g z β κ : B) (Tail H L : B)
    (targetTable : ActionTable R M (J Act) (J G) (J P) (J z))
    (sourceTotal : PortableMove.CondTotal S N P Act g)
    (hg : S g G) (fix : ∀ p, S p P → e (J p)=p)
    (fixZero : e (J z)=z) (fixBound : e (J β)=β)
    (bound : ActiveBelow S N g β) (hβ : sub S β κ)
    (highEntries : ∀ t, S t Tail → ∀ x, S x t → ∃ a n i d b,
      x=PortableCohen.tuple S N a n i d b ∧ ¬ S a κ)
    (fac : LiteralCond S P × LiteralCond S Tail ≃ LiteralCond S (e (J P)))
    (literal : ∀ p t, (fac (p,t)).val=union S N p.val t.val)
    (projExact : ∀ (q : LiteralCond S (e (J P))) p, S (pair S N q.val p) L ↔
      S (fac.symm q).2.val H ∧ p=(fac.symm q).1.val) :
    DiagonalProjection S N (e (J P)) P L (e (J Act)) Act (e (J g)) g := by
  let ρg : Fin 2 → B := ![g,G]
  have hgSrc : realize S (.mem 0 1) ρg := by change S g G; exact hg
  have hg' : R (J g) (J G) := (ele (.mem 0 1) ρg).mpr hgSrc
  have target_read (p q : A) :
      PortableMove.CondMove S N (e (J Act)) (e (J g)) (e p) (e q) ↔
        R p (J P) ∧ R q (J P) ∧ ConditionImage S N (e (J g)) z (e p) (e q) := by
    refine (end_conditionMove R S M N j _ _ _ _).trans ?_
    exact (targetTable (J g) p q).trans
      ((and_iff_right hg').trans (Iff.rfl.and (Iff.rfl.and
        ((end_conditionImage_iff R S M N j (J g) (J z) p q).symm.trans (by rw [fixZero])))))
  have targetUnique : PortableMove.CondUnique S N (e (J P)) (e (J Act)) (e (J g)) := by
    intro p q q' hp hq hq' hm hm'
    obtain ⟨p,hp₀,rfl⟩ := j.lift_member _ _ hp
    obtain ⟨q,hq₀,rfl⟩ := j.lift_member _ _ hq
    obtain ⟨q',hq'₀,rfl⟩ := j.lift_member _ _ hq'
    have e' := literal_action_unique R M targetTable p q q' hp₀ hq₀ hq'₀
      ((end_conditionMove R S M N j _ _ _ _).mp hm) ((end_conditionMove R S M N j _ _ _ _).mp hm')
    exact congrArg e e'
  apply literal_factor_diagonalProjection S N P (e (J P)) Tail H L Act (e (J Act)) g (e (J g)) z
    fac literal projExact sourceTotal targetUnique
  · intro p q hp hq hm
    have hJ := (ground_image_condition_move R S M N j J ele Act g p q).mpr hm
    have eq := ((target_read (J p) (J q)).mp hJ).2.2
    rwa [fix p hp,fix q hq] at eq
  · intro p q hp hq hm
    obtain ⟨p,hp₀,rfl⟩ := j.lift_member _ _ hp
    obtain ⟨q,hq₀,rfl⟩ := j.lift_member _ _ hq
    exact (target_read p q).mpr ⟨hp₀,hq₀,hm⟩
  · intro t ht
    exact actual_group_image_fixes_high R S M N j J ele g z β κ t fixBound bound hβ (highEntries t ht)

#print axioms end_conditionImage_iff
#print axioms actual_ground_image_diagonal
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

