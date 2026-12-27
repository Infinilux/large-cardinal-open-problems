import KYGroundAtomicTable
import KYGroundRulePresentation

/-! Ground membership formulas for the actual coded atomic row rules.
The order graph is an explicit ground parameter and must represent the
actual condition order. Every quantified variable here is a ground object. -/

namespace KYGroundModel.GroundAtomic

open KYForcingNames KYForcingNames.Atomic GroundTables GroundDischarge GroundHS
open KaragilaYuan.InternalLos

universe u
variable {P : Type u} [Preorder P]

/-- Actual order relation, represented on exact condition codes. -/
structure PosetCodes (C : CodedGround P) (enc : P → ZFSet.{u}) where
  conditions : GroundType C
  order : GroundType C
  complete : ∀ p, enc p ∈ conditions.1
  exactCode : ∀ c ∈ conditions.1, ∃ p, enc p = c
  correct : ∀ p q, ZFSet.pair (enc p) (enc q) ∈ order.1 ↔ p ≤ q

omit [Preorder P] in
private theorem paired_ground (C : CodedGround P) (M : GroundModelZF C)
    {a b : ZFSet.{u}} (ha : a ∈ C.ground) (hb : b ∈ C.ground) :
    ZFSet.pair a b ∈ C.ground :=
  pair_ground C M (singleton_ground C M ha) (pair_ground C M ha hb)

omit [Preorder P] in
private theorem paired_components (C : CodedGround P) {a b : ZFSet.{u}}
    (h : ZFSet.pair a b ∈ C.ground) : a ∈ C.ground ∧ b ∈ C.ground := by
  have hg : ({a,b} : ZFSet.{u}) ∈ C.ground := C.transitive (ZFSet.mem_pair.mpr (.inr rfl)) h
  exact ⟨C.transitive (ZFSet.mem_pair.mpr (.inl rfl)) hg,
    C.transitive (ZFSet.mem_pair.mpr (.inr rfl)) hg⟩

/-- Look up the actual pair of a coded node and a coded condition/tag key. -/
def cellAt {n : ℕ} (T a b p t : Fin n) : Formula n :=
  .ex (.ex (.and (pairAt 1 a.succ.succ b.succ.succ)
    (.and (pairAt 0 p.succ.succ t.succ.succ) (pairMemAt T.succ.succ 1 0))))

omit [Preorder P] in
theorem realize_cellAt (C : CodedGround P) (M : GroundModelZF C) {n : ℕ}
    (T a b p t : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (cellAt T a b p t) ρ ↔
      ZFSet.pair (ZFSet.pair (ρ a).1 (ρ b).1) (ZFSet.pair (ρ p).1 (ρ t).1) ∈ (ρ T).1 := by
  simp only [cellAt, realize, ground_realize_pairAt C M, realize_pairMemAt C M]
  change (∃ x y : GroundType C, x.1 = ZFSet.pair (ρ a).1 (ρ b).1 ∧
    y.1 = ZFSet.pair (ρ p).1 (ρ t).1 ∧ ZFSet.pair x.1 y.1 ∈ (ρ T).1) ↔ _
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    rwa [hx,hy] at h
  · intro h
    exact ⟨⟨_,paired_ground C M (ρ a).2 (ρ b).2⟩,
      ⟨_,paired_ground C M (ρ p).2 (ρ t).2⟩,rfl,rfl,h⟩

/-- A local predecessor changes exactly one side to an immediate child. -/
def lowerAt {n : ℕ} (lo hi conditions : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.and
    (pairAt lo.succ.succ.succ.succ 3 2)
    (.and (pairAt hi.succ.succ.succ.succ 1 0)
      (Axioms.disj
        (.and (.eq 2 0) (childAt 1 3 conditions.succ.succ.succ.succ))
        (.and (.eq 3 1) (childAt 0 2 conditions.succ.succ.succ.succ))))))))

theorem realize_lowerAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (D : PosetCodes C enc) {n : ℕ}
    (lo hi conditions : Fin n) (ρ : Fin n → GroundType C)
    (hc : ρ conditions = D.conditions) (he : C.condCode = enc) :
    realize GroundMem (lowerAt lo hi conditions) ρ ↔ lowerNode enc (ρ lo).1 (ρ hi).1 := by
  rw [show lowerNode enc (ρ lo).1 (ρ hi).1 ↔
    ∃ a b x y : GroundType C, (ρ lo).1 = ZFSet.pair a.1 b.1 ∧
      (ρ hi).1 = ZFSet.pair x.1 y.1 ∧
      ((b = y ∧ Edge enc x.1 a.1) ∨ (a = x ∧ Edge enc y.1 b.1)) by
    constructor
    · rintro ⟨a,b,x,y,h₁,h₂,h₃⟩
      obtain ⟨ha,hb⟩ := paired_components C (h₁ ▸ (ρ lo).2)
      obtain ⟨hx,hy⟩ := paired_components C (h₂ ▸ (ρ hi).2)
      refine ⟨⟨a,ha⟩,⟨b,hb⟩,⟨x,hx⟩,⟨y,hy⟩,h₁,h₂,?_⟩
      rcases h₃ with ⟨h,h'⟩ | ⟨h,h'⟩
      · exact .inl ⟨Subtype.ext h,h'⟩
      · exact .inr ⟨Subtype.ext h,h'⟩
    · rintro ⟨a,b,x,y,h₁,h₂,h₃⟩
      refine ⟨a.1,b.1,x.1,y.1,h₁,h₂,?_⟩
      rcases h₃ with ⟨h,h'⟩ | ⟨h,h'⟩
      · exact .inl ⟨congrArg Subtype.val h,h'⟩
      · exact .inr ⟨congrArg Subtype.val h,h'⟩]
  simp only [lowerAt, realize, ground_realize_pairAt C M, Axioms.realize_disj]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  have hfull : ∀ p, C.condCode p ∈ (ρ conditions).1 := by rw [hc,he]; exact D.complete
  have hex : ∀ c ∈ (ρ conditions).1, ∃ p, C.condCode p = c := by rw [hc,he]; exact D.exactCode
  have left := realize_childAt C M (1 : Fin (n+4)) 3 conditions.succ.succ.succ.succ
    (extend y (extend x (extend b (extend a ρ)))) hfull hex
  have right := realize_childAt C M (0 : Fin (n+4)) 2 conditions.succ.succ.succ.succ
    (extend y (extend x (extend b (extend a ρ)))) hfull hex
  unfold CodeChild at left right
  rw [he] at left right
  exact Iff.rfl.and (Iff.rfl.and ((Iff.rfl.and left).or (Iff.rfl.and right)))

private def eqSliceAt {n : ℕ} (forward : Bool)
    (T a b p conditions ord tag : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 conditions.succ)
    (Axioms.all (Axioms.imp (pairMemAt (if forward then a.succ.succ else b.succ.succ) 1 0)
      (Axioms.all (Axioms.imp
        (.and (.mem 0 conditions.succ.succ.succ)
          (.and (pairMemAt ord.succ.succ.succ 0 p.succ.succ.succ)
            (pairMemAt ord.succ.succ.succ 0 2)))
        (cellAt T.succ.succ.succ (if forward then 1 else a.succ.succ.succ)
          (if forward then b.succ.succ.succ else 1) 0 tag.succ.succ.succ))))))

private theorem realize_eqSliceAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (D : PosetCodes C enc) {n : ℕ} (forward : Bool)
    (T a b p conditions ord tag : Fin n) (ρ : Fin n → GroundType C)
    (hc : ρ conditions = D.conditions) (ho : ρ ord = D.order)
    (q : P) (hq : (ρ p).1 = enc q) (t : Tag) (ht : (ρ tag).1 = t.code) :
    realize GroundMem (eqSliceAt forward T a b p conditions ord tag) ρ ↔
      ∀ r c, ZFSet.pair (enc r) c ∈ (if forward then (ρ a).1 else (ρ b).1) →
        ∀ s ≤ q, s ≤ r → bitAt enc (ρ T).1
          (if forward then c else (ρ a).1) (if forward then (ρ b).1 else c) s t := by
  have hshape :
      realize GroundMem (eqSliceAt forward T a b p conditions ord tag) ρ ↔
        ∀ r : GroundType C, r.1 ∈ D.conditions.1 → ∀ c : GroundType C,
          ZFSet.pair r.1 c.1 ∈ (if forward then (ρ a).1 else (ρ b).1) →
          ∀ s : GroundType C, s.1 ∈ D.conditions.1 ∧
            ZFSet.pair s.1 (enc q) ∈ D.order.1 ∧ ZFSet.pair s.1 r.1 ∈ D.order.1 →
            ZFSet.pair (ZFSet.pair (if forward then c.1 else (ρ a).1)
              (if forward then (ρ b).1 else c.1)) (ZFSet.pair s.1 t.code) ∈ (ρ T).1 := by
    cases forward <;> simp only [eqSliceAt, Axioms.realize_all, Axioms.realize_imp, realize,
      realize_pairMemAt C M, realize_cellAt C M, Bool.false_eq_true, ↓reduceIte]
    all_goals
      apply forall_congr'
      intro r
      refine imp_congr ?_ ?_
      · change r.1 ∈ (ρ conditions).1 ↔ _
        rw [hc]
      · apply forall_congr'
        intro c
        apply imp_congr_right
        intro _
        apply forall_congr'
        intro s
        apply imp_congr
        · change (s.1 ∈ (ρ conditions).1 ∧ ZFSet.pair s.1 (ρ p).1 ∈ (ρ ord).1 ∧
            ZFSet.pair s.1 r.1 ∈ (ρ ord).1) ↔ _
          rw [hc,ho,hq]
        · change ZFSet.pair _ (ZFSet.pair s.1 (ρ tag).1) ∈ (ρ T).1 ↔ _
          rw [ht]
          rfl
  rw [hshape]
  constructor
  · intro h r c hc s hsq hsr
    let r' : GroundType C := ⟨enc r,C.transitive (D.complete r) D.conditions.2⟩
    let s' : GroundType C := ⟨enc s,C.transitive (D.complete s) D.conditions.2⟩
    have hE : (if forward then (ρ a).1 else (ρ b).1) ∈ C.ground := by
      cases forward <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (ρ b).2
      · exact (ρ a).2
    let c' : GroundType C := ⟨c,(pair_components_ground C hE hc).2⟩
    exact h r' (D.complete r) c' hc s' ⟨D.complete s,(D.correct s q).mpr hsq,(D.correct s r).mpr hsr⟩
  · intro h r hr c hc s hs
    obtain ⟨r',he⟩ := D.exactCode r.1 hr
    obtain ⟨s',hf⟩ := D.exactCode s.1 hs.1
    rw [← he] at hc
    have hq' := hs.2.1
    have hr' := hs.2.2
    rw [← hf] at hq' hr'
    rw [← he] at hr'
    rw [← hf]
    exact h r' c.1 hc s' ((D.correct s' q).mp hq') ((D.correct s' r').mp hr')

private def memSliceAt {n : ℕ} (forward : Bool)
    (T a b p conditions ord tag : Fin n) : Formula n :=
  let last : Formula (n+4) := .and
    (pairMemAt (if forward then b.succ.succ.succ.succ else a.succ.succ.succ.succ) 1 0)
    (.and (pairMemAt ord.succ.succ.succ.succ 2 1)
      (cellAt T.succ.succ.succ.succ (if forward then a.succ.succ.succ.succ else 0)
        (if forward then 0 else b.succ.succ.succ.succ) 2 tag.succ.succ.succ.succ))
  let witness : Formula (n+1) := .ex (.and (.mem 0 conditions.succ.succ)
    (.and (pairMemAt ord.succ.succ 0 1) (.ex (.and (.mem 0 conditions.succ.succ.succ) (.ex last)))))
  Axioms.all (Axioms.imp (.and (.mem 0 conditions.succ)
    (pairMemAt ord.succ 0 p.succ)) witness)

private theorem realize_memSliceAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (D : PosetCodes C enc) {n : ℕ} (forward : Bool)
    (T a b p conditions ord tag : Fin n) (ρ : Fin n → GroundType C)
    (hc : ρ conditions = D.conditions) (ho : ρ ord = D.order)
    (q : P) (hq : (ρ p).1 = enc q) (t : Tag) (ht : (ρ tag).1 = t.code) :
    realize GroundMem (memSliceAt forward T a b p conditions ord tag) ρ ↔
      ∀ r ≤ q, ∃ s ≤ r, ∃ p' c,
        ZFSet.pair (enc p') c ∈ (if forward then (ρ b).1 else (ρ a).1) ∧
        s ≤ p' ∧ bitAt enc (ρ T).1
          (if forward then (ρ a).1 else c) (if forward then c else (ρ b).1) s t := by
  have hshape :
      realize GroundMem (memSliceAt forward T a b p conditions ord tag) ρ ↔
        ∀ r : GroundType C, r.1 ∈ D.conditions.1 ∧ ZFSet.pair r.1 (enc q) ∈ D.order.1 →
          ∃ s : GroundType C, s.1 ∈ D.conditions.1 ∧ ZFSet.pair s.1 r.1 ∈ D.order.1 ∧
          ∃ p' : GroundType C, p'.1 ∈ D.conditions.1 ∧ ∃ c : GroundType C,
            ZFSet.pair p'.1 c.1 ∈ (if forward then (ρ b).1 else (ρ a).1) ∧
            ZFSet.pair s.1 p'.1 ∈ D.order.1 ∧
            ZFSet.pair (ZFSet.pair (if forward then (ρ a).1 else c.1)
              (if forward then c.1 else (ρ b).1)) (ZFSet.pair s.1 t.code) ∈ (ρ T).1 := by
    cases forward <;> simp only [memSliceAt, Axioms.realize_all, Axioms.realize_imp, realize,
      realize_pairMemAt C M, realize_cellAt C M, Bool.false_eq_true, ↓reduceIte]
    all_goals
      apply forall_congr'
      intro r
      apply imp_congr
      · change (r.1 ∈ (ρ conditions).1 ∧ ZFSet.pair r.1 (ρ p).1 ∈ (ρ ord).1) ↔ _
        rw [hc, ho, hq]
      · apply exists_congr
        intro s
        apply and_congr
        · change s.1 ∈ (ρ conditions).1 ↔ _
          rw [hc]
        · apply and_congr
          · change ZFSet.pair s.1 r.1 ∈ (ρ ord).1 ↔ _
            rw [ho]
          · apply exists_congr
            intro p'
            apply and_congr
            · change p'.1 ∈ (ρ conditions).1 ↔ _
              rw [hc]
            · apply exists_congr
              intro c
              apply and_congr Iff.rfl
              apply and_congr
              · change ZFSet.pair s.1 p'.1 ∈ (ρ ord).1 ↔ _
                rw [ho]
              · change ZFSet.pair _ (ZFSet.pair s.1 (ρ tag).1) ∈ (ρ T).1 ↔ _
                rw [ht]
                rfl
  rw [hshape]
  constructor
  · intro h r hr
    let r' : GroundType C := ⟨enc r,C.transitive (D.complete r) D.conditions.2⟩
    obtain ⟨s, hs, hsr, p', hp', c, hc, hsp, hL⟩ := h r' ⟨D.complete r,(D.correct r q).mpr hr⟩
    obtain ⟨s', he⟩ := D.exactCode s.1 hs
    obtain ⟨p'', hf⟩ := D.exactCode p'.1 hp'
    rw [← he] at hsr hsp hL
    rw [← hf] at hsp hc
    exact ⟨s', (D.correct s' r).mp hsr, p'', c.1, hc,(D.correct s' p'').mp hsp,hL⟩
  · intro h r hr
    obtain ⟨r',he⟩ := D.exactCode r.1 hr.1
    have hr' := hr.2
    rw [← he] at hr'
    obtain ⟨s,hs,p',c,hc,hsp,hL⟩ := h r' ((D.correct r' q).mp hr')
    let s' : GroundType C := ⟨enc s,C.transitive (D.complete s) D.conditions.2⟩
    let p'' : GroundType C := ⟨enc p',C.transitive (D.complete p') D.conditions.2⟩
    have hE : (if forward then (ρ b).1 else (ρ a).1) ∈ C.ground := by
      cases forward <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (ρ a).2
      · exact (ρ b).2
    let c' : GroundType C := ⟨c,(pair_components_ground C hE hc).2⟩
    refine ⟨s',D.complete s,?_,p'',D.complete p',c',hc,(D.correct s p').mpr hsp,hL⟩
    rw [← he]
    exact (D.correct s r').mpr hs

/-- Parse the node/key and apply the three ordinary atomic clauses.
Tags are actual ground parameters, not new predicate symbols. -/
def atomicRowAt {n : ℕ} (node T key conditions ord eqTag leftTag rightTag : Fin n) : Formula n :=
  let up (i : Fin n) := i.succ.succ.succ.succ
  let eqRow : Formula (n+4) :=
    .and (eqSliceAt true (up T) 3 2 1 (up conditions) (up ord) (up leftTag))
      (eqSliceAt false (up T) 3 2 1 (up conditions) (up ord) (up rightTag))
  let leftRow := memSliceAt true (up T) 3 2 1 (up conditions) (up ord) (up eqTag)
  let rightRow := memSliceAt false (up T) 3 2 1 (up conditions) (up ord) (up eqTag)
  let which := Axioms.disj (.and (.eq 0 (up eqTag)) eqRow)
    (Axioms.disj (.and (.eq 0 (up leftTag)) leftRow) (.and (.eq 0 (up rightTag)) rightRow))
  .ex (.ex (.ex (.ex (.and (pairAt (up node) 3 2)
    (.and (pairAt (up key) 1 0) (.and (.mem 1 (up conditions)) which))))))

/-- The internally expressed row agrees with the actual code-level atomic
recursor's row. No forcing table truth is presumed in this formula. -/
theorem realize_atomicRowAt (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (D : PosetCodes C enc) {n : ℕ}
    (node T key conditions ord eqTag leftTag rightTag : Fin n) (ρ : Fin n → GroundType C)
    (hc : ρ conditions = D.conditions) (ho : ρ ord = D.order)
    (hEq : (ρ eqTag).1 = Tag.equal.code)
    (hLeft : (ρ leftTag).1 = Tag.member.code)
    (hRight : (ρ rightTag).1 = Tag.reversed.code) :
    realize GroundMem (atomicRowAt node T key conditions ord eqTag leftTag rightTag) ρ ↔
      evalBit enc (ρ node).1 (ρ T).1 (ρ key).1 := by
  simp only [atomicRowAt, realize, Axioms.realize_disj, ground_realize_pairAt C M]
  constructor
  · rintro ⟨a,b,p,t,hn,hk,hp,h⟩
    have hp' : p.1 ∈ D.conditions.1 := by
      change p.1 ∈ (ρ conditions).1 at hp
      rwa [hc] at hp
    obtain ⟨q,hq⟩ := D.exactCode p.1 hp'
    let e := extend t (extend p (extend b (extend a ρ)))
    rcases h with ⟨he,hl,hr⟩ | ⟨he,hl⟩ | ⟨he,hr⟩
    · refine ⟨a.1,b.1,q,.equal,hn,?_ , ?_⟩
      · change (ρ key).1 = ZFSet.pair p.1 t.1 at hk
        have ht : t.1 = Tag.equal.code := (congrArg Subtype.val he).trans hEq
        rwa [cell, ← ht, hq] 
      · exact ⟨(realize_eqSliceAt C M enc D true T.succ.succ.succ.succ 3 2 1
          conditions.succ.succ.succ.succ ord.succ.succ.succ.succ leftTag.succ.succ.succ.succ
          e hc ho q hq.symm .member hLeft).mp hl,
          (realize_eqSliceAt C M enc D false T.succ.succ.succ.succ 3 2 1
            conditions.succ.succ.succ.succ ord.succ.succ.succ.succ rightTag.succ.succ.succ.succ
            e hc ho q hq.symm .reversed hRight).mp hr⟩
    · refine ⟨a.1,b.1,q,.member,hn,?_ , ?_⟩
      · change (ρ key).1 = ZFSet.pair p.1 t.1 at hk
        have ht : t.1 = Tag.member.code := (congrArg Subtype.val he).trans hLeft
        rwa [cell, ← ht, hq]
      · exact (realize_memSliceAt C M enc D true T.succ.succ.succ.succ 3 2 1
          conditions.succ.succ.succ.succ ord.succ.succ.succ.succ eqTag.succ.succ.succ.succ
          e hc ho q hq.symm .equal hEq).mp hl
    · refine ⟨a.1,b.1,q,.reversed,hn,?_ , ?_⟩
      · change (ρ key).1 = ZFSet.pair p.1 t.1 at hk
        have ht : t.1 = Tag.reversed.code := (congrArg Subtype.val he).trans hRight
        rwa [cell, ← ht, hq]
      · exact (realize_memSliceAt C M enc D false T.succ.succ.succ.succ 3 2 1
          conditions.succ.succ.succ.succ ord.succ.succ.succ.succ eqTag.succ.succ.succ.succ
          e hc ho q hq.symm .equal hEq).mp hr
  · rintro ⟨a,b,p,t,hn,hk,h⟩
    obtain ⟨ha,hb⟩ := paired_components C (hn ▸ (ρ node).2)
    let a' : GroundType C := ⟨a,ha⟩
    let b' : GroundType C := ⟨b,hb⟩
    let p' : GroundType C := ⟨enc p,C.transitive (D.complete p) D.conditions.2⟩
    have hpg : GroundMem p' (ρ conditions) := by
      rw [hc]
      exact D.complete p
    cases t with
    | equal =>
      let e := extend (ρ eqTag) (extend p' (extend b' (extend a' ρ)))
      have hkey : (ρ key).1 = ZFSet.pair p'.1 (ρ eqTag).1 := by simpa only [hEq, cell] using hk
      refine ⟨a',b',p',ρ eqTag,hn,hkey,hpg,.inl ⟨rfl,?_ ,?_⟩⟩
      · exact (realize_eqSliceAt C M enc D true T.succ.succ.succ.succ 3 2 1
          conditions.succ.succ.succ.succ ord.succ.succ.succ.succ leftTag.succ.succ.succ.succ
          e hc ho p rfl .member hLeft).mpr h.1
      · exact (realize_eqSliceAt C M enc D false T.succ.succ.succ.succ 3 2 1
          conditions.succ.succ.succ.succ ord.succ.succ.succ.succ rightTag.succ.succ.succ.succ
          e hc ho p rfl .reversed hRight).mpr h.2
    | member =>
      let e := extend (ρ leftTag) (extend p' (extend b' (extend a' ρ)))
      have hkey : (ρ key).1 = ZFSet.pair p'.1 (ρ leftTag).1 := by simpa only [hLeft, cell] using hk
      refine ⟨a',b',p',ρ leftTag,hn,hkey,hpg,.inr (.inl ⟨rfl,?_⟩)⟩
      exact (realize_memSliceAt C M enc D true T.succ.succ.succ.succ 3 2 1
          conditions.succ.succ.succ.succ ord.succ.succ.succ.succ eqTag.succ.succ.succ.succ
          e hc ho p rfl .equal hEq).mpr h
    | reversed =>
      let e := extend (ρ rightTag) (extend p' (extend b' (extend a' ρ)))
      have hkey : (ρ key).1 = ZFSet.pair p'.1 (ρ rightTag).1 := by simpa only [hRight, cell] using hk
      refine ⟨a',b',p',ρ rightTag,hn,hkey,hpg,.inr (.inr ⟨rfl,?_⟩)⟩
      exact (realize_memSliceAt C M enc D false T.succ.succ.succ.succ 3 2 1
          conditions.succ.succ.succ.succ ord.succ.succ.succ.succ eqTag.succ.succ.succ.succ
          e hc ho p rfl .equal hEq).mpr h

omit [Preorder P] in
private theorem tag_code_ground (C : CodedGround P) (M : GroundModelZF C) (t : Tag) :
    (t.code : ZFSet.{u}) ∈ C.ground := by
  have h₀ := empty_ground C M
  have h₁ := singleton_ground C M h₀
  cases t
  · exact h₀
  · exact h₁
  · exact pair_ground C M h₀ h₁

omit [Preorder P] in
private theorem tagSet_ground (C : CodedGround P) (M : GroundModelZF C) :
    (tagSet : ZFSet.{u}) ∈ C.ground := by
  let A : ZFSet.{u} := {Tag.equal.code}
  let B : ZFSet.{u} := {Tag.member.code, Tag.reversed.code}
  have hA : A ∈ C.ground := singleton_ground C M (tag_code_ground C M .equal)
  have hB : B ∈ C.ground := pair_ground C M (tag_code_ground C M .member) (tag_code_ground C M .reversed)
  have h : (tagSet : ZFSet.{u}) = ZFSet.sUnion ({A,B} : ZFSet.{u}) := by
    rw [ZFSet.sUnion_pair]
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_union]
    change z ∈ insert Tag.equal.code ({Tag.member.code, Tag.reversed.code} : ZFSet.{u}) ↔ _
    rw [ZFSet.mem_insert_iff]
    exact (ZFSet.mem_singleton (x := z) (y := Tag.equal.code)).symm.or Iff.rfl
  exact h.symm ▸ sUnion_ground C M (pair_ground C M hA hB)

private def atomParams (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (D : PosetCodes C enc) : Fin 5 → GroundType C :=
  extend D.conditions (extend D.order
    (extend ⟨Tag.equal.code,tag_code_ground C M .equal⟩
      (extend ⟨Tag.member.code,tag_code_ground C M .member⟩
        (extend ⟨Tag.reversed.code,tag_code_ground C M .reversed⟩ Axioms.emptyEnv))))

/-- A fully checked pure presentation of the actual lower and bit rule:
there is no remaining local truth-table definability parameter. -/
def rulePresentation (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (B : Bounds enc)
    (D : PosetCodes C enc) (he : C.condCode = enc) : RulePresentation C (rule enc inj B) where
  parameters := 5
  env := atomParams C M enc D
  lowerFormula := lowerAt 0 1 2
  bitFormula := atomicRowAt 0 1 2 3 4 5 6 7
  lower_correct b a :=
    realize_lowerAt C M enc D 0 1 2 (extend b (extend a (atomParams C M enc D))) rfl he
  bit_correct a T i :=
    realize_atomicRowAt C M enc D 0 1 2 3 4 5 6 7
      (extend a (extend T (extend i (atomParams C M enc D)))) rfl rfl rfl rfl rfl

theorem groundRules_codedAtomic (C : CodedGround P) (M : GroundModelZF C)
    (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (B : Bounds enc)
    (D : PosetCodes C enc) (he : C.condCode = enc) (hcond : B.conditions = D.conditions.1)
    (hLeft : B.left ∈ C.ground) (hRight : B.right ∈ C.ground) :
    GroundRules C (rule enc inj B) := by
  refine groundRulesOfPresentation C M _ (rulePresentation C M enc inj B D he) ?_ ?_
  · exact prod_ground C M hLeft hRight
  · change ZFSet.prod B.conditions tagSet ∈ C.ground
    rw [hcond]
    exact prod_ground C M D.conditions.2 (tagSet_ground C M)

/-- Existence of the exact genuine familiar atomic table in the actual
ground, on any supplied child-closed ground pair bounds. Only the actual
condition set and order graph are additional coded parameters; neither
atomic forcing definability nor existence of any partial/total table is
assumed. -/
theorem coded_atomic_table_in_ground (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (B : Bounds enc) (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (D : PosetCodes (CanonicalDecoder.codedGround enc inj V hV) enc)
    (hcond : B.conditions = D.conditions.1)
    (hLeft : B.left ∈ V) (hRight : B.right ∈ V) :
    ∃ T ∈ V, ∀ a ∈ B.left, ∀ b ∈ B.right, ∀ x y,
      CanonicalDecoder.decode enc inj a = some x → CanonicalDecoder.decode enc inj b = some y →
      ∀ p, (bitAt enc T a b p .equal ↔ EqForce p x y) ∧
        (bitAt enc T a b p .member ↔ MemForce p x y) ∧
        (bitAt enc T a b p .reversed ↔ RevMemForce p x y) :=
  total_atomic_ground_table enc inj B V hV M
    (groundRules_codedAtomic _ M enc inj B D rfl hcond hLeft hRight)

#print axioms realize_cellAt
#print axioms realize_lowerAt
#print axioms realize_atomicRowAt
#print axioms rulePresentation
#print axioms groundRules_codedAtomic
#print axioms coded_atomic_table_in_ground

end KYGroundModel.GroundAtomic
