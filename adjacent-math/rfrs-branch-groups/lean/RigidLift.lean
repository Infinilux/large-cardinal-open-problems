import ExactRigidQuotient

namespace RigidQuotient

theorem wordInv_append (u v : Word) : wordInv (u++v)=wordInv v++wordInv u := by
  simp [wordInv,List.reverse_append,List.map_append]

theorem trivial_inverse_product (w : Word) : Trivial (wordInv w++w) := by
  intro v; rw [act_append,act_inverse_right,act_nil]

theorem section_inv_action {w : Word} (h : Stabilizes w) (p : Pos) :
    ActionEq (sect p (wordInv w)) (wordInv (sect p w)) := by
  have hh := trivial_sect (trivial_product_inverse w) p
  rw [section_stable_append h] at hh
  intro v
  have he := hh (act (wordInv (sect p w)) v)
  rw [act_append,act_inverse_right,act_nil] at he
  exact he

theorem rigid_inv {p : Pos} {w : Word} (h : RigidAt p w) :
    RigidAt p (wordInv w) :=
  ⟨stabilizes_inv h.1,fun q hq => action_trans (section_inv_action h.1 q)
    (trivial_inv (h.2 q hq))⟩

def Liftable (p : Pos) (u : Word) : Prop :=
  ∃ w,RigidAt p w ∧ ActionEq (sect p w) u

theorem lift_eq {p : Pos} {u v : Word} (h : Liftable p u) (he : ActionEq u v) :
    Liftable p v := by
  obtain ⟨w,hw,hh⟩ := h
  exact ⟨w,hw,action_trans hh he⟩

theorem lift_nil (p : Pos) : Liftable p [] :=
  ⟨[],⟨rfl,fun _ _ => action_refl _⟩,action_refl _⟩

theorem lift_trivial {p : Pos} {u : Word} (h : Trivial u) : Liftable p u :=
  lift_eq (lift_nil p) (action_symm h)

theorem lift_mul {p : Pos} {u v : Word} (h : Liftable p u) (h' : Liftable p v) :
    Liftable p (u++v) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,he'⟩ := h'
  refine ⟨a++b,rigid_append ha hb,?_⟩
  rw [section_stable_append ha.1]
  exact action_append he he'

theorem lift_inv {p : Pos} {u : Word} (h : Liftable p u) : Liftable p (wordInv u) := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨wordInv a,rigid_inv ha,action_trans (section_inv_action ha.1 p) (action_inv he)⟩

/-- Prefix and suffix cancellations as equalities of actual tree actions. -/
theorem cancel_middle (x y z : Word) :
    ActionEq (x++y++wordInv y++z) (x++z) := by
  intro v
  simp only [act_append,act_inverse]

theorem cancel_middle_inv (x y z : Word) :
    ActionEq (x++wordInv y++y++z) (x++z) := by
  intro v
  simp only [act_append,act_inverse_right]

def comm (u v : Word) : Word := u++v++wordInv u++wordInv v
def conj (u v : Word) : Word := u++v++wordInv u

theorem comm_action {a b c d : Word} (h : ActionEq a c) (h' : ActionEq b d) :
    ActionEq (comm a b) (comm c d) :=
  action_append (action_append (action_append h h') (action_inv h)) (action_inv h')

theorem comm_trivial_left {u : Word} (h : Trivial u) (v : Word) : Trivial (comm u v) :=
  by
    apply action_trans (comm_action h (action_refl v))
    change Trivial (v++[]++wordInv v); simpa using trivial_product_inverse v

theorem comm_trivial_right {v : Word} (h : Trivial v) (u : Word) : Trivial (comm u v) :=
  by
    apply action_trans (comm_action (action_refl u) h)
    change Trivial (u++[]++wordInv u++[]); simpa using trivial_product_inverse u

/-- A section of a conjugate by a stabilizer word is the actual
conjugate of the sections; similarly for commutators. -/
theorem section_conj {a b : Word} (ha : Stabilizes a) (hb : Stabilizes b) (p : Pos) :
    ActionEq (sect p (conj a b)) (conj (sect p a) (sect p b)) := by
  unfold conj
  rw [section_stable_append (stabilizes_append ha hb),section_stable_append ha]
  exact action_append (action_refl _) (section_inv_action ha p)

theorem section_comm {a b : Word} (ha : Stabilizes a) (hb : Stabilizes b) (p : Pos) :
    ActionEq (sect p (comm a b)) (comm (sect p a) (sect p b)) := by
  unfold comm
  rw [section_stable_append (stabilizes_append (stabilizes_append ha hb) (stabilizes_inv ha)),
    section_stable_append (stabilizes_append ha hb),section_stable_append ha]
  exact action_append (action_append (action_refl _) (section_inv_action ha p)) (section_inv_action hb p)

theorem stabilizes_conj {a b : Word} (ha : Stabilizes a) (hb : Stabilizes b) :
    Stabilizes (conj a b) := stabilizes_append (stabilizes_append ha hb) (stabilizes_inv ha)

theorem stabilizes_comm {a b : Word} (ha : Stabilizes a) (hb : Stabilizes b) :
    Stabilizes (comm a b) := stabilizes_append (stabilizes_conj ha hb) (stabilizes_inv hb)

theorem rigid_conj {p : Pos} {a b : Word} (ha : Stabilizes a) (hb : RigidAt p b) :
    RigidAt p (conj a b) := by
  refine ⟨stabilizes_conj ha hb.1,?_⟩
  intro q hq
  apply action_trans (section_conj ha hb.1 q)
  exact action_trans (action_append (action_append (action_refl _) (hb.2 q hq)) (action_refl _))
    (by simpa [Trivial] using trivial_product_inverse (sect q a))

/-- Actual strong fractality at the first vertex. -/
theorem fractal_zero (u : Word) :
    ∃ w,Stabilizes w ∧ ActionEq (sect .zero w) u := by
  have a : ∃ w,Stabilizes w ∧ ActionEq (sect .zero w) [.a] :=
    ⟨wordA0,by unfold Stabilizes; decide,action_refl _⟩
  have b : ∃ w,Stabilizes w ∧ ActionEq (sect .zero w) [.b] :=
    ⟨wordA2,by unfold Stabilizes; decide,action_refl _⟩
  have c : ∃ w,Stabilizes w ∧ ActionEq (sect .zero w) [.c] := by
    refine ⟨wordC1,by unfold Stabilizes; decide,?_⟩
    change ActionEq ([Letter.ci]++[Letter.c]++[Letter.c]) [.c]
    exact action_trivial_left (trivial_inverse_product [.c]) _
  have gen (l : Letter) : ∃ w,Stabilizes w ∧ ActionEq (sect .zero w) [l] := by
    cases l
    · exact a
    · exact b
    · exact c
    · obtain ⟨w,hw,he⟩ := a
      exact ⟨wordInv w,stabilizes_inv hw,action_trans (section_inv_action hw _) (action_inv he)⟩
    · obtain ⟨w,hw,he⟩ := b
      exact ⟨wordInv w,stabilizes_inv hw,action_trans (section_inv_action hw _) (action_inv he)⟩
    · obtain ⟨w,hw,he⟩ := c
      exact ⟨wordInv w,stabilizes_inv hw,action_trans (section_inv_action hw _) (action_inv he)⟩
  induction u with
  | nil => exact ⟨[],rfl,action_refl _⟩
  | cons l u ih =>
    obtain ⟨w,hw,he⟩ := gen l
    obtain ⟨v,hv,he'⟩ := ih
    refine ⟨w++v,stabilizes_append hw hv,?_⟩
    rw [section_stable_append hw]
    exact action_append he he'

theorem lift_conj_zero {u v : Word} (h : Liftable .zero v) :
    Liftable .zero (conj u v) := by
  obtain ⟨a,ha,he⟩ := fractal_zero u
  obtain ⟨b,hb,he'⟩ := h
  refine ⟨conj a b,rigid_conj ha hb,?_⟩
  exact action_trans (section_conj ha hb.1 _) (action_append (action_append he he') (action_inv he))

/-- The three generator commutators are supported in root zero via
the explicit source witnesses, calculated with actual sections. -/
theorem lift_basic_ab : Liftable .zero (comm [.a] [.b]) := by
  let a := wordA0
  let b := wordA2
  have ha : Stabilizes a := by unfold Stabilizes; decide
  have hb : Stabilizes b := by unfold Stabilizes; decide
  refine ⟨comm a b,⟨stabilizes_comm ha hb,?_⟩,?_⟩
  · intro q hq
    apply action_trans (section_comm ha hb q)
    cases q
    · contradiction
    · apply comm_trivial_right
      change Trivial ([Letter.b]++[Letter.bi])
      exact trivial_product_inverse [.b]
    · apply comm_trivial_left
      exact action_refl []
  · exact section_comm ha hb .zero

theorem lift_basic_ac : Liftable .zero (comm [.a] [.c]) := by
  let a := wordC0
  let b := wordC1
  have ha : Stabilizes a := by unfold Stabilizes; decide
  have hb : Stabilizes b := by unfold Stabilizes; decide
  refine ⟨comm a b,⟨stabilizes_comm ha hb,?_⟩,?_⟩
  · intro q hq
    apply action_trans (section_comm ha hb q)
    cases q
    · contradiction
    · exact comm_trivial_left (action_refl []) _
    · apply comm_trivial_right
      change Trivial ([Letter.bi]++[Letter.b])
      exact trivial_inverse_product [.b]
  · apply action_trans (section_comm ha hb .zero)
    apply comm_action (action_refl _)
    change ActionEq ([Letter.ci]++[Letter.c]++[Letter.c]) [.c]
    exact action_trivial_left (trivial_inverse_product [.c]) _

theorem lift_basic_bc : Liftable .zero (comm [.b] [.c]) := by
  let a := wordA2
  let b := wordC1
  have ha : Stabilizes a := by unfold Stabilizes; decide
  have hb : Stabilizes b := by unfold Stabilizes; decide
  refine ⟨comm a b,⟨stabilizes_comm ha hb,?_⟩,?_⟩
  · intro q hq
    apply action_trans (section_comm ha hb q)
    cases q
    · contradiction
    · apply comm_trivial_left
      change Trivial ([Letter.b]++[Letter.bi])
      exact trivial_product_inverse [.b]
    · apply comm_trivial_right
      change Trivial ([Letter.bi]++[Letter.b])
      exact trivial_inverse_product [.b]
  · apply action_trans (section_comm ha hb .zero)
    apply comm_action (action_refl _)
    change ActionEq ([Letter.ci]++[Letter.c]++[Letter.c]) [.c]
    exact action_trivial_left (trivial_inverse_product [.c]) _

/-- Commutators in either orientation and with inverse letters follow
from conjugation and inversion, checked as action identities. -/
theorem lift_comm_swap {u v : Word} (h : Liftable .zero (comm u v)) :
    Liftable .zero (comm v u) := by
  apply lift_eq (lift_inv h)
  simp [comm,wordInv_append,wordInv_involution,List.append_assoc,action_refl]

theorem lift_comm_inv_left {u v : Word} (h : Liftable .zero (comm u v)) :
    Liftable .zero (comm (wordInv u) v) := by
  apply lift_eq (lift_conj_zero (u:=wordInv u) (lift_inv h))
  intro x
  simp only [conj,comm,wordInv_append,wordInv_involution,act_append,act_inverse_right]

theorem lift_comm_inv_right {u v : Word} (h : Liftable .zero (comm u v)) :
    Liftable .zero (comm u (wordInv v)) :=
  lift_comm_swap (lift_comm_inv_left (lift_comm_swap h))

theorem comm_same_trivial (u : Word) : Trivial (comm u u) := by
  intro v
  simp only [comm,act_append,act_inverse,act_nil]

theorem lift_all_letter_comm (l k : Letter) : Liftable .zero (comm [l] [k]) := by
  have aa := lift_trivial (p:=.zero) (comm_same_trivial [.a])
  have bb := lift_trivial (p:=.zero) (comm_same_trivial [.b])
  have cc := lift_trivial (p:=.zero) (comm_same_trivial [.c])
  have ab := lift_basic_ab
  have ac := lift_basic_ac
  have bc := lift_basic_bc
  have ba := lift_comm_swap ab
  have ca := lift_comm_swap ac
  have cb := lift_comm_swap bc
  cases l <;> cases k <;>
    first | assumption | exact lift_comm_inv_left aa | exact lift_comm_inv_left ab | exact lift_comm_inv_left ac
          | exact lift_comm_inv_left ba | exact lift_comm_inv_left bb | exact lift_comm_inv_left bc
          | exact lift_comm_inv_left ca | exact lift_comm_inv_left cb | exact lift_comm_inv_left cc
          | exact lift_comm_inv_right aa | exact lift_comm_inv_right ab | exact lift_comm_inv_right ac
          | exact lift_comm_inv_right ba | exact lift_comm_inv_right bb | exact lift_comm_inv_right bc
          | exact lift_comm_inv_right ca | exact lift_comm_inv_right cb | exact lift_comm_inv_right cc
          | exact lift_comm_inv_right (lift_comm_inv_left aa) | exact lift_comm_inv_right (lift_comm_inv_left ab)
          | exact lift_comm_inv_right (lift_comm_inv_left ac) | exact lift_comm_inv_right (lift_comm_inv_left ba)
          | exact lift_comm_inv_right (lift_comm_inv_left bb) | exact lift_comm_inv_right (lift_comm_inv_left bc)
          | exact lift_comm_inv_right (lift_comm_inv_left ca) | exact lift_comm_inv_right (lift_comm_inv_left cb)
          | exact lift_comm_inv_right (lift_comm_inv_left cc)

/-- Equality modulo words admitting a rigid lift at root zero. -/
def LiftDiff (u v : Word) : Prop := Liftable .zero (u++wordInv v)

theorem diff_action {u v : Word} (h : ActionEq u v) : LiftDiff u v :=
  lift_trivial ((action_eq_iff_trivial_difference u v).mp h)

theorem diff_trans {u v w : Word} (h : LiftDiff u v) (h' : LiftDiff v w) : LiftDiff u w := by
  apply lift_eq (lift_mul h h')
  intro x
  simp only [act_append,act_inverse_right]

theorem diff_left (x : Word) {u v : Word} (h : LiftDiff u v) :
    LiftDiff (x++u) (x++v) := by
  apply lift_eq (lift_conj_zero (u:=x) h)
  rw [wordInv_append]
  simp [conj,List.append_assoc,action_refl]

theorem diff_right (x : Word) {u v : Word} (h : LiftDiff u v) :
    LiftDiff (u++x) (v++x) := by
  apply lift_eq h
  intro y
  simp only [wordInv_append,act_append,act_inverse]

theorem diff_swap (l k : Letter) : LiftDiff [l,k] [k,l] := by
  exact lift_all_letter_comm l k

theorem diff_perm {u v : Word} (h : u.Perm v) : LiftDiff u v := by
  induction h with
  | nil => exact diff_action (action_refl [])
  | cons j h ih => exact diff_left [j] ih
  | swap j k l => exact diff_right l (diff_swap k j)
  | trans _ _ ih ih' => exact diff_trans ih ih'

/-- Signed coordinate for the letter at the head of a zero-exponent word. -/
def signedCoord (l : Letter) (z : Z3) : Int :=
  match l with
  | .a => z.x | .b => z.y | .c => z.z
  | .ai => -z.x | .bi => -z.y | .ci => -z.z

theorem coord_add (l : Letter) (a b : Z3) :
    signedCoord l (a.add b)=signedCoord l a+signedCoord l b := by
  cases l <;> simp [signedCoord,Z3.add] <;> omega

theorem coord_self (l : Letter) : signedCoord l (exponent l)=1 := by cases l <;> decide

theorem coord_nonneg (l k : Letter) (h : k≠l.inv) :
    0≤signedCoord l (exponent k) := by cases l <;> cases k <;> simp_all [Letter.inv] <;> decide

theorem coord_word_nonneg (l : Letter) (w : Word) (h : l.inv∉w) :
    0≤signedCoord l (exponents w) := by
  induction w with
  | nil => cases l <;> decide
  | cons k w ih =>
    rw [exponents,coord_add]
    exact Int.add_nonneg (coord_nonneg l k (fun he => h (by simp [he]))) (ih (fun he => h (by simp [he])))

theorem inverse_mem_of_exponents_zero (l : Letter) (w : Word)
    (h : exponents (l::w)=Z3.zero) : l.inv∈w := by
  by_cases hm : l.inv∈w
  · exact hm
  · have hh := coord_word_nonneg l w hm
    have he := congrArg (signedCoord l) h
    rw [exponents,coord_add,coord_self] at he
    have hz : signedCoord l Z3.zero=0 := by cases l <;> rfl
    rw [hz] at he
    omega

theorem reduced_pair_exponents (l : Letter) (u v : Word)
    (h : exponents (l::(u++l.inv::v))=Z3.zero) :
    exponents (u++v)=Z3.zero := by
  rw [exponents,exponent_append,exponents,exponent_neg] at h
  rw [exponent_append]
  generalize h1 : exponent l=e at h
  generalize h2 : exponents u=a at h ⊢
  generalize h3 : exponents v=b at h ⊢
  cases e; cases a; cases b
  simp [Z3.add,Z3.neg,Z3.zero] at h ⊢
  omega

/-- Every zero-exponent word lifts rigidly at the first vertex. The
proof moves an inverse letter next to the first letter using actual
commutator lifts, cancels that pair and inducts on length. -/
theorem lift_zero_exponents (w : Word) (h : exponents w=Z3.zero) : Liftable .zero w := by
  have aux (n : Nat) : ∀ v : Word,v.length=n → exponents v=Z3.zero → Liftable .zero v := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hlen hzero
      cases v with
      | nil => exact lift_nil _
      | cons l w =>
        obtain ⟨u,v,he⟩ := List.mem_iff_append.mp (inverse_mem_of_exponents_zero l w hzero)
        rw [he] at hzero hlen
        have hl : (u++v).length<n := by simp at hlen ⊢; omega
        have hr := ih (u++v).length hl (u++v) rfl (reduced_pair_exponents l u v hzero)
        have hp : (l::(u++l.inv::v)).Perm (l::l.inv::(u++v)) :=
          .cons _ List.perm_middle
        have hd := diff_perm hp
        have hc : ActionEq (l::l.inv::(u++v)) (u++v) :=
          action_trivial_left (trivial_product_inverse [l]) _
        have hh := diff_trans hd (diff_action hc)
        have hfinal := lift_mul hh hr
        apply lift_eq hfinal
        intro x
        simp only [act_append,act_inverse_right,he]
  exact aux w.length w rfl h

theorem rootWord_inverse (t : Word) (p : Pos) :
    rootWord (rootWord p t) (wordInv t)=p := by
  have h := action_root (trivial_product_inverse t) p
  rw [rootWord_append] at h
  exact h

theorem rootWord_inverse_right (t : Word) (p : Pos) :
    rootWord (rootWord p (wordInv t)) t=p := by
  have h := action_root (trivial_inverse_product t) p
  rw [rootWord_append] at h
  exact h

theorem general_section_inverse (t : Word) (p : Pos) :
    ActionEq (sect (rootWord p t) (wordInv t)) (wordInv (sect p t)) := by
  have hh := trivial_sect (trivial_product_inverse t) p
  rw [section_append] at hh
  intro v
  have he := hh (act (wordInv (sect p t)) v)
  rw [act_append,act_inverse_right,act_nil] at he
  exact he

/-- Transport rigid support along any word's first-level permutation. -/
theorem transport_rigid {t w : Word} {p : Pos} (hw : RigidAt p w) :
    RigidAt (rootWord p t) (wordInv t++w++t) := by
  refine ⟨?_,?_⟩
  · unfold Stabilizes
    rw [rootWord_append,rootWord_append,stabilizes_all hw.1,rootWord_inverse_right]
  · intro q hq
    let r := rootWord q (wordInv t)
    have hr : rootWord r t=q := rootWord_inverse_right t q
    have hrp : r≠p := fun he => hq (hr.symm.trans (congrArg (fun k => rootWord k t) he))
    rw [List.append_assoc,section_append,section_stable_append hw.1]
    change Trivial (sect q (wordInv t)++(sect r w++sect r t))
    have he := general_section_inverse t r
    rw [hr] at he
    apply action_trans (action_append he (action_append (hw.2 r hrp) (action_refl _)))
    intro v
    simp only [act_append,act_nil,act_inverse_right]

theorem transport_section {t w : Word} {p : Pos} (hw : Stabilizes w) :
    ActionEq (sect (rootWord p t) (wordInv t++w++t))
      (wordInv (sect p t)++sect p w++sect p t) := by
  rw [List.append_assoc,section_append,rootWord_inverse,section_stable_append hw]
  rw [List.append_assoc]
  exact action_append (general_section_inverse t p) (action_refl _)

theorem exponent_conj_zero (s u : Word) (h : exponents u=Z3.zero) :
    exponents (conj s u)=Z3.zero := by
  unfold conj
  rw [exponent_append,exponent_append,exponent_inverse,h,Z3.add_zero,Z3.add_neg]

theorem rigid_lift_proved : RigidLiftInput := by
  intro u hu p
  let t := rep p
  have ht : rootWord .zero t=p := by cases p <;> rfl
  let s := sect .zero t
  obtain ⟨w,hw,he⟩ := lift_zero_exponents (conj s u) (exponent_conj_zero s u hu)
  refine ⟨wordInv t++w++t,?_,?_⟩
  · rw [← ht]
    exact transport_rigid hw
  · rw [← ht]
    apply action_trans (transport_section (t:=t) hw.1)
    change ActionEq (wordInv s++sect .zero w++s) u
    apply action_trans (action_append (action_append (action_refl _) he) (action_refl _))
    intro v
    simp only [conj,act_append,act_inverse_right]

#print axioms rigid_lift_proved
end RigidQuotient
