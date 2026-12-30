import Envelope

namespace HKSS.Heyting

variable {H : Type} (A : Heyting H)

def envBot : A.Envelope := A.ofTerm .bot
def envTop : A.Envelope := A.ofTerm .top

def envNeg (x : A.Envelope) : A.Envelope :=
  ⟨fun p => ¬ x.val p,by
    obtain ⟨t,ht⟩ := x.property
    exact ⟨.neg t,by rw [ht]; rfl⟩⟩

def envMeet (x y : A.Envelope) : A.Envelope :=
  ⟨fun p => x.val p ∧ y.val p,by
    obtain ⟨s,hs⟩ := x.property
    obtain ⟨t,ht⟩ := y.property
    exact ⟨.meet s t,by rw [hs,ht]; rfl⟩⟩

def envJoin (x y : A.Envelope) : A.Envelope :=
  ⟨fun p => x.val p ∨ y.val p,by
    obtain ⟨s,hs⟩ := x.property
    obtain ⟨t,ht⟩ := y.property
    exact ⟨.join s t,by rw [hs,ht]; rfl⟩⟩

theorem env_ext {x y : A.Envelope} (h : ∀ p, x.val p ↔ y.val p) : x=y :=
  Subtype.ext (funext fun p => propext (h p))

theorem env_antisymm {x y : A.Envelope} (h : A.envLE x y) (k : A.envLE y x) : x=y :=
  A.env_ext fun p => ⟨h p,k p⟩

theorem env_refl (x : A.Envelope) : A.envLE x x := fun _ h => h

theorem env_trans {x y z : A.Envelope} (h : A.envLE x y) (k : A.envLE y z) :
    A.envLE x z := fun p hp => k p (h p hp)

theorem embed_meet (a b : H) :
    A.embed (A.meet a b) = A.envMeet (A.embed a) (A.embed b) :=
  A.env_ext fun p => PrimeFilter.meet_iff A p a b

theorem embed_join (a b : H) :
    A.embed (A.join a b) = A.envJoin (A.embed a) (A.embed b) :=
  A.env_ext fun p => PrimeFilter.join_iff A p a b

theorem embed_bot : A.embed A.bot = A.envBot :=
  A.env_ext fun p => ⟨p.bot_not_mem,False.elim⟩

theorem embed_top : A.embed A.top = A.envTop :=
  A.env_ext fun p => ⟨fun _ => trivial,fun _ => p.top_mem⟩

noncomputable def represent (x : A.Envelope) : BTerm H :=
  Classical.choose x.property

theorem represent_eq (x : A.Envelope) : A.ofTerm (A.represent x)=x :=
  Subtype.ext (Classical.choose_spec x.property).symm

/-- Greatest embedded Heyting element below the Boolean envelope element. -/
noncomputable def interior (x : A.Envelope) : A.Envelope :=
  A.embed (A.interiorTerm (A.represent x))

variable (e : Nat → H) (he : ∀ x, ∃ n,e n=x)
include e he

theorem interior_term (t : BTerm H) : A.interior (A.ofTerm t)=A.embed (A.interiorTerm t) := by
  unfold interior
  rw [A.interior_independent e he (A.represent_eq (A.ofTerm t))]

theorem interior_below (x : A.Envelope) : A.envLE (A.interior x) x := by
  unfold interior
  have h := (A.interior_greatest e he (A.interiorTerm (A.represent x)) (A.represent x)).mpr (A.refl _)
  rwa [A.represent_eq] at h

theorem interior_max (x : A.Envelope) (h : H) :
    A.envLE (A.embed h) x ↔ A.envLE (A.embed h) (A.interior x) := by
  have h₁ := A.interior_greatest e he h (A.represent x)
  rw [A.represent_eq] at h₁
  exact h₁.trans (A.embed_order e he _ _).symm

theorem interior_embed (h : H) : A.interior (A.embed h)=A.embed h := by
  apply A.env_antisymm (A.interior_below e he _)
  exact (A.interior_max e he _ h).mp (A.env_refl _)

theorem interior_idem (x : A.Envelope) : A.interior (A.interior x)=A.interior x :=
  A.interior_embed e he _

theorem interior_mono {x y : A.Envelope} (h : A.envLE x y) :
    A.envLE (A.interior x) (A.interior y) :=
  (A.interior_max e he y _).mp (A.env_trans (A.interior_below e he x) h)

theorem interior_top : A.interior A.envTop=A.envTop := by
  rw [← A.embed_top,A.interior_embed e he]

theorem interior_meet (x y : A.Envelope) :
    A.interior (A.envMeet x y)=A.envMeet (A.interior x) (A.interior y) := by
  apply A.env_antisymm
  · intro p hp
    exact ⟨A.interior_mono e he (x := A.envMeet x y) (y := x) (fun _ h => h.1) p hp,
      A.interior_mono e he (x := A.envMeet x y) (y := y) (fun _ h => h.2) p hp⟩
  · have h : A.envLE (A.envMeet (A.interior x) (A.interior y)) (A.envMeet x y) :=
      fun p hp => ⟨A.interior_below e he x p hp.1,A.interior_below e he y p hp.2⟩
    change A.envLE (A.envMeet (A.embed (A.interiorTerm (A.represent x)))
      (A.embed (A.interiorTerm (A.represent y)))) _ at h ⊢
    rw [← A.embed_meet] at h ⊢
    exact (A.interior_max e he _ _).mp h

noncomputable def closure (x : A.Envelope) : A.Envelope :=
  A.envNeg (A.interior (A.envNeg x))


omit e he in
theorem envNeg_invol (x : A.Envelope) : A.envNeg (A.envNeg x)=x := by
  classical
  apply A.env_ext
  intro p; change (¬¬x.val p) ↔ x.val p
  simp

omit e he in
theorem envNeg_join (x y : A.Envelope) :
    A.envNeg (A.envJoin x y)=A.envMeet (A.envNeg x) (A.envNeg y) :=
  A.env_ext fun _ => not_or

omit e he in
theorem envNeg_meet (x y : A.Envelope) :
    A.envNeg (A.envMeet x y)=A.envJoin (A.envNeg x) (A.envNeg y) := by
  classical
  apply A.env_ext
  intro p
  change (¬ (x.val p ∧ y.val p)) ↔ (¬x.val p ∨ ¬y.val p)
  by_cases h : x.val p <;> simp [h]

omit e he in
theorem envNeg_bot : A.envNeg A.envBot=A.envTop :=
  A.env_ext fun _ => by change (¬ False) ↔ True; simp

omit e he in
theorem envNeg_top : A.envNeg A.envTop=A.envBot :=
  A.env_ext fun _ => by change (¬ True) ↔ False; simp

theorem closure_bot : A.closure A.envBot=A.envBot := by
  rw [closure,A.envNeg_bot,A.interior_top e he,A.envNeg_top]

theorem closure_extensive (x : A.Envelope) : A.envLE x (A.closure x) := by
  intro p hp hn
  exact A.interior_below e he (A.envNeg x) p hn hp

theorem closure_idem (x : A.Envelope) : A.closure (A.closure x)=A.closure x := by
  simp only [closure,A.envNeg_invol,A.interior_idem e he]

theorem closure_join (x y : A.Envelope) :
    A.closure (A.envJoin x y)=A.envJoin (A.closure x) (A.closure y) := by
  rw [closure,A.envNeg_join,A.interior_meet e he,A.envNeg_meet]
  rfl

theorem open_iff (x : A.Envelope) :
    A.interior x=x ↔ ∃ h : H, A.embed h=x := by
  constructor
  · intro h; exact ⟨_,h⟩
  · rintro ⟨h,rfl⟩; exact A.interior_embed e he h

theorem implication_recovered (a b : H) :
    A.interior (A.envJoin (A.envNeg (A.embed a)) (A.embed b)) = A.embed (A.imp a b) := by
  have heq : A.envJoin (A.envNeg (A.embed a)) (A.embed b) = A.ofTerm (.join (.neg (.atom a)) (.atom b)) := rfl
  rw [heq,A.interior_term e he]
  apply congrArg (A.embed)
  change A.meet (A.imp (A.meet a A.top) (A.join A.bot b)) A.top = A.imp a b
  rw [A.meet_top,A.meet_top]
  have h : A.join A.bot b=b :=
    A.antisymm (A.join_le (A.bot_le b) (A.refl b)) (A.le_join_right _ _)
  rw [h]

#print axioms interior_meet
#print axioms closure_join
#print axioms implication_recovered
end HKSS.Heyting
