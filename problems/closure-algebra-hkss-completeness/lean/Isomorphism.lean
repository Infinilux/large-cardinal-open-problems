import Closure

namespace HKSS

structure HeytingHom {H K : Type} (A : Heyting H) (B : Heyting K) where
  fn : H → K
  order : ∀ {a b}, A.le a b → B.le (fn a) (fn b)
  bot : fn A.bot = B.bot
  top : fn A.top = B.top
  meet : ∀ a b, fn (A.meet a b) = B.meet (fn a) (fn b)
  join : ∀ a b, fn (A.join a b) = B.join (fn a) (fn b)
  imp : ∀ a b, fn (A.imp a b) = B.imp (fn a) (fn b)

structure HeytingIso {H K : Type} (A : Heyting H) (B : Heyting K) where
  toHom : HeytingHom A B
  fromHom : HeytingHom B A
  left_inv : ∀ a, fromHom.fn (toHom.fn a)=a
  right_inv : ∀ b, toHom.fn (fromHom.fn b)=b

def BTerm.map {H K : Type} (f : H → K) : BTerm H → BTerm K
  | .atom a => .atom (f a)
  | .bot => .bot
  | .top => .top
  | .neg x => .neg (x.map f)
  | .meet x y => .meet (x.map f) (y.map f)
  | .join x y => .join (x.map f) (y.map f)

namespace HeytingHom
variable {H K : Type} {A : Heyting H} {B : Heyting K}
variable (f : HeytingHom A B)

/-- Inverse image of a prime filter under a bounded lattice homomorphism. -/
def pull (P : B.PrimeFilter) : A.PrimeFilter where
  has := fun a => P.has (f.fn a)
  top_mem := by rw [f.top]; exact P.top_mem
  bot_not_mem := by rw [f.bot]; exact P.bot_not_mem
  upward := fun ha h => P.upward ha (f.order h)
  meet_mem := by intro a b ha hb; rw [f.meet]; exact P.meet_mem ha hb
  prime := by intro a b h; rw [f.join] at h; exact P.prime h

theorem eval_map (P : B.PrimeFilter) (t : BTerm H) :
    B.eval P (t.map f.fn) ↔ A.eval (f.pull P) t := by
  induction t <;> simp_all [BTerm.map,Heyting.eval,pull]

/-- The actual induced Boolean map on generated truth sets. -/
def envMap (x : A.Envelope) : B.Envelope :=
  ⟨fun P => x.val (f.pull P),by
    obtain ⟨t,ht⟩ := x.property
    refine ⟨t.map f.fn,?_⟩
    funext P
    rw [ht]
    exact propext (f.eval_map P t).symm⟩

theorem map_term (t : BTerm H) : f.envMap (A.ofTerm t)=B.ofTerm (t.map f.fn) :=
  B.env_ext fun P => (f.eval_map P t).symm

theorem map_embed (h : H) : f.envMap (A.embed h)=B.embed (f.fn h) := rfl

theorem map_bot : f.envMap A.envBot=B.envBot := rfl
theorem map_top : f.envMap A.envTop=B.envTop := rfl
theorem map_neg (x : A.Envelope) : f.envMap (A.envNeg x)=B.envNeg (f.envMap x) := rfl
theorem map_meet (x y : A.Envelope) :
    f.envMap (A.envMeet x y)=B.envMeet (f.envMap x) (f.envMap y) := rfl
theorem map_join (x y : A.Envelope) :
    f.envMap (A.envJoin x y)=B.envJoin (f.envMap x) (f.envMap y) := rfl

theorem map_order {x y : A.Envelope} (h : A.envLE x y) :
    B.envLE (f.envMap x) (f.envMap y) := fun P => h (f.pull P)

end HeytingHom

namespace HeytingIso
variable {H K : Type} {A : Heyting H} {B : Heyting K}
variable (f : HeytingIso A B)

theorem pull_left (P : A.PrimeFilter) :
    f.toHom.pull (f.fromHom.pull P)=P := by
  have h : (f.toHom.pull (f.fromHom.pull P)).has=P.has := by
    funext x; change P.has (f.fromHom.fn (f.toHom.fn x))=P.has x
    rw [f.left_inv]
  generalize hq : f.toHom.pull (f.fromHom.pull P) = Q at h ⊢
  cases Q; cases P; cases h; rfl

theorem pull_right (P : B.PrimeFilter) :
    f.fromHom.pull (f.toHom.pull P)=P := by
  have h : (f.fromHom.pull (f.toHom.pull P)).has=P.has := by
    funext x; change P.has (f.toHom.fn (f.fromHom.fn x))=P.has x
    rw [f.right_inv]
  generalize hq : f.fromHom.pull (f.toHom.pull P) = Q at h ⊢
  cases Q; cases P; cases h; rfl

theorem map_left (x : A.Envelope) : f.fromHom.envMap (f.toHom.envMap x)=x := by
  apply A.env_ext
  intro P; change x.val (f.toHom.pull (f.fromHom.pull P)) ↔ x.val P
  rw [f.pull_left]

theorem map_right (x : B.Envelope) : f.toHom.envMap (f.fromHom.envMap x)=x := by
  apply B.env_ext
  intro P; change x.val (f.fromHom.pull (f.toHom.pull P)) ↔ x.val P
  rw [f.pull_right]

theorem map_order_iff {x y : A.Envelope} :
    B.envLE (f.toHom.envMap x) (f.toHom.envMap y) ↔ A.envLE x y := by
  constructor
  · intro h
    have h' := f.fromHom.map_order h
    rwa [f.map_left,f.map_left] at h'
  · exact f.toHom.map_order

variable (e : Nat → H) (he : ∀ a, ∃ n,e n=a)
variable (d : Nat → K) (hd : ∀ b, ∃ n,d n=b)
include e he d hd

theorem map_interior (x : A.Envelope) :
    f.toHom.envMap (A.interior x)=B.interior (f.toHom.envMap x) := by
  apply B.env_antisymm
  · change B.envLE (f.toHom.envMap (A.embed (A.interiorTerm (A.represent x)))) _
    rw [f.toHom.map_embed]
    apply (B.interior_max d hd _ _).mp
    exact f.toHom.map_order (A.interior_below e he x)
  · let b := B.interiorTerm (B.represent (f.toHom.envMap x))
    change B.envLE (B.embed b) _
    have h : B.envLE (B.embed b) (f.toHom.envMap x) := B.interior_below d hd _
    have h' := f.fromHom.map_order h
    rw [f.fromHom.map_embed,f.map_left] at h'
    have h'' := f.toHom.map_order ((A.interior_max e he _ _).mp h')
    rw [f.toHom.map_embed,f.right_inv] at h''
    exact h''

theorem map_closure (x : A.Envelope) :
    f.toHom.envMap (A.closure x)=B.closure (f.toHom.envMap x) := by
  unfold Heyting.closure
  rw [f.toHom.map_neg,f.map_interior e he d hd,f.toHom.map_neg]

end HeytingIso

/-- An actual isomorphism of the Boolean algebras with interior. For a
closure-algebra isomorphism the interior law follows by Boolean duality. -/
structure EnvelopeHom {H K : Type} (A : Heyting H) (B : Heyting K) where
  fn : A.Envelope → B.Envelope
  bot : fn A.envBot=B.envBot
  top : fn A.envTop=B.envTop
  neg : ∀ x, fn (A.envNeg x)=B.envNeg (fn x)
  meet : ∀ x y, fn (A.envMeet x y)=B.envMeet (fn x) (fn y)
  join : ∀ x y, fn (A.envJoin x y)=B.envJoin (fn x) (fn y)
  interior : ∀ x, fn (A.interior x)=B.interior (fn x)

structure EnvelopeIso {H K : Type} (A : Heyting H) (B : Heyting K) where
  toHom : EnvelopeHom A B
  fromHom : EnvelopeHom B A
  left_inv : ∀ a, fromHom.fn (toHom.fn a)=a
  right_inv : ∀ b, toHom.fn (fromHom.fn b)=b

namespace HeytingIso
variable {H K : Type} {A : Heyting H} {B : Heyting K}

def symm (f : HeytingIso A B) : HeytingIso B A :=
  ⟨f.fromHom,f.toHom,f.right_inv,f.left_inv⟩

variable (f : HeytingIso A B) (e : Nat → H) (he : ∀ a, ∃ n,e n=a)
    (d : Nat → K) (hd : ∀ b, ∃ n,d n=b)

def toEnvelopeHom : EnvelopeHom A B :=
  ⟨f.toHom.envMap,f.toHom.map_bot,f.toHom.map_top,f.toHom.map_neg,
    f.toHom.map_meet,f.toHom.map_join,f.map_interior e he d hd⟩

def toEnvelopeIso : EnvelopeIso A B :=
  ⟨f.toEnvelopeHom e he d hd,f.symm.toEnvelopeHom d hd e he,f.map_left,f.map_right⟩

end HeytingIso

namespace EnvelopeHom
variable {H K : Type} {A : Heyting H} {B : Heyting K}
variable (f : EnvelopeHom A B)

theorem map_closure (x : A.Envelope) : f.fn (A.closure x)=B.closure (f.fn x) := by
  unfold Heyting.closure
  rw [f.neg,f.interior,f.neg]

theorem map_ofTerm {g : H → K} (hg : ∀ a, f.fn (A.embed a)=B.embed (g a)) (t : BTerm H) :
    f.fn (A.ofTerm t)=B.ofTerm (t.map g) := by
  induction t with
  | atom a => exact hg a
  | bot => exact f.bot
  | top => exact f.top
  | neg t ih =>
    change f.fn (A.envNeg (A.ofTerm t))=B.envNeg (B.ofTerm (t.map g))
    rw [f.neg,ih]
  | meet s t hs ht =>
    change f.fn (A.envMeet (A.ofTerm s) (A.ofTerm t))=B.envMeet (B.ofTerm (s.map g)) (B.ofTerm (t.map g))
    rw [f.meet,hs,ht]
  | join s t hs ht =>
    change f.fn (A.envJoin (A.ofTerm s) (A.ofTerm t))=B.envJoin (B.ofTerm (s.map g)) (B.ofTerm (t.map g))
    rw [f.join,hs,ht]

variable (e : Nat → H) (he : ∀ a, ∃ n,e n=a)
    (d : Nat → K) (hd : ∀ b, ∃ n,d n=b)

noncomputable def restrict (a : H) : K :=
  B.interiorTerm (B.represent (f.fn (A.embed a)))

include e he
theorem restrict_embed (a : H) :
    B.embed (f.restrict a)=f.fn (A.embed a) := by
  change B.interior (f.fn (A.embed a))=_
  rw [← f.interior,A.interior_embed e he]

include d hd
noncomputable def restrict_isHom : HeytingHom A B where
  fn := f.restrict
  order := by
    intro a b hab
    apply (B.embed_order d hd _ _).mp
    rw [f.restrict_embed e he,f.restrict_embed e he]
    have hh : A.envMeet (A.embed a) (A.embed b)=A.embed a := by
      rw [← A.embed_meet,A.meet_eq_left hab]
    have hm := congrArg f.fn hh
    rw [f.meet] at hm
    intro P hp
    have hpm : (B.envMeet (f.fn (A.embed a)) (f.fn (A.embed b))).val P := by rw [hm]; exact hp
    exact hpm.2
  bot := by
    apply B.embed_injective d hd
    rw [f.restrict_embed e he,A.embed_bot,B.embed_bot,f.bot]
  top := by
    apply B.embed_injective d hd
    rw [f.restrict_embed e he,A.embed_top,B.embed_top,f.top]
  meet := by
    intro a b; apply B.embed_injective d hd
    rw [f.restrict_embed e he,A.embed_meet,f.meet,B.embed_meet,f.restrict_embed e he,f.restrict_embed e he]
  join := by
    intro a b; apply B.embed_injective d hd
    rw [f.restrict_embed e he,A.embed_join,f.join,B.embed_join,f.restrict_embed e he,f.restrict_embed e he]
  imp := by
    intro a b; apply B.embed_injective d hd
    rw [f.restrict_embed e he,← A.implication_recovered e he,f.interior,f.join,f.neg,
      ← B.implication_recovered d hd,f.restrict_embed e he,f.restrict_embed e he]

end EnvelopeHom

namespace EnvelopeIso
variable {H K : Type} {A : Heyting H} {B : Heyting K}
variable (f : EnvelopeIso A B) (e : Nat → H) (he : ∀ a, ∃ n,e n=a)
    (d : Nat → K) (hd : ∀ b, ∃ n,d n=b)

noncomputable def toHeytingIso : HeytingIso A B where
  toHom := f.toHom.restrict_isHom e he d hd
  fromHom := f.fromHom.restrict_isHom d hd e he
  left_inv := by
    intro a
    apply A.embed_injective e he
    change A.embed (f.fromHom.restrict (f.toHom.restrict a))=A.embed a
    rw [f.fromHom.restrict_embed d hd,f.toHom.restrict_embed e he,f.left_inv]
  right_inv := by
    intro a
    apply B.embed_injective d hd
    change B.embed (f.toHom.restrict (f.fromHom.restrict a))=B.embed a
    rw [f.toHom.restrict_embed e he,f.fromHom.restrict_embed d hd,f.right_inv]

theorem extension_recovers (x : A.Envelope) :
    (f.toHeytingIso e he d hd).toHom.envMap x=f.toHom.fn x := by
  rw [← A.represent_eq x]
  rw [HeytingHom.map_term,f.toHom.map_ofTerm (fun a => (f.toHom.restrict_embed e he a).symm)]
  rfl

end EnvelopeIso

theorem HeytingIso.restriction_recovers {H K : Type} {A : Heyting H} {B : Heyting K}
    (f : HeytingIso A B) (e : Nat → H) (he : ∀ a, ∃ n,e n=a)
    (d : Nat → K) (hd : ∀ b, ∃ n,d n=b) (a : H) :
    ((f.toEnvelopeIso e he d hd).toHeytingIso e he d hd).toHom.fn a=f.toHom.fn a := by
  apply B.embed_injective d hd
  change B.embed ((f.toEnvelopeIso e he d hd).toHom.restrict a)=B.embed (f.toHom.fn a)
  rw [EnvelopeHom.restrict_embed _ e he]
  exact f.toHom.map_embed a

#print axioms HeytingIso.map_closure
#print axioms EnvelopeIso.extension_recovers
#print axioms HeytingIso.restriction_recovers

end HKSS
