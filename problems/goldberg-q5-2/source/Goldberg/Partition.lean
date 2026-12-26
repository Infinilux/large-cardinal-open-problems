import Goldberg.Reflection
/- Simultaneous representatives and the powerset of atom classes. -/
set_option autoImplicit false

namespace Goldberg
universe u
variable {X : Type u} {F : Basis X}

def Basis.Point (F : Basis X) :=
  {q : F.Q // ∃ A, F.cls A = q ∧ F.Atom A}

def Basis.Below (F : Basis X) (q r : F.Q) :=
  ∃ A B, F.cls A = q ∧ F.cls B = r ∧ F.Incl A B

/-- Order isomorphism with the full powerset. Subset is pointwise implication. -/
structure Powerset (F : Basis X) where
  code : F.Q → (F.Point → Prop)
  decode : (F.Point → Prop) → F.Q
  left : ∀ q, decode (code q) = q
  right : ∀ U, code (decode U) = U
  order : ∀ q r, F.Below q r ↔ Sub (code q) (code r)

namespace Split
variable (s : Split F)

def block (x : X) := fiber (F := F) s.r x
theorem self (x : X) : s.block x x := fun _ => Iff.rfl

theorem joint {x y z : X} (a : s.block x z) (b : s.block y z) :
    s.block x y := fun q => (b q).symm.trans (a q)

theorem read_event (A : Event X) : F.Same (s.r (F.cls A)) A :=
  F.eq_cls.mp (s.rep _)

theorem atom (logic : EM) {x : X} (hx : s.K x) : F.Atom (s.block x) := by
  apply F.atom_of_decides (s.positive x hx)
  intro A
  obtain ⟨C,hC,h⟩ := s.read_event A
  rcases logic (s.r (F.cls A) x) with pos | neg
  · exact Or.inl ⟨C,hC,fun y hy b => (h y hy).mp ((b _).mpr pos)⟩
  · exact Or.inr ⟨C,hC,fun y hy b a => neg ((b _).mp ((h y hy).mpr a))⟩

include s in
theorem atomic (logic : EM) : F.Atomic := by
  intro A p
  obtain ⟨C,hC,h⟩ := s.read_event A
  obtain ⟨x,hx,ha⟩ := p _ (F.inter s.basic hC)
  have hr := (h x hx.2).mpr ha
  let B : Event X := fun y => s.block x y ∧ A y
  have pos : F.Pos B := by
    intro D hD
    obtain ⟨y,hy,b⟩ := s.positive x hx.1 _ (F.inter hD hC)
    exact ⟨y,hy.1,b,(h y hy.2).mp ((b _).mpr hr)⟩
  refine ⟨B,fun _ hy => hy.2,F.atom_of_decides pos ?_⟩
  intro D
  rcases (s.atom logic hx.1).2.2.2.2.2 D with ⟨E,hE,k⟩ | ⟨E,hE,k⟩
  · exact Or.inl ⟨E,hE,fun y hy b => k y hy b.1⟩
  · exact Or.inr ⟨E,hE,fun y hy b => k y hy b.1⟩

variable (logic : EM)
def point (x : X) (hx : s.K x) : F.Point :=
  ⟨F.cls (s.block x),s.block x,rfl,s.atom logic hx⟩

theorem same_point {x y : X} {hx : s.K x} {hy : s.K y} :
    s.point logic x hx = s.point logic y hy ↔ s.block x y := by
  constructor
  · intro e
    have eq : F.cls (s.block x) = F.cls (s.block y) :=
      congrArg (fun z : F.Point => z.val) e
    obtain ⟨C,hC,h⟩ := F.eq_cls.mp eq
    obtain ⟨z,hz,b⟩ := s.positive x hx C hC
    exact s.joint b ((h z hz).mp b)
  · intro e
    apply Subtype.ext
    apply F.eq_cls.mpr
    refine ⟨_,F.top,fun z _ => ⟨fun b q => (b q).trans (e q).symm,?_⟩⟩
    exact fun b q => (b q).trans (e q)

theorem all_points (a : F.Point) : ∃ x, ∃ hx : s.K x, s.point logic x hx = a := by
  obtain ⟨q,A,rfl,atA⟩ := a
  obtain ⟨C,hC,h⟩ := s.read_event A
  obtain ⟨x,hx,ha⟩ := atA.1 _ (F.inter s.basic hC)
  have hr := (h x hx.2).mpr ha
  have sub : ∀ y, C y → s.block x y → A y :=
    fun y hy b => (h y hy).mp ((b _).mpr hr)
  let B : Event X := fun y => s.block x y ∧ A y
  have e : F.Same (s.block x) B :=
    ⟨C,hC,fun y hy => ⟨fun b => ⟨b,sub y hy b⟩,fun b => b.1⟩⟩
  have hB := F.pos_same e (s.positive x hx.1)
  have eq := F.atom_subset atA (A := B) (fun _ a => a.2) hB
  refine ⟨x,hx.1,Subtype.ext ?_⟩
  exact F.eq_cls.mpr (F.trans e (F.symm eq))

def code (q : F.Q) (a : F.Point) :=
  ∃ x, ∃ hx : s.K x, s.point logic x hx = a ∧ s.r q x

def pieces (U : F.Point → Prop) (x : X) :=
  ∃ hx : s.K x, U (s.point logic x hx)

theorem eval_code (q : F.Q) {x : X} (hx : s.K x) :
    s.code logic q (s.point logic x hx) ↔ s.r q x := by
  constructor
  · rintro ⟨y,hy,e,h⟩
    exact ((s.same_point logic).mp e q).mpr h
  · exact fun h => ⟨x,hx,rfl,h⟩

theorem eval_pieces (U : F.Point → Prop) {x : X} (hx : s.K x) :
    s.r (F.cls (s.pieces logic U)) x ↔ U (s.point logic x hx) := by
  obtain ⟨C,hC,h⟩ := s.read_event (s.pieces logic U)
  obtain ⟨y,hy,b⟩ := s.positive x hx _ (F.inter s.basic hC)
  have e : s.point logic y hy.1 = s.point logic x hx :=
    ((s.same_point logic).mpr b).symm
  refine (b _).symm.trans ((h y hy.2).trans ?_)
  constructor
  · rintro ⟨_,k⟩
    exact e ▸ k
  · exact fun k => ⟨hy.1,e.symm ▸ k⟩

theorem order_iff (q r : F.Q) :
    F.Below q r ↔ Sub (s.code logic q) (s.code logic r) := by
  constructor
  · rintro ⟨A,B,rfl,rfl,C,hC,ab⟩ a ⟨x,hx,e,h⟩
    obtain ⟨D,hD,k⟩ := s.read_event A
    obtain ⟨E,hE,l⟩ := s.read_event B
    obtain ⟨y,hy,b⟩ := s.positive x hx _ (F.inter hC (F.inter hD hE))
    have ay := (k y hy.2.1).mp ((b _).mpr h)
    exact ⟨x,hx,e,(b _).mp ((l y hy.2.2).mpr (ab y hy.1 ay))⟩
  · intro h
    refine ⟨_,_,s.rep q,s.rep r,_,s.basic,fun x hx a => ?_⟩
    exact (s.eval_code logic r hx).mp (h _ ((s.eval_code logic q hx).mpr a))

def powerset : Powerset F where
  code := s.code logic
  decode U := F.cls (s.pieces logic U)
  left q := by
    refine Eq.trans (F.eq_cls.mpr ?_) (s.rep q)
    refine ⟨_,s.basic,fun x hx => ?_⟩
    exact ⟨fun ⟨_,h⟩ => (s.eval_code logic q hx).mp h,
      fun h => ⟨hx,(s.eval_code logic q hx).mpr h⟩⟩
  right U := by
    funext a
    obtain ⟨x,hx,rfl⟩ := s.all_points logic a
    exact propext ((s.eval_code logic _ hx).trans (s.eval_pieces logic U hx))
  order := s.order_iff logic

end Split
end Goldberg
