import KYPortableTailBoolean

/-! One complete equality/membership induction step of the factor
comparison. Positive edge witnesses commute with tail projection by
literal rows and directedness; the Boolean laws handle the quantifiers. -/

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open scoped Classical
universe u v w
variable {P : Type u} {T : Type v} {A : Type w}
variable [Preorder P] [Preorder T]

def Witness {X : Type*} [Preorder X] (edges : X → A → A → Prop)
    (root : A) (D : X → A → Prop) (p : X) : Prop :=
  ∃ q y, edges q root y ∧ p≤q ∧ D p y

structure AtomKernel (X : Type*) (A : Type*) [Preorder X] where
  edge : X → A → A → Prop
  eq : X → A → A → Prop
  mem : X → A → A → Prop
  eqMono : ∀ {q p a b}, q≤p → eq p a b → eq q a b
  eqSymm : ∀ {p a b}, eq p a b → eq p b a
  memWitness : ∀ p a b, mem p a b ↔ Reg₁ (Witness edge b (fun q y => eq q a y)) p
  eqWitness : ∀ p a b, eq p a b ↔
    Neg₁ (fun q => Witness edge a (fun r y => Neg₁ (fun s => mem s y b) r) q ∨
      Witness edge b (fun r y => Neg₁ (fun s => mem s y a) r) q) p

variable (U : AtomKernel (P × T) A) (V : AtomKernel P A)
variable (H : Set T) (f : A → A)

def ProductMemWitness (a b : A) (p : P) (t : T) : Prop :=
  Witness U.edge b (fun q y => U.eq q a y) (p,t)

def ProductEqWitness (a b : A) (p : P) (t : T) : Prop :=
  Witness U.edge a (fun r y => Neg₁ (fun s => U.mem s y b) r) (p,t) ∨
    Witness U.edge b (fun r y => Neg₁ (fun s => U.mem s y a) r) (p,t)

def Goes (a b : A) : Prop :=
  (∀ p, Proj H (fun q t => U.eq (q,t) a b) p ↔ V.eq p (f a) (f b)) ∧
  (∀ p, Proj H (fun q t => U.mem (q,t) a b) p ↔ V.mem p (f a) (f b)) ∧
  (∀ p, Proj H (fun q t => U.mem (q,t) b a) p ↔ V.mem p (f b) (f a))

def Child (b a : A) : Prop := ∃ q, U.edge q a b

def ExactRows : Prop :=
  ∀ a p z, V.edge p (f a) z ↔ ∃ t∈H, ∃ b, U.edge (p,t) a b ∧ z=f b

structure TailAtomDecisions (S : A → Prop) : Prop where
  memWitness : ∀ a b, S a → S b → MeetsDecisions H (ProductMemWitness U a b)
  negMemWitness : ∀ a b, S a → S b → MeetsDecisions H (Neg₂ (ProductMemWitness U a b))
  eqWitness : ∀ a b, S a → S b → MeetsDecisions H (ProductEqWitness U a b)
  mem : ∀ a b, S a → S b → MeetsDecisions H (fun p t => U.mem (p,t) a b)

private theorem witness_down {X : Type*} [Preorder X] {edge : X → A → A → Prop}
    {a : A} {D : X → A → Prop}
    (h : ∀ {q p y}, q≤p → D p y → D q y) {q p : X} (hp : q≤p) :
    Witness edge a D p → Witness edge a D q := by
  rintro ⟨r,y,hy,hr,hd⟩
  exact ⟨r,y,hy,hp.trans hr,h hp hd⟩

private theorem kernel_mem_down {X : Type*} [Preorder X] (B : AtomKernel X A)
    {q p : X} {a b : A} (hp : q≤p) (hm : B.mem p a b) :
    B.mem q a b := by
  apply (B.memWitness q a b).mpr
  exact fun r hr => (B.memWitness p a b).mp hm r (hr.trans hp)

variable (dir : ∀ {h t : T}, h∈H → t∈H → ∃ s∈H, s≤h ∧ s≤t)
variable (up : ∀ {h t : T}, h∈H → h≤t → t∈H)

include dir up in
private theorem project_witness (rows : ExactRows U V H f)
    (root : A) (D : P → T → A → Prop) (E : P → A → Prop)
    (mono : ∀ {p t h y}, h≤t → D p t y → D p h y)
    (agree : ∀ y, Child U y root → ∀ p, Proj H (fun q t => D q t y) p ↔ E p (f y))
    (p : P) :
    Proj H (fun q t => Witness U.edge root (fun s y => D s.1 s.2 y) (q,t)) p ↔
      Witness V.edge (f root) E p := by
  constructor
  · rintro ⟨t,ht,⟨q,h⟩,y,hy,hq,hD⟩
    exact ⟨q,f y,(rows root q (f y)).mpr ⟨h,up ht hq.2,y,hy,rfl⟩,hq.1,
      (agree y ⟨(q,h),hy⟩ p).mp ⟨t,ht,hD⟩⟩
  · rintro ⟨q,z,hz,hq,hE⟩
    obtain ⟨h,hh,y,hy,rfl⟩ := (rows root q z).mp hz
    obtain ⟨t,ht,hD⟩ := (agree y ⟨(q,h),hy⟩ p).mpr hE
    obtain ⟨s,hs,hsh,hst⟩ := dir hh ht
    exact ⟨s,hs,(q,h),y,hy,⟨hq,hsh⟩,mono hst hD⟩

private theorem prod_neg₁_eq (D : P × T → Prop) (p : P) (t : T) :
    Neg₁ D (p,t) ↔ Neg₂ (fun q h => D (q,h)) p t := by
  constructor
  · intro h q hq s hs
    exact h (q,s) ⟨hq,hs⟩
  · rintro h ⟨q,s⟩ hs
    exact h q hs.1 s hs.2

private theorem prod_reg₁_eq (D : P × T → Prop) (p : P) (t : T) :
    Reg₁ D (p,t) ↔ Reg₂ (fun q h => D (q,h)) p t := by
  rw [reg₁_dense,reg₂_dense]
  constructor
  · intro h q hq s hs
    obtain ⟨⟨r,t'⟩,hr,hd⟩ := h (q,s) ⟨hq,hs⟩
    exact ⟨r,hr.1,t',hr.2,hd⟩
  · rintro h ⟨q,s⟩ hs
    obtain ⟨r,hr,t',ht',hd⟩ := h q hs.1 s hs.2
    exact ⟨(r,t'),⟨hr,ht'⟩,hd⟩

private theorem kernel_eq_flip {X : Type*} [Preorder X] (B : AtomKernel X A) (p : X) (a b : A) :
    B.eq p a b ↔ B.eq p b a :=
  ⟨B.eqSymm,B.eqSymm⟩

include dir up in
private theorem mem_step (rows : ExactRows U V H f) {S : A → Prop} (dec : TailAtomDecisions U H S) (a b : A)
    (ha : S a) (hb : S b)
    (right : ∀ y, Child U y b → ∀ p, Proj H (fun q t => U.eq (q,t) a y) p ↔ V.eq p (f a) (f y)) :
    ∀ p, Proj H (fun q t => U.mem (q,t) a b) p ↔ V.mem p (f a) (f b) := by
  intro p
  have m (q : P) (t : T) := (U.memWitness (q,t) a b).trans
    (prod_reg₁_eq (Witness U.edge b (fun s y => U.eq s a y)) q t)
  have down : Down₂ (ProductMemWitness U a b) := by
    intro p q t h hp hh
    exact witness_down (edge:=U.edge) (a:=b) (D:=fun s y => U.eq s a y)
      (fun hp hE => U.eqMono hp hE) (show (q,h)≤(p,t) from ⟨hp,hh⟩)
  have step (q : P) := project_witness U V H f dir up rows b
    (fun r s y => U.eq (r,s) a y) (fun r y => V.eq r (f a) y)
    (by intro p t h _ ht he; exact U.eqMono (show (p,h)≤(p,t) from ⟨le_rfl,ht⟩) he) right q
  exact (exists_congr (fun t => Iff.rfl.and (m p t))).trans
    ((proj_reg H down dir (dec.memWitness a b ha hb) (dec.negMemWitness a b ha hb) p).trans
      ((forall_congr' fun q => imp_congr_right (fun _ =>
        not_congr (forall_congr' fun r => imp_congr_right (fun _ => not_congr (step r))))).trans
        (V.memWitness p (f a) (f b)).symm))

include dir up in
private theorem eq_side (rows : ExactRows U V H f) {S : A → Prop} (dec : TailAtomDecisions U H S)
    (a b : A) (hb : S b) (hChild : ∀ y, Child U y a → S y)
    (left : ∀ y, Child U y a → ∀ p, Proj H (fun q t => U.mem (q,t) y b) p ↔ V.mem p (f y) (f b))
    (p : P) :
    Proj H (fun q t => Witness U.edge a (fun r y => Neg₁ (fun s => U.mem s y b) r) (q,t)) p ↔
      Witness V.edge (f a) (fun r y => Neg₁ (fun s => V.mem s y (f b)) r) p := by
  apply project_witness U V H f dir up rows a
    (fun q t y => Neg₁ (fun s => U.mem s y b) (q,t))
    (fun r y => Neg₁ (fun s => V.mem s y (f b)) r) _ _ p
  · intro q t h y ht he
    exact fun s hs => he s (hs.trans ⟨le_rfl,ht⟩)
  · intro y hy q
    have hDown : Down₂ (fun r s => U.mem (r,s) y b) :=
      fun hr hs => kernel_mem_down U ⟨hr,hs⟩
    exact (exists_congr (fun t => Iff.rfl.and (prod_neg₁_eq (fun s => U.mem s y b) q t))).trans
      ((proj_neg H hDown dir (dec.mem y b (hChild y hy) hb) q).trans
        (forall_congr' fun r => imp_congr_right (fun _ => not_congr (left y hy r))))

include dir up in
theorem factor_atom_step (rows : ExactRows U V H f) {S : A → Prop} (dec : TailAtomDecisions U H S) (a b : A)
    (ha : S a) (hb : S b)
    (closed : ∀ z, S z → ∀ y, Child U y z → S y)
    (left : ∀ y, Child U y a → Goes U V H f y b)
    (right : ∀ y, Child U y b → Goes U V H f a y) :
    Goes U V H f a b := by
  refine ⟨?_,mem_step U V H f dir up rows dec a b ha hb (fun y hy => (right y hy).1),
    mem_step U V H f dir up rows dec b a hb ha (fun y hy p => ?_)⟩
  · intro p
    have e (q : P) (t : T) := (U.eqWitness (q,t) a b).trans
      (prod_neg₁_eq (fun r => Witness U.edge a (fun s y => Neg₁ (fun z => U.mem z y b) s) r ∨
        Witness U.edge b (fun s y => Neg₁ (fun z => U.mem z y a) s) r) q t)
    have down : Down₂ (ProductEqWitness U a b) := by
      intro p q t h hp hh he
      exact he.elim
        (fun hl => .inl (witness_down (fun h₁ f₁ r h₂ => f₁ r (h₂.trans h₁))
          (show (q,h)≤(p,t) from ⟨hp,hh⟩) hl))
        (fun hr => .inr (witness_down (fun h₁ f₁ r h₂ => f₁ r (h₂.trans h₁))
          (show (q,h)≤(p,t) from ⟨hp,hh⟩) hr))
    have proj (q : P) : Proj H (ProductEqWitness U a b) q ↔
        Witness V.edge (f a) (fun r y => Neg₁ (fun s => V.mem s y (f b)) r) q ∨
          Witness V.edge (f b) (fun r y => Neg₁ (fun s => V.mem s y (f a)) r) q := by
      have hl := eq_side U V H f dir up rows dec a b hb (closed a ha) (fun y hy => (left y hy).2.1) q
      have hr := eq_side U V H f dir up rows dec b a ha (closed b hb) (fun y hy => (right y hy).2.2) q
      refine Iff.trans ?_ (hl.or hr)
      exact ⟨fun ⟨t,ht,h⟩ => h.elim (fun h => .inl ⟨t,ht,h⟩) (fun h => .inr ⟨t,ht,h⟩),
        fun h => h.elim (fun ⟨t,ht,h⟩ => ⟨t,ht,.inl h⟩) (fun ⟨t,ht,h⟩ => ⟨t,ht,.inr h⟩)⟩
    exact (exists_congr (fun t => Iff.rfl.and (e p t))).trans
      ((proj_neg H down dir (dec.eqWitness a b ha hb) p).trans
        ((forall_congr' fun q => imp_congr_right (fun _ => not_congr (proj q))).trans
          (V.eqWitness p (f a) (f b)).symm))
  · exact (exists_congr (fun t => Iff.rfl.and (kernel_eq_flip U (p,t) b y))).trans
      (((left y hy).1 p).trans (kernel_eq_flip V p (f y) (f b)))

#print axioms factor_atom_step
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

