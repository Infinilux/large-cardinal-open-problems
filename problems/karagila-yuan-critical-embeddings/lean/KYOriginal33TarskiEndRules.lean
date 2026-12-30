import KYOriginal33TarskiTruthFromBook
import KYPortableSameHeadActualDiagonal

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (e : EndExtension R S)

theorem triple_end_iff (f a b c : A) :
    Triple S N (e.map f) (e.map a) (e.map b) (e.map c) ↔ Triple R M f a b c := by
  change S (pair S N (e.map a) (pair S N (e.map b) (e.map c))) (e.map f) ↔ _
  rw [← e.pair_map R S M N,← e.pair_map R S M N,e.mem_iff]
  rfl

theorem edge_end_lifts {F : A} {a b : B} (he : Edge S N (e.map F) a b) :
    ∃ x y, e.map x=a ∧ e.map y=b ∧ Edge R M F x y := by
  obtain ⟨p,_,hp⟩ := e.lift_member F (pair S N a b) he
  obtain ⟨x,y,rfl,rfl⟩ := InternalAtomic.PortableTail.end_pair_components R S N e p hp
  exact ⟨x,y,rfl,rfl,(e.edge_iff R S M N F x y).1 he⟩

theorem triple_end_lifts {F : A} {a b c : B} (he : Triple S N (e.map F) a b c) :
    ∃ x y z, e.map x=a ∧ e.map y=b ∧ e.map z=c ∧ Triple R M F x y z := by
  obtain ⟨p,_,hp⟩ := e.lift_member F (pair S N a (pair S N b c)) he
  obtain ⟨x,q,rfl,hq⟩ := InternalAtomic.PortableTail.end_pair_components R S N e p hp
  obtain ⟨y,z,rfl,rfl⟩ := InternalAtomic.PortableTail.end_pair_components R S N e q hq
  exact ⟨x,y,z,rfl,rfl,rfl,(triple_end_iff R S M N e F x y z).1 he⟩

theorem function_end_image {g D E : A} (h : FunctionCode R M g D E) :
    FunctionCode S N (e.map g) (e.map D) (e.map E) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := e.lift_member _ _ ha
    obtain ⟨y,hy,he⟩ := h.total x hx
    exact ⟨e.map y,(e.mem_iff _ _).2 hy,(e.edge_iff R S M N _ _ _).2 he⟩
  · intro p hp
    obtain ⟨p',hp',rfl⟩ := e.lift_member _ _ hp
    obtain ⟨x,y,hx,hy,rfl⟩ := h.entries p' hp'
    exact ⟨e.map x,e.map y,(e.mem_iff _ _).2 hx,(e.mem_iff _ _).2 hy,e.pair_map R S M N _ _⟩
  · intro i x y hx hy
    obtain ⟨j,a,rfl,rfl,ha⟩ := edge_end_lifts R S M N e hx
    obtain ⟨k,b,he,rfl,hb⟩ := edge_end_lifts R S M N e hy
    have eq := e.map.injective he
    subst k
    exact congrArg e.map (h.single _ _ _ ha hb)

private theorem end_atom_match (m : Bool) {L r i j : A} :
    (∃ a b, Triple S N (e.map L) (e.map r) (e.map i) a ∧
      Triple S N (e.map L) (e.map r) (e.map j) b ∧ (if m then S a b else a=b)) ↔
    ∃ a b, Triple R M L r i a ∧ Triple R M L r j b ∧ (if m then R a b else a=b) := by
  constructor
  · rintro ⟨a,b,ha,hb,hm⟩
    obtain ⟨r',i',a',hr,hi,rfl,ha'⟩ := triple_end_lifts R S M N e ha
    obtain ⟨r'',j',b',hr',hj,rfl,hb'⟩ := triple_end_lifts R S M N e hb
    have er := e.map.injective hr
    have er' := e.map.injective hr'
    have ei := e.map.injective hi
    have ej := e.map.injective hj
    subst r' r'' i' j'
    exact ⟨a',b',ha',hb',by cases m <;> first | exact e.map.injective hm | exact (e.mem_iff _ _).1 hm⟩
  · rintro ⟨a,b,ha,hb,hm⟩
    exact ⟨e.map a,e.map b,(triple_end_iff R S M N e _ _ _ _).2 ha,
      (triple_end_iff R S M N e _ _ _ _).2 hb,by
        cases m <;> first | exact congrArg e.map hm | exact (e.mem_iff _ _).2 hm⟩

theorem rules_end_image {p : Fin 10 → A} (h : Rules R M p) :
    Rules S N (e.map ∘ p) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro f i j r hDecl hr
    obtain ⟨f',i',j',rfl,rfl,rfl,hd⟩ := triple_end_lifts R S M N e hDecl
    obtain ⟨r',hr',rfl⟩ := e.lift_member _ _ hr
    exact (e.edge_iff R S M N _ _ _).trans
      ((h.eqRule _ _ _ _ hd hr').trans (end_atom_match R S M N e false).symm)
  · intro f i j r hDecl hr
    obtain ⟨f',i',j',rfl,rfl,rfl,hd⟩ := triple_end_lifts R S M N e hDecl
    obtain ⟨r',hr',rfl⟩ := e.lift_member _ _ hr
    exact (e.edge_iff R S M N _ _ _).trans
      ((h.memRule _ _ _ _ hd hr').trans (end_atom_match R S M N e true).symm)
  · intro f a r hDecl hr
    obtain ⟨f',a',rfl,rfl,hd⟩ := edge_end_lifts R S M N e hDecl
    obtain ⟨r',hr',rfl⟩ := e.lift_member _ _ hr
    exact (e.edge_iff R S M N _ _ _).trans
      ((h.notRule _ _ _ hd hr').trans (not_congr (e.edge_iff R S M N _ _ _).symm))
  · intro f a b r hDecl hr
    obtain ⟨f',a',b',rfl,rfl,rfl,hd⟩ := triple_end_lifts R S M N e hDecl
    obtain ⟨r',hr',rfl⟩ := e.lift_member _ _ hr
    exact (e.edge_iff R S M N _ _ _).trans ((h.andRule _ _ _ _ hd hr').trans
      (((e.edge_iff R S M N _ _ _).symm).and ((e.edge_iff R S M N _ _ _).symm)))
  · intro f a r hDecl hr
    obtain ⟨f',a',rfl,rfl,hd⟩ := edge_end_lifts R S M N e hDecl
    obtain ⟨r',hr',rfl⟩ := e.lift_member _ _ hr
    refine (e.edge_iff R S M N _ _ _).trans ((h.exRule _ _ _ hd hr').trans ?_)
    constructor
    · rintro ⟨x,t,hx,ht,he,hm⟩
      exact ⟨e.map x,e.map t,(e.mem_iff _ _).2 hx,(e.mem_iff _ _).2 ht,
        (triple_end_iff R S M N e _ _ _ _).2 he,(e.edge_iff R S M N _ _ _).2 hm⟩
    · rintro ⟨x,t,hx,ht,he,hm⟩
      obtain ⟨x',hx',rfl⟩ := e.lift_member _ _ hx
      obtain ⟨t',ht',rfl⟩ := e.lift_member _ _ ht
      exact ⟨x',t',hx',ht',(triple_end_iff R S M N e _ _ _ _).1 he,
        (e.edge_iff R S M N _ _ _).1 hm⟩

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
