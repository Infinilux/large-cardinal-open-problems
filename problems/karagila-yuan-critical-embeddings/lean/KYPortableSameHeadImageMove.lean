import KYPortableSameHeadEqualityInput

/-! Literal image-name motion: ground elementarity transfers the fixed
move query; an end embedding transports its internally owned table.
Thus the actual image of a moved source name is the moved actual image. -/

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation InternalTables InternalSeed KYGroundModel ZFSyntax GroundNameAction
open scoped Classical

universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (j : EndExtension R S)
local notation "e" => j.map

theorem end_conditionMove (Act g p q : A) :
    PortableMove.CondMove S N (e Act) (e g) (e p) (e q) ↔ PortableMove.CondMove R M Act g p q := by
  unfold PortableMove.CondMove
  rw [← j.pair_map R S M N p q]
  exact j.edge_iff R S M N _ _ _

theorem end_moveHit (T z a b : A) :
    PortableMove.Hit S N (e T) (e z) (e a) (e b) ↔ PortableMove.Hit R M T z a b := by
  unfold PortableMove.Hit
  rw [← j.pair_map R S M N a b]
  exact j.edge_iff R S M N _ _ _

theorem end_moveSlice (side : Bool) (Q Act g z T a b : A) :
    PortableMove.Slice S N side (e Q) (e Act) (e g) (e z) (e T) (e a) (e b) ↔
      PortableMove.Slice R M side Q Act g z T a b := by
  cases side <;> simp only [PortableMove.Slice,Bool.false_eq_true,↓reduceIte] <;> constructor
  · intro h p c hp hc
    obtain ⟨q,d,hq,hd,hm,hh⟩ := h (e p) (e c) ((j.mem_iff _ _).mpr hp)
      ((j.edge_iff R S M N _ _ _).mpr hc)
    obtain ⟨q,hq₀,rfl⟩ := j.lift_member _ _ hq
    obtain ⟨_,d,_,rfl,_⟩ := end_pair_children R S M N j a hd
    exact ⟨q,d,hq₀,(j.edge_iff R S M N _ _ _).mp hd,(end_conditionMove R S M N j _ _ _ _).mp hm,
      (end_moveHit R S M N j _ _ _ _).mp hh⟩
  · intro h p c hp hc
    obtain ⟨p,hp₀,rfl⟩ := j.lift_member _ _ hp
    obtain ⟨_,c,_,rfl,_⟩ := end_pair_children R S M N j b hc
    obtain ⟨q,d,hq,hd,hm,hh⟩ := h p c hp₀ ((j.edge_iff R S M N _ _ _).mp hc)
    exact ⟨e q,e d,(j.mem_iff _ _).mpr hq,(j.edge_iff R S M N _ _ _).mpr hd,
      (end_conditionMove R S M N j _ _ _ _).mpr hm,(end_moveHit R S M N j _ _ _ _).mpr hh⟩
  · intro h p c hp hc
    obtain ⟨q,d,hq,hd,hm,hh⟩ := h (e p) (e c) ((j.mem_iff _ _).mpr hp)
      ((j.edge_iff R S M N _ _ _).mpr hc)
    obtain ⟨q,hq₀,rfl⟩ := j.lift_member _ _ hq
    obtain ⟨_,d,_,rfl,_⟩ := end_pair_children R S M N j b hd
    exact ⟨q,d,hq₀,(j.edge_iff R S M N _ _ _).mp hd,(end_conditionMove R S M N j _ _ _ _).mp hm,
      (end_moveHit R S M N j _ _ _ _).mp hh⟩
  · intro h p c hp hc
    obtain ⟨p,hp₀,rfl⟩ := j.lift_member _ _ hp
    obtain ⟨_,c,_,rfl,_⟩ := end_pair_children R S M N j a hc
    obtain ⟨q,d,hq,hd,hm,hh⟩ := h p c hp₀ ((j.edge_iff R S M N _ _ _).mp hc)
    exact ⟨e q,e d,(j.mem_iff _ _).mpr hq,(j.edge_iff R S M N _ _ _).mpr hd,
      (end_conditionMove R S M N j _ _ _ _).mpr hm,(end_moveHit R S M N j _ _ _ _).mpr hh⟩

theorem end_moveRow (Q Act g z T a b : A) :
    PortableMove.Row S N (e Q) (e Act) (e g) (e z) (e T) (e a) (e b) ↔
      PortableMove.Row R M Q Act g z T a b :=
  (end_moveSlice R S M N j true Q Act g z T a b).and (end_moveSlice R S M N j false Q Act g z T a b)

theorem end_move_table {Q D Act g z tab : A}
    (h : Good R M (PortableMove.rule R M Q D Act g z) (product R M D D) tab) :
    Good S N (PortableMove.rule S N (e Q) (e D) (e Act) (e g) (e z))
      (product S N (e D) (e D)) (e tab) := by
  refine ⟨fun _ h => h,?_,fun _ _ _ h _ => h,?_⟩
  · change sub S (e tab) (product S N (product S N (e D) (e D)) (single S N (e z)))
    rw [show single S N (e z) = e (single R M z) from (j.upair_map R S M N z z).symm,
      ← j.product_map R S M N D D,← j.product_map R S M N]
    exact (j.sub_iff R S _ _).mpr h.2.1
  · intro node hn key hk
    have eq : key=e z := (mem_single S N _ _).mp hk
    subst key
    obtain ⟨a,b,ha,hb,rfl⟩ := (mem_product S N _ _ _).mp hn
    obtain ⟨a,ha₀,rfl⟩ := j.lift_member _ _ ha
    obtain ⟨b,hb₀,rfl⟩ := j.lift_member _ _ hb
    refine (end_moveHit R S M N j _ _ _ _).trans ?_
    refine (PortableMove.table_hit_iff R M h ha₀ hb₀).trans ?_
    refine (end_moveRow R S M N j _ _ _ _ _ _ _).symm.trans ?_
    refine Iff.trans ?_ (PortableMove.rule_bit S N (e Q) (e D) (e Act) (e g) (e z)
      (pair S N (e a) (e b)) (e tab) (e z)).symm
    exact ⟨fun h => ⟨rfl,e a,e b,rfl,h⟩,fun ⟨_,a',b',he,h⟩ => by
      obtain ⟨rfl,rfl⟩ := pair_inj S N he
      exact h⟩

theorem end_moves_iff (Q Act g z a b : A) :
    PortableMove.Moves S N (e Q) (e Act) (e g) (e z) (e a) (e b) ↔
      PortableMove.Moves R M Q Act g z a b := by
  obtain ⟨D,hD,ha,hb⟩ := childCover_of_ZF R M Q a b
  obtain ⟨T,hT⟩ := PortableMove.exists_move_table R M Q D Act g z hD
  exact (PortableMove.moves_read S N (end_childClosed R S M N j Q D hD)
    (end_move_table R S M N j hT) ((j.mem_iff _ _).mpr ha) ((j.mem_iff _ _).mpr hb)).trans
      ((end_moveHit R S M N j T z a b).trans ((PortableMove.moves_read R M hD hT ha hb).symm))

include M in
theorem ground_image_moves (J : B → A) (ele : InternalSeed.Elementary S R J)
    (Q Act g z a b : B) :
    PortableMove.Moves S N (e (J Q)) (e (J Act)) (e (J g)) (e (J z)) (e (J a)) (e (J b)) ↔
      PortableMove.Moves S N Q Act g z a b := by
  let φ : Formula 6 := moveQueryAt 0 1 2 3 4 5
  let ρ : Fin 6 → B := ![a,b,Q,Act,g,z]
  exact (end_moves_iff R S M N j (J Q) (J Act) (J g) (J z) (J a) (J b)).trans
    ((PortableMove.realize_moveQuery R M 0 1 2 3 4 5 (J ∘ ρ)).symm.trans
      ((ele φ ρ).trans (PortableMove.realize_moveQuery S N 0 1 2 3 4 5 ρ)))


theorem end_labelled_iff (Q a : A) :
    PortableMove.Labelled S N (e Q) (e a) ↔ PortableMove.Labelled R M Q a := by
  constructor
  · intro h z hz
    obtain ⟨q,b,hq,hE⟩ := h (e z) ((j.mem_iff _ _).mpr hz)
    obtain ⟨q,hq₀,rfl⟩ := j.lift_member _ _ hq
    have hb : S (pair S N (e q) b) (e a) := hE ▸ ((j.mem_iff _ _).mpr hz)
    obtain ⟨_,b,_,rfl,_⟩ := end_pair_children R S M N j a hb
    exact ⟨q,b,hq₀,j.map.injective (hE.trans (j.pair_map R S M N _ _).symm)⟩
  · intro h z hz
    obtain ⟨z,hz₀,rfl⟩ := j.lift_member _ _ hz
    obtain ⟨q,b,hq,rfl⟩ := h z hz₀
    exact ⟨e q,e b,(j.mem_iff _ _).mpr hq,j.pair_map R S M N _ _⟩

theorem end_closedHS (a Q G I C Act z : A) (h : ClosedHS R M a Q G I C Act z) :
    ClosedHS S N (e a) (e Q) (e G) (e I) (e C) (e Act) (e z) := by
  obtain ⟨D,ha,hD,localD⟩ := h
  refine ⟨e D,(j.mem_iff _ _).mpr ha,end_childClosed R S M N j Q D hD,?_⟩
  intro b hb
  obtain ⟨b,hb₀,rfl⟩ := j.lift_member _ _ hb
  obtain ⟨hLabel,hSym⟩ := localD b hb₀
  refine ⟨?_,?_⟩
  · have l := (PortableMove.realize_labelled R M 0 1 (![b,Q,G,I,C,Act,z] : Fin 7 → A)).mp hLabel
    exact (PortableMove.realize_labelled S N 0 1 (![e b,e Q,e G,e I,e C,e Act,e z] : Fin 7 → B)).mpr
      ((end_labelled_iff R S M N j Q b).mpr l)
  · obtain ⟨i,hi,hI⟩ := (PortableMove.uniformSym_exact R M b Q G I C Act z).mp hSym
    refine (PortableMove.uniformSym_exact S N (e b) (e Q) (e G) (e I) (e C) (e Act) (e z)).mpr
      ⟨e i,(j.mem_iff _ _).mpr hi,?_⟩
    intro g hg hInc
    obtain ⟨g,hg₀,rfl⟩ := j.lift_member _ _ hg
    exact (end_moves_iff R S M N j Q Act g z b b).mpr (hI g hg₀ ((j.edge_iff R S M N _ _ _).mp hInc))

include M in
theorem ground_image_HS (J : B → A) (ele : InternalSeed.Elementary S R J)
    (a Q G I C Act z : B) (h : ClosedHS S N a Q G I C Act z) :
    ClosedHS S N (e (J a)) (e (J Q)) (e (J G)) (e (J I)) (e (J C)) (e (J Act)) (e (J z)) := by
  let φ : Formula 7 := GroundNameAction.admittedHSAt 0 1 2 3 4 5 6
  let ρ : Fin 7 → B := ![a,Q,G,I,C,Act,z]
  have hSrc : realize S φ ρ := (realize_admittedHSAt_any S N 0 1 2 3 4 5 6 ρ).mpr h
  have hTgt := (ele φ ρ).mpr hSrc
  have hRaw := (realize_admittedHSAt_any R M 0 1 2 3 4 5 6 (J ∘ ρ)).mp hTgt
  change ClosedHS R M (J a) (J Q) (J G) (J I) (J C) (J Act) (J z) at hRaw
  exact end_closedHS R S M N j (J a) (J Q) (J G) (J I) (J C) (J Act) (J z) hRaw

#print axioms ground_image_HS

#print axioms end_moves_iff
#print axioms ground_image_moves
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

