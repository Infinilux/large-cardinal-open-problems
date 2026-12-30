import KYPortableNameMoveTable
import KYFiniteOrbitNameGuard

set_option Elab.async false
set_option maxHeartbeats 1700000

/-! The pure move query used by the original hereditary-symmetry
guard, interpreted without an ambient name recursion. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove

open InternalLos InternalZF InternalTables InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction GroundHS GroundDischarge
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem table_on_bigger {Q D E act g z T : A}
    (hDE : sub R D E) (hD : ChildClosed R M Q D)
    (hT : Good R M (rule R M Q D act g z) (product R M D D) T) :
    Good R M (rule R M Q E act g z) (product R M D D) T := by
  refine ⟨?_,hT.2.1,?_,hT.2.2.2⟩
  · intro p hp
    obtain ⟨a,b,ha,hb,rfl⟩ := (mem_product R M D D p).mp hp
    exact (pair_mem_product R M E E a b).mpr ⟨hDE _ ha,hDE _ hb⟩
  · intro hi hhi lo _ hl
    obtain ⟨a,b,c,d,rfl,rfl,hc,hd⟩ := (rule_lower R M Q E act g z lo hi).mp hl
    obtain ⟨ha,hb⟩ := (pair_mem_product R M D D a b).mp hhi
    exact (pair_mem_product R M D D c d).mpr ⟨hD _ ha _ hc,hD _ hb _ hd⟩

theorem table_overlap {Q D E act g z T U a b : A}
    (hD : ChildClosed R M Q D) (hE : ChildClosed R M Q E)
    (hT : Good R M (rule R M Q D act g z) (product R M D D) T)
    (hU : Good R M (rule R M Q E act g z) (product R M E E) U)
    (ha : R a D) (hb : R b D) (ha' : R a E) (hb' : R b E) :
    Hit R M T z a b ↔ Hit R M U z a b := by
  let V := union R M D E
  have hV : ChildClosed R M Q V := childClosed_union R M hD hE
  have hW : SetWF R (rule R M Q V act g z).nodes (lower R (rule R M Q V act g z)) := by
    intro s hs hne
    obtain ⟨x,hx,hMin⟩ := lower_setWF R M Q V s hs hne
    exact ⟨x,hx,fun y hy h => hMin y hy ((rule_lower R M Q V act g z y x).mp h)⟩
  exact good_agree R M (rule R M Q V act g z) hW (rule_local R M Q V act g z hV)
    (table_on_bigger R M (fun x hx => (mem_union R M D E x).mpr (.inl hx)) hD hT)
    (table_on_bigger R M (fun x hx => (mem_union R M D E x).mpr (.inr hx)) hE hU)
    (pair R M a b) ((pair_mem_product R M D D a b).mpr ⟨ha,hb⟩)
    ((pair_mem_product R M E E a b).mpr ⟨ha',hb'⟩) z ((mem_single R M z z).mpr rfl)

def Moves (Q act g z a b : A) : Prop :=
  ∃ D T, ChildClosed R M Q D ∧ R a D ∧ R b D ∧
    Good R M (rule R M Q D act g z) (product R M D D) T ∧ Hit R M T z a b

theorem moves_read {Q D act g z T a b : A}
    (hD : ChildClosed R M Q D)
    (hT : Good R M (rule R M Q D act g z) (product R M D D) T)
    (ha : R a D) (hb : R b D) :
    Moves R M Q act g z a b ↔ Hit R M T z a b := by
  constructor
  · rintro ⟨E,U,hE,ha',hb',hU,h⟩
    exact (table_overlap R M hE hD hU hT ha' hb' ha hb).mp h
  · exact fun h => ⟨D,T,hD,ha,hb,hT,h⟩

def TransitiveSet (D : A) : Prop := ∀ ⦃x y⦄, R x y → R y D → R x D

theorem realize_transitiveSet {n} (D : Fin n) (ρ : Fin n → A) :
    realize R (GroundRank.transAt D) ρ ↔ TransitiveSet R (ρ D) := by
  simp only [GroundRank.transAt,Axioms.realize_all,Axioms.realize_imp,realize,TransitiveSet]
  exact ⟨fun h x y hxy hy => h y hy x hxy,fun h _ hy _ hxy => h hxy hy⟩

theorem transitive_childClosed {Q D : A} (hD : TransitiveSet R D) :
    ChildClosed R M Q D :=
  fun _ hx _ h => by
    obtain ⟨p,q,hp,hq,hr⟩ := child_path3 R M h
    exact hD hr (hD hq (hD hp hx))

theorem realize_moveTable {n} (nodes T Q act g z : Fin n) (ρ : Fin n → A)
    (D : A) (hn : ρ nodes=product R M D D) :
    realize R (moveTableAt nodes T Q act g z) ρ ↔
      Good R M (rule R M (ρ Q) D (ρ act) (ρ g) (ρ z)) (product R M D D) (ρ T) := by
  simp only [moveTableAt,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,realize,
    realize_pairAt_any R M,realize_pairMemAt_any R M]
  change ((∀ p, R p (ρ T) → ∃ b, R b (ρ nodes) ∧ p=pair R M b (ρ z)) ∧
    (∀ p, R p (ρ nodes) → (R (pair R M p (ρ z)) (ρ T) ↔
      realize R (moveRowAt 0 T.succ z.succ Q.succ act.succ g.succ z.succ) (extend p ρ)))) ↔ _
  rw [hn]
  constructor
  · rintro ⟨bound,row⟩
    refine ⟨fun _ h => h,?_ ,fun _ _ _ hb _ => hb,?_⟩
    · intro p hp
      obtain ⟨b,hb,he⟩ := bound p hp
      exact (mem_product R M _ _ p).mpr
        ⟨b,ρ z,hb,(mem_single R M (ρ z) (ρ z)).mpr rfl,he⟩
    · intro p hp i hi
      have he : i=ρ z := (mem_single R M (ρ z) i).mp hi
      subst i
      exact (row p hp).trans ((realize_moveRow R M 0 T.succ z.succ Q.succ
        act.succ g.succ z.succ (extend p ρ)).trans
        (rule_bit R M (ρ Q) D (ρ act) (ρ g) (ρ z) p (ρ T) (ρ z)).symm)
  · intro h
    constructor
    · intro p hp
      obtain ⟨b,i,hb,hi,he⟩ := (mem_product R M _ _ p).mp (h.2.1 p hp)
      have hzero := (mem_single R M (ρ z) i).mp hi
      exact ⟨b,hb,hzero ▸ he⟩
    · intro p hp
      exact (h.2.2.2 p hp (ρ z) ((mem_single R M (ρ z) _).mpr rfl)).trans
        ((rule_bit R M (ρ Q) D (ρ act) (ρ g) (ρ z) p (ρ T) (ρ z)).trans
          (realize_moveRow R M 0 T.succ z.succ Q.succ act.succ g.succ z.succ (extend p ρ)).symm)

private theorem realize_moveProd {n} (p a b : Fin n) (ρ : Fin n → A) :
    realize R (GroundAtomic.prodAt p a b) ρ ↔ ρ p=product R M (ρ a) (ρ b) :=
  realize_productAt R M p a b ρ

/-- Exact literal query; the model need not be externally well founded.
The operation is a single fixed formula of the existing HS guard. -/
theorem realize_moveQuery {n} (a b Q act g z : Fin n) (ρ : Fin n → A) :
    realize R (moveQueryAt a b Q act g z) ρ ↔
      Moves R M (ρ Q) (ρ act) (ρ g) (ρ z) (ρ a) (ρ b) := by
  simp only [moveQueryAt,realize,realize_transitiveSet R,realize_moveProd R M,realize_hit R M]
  constructor
  · rintro ⟨D,N,T,hD,ha,hb,hProd,hTable,hHit⟩
    have hT := (realize_moveTable R M 1 0 Q.succ.succ.succ act.succ.succ.succ
      g.succ.succ.succ z.succ.succ.succ (extend T (extend N (extend D ρ))) D hProd).mp hTable
    exact ⟨D,T,transitive_childClosed R M hD,ha,hb,hT,hHit⟩
  · intro h
    obtain ⟨D,ha,hb,hD⟩ := InternalOmega.exists_common_transitive_bound R M (ρ a) (ρ b)
    let N := product R M D D
    have hChild : ChildClosed R M (ρ Q) D := transitive_childClosed R M hD
    obtain ⟨T,hT⟩ := exists_move_table R M (ρ Q) D (ρ act) (ρ g) (ρ z) hChild
    refine ⟨D,N,T,hD,ha,hb,rfl,?_,(moves_read R M hChild hT ha hb).mp h⟩
    exact (realize_moveTable R M 1 0 Q.succ.succ.succ act.succ.succ.succ
      g.succ.succ.succ z.succ.succ.succ (extend T (extend N (extend D ρ))) D rfl).mpr hT

def Steps (f : Bool) (Q act g z a b : A) : Prop :=
  ∀ p c, R p Q → R (pair R M p c) (if f then a else b) →
    ∃ q d, R q Q ∧ R (pair R M q d) (if f then b else a) ∧
      CondMove R M act g (if f then p else q) (if f then q else p) ∧
      Moves R M Q act g z (if f then c else d) (if f then d else c)

theorem moves_iff_steps (Q act g z a b : A) :
    Moves R M Q act g z a b ↔ Steps R M true Q act g z a b ∧ Steps R M false Q act g z a b := by
  obtain ⟨D,hD,ha,hb⟩ := childCover_of_ZF R M Q a b
  obtain ⟨T,hT⟩ := exists_move_table R M Q D act g z hD
  rw [moves_read R M hD hT ha hb,table_hit_iff R M hT ha hb]
  have hit (p c q d : A) (hp : R p Q) (hc : R (pair R M p c) a)
      (hq : R q Q) (hd : R (pair R M q d) b) :=
    (moves_read R M hD hT (hD a ha c ⟨p,hp,hc⟩) (hD b hb d ⟨q,hq,hd⟩)).symm
  unfold Row
  apply and_congr
  · constructor <;> intro h p c hp hc <;> obtain ⟨q,d,hq,hd,hm,he⟩ := h p c hp hc
    · exact ⟨q,d,hq,hd,hm,(hit p c q d hp hc hq hd).mp he⟩
    · exact ⟨q,d,hq,hd,hm,(hit p c q d hp hc hq hd).mpr he⟩
  · constructor <;> intro h q d hq hd <;> obtain ⟨p,c,hp,hc,hm,he⟩ := h q d hq hd
    · exact ⟨p,c,hp,hc,hm,(hit p c q d hp hc hq hd).mp he⟩
    · exact ⟨p,c,hp,hc,hm,(hit p c q d hp hc hq hd).mpr he⟩

/-- An orbit root is fixed once the top label is fixed and the given
group element permutes the actual orbit children both ways. This is a
deduction in the old query, not an extra root-symmetry input. -/
theorem orbitRoot_moves_self {n : ℕ} {φ : Formula (n+3)} {ρ : Fin n → A}
    {Q G Ω top x act h z : A} (hx : OrbitRoot R M φ ρ G Ω top x) (ht : R top Q)
    (htop : CondMove R M act h top top)
    (hforward : ∀ y, OrbitCell R φ ρ G Ω y →
      ∃ y', OrbitCell R φ ρ G Ω y' ∧ Moves R M Q act h z y y')
    (hbackward : ∀ y', OrbitCell R φ ρ G Ω y' →
      ∃ y, OrbitCell R φ ρ G Ω y ∧ Moves R M Q act h z y y') :
    Moves R M Q act h z x x := by
  apply (moves_iff_steps R M Q act h z x x).mpr
  constructor
  · intro p c _ hc
    obtain ⟨he,hy⟩ := (orbitRoot_entry_iff R M hx p c).mp hc
    subst p
    obtain ⟨d,hd,hm⟩ := hforward c hy
    exact ⟨top,d,ht,(orbitRoot_entry_iff R M hx top d).mpr ⟨rfl,hd⟩,htop,hm⟩
  · intro q d _ hd
    obtain ⟨he,hy⟩ := (orbitRoot_entry_iff R M hx q d).mp hd
    subst q
    obtain ⟨c,hc,hm⟩ := hbackward d hy
    exact ⟨top,c,ht,(orbitRoot_entry_iff R M hx top c).mpr ⟨rfl,hc⟩,htop,hm⟩

theorem uniformSym_of_full_group_moves (x Q G I C Act z i : A) (hi : R i I)
    (hMove : ∀ g, R g G → Moves R M Q Act g z x x) :
    realize R (uniformSymAt 0 1 2 3 4 5 6) (![x,Q,G,I,C,Act,z] : Fin 7 → A) := by
  simp only [uniformSymAt,realize,Axioms.realize_all,Axioms.realize_imp,realize_pairMemAt_any R M,
    realize_moveQuery R M]
  exact ⟨i,hi,fun g h => hMove g h.1⟩

#print axioms realize_moveQuery
#print axioms orbitRoot_moves_self
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
