import KYSyntacticRankedReach

set_option Elab.async false
set_option maxHeartbeats 1600000

/-! Literal simultaneous move-name comparison in arbitrary models of ZF.
The truth table is constructed by internal Separation/Power and a proof
of well-foundedness only for internally owned subsets. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove

open InternalLos InternalZF InternalTables InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction GroundHS GroundDischarge
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def CondMove (act g p q : A) : Prop :=
  R (pair R M g (pair R M p q)) act

def Hit (T zero a b : A) : Prop :=
  R (pair R M (pair R M a b) zero) T

theorem realize_condMove {n} (act g p q : Fin n) (ρ : Fin n → A) :
    realize R (innerPairAt act g p q) ρ ↔ CondMove R M (ρ act) (ρ g) (ρ p) (ρ q) := by
  simp only [innerPairAt,CondMove,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
  exact ⟨fun ⟨x,hx,h⟩ => hx ▸ h,fun h => ⟨_,rfl,h⟩⟩

theorem realize_hit {n} (T a b zero : Fin n) (ρ : Fin n → A) :
    realize R (lookupAt T a b zero) ρ ↔ Hit R M (ρ T) (ρ zero) (ρ a) (ρ b) := by
  simp only [lookupAt,Hit,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
  exact ⟨fun ⟨x,hx,h⟩ => hx ▸ h,fun h => ⟨_,rfl,h⟩⟩

def Lower (Q lo hi : A) : Prop :=
  ∃ a b c d, lo=pair R M c d ∧ hi=pair R M a b ∧ child R M Q c a ∧ child R M Q d b

theorem realize_moveLower {n} (lo hi Q : Fin n) (ρ : Fin n → A) :
    realize R (moveLowerAt lo hi Q) ρ ↔ Lower R M (ρ Q) (ρ lo) (ρ hi) := by
  simp only [Lower,moveLowerAt,realize,realize_pairAt_any R M,realize_childAt_any R M]
  rfl

def Slice (f : Bool) (Q act g z T a b : A) : Prop :=
  ∀ p c, R p Q → R (pair R M p c) (if f then a else b) →
    ∃ q d, R q Q ∧ R (pair R M q d) (if f then b else a) ∧
      CondMove R M act g (if f then p else q) (if f then q else p) ∧
      Hit R M T z (if f then c else d) (if f then d else c)

/-- Spelling out the original module's private slice without changing
the literal syntax of its public query. -/
private def sliceAt {n : ℕ} (f : Bool) (T a b Q act g z : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.imp
    (.and (.mem 1 Q.succ.succ)
      (pairMemAt (if f then a.succ.succ else b.succ.succ) 1 0))
    (.ex (.ex (.and (.mem 1 Q.succ.succ.succ.succ)
      (.and (pairMemAt (if f then b.succ.succ.succ.succ else a.succ.succ.succ.succ) 1 0)
        (.and (innerPairAt act.succ.succ.succ.succ g.succ.succ.succ.succ
          (if f then 3 else 1) (if f then 1 else 3))
          (lookupAt T.succ.succ.succ.succ (if f then 2 else 0)
            (if f then 0 else 2) z.succ.succ.succ.succ))))))))

private theorem realize_slice {n} (f : Bool) (T a b Q act g z : Fin n) (ρ : Fin n → A) :
    realize R (sliceAt f T a b Q act g z) ρ ↔
      Slice R M f (ρ Q) (ρ act) (ρ g) (ρ z) (ρ T) (ρ a) (ρ b) := by
  cases f <;> simp only [Slice,sliceAt,Axioms.realize_all,Axioms.realize_imp,
    realize,realize_pairMemAt_any R M,realize_condMove R M,realize_hit R M,
    Bool.false_eq_true,↓reduceIte,and_imp] <;> rfl

def Row (Q act g z T a b : A) : Prop :=
  Slice R M true Q act g z T a b ∧ Slice R M false Q act g z T a b

theorem realize_moveRow {n} (node T key Q act g z : Fin n) (ρ : Fin n → A) :
    realize R (moveRowAt node T key Q act g z) ρ ↔
      ρ key=ρ z ∧ ∃ a b, ρ node=pair R M a b ∧ Row R M (ρ Q) (ρ act) (ρ g) (ρ z) (ρ T) a b := by
  change realize R ((Formula.eq key z).and
    (.ex (.ex ((pairAt node.succ.succ 1 0).and
      ((sliceAt true T.succ.succ 1 0 Q.succ.succ act.succ.succ g.succ.succ z.succ.succ).and
        (sliceAt false T.succ.succ 1 0 Q.succ.succ act.succ.succ g.succ.succ z.succ.succ)))))) ρ ↔ _
  simp only [Row,realize,realize_pairAt_any R M,realize_slice R M]
  rfl

noncomputable def rule (Q D act g z : A) : Rule (A:=A) 4 where
  nodes := product R M D D
  keys := single R M z
  env := ![Q,act,g,z]
  lowerF := moveLowerAt 0 1 2
  bitF := moveRowAt 0 1 2 3 4 5 6

theorem rule_lower (Q D act g z lo hi : A) :
    lower R (rule R M Q D act g z) lo hi ↔ Lower R M Q lo hi :=
  realize_moveLower R M 0 1 2 _

theorem rule_bit (Q D act g z node T key : A) :
    bit R (rule R M Q D act g z) node T key ↔
      key=z ∧ ∃ a b, node=pair R M a b ∧ Row R M Q act g z T a b :=
  realize_moveRow R M 0 1 2 3 4 5 6 _

theorem lower_setWF (Q D : A) :
    SetWF R (product R M D D) (Lower R M Q) := by
  intro s hs hne
  let ϕ : InternalZF.Def R (fun a => ∃ b, R (pair R M a b) s) :=
    ⟨1,.ex (pairMemAt 2 1 0),fun _ => s,fun a => by
      simp only [realize,realize_pairMemAt_any R M]
      rfl⟩
  let S := InternalZF.sep R M D ϕ
  have hS (a : A) : R a S ↔ R a D ∧ ∃ b, R (pair R M a b) s :=
    mem_sep R M _ _ a
  obtain ⟨x,hx⟩ := hne
  obtain ⟨a,b,ha,hb,rfl⟩ := (mem_product R M D D x).mp (hs x hx)
  obtain ⟨p,hp,hmin⟩ := child_setWF R M Q D S
    (fun z hz => ((hS z).mp hz).1) ⟨a,(hS a).mpr ⟨ha,b,hx⟩⟩
  obtain ⟨q,hq⟩ := ((hS p).mp hp).2
  refine ⟨pair R M p q,hq,?_⟩
  rintro y hy ⟨a',b',c,d,rfl,hpair,hc,_⟩
  obtain ⟨epa,_⟩ := pair_inj R M hpair
  have hcD := ((pair_mem_product R M D D c d).mp (hs _ hy)).1
  exact hmin c ((hS c).mpr ⟨hcD,d,hy⟩) (epa.symm ▸ hc)

theorem rule_local (Q D act g z : A) (hD : ChildClosed R M Q D) :
    LocalRule R M (rule R M Q D act g z) := by
  intro p hp key hk T U hagree
  obtain ⟨a,b,ha,hb,rfl⟩ := (mem_product R M D D p).mp hp
  rw [rule_bit,rule_bit]
  apply and_congr_right
  intro _
  have e (V : A) : (∃ a' b', pair R M a b=pair R M a' b' ∧ Row R M Q act g z V a' b') ↔
      Row R M Q act g z V a b :=
    ⟨fun ⟨a',b',he,hV⟩ => by obtain ⟨rfl,rfl⟩ := pair_inj R M he; exact hV,
      fun h => ⟨a,b,rfl,h⟩⟩
  rw [e T,e U]
  have hkey : R z (rule R M Q D act g z).keys := (mem_single R M z z).mpr rfl
  have hhit (c d : A) (hc : child R M Q c a) (hd : child R M Q d b) :
      Hit R M T z c d ↔ Hit R M U z c d :=
    hagree (pair R M c d) ((pair_mem_product R M D D c d).mpr ⟨hD a ha c hc,hD b hb d hd⟩)
      ((rule_lower R M Q D act g z _ _).mpr ⟨a,b,c,d,rfl,rfl,hc,hd⟩) z hkey
  unfold Row
  apply and_congr
  · constructor <;> intro h p₁ c hp₁ hc <;> obtain ⟨q₁,d,hq₁,hd,hm,hz⟩ := h p₁ c hp₁ hc
    · exact ⟨q₁,d,hq₁,hd,hm,(hhit c d ⟨p₁,hp₁,hc⟩ ⟨q₁,hq₁,hd⟩).mp hz⟩
    · exact ⟨q₁,d,hq₁,hd,hm,(hhit c d ⟨p₁,hp₁,hc⟩ ⟨q₁,hq₁,hd⟩).mpr hz⟩
  · constructor <;> intro h q₁ d hq₁ hd <;> obtain ⟨p₁,c,hp₁,hc,hm,hz⟩ := h q₁ d hq₁ hd
    · exact ⟨p₁,c,hp₁,hc,hm,(hhit c d ⟨p₁,hp₁,hc⟩ ⟨q₁,hq₁,hd⟩).mp hz⟩
    · exact ⟨p₁,c,hp₁,hc,hm,(hhit c d ⟨p₁,hp₁,hc⟩ ⟨q₁,hq₁,hd⟩).mpr hz⟩

theorem exists_move_table (Q D act g z : A) (hD : ChildClosed R M Q D) :
    ∃ T, Good R M (rule R M Q D act g z) (product R M D D) T := by
  have hw : SetWF R (rule R M Q D act g z).nodes (lower R (rule R M Q D act g z)) := by
    intro s hs hne
    obtain ⟨a,ha,hmin⟩ := lower_setWF R M Q D s hs hne
    exact ⟨a,ha,fun b hb h => hmin b hb ((rule_lower R M Q D act g z b a).mp h)⟩
  exact total_table R M (rule R M Q D act g z) hw (rule_local R M Q D act g z hD)

theorem table_hit_iff {Q D act g z T a b : A}
    (hT : Good R M (rule R M Q D act g z) (product R M D D) T)
    (ha : R a D) (hb : R b D) :
    Hit R M T z a b ↔ Row R M Q act g z T a b := by
  have ht := hT.2.2.2 (pair R M a b) ((pair_mem_product R M D D a b).mpr ⟨ha,hb⟩)
    z ((mem_single R M z z).mpr rfl)
  refine ht.trans ((rule_bit R M Q D act g z _ _ _).trans ?_)
  exact ⟨fun ⟨_,a',b',h,hrow⟩ => by obtain ⟨rfl,rfl⟩ := pair_inj R M h; exact hrow,
    fun h => ⟨rfl,a,b,rfl,h⟩⟩

#print axioms exists_move_table
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
