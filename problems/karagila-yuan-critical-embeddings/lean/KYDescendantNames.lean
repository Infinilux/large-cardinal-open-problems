import KYForcingNames
import Mathlib.Logic.Relation

/-! The candidate pool of §5 is the actual hereditary name closure of a
single name. In particular this pool is small in the forcing universe, not
arbitrary extra set-sized data. -/
namespace KYForcingNames.Name

open Set Relation
universe u v
variable {P : Type u}

def descendants (x : Name P) : Set (Name P) :=
  {a | ReflTransGen Child a x}

theorem descendants_eq (x : Name P) :
    descendants x = insert x (⋃ p : entries x, descendants p.1.2) := by
  ext a
  change ReflTransGen Child a x ↔ _
  constructor
  · intro h
    rcases h.cases_tail with he | ⟨y, h, q, hy⟩
    · exact mem_insert_iff.mpr (Or.inl he.symm)
    · exact mem_insert_iff.mpr (Or.inr (mem_iUnion.mpr ⟨⟨(q,y),hy⟩, h⟩))
  · intro h
    rcases mem_insert_iff.mp h with rfl | h
    · exact ReflTransGen.refl
    · obtain ⟨p,hp⟩ := mem_iUnion.mp h
      exact ReflTransGen.tail hp ⟨p.1.1,p.2⟩

instance small_descendants (x : Name P) : Small.{u} (descendants x) := by
  induction x using child_wf.induction with
  | h x ih =>
    rw [descendants_eq]
    have (p : entries x) : Small.{u} (descendants p.1.2) :=
      ih p.1.2 ⟨p.1.1,p.2⟩
    infer_instance

theorem descendants_hs {G : Type v} [Group G] [MulAction G P]
    {S : Set (Subgroup G)} {x a : Name P} (h : HS S x) (ha : a ∈ descendants x) :
    HS S a := by
  change ReflTransGen Child a x at ha
  induction ha with
  | refl => exact h
  | tail _ edge ih => exact ih (((hs_iff S _).mp h).2 _ edge)

theorem smul_mem_descendants {G : Type v} [Group G] [MulAction G P]
    (g : G) {x a : Name P} (ha : a ∈ descendants x) :
    g • a ∈ descendants (g • x) := by
  change ReflTransGen Child a x at ha
  induction ha with
  | refl => exact ReflTransGen.refl
  | tail _ edge ih => exact ReflTransGen.tail ih ((child_smul_iff g).2 edge)

theorem fixed_descendants {G : Type v} [Group G] [MulAction G P]
    (g : G) {x a : Name P} (hx : g • x = x) :
    g • a ∈ descendants x ↔ a ∈ descendants x := by
  constructor
  · intro h
    have hx' : g⁻¹ • x = x := (congrArg (g⁻¹ • ·) hx).symm.trans (inv_smul_smul _ _)
    simpa only [hx', inv_smul_smul] using smul_mem_descendants g⁻¹ h
  · intro h
    simpa only [hx] using smul_mem_descendants g h

/-- Comprehension over a small hereditary closure: this is the name
construction used in §5, before the separate orbit-union step. -/
noncomputable def descendantName (x : Name P) (decides : P → Name P → Prop) : Name P :=
  let S : Set (P × Name P) := {p | p.2 ∈ descendants x ∧ decides p.1 p.2}
  haveI : Small.{u} S := small_of_injective
    (f := fun a : S => (a.1.1, (⟨a.1.2, a.2.1⟩ : descendants x))) (by
      intro a b h
      exact Subtype.ext (Prod.ext (congrArg (Prod.fst : P × descendants x → P) h)
        (congrArg (fun z : P × descendants x => z.2.val) h)))
  ofEntries S

theorem mem_entries_descendantName (x : Name P) (decides : P → Name P → Prop)
    (p : P) (a : Name P) :
    (p,a) ∈ entries (descendantName x decides) ↔ a ∈ descendants x ∧ decides p a := by
  simp [descendantName]

theorem val_descendantName (F : Set P) (x : Name P) (decides : P → Name P → Prop)
    (v : ZFSet.{u})
    (sound : ∀ p ∈ F, ∀ a ∈ descendants x, decides p a → val F a ∈ v)
    (complete : ∀ b ∈ v, ∃ a ∈ descendants x, ∃ p ∈ F, decides p a ∧ val F a = b) :
    val F (descendantName x decides) = v := by
  apply ZFSet.ext
  intro b
  rw [mem_val_iff]
  constructor
  · rintro ⟨q, hq, a, he, rfl⟩
    obtain ⟨ha, hd⟩ := (mem_entries_descendantName x decides q a).mp he
    exact sound q hq a ha hd
  · intro hb
    obtain ⟨a, ha, q, hq, h, he⟩ := complete b hb
    exact ⟨q, hq, a, (mem_entries_descendantName x decides q a).mpr ⟨ha, h⟩, he⟩

theorem smul_descendantName {G : Type v} [Group G] [MulAction G P]
    (g : G) (x : Name P) (decides : P → Name P → Prop)
    (hx : g • x = x) (equiv : ∀ p a, decides (g • p) (g • a) ↔ decides p a) :
    g • descendantName x decides = descendantName x decides := by
  apply eq_iff_entries.mpr
  ext v
  rcases v with ⟨p, a⟩
  rw [entries_smul, mem_entries_descendantName]
  constructor
  · rintro ⟨⟨r,b⟩, hr, he⟩
    have hpr : g • r = p := congrArg Prod.fst he
    have hab : g • b = a := congrArg Prod.snd he
    rw [← hpr, ← hab]
    obtain ⟨hb, hd⟩ := (mem_entries_descendantName _ _ _ _).1 hr
    exact ⟨(fixed_descendants g hx).2 hb, (equiv r b).2 hd⟩
  · rintro ⟨ha, hd⟩
    have hpr : g • (g⁻¹ • p) = p := smul_inv_smul _ _
    have hab : g • (g⁻¹ • a) = a := smul_inv_smul _ _
    refine ⟨(g⁻¹ • p, g⁻¹ • a), (mem_entries_descendantName _ _ _ _).2 ⟨?_, ?_⟩,
      Prod.ext hpr hab⟩
    · apply (fixed_descendants g hx).1
      rwa [hab]
    · apply (equiv _ _).1
      rwa [hpr, hab]

theorem hs_descendantName {G : Type v} [Group G] [MulAction G P]
    {S : Set (Subgroup G)} {x : Name P} (hx : HS S x)
    (decides : P → Name P → Prop) (H : Subgroup G) (hH : H ∈ S)
    (up : ∀ {U V : Subgroup G}, U ∈ S → U ≤ V → V ∈ S)
    (fix : ∀ g ∈ H, g • x = x)
    (equiv : ∀ g ∈ H, ∀ p a, decides (g • p) (g • a) ↔ decides p a) :
    HS S (descendantName x decides) := by
  apply (hs_iff _ _).2
  constructor
  · apply up hH
    intro g hg
    exact MulAction.mem_stabilizer_iff.mpr
      (smul_descendantName g x decides (fix g hg) (equiv g hg))
  · rintro y ⟨p, hp⟩
    exact descendants_hs hx ((mem_entries_descendantName _ _ _ _).1 hp).1

#print axioms small_descendants
#print axioms fixed_descendants
#print axioms val_descendantName
#print axioms hs_descendantName

end KYForcingNames.Name
