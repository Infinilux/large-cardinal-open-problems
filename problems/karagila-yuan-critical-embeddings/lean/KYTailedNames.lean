import KYForcingNames

/-! Genuine recursive preliminary evaluation in the tail coordinate of a
product. This supplies the name operation in Karagila–Yuan, Thm. 2.3.
Elementary lifting and amenability require separate ground-model data. -/
namespace KYForcingNames
open Set
universe u v w

variable {P R : Type u}

namespace RawName

def tailSlice (H : Set R) : RawName (P × R) → RawName P
  | ⟨I, l, x⟩ =>
    ⟨{i : I // (l i).2 ∈ H}, fun i ↦ (l i.1).1, fun i ↦ tailSlice H (x i.1)⟩

theorem tailSlice_bisim (H : Set R) :
    ∀ {x y : RawName (P × R)}, Bisim x y → Bisim (tailSlice H x) (tailSlice H y)
  | ⟨_, p, x⟩, ⟨_, q, y⟩, h => by
    obtain ⟨hl, hr⟩ := bisim_iff.mp h
    apply bisim_iff.mpr
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hp, hb⟩ := hl i
      exact ⟨⟨j, (congrArg Prod.snd hp) ▸ hi⟩, congrArg Prod.fst hp,
        tailSlice_bisim H (x := x i) (y := y j) hb⟩
    · rintro ⟨j, hj⟩
      obtain ⟨i, hp, hb⟩ := hr j
      exact ⟨⟨i, (congrArg Prod.snd hp.symm) ▸ hj⟩, congrArg Prod.fst hp,
        tailSlice_bisim H (x := x i) (y := y j) hb⟩

theorem val_tailSlice (F : Set P) (H : Set R) :
    ∀ x : RawName (P × R), PSet.Equiv (val F (tailSlice H x)) (val (F ×ˢ H) x)
  | ⟨_, l, x⟩ => by
    apply PSet.equiv_iff.mpr
    constructor
    · rintro ⟨⟨i, hiH⟩, hiF⟩
      exact ⟨⟨i, hiF, hiH⟩, val_tailSlice F H (x i)⟩
    · rintro ⟨i, hiF, hiH⟩
      exact ⟨⟨⟨i, hiH⟩, hiF⟩, val_tailSlice F H (x i)⟩

theorem tailSlice_relabel (H : Set R) (f : P → P) :
    ∀ x : RawName (P × R),
      Bisim (tailSlice H (relabel (Prod.map f id) x)) (relabel f (tailSlice H x))
  | ⟨_, l, x⟩ => by
    apply bisim_iff.mpr
    exact ⟨fun i ↦ ⟨⟨i.1, i.2⟩, rfl, tailSlice_relabel H f (x i.1)⟩,
      fun i ↦ ⟨⟨i.1, i.2⟩, rfl, tailSlice_relabel H f (x i.1)⟩⟩

end RawName

namespace Name

def tailSlice (H : Set R) (x : Name (P × R)) : Name P :=
  Quotient.lift (fun a ↦ mk (a.tailSlice H))
    (fun _ _ h ↦ mk_eq_mk.mpr (RawName.tailSlice_bisim H h)) x

theorem val_tailSlice (F : Set P) (H : Set R) (x : Name (P × R)) :
    val F (tailSlice H x) = val (F ×ˢ H) x :=
  Quotient.inductionOn x (fun a ↦ ZFSet.sound (RawName.val_tailSlice F H a))

theorem tailSlice_relabel (H : Set R) (f : P → P) (x : Name (P × R)) :
    tailSlice H (relabel (Prod.map f id) x) = relabel f (tailSlice H x) :=
  Quotient.inductionOn x (fun a ↦ mk_eq_mk.mpr (RawName.tailSlice_relabel H f a))

theorem mem_entries_tailSlice (H : Set R) (x : Name (P × R)) (p : P) (z : Name P) :
    (p, z) ∈ entries (tailSlice H x) ↔
      ∃ r ∈ H, ∃ y, ((p, r), y) ∈ entries x ∧ tailSlice H y = z := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change (p, z) ∈ rawEntries (x.tailSlice H) ↔
      ∃ r ∈ H, ∃ y, ((p, r), y) ∈ rawEntries x ∧ tailSlice H y = z
    cases x with
    | mk I l c =>
      constructor
      · rintro ⟨⟨i, hi⟩, he⟩
        have hp : (l i).1 = p := congrArg Prod.fst he
        have hz : tailSlice H (mk (c i)) = z := congrArg Prod.snd he
        exact ⟨(l i).2, hi, mk (c i), ⟨i, Prod.ext (Prod.ext hp rfl) rfl⟩, hz⟩
      · rintro ⟨r, hr, y, ⟨i, hi⟩, hz⟩
        have he : l i = (p, r) := congrArg Prod.fst hi
        have hh : (l i).2 ∈ H := (congrArg Prod.snd he).symm ▸ hr
        have hy : mk (c i) = y := congrArg Prod.snd hi
        have hp : (l i).1 = p := congrArg Prod.fst he
        exact ⟨⟨i, hh⟩, Prod.ext hp ((congrArg (tailSlice H) hy).trans hz)⟩

variable {G : Type v} {K : Type w} [Group G] [Group K]
variable [MulAction G P] [MulAction K (P × R)]

/-- Symmetry and hereditary symmetry survive tail interpretation. The
compatibility equation says the embedded automorphism acts trivially on the
tail; the filter condition is the genuine subgroup comap. -/
theorem hs_tailSlice (H : Set R) (i : G →* K)
    (src : Set (Subgroup G)) (tgt : Set (Subgroup K))
    (comap : ∀ U ∈ tgt, Subgroup.comap i U ∈ src)
    (up : ∀ {S T : Subgroup G}, S ∈ src → S ≤ T → T ∈ src)
    (act : ∀ (g : G) (a : P × R), (i g) • a = (g • a.1, a.2)) :
    ∀ {x : Name (P × R)}, HS tgt x → HS src (tailSlice H x) := by
  intro x
  induction x using child_wf.induction with
  | h x ih =>
    intro hx
    obtain ⟨hs, hchildren⟩ := (hs_iff tgt x).mp hx
    apply (hs_iff src _).mpr
    constructor
    · apply up (comap (MulAction.stabilizer K x) hs)
      intro g hg
      have he : (i g) • x = x := MulAction.mem_stabilizer_iff.mp hg
      apply MulAction.mem_stabilizer_iff.mpr
      change relabel (fun p : P => g • p) (tailSlice H x) = tailSlice H x
      rw [← tailSlice_relabel]
      have fact : Prod.map (fun p : P => g • p) id = fun a : P × R => (i g) • a := by
        funext a
        exact (act g a).symm
      rw [fact]
      exact congrArg (tailSlice H) he
    · intro z hz
      obtain ⟨p, hp⟩ := hz
      obtain ⟨r, _, y, hy, rfl⟩ := (mem_entries_tailSlice H x p z).mp hp
      exact ih y ⟨(p, r), hy⟩ (hchildren _ ⟨(p, r), hy⟩)

#print axioms val_tailSlice
#print axioms hs_tailSlice

end Name
end KYForcingNames
