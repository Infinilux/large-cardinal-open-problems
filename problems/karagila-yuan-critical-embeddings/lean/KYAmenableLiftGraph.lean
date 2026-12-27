import KYElementaryLift
import ActualNameBridge
import KYGroundModel

/-! Set-by-set graph names for the lift of Karagila–Yuan Theorem 2.3.
The graph uses precisely the active entries of the name for its domain.
Its formal membership equation and hereditary symmetry are proved, while
ground admission of the constructed code remains an explicit obligation. -/

namespace KYForcingNames
namespace FirstOrder

open Set Name Atomic
open UniformSupportChoice.ActualNameBridge
universe u v
variable {P R : Type u} 
variable {G : Type v} [Group G] [MulAction G P]

noncomputable def imageGraphEntries (top : P) (J : Name P → Name P)
    (a : Name P) : Set (P × Name P) :=
  (fun x : P × Name P => (x.1, kpairName top x.2 (J x.2))) '' entries a

instance imageGraphEntries_small (top : P) (J : Name P → Name P) (a : Name P) :
    Small.{u} (imageGraphEntries top J a) := small_image _ _

noncomputable def imageGraphName (top : P) (J : Name P → Name P) (a : Name P) : Name P :=
  ofEntries (imageGraphEntries top J a)

theorem mem_val_imageGraphName (F : Set P) (top : P) (ht : top ∈ F)
    (J : Name P → Name P) (a : Name P) (v : ZFSet.{u}) :
    v ∈ val F (imageGraphName top J a) ↔
      ∃ p ∈ F, ∃ x, (p,x) ∈ entries a ∧ v = ZFSet.pair (val F x) (val F (J x)) := by
  rw [mem_val_iff]
  simp only [imageGraphName, entries_ofEntries, imageGraphEntries, mem_image]
  constructor
  · rintro ⟨q, hq, y, ⟨⟨p,x⟩, hp, he⟩, hv⟩
    have hqp : p = q := congrArg Prod.fst he
    have hy : kpairName top x (J x) = y := congrArg Prod.snd he
    refine ⟨p, hqp.symm ▸ hq, x, hp, ?_⟩
    rw [← hv, ← hy, val_kpairName ht]
  · rintro ⟨p, hp, x, hx, rfl⟩
    exact ⟨p, hp, _, ⟨(p,x), hx, rfl⟩, val_kpairName ht _ _⟩

theorem smul_imageGraphName (g : G) (top : P) (ht : g • top = top)
    (J : Name P → Name P) (a : Name P)
    (comm : ∀ x, J (g • x) = g • J x) :
    g • imageGraphName top J a = imageGraphName top J (g • a) := by
  apply eq_iff_entries.mpr
  simp only [entries_smul, imageGraphName, entries_ofEntries, imageGraphEntries,
    Set.image_image]
  congr 1
  funext z
  simp only [smul_kpairName g top ht, comm]

theorem hs_imageGraphName (H : ℕ → Subgroup G) (hH : Antitone H)
    (top : P) (ht : ∀ g : G, g • top = top)
    (J : Name P → Name P) (a : Name P)
    (comm : ∀ (g : G) (x : Name P), J (g • x) = g • J x)
    (maps : ∀ x, Child x a → HS (acceptable H) x → HS (acceptable H) (J x))
    (ha : HS (acceptable H) a) :
    HS (acceptable H) (imageGraphName top J a) := by
  obtain ⟨haS, haChild⟩ := (hs_iff _ _).mp ha
  apply (hs_iff _ _).mpr
  constructor
  · obtain ⟨n, hn⟩ := haS
    refine ⟨n, ?_⟩
    intro g hg
    apply MulAction.mem_stabilizer_iff.mpr
    rw [smul_imageGraphName g top (ht g) J a (comm g)]
    rw [MulAction.mem_stabilizer_iff.mp (hn hg)]
  · intro y hy
    obtain ⟨p, hp⟩ := hy
    rw [imageGraphName, entries_ofEntries, imageGraphEntries] at hp
    obtain ⟨⟨q,x⟩, hqx, he⟩ := hp
    have he' : kpairName top x (J x) = y := congrArg Prod.snd he
    subst y
    have hx := haChild x ⟨q, hqx⟩
    exact kpairName_hs hH top ht hx (maps x ⟨q, hqx⟩ hx)

variable [Preorder P] [Preorder R]

/-- Values of the graph name are exactly the graph of the elementary
restriction, not a graph selected externally in the extension. -/
theorem mem_liftGraph (d : LiftData (P := P) (R := R))
    (a : Name P) (ha : a ∈ d.headNames) (top : P) (ht : top ∈ d.headFilter) (v : ZFSet.{u}) :
    v ∈ val d.headFilter (imageGraphName top (fun x => tailSlice d.tailFilter (d.jName x)) a) ↔
      ∃ x : values d.headNames d.headFilter, x.1 ∈ val d.headFilter a ∧
        v = ZFSet.pair x.1 (d.elementaryLift x).1 := by
  rw [mem_val_imageGraphName _ _ ht]
  constructor
  · rintro ⟨p, hp, x, hpx, he⟩
    have hx : x ∈ d.headNames := d.childHead ha ⟨p, hpx⟩
    refine ⟨⟨val d.headFilter x, x, hx, rfl⟩, ?_, ?_⟩
    · exact (mem_val_iff _ _ _).mpr ⟨p, hp, x, hpx, rfl⟩
    · rw [d.elementaryLift_val_head x hx]
      exact he
  · rintro ⟨x, hx, he⟩
    obtain ⟨p, hp, y, hpy, hy⟩ := (mem_val_iff _ _ _).1 hx
    have hy' : y ∈ d.headNames := d.childHead ha ⟨p,hpy⟩
    have he' : (⟨val d.headFilter y, y, hy', rfl⟩ : values d.headNames d.headFilter) = x :=
      Subtype.ext hy
    refine ⟨p, hp, y, hpy, ?_⟩
    rw [← he', d.elementaryLift_val_head y hy'] at he
    exact he

/-- When the ground admits the explicit graph code on each domain, that
graph is an element of the *same* source symmetric model. -/
theorem amenableOnDomain
    (d : LiftData (P := P) (R := R)) (V : KYGroundModel.GroundArena P)
    (H : ℕ → Subgroup G) (hH : Antitone H)
    (source : d.headNames = KYGroundModel.admittedHS V (acceptable H))
    (top : P) (ht : top ∈ d.headFilter)
    (fixed : ∀ g : G, g • top = top)
    (J : Name P → Name P) (J_def : ∀ x, J x = tailSlice d.tailFilter (d.jName x))
    (comm : ∀ (g : G) (x : Name P), J (g • x) = g • J x)
    (hsLift : ∀ x ∈ d.headNames, HS (acceptable H) (J x))
    (a : Name P) (ha : a ∈ d.headNames) (admitGraph : V.admits (imageGraphName top J a)) :
    ∃ graph, KYGroundModel.InW V (acceptable H) d.headFilter graph ∧
      ∀ v, v ∈ graph ↔
        ∃ x : values d.headNames d.headFilter, x.1 ∈ val d.headFilter a ∧
          v = ZFSet.pair x.1 (d.elementaryLift x).1 := by
  have hasa : HS (acceptable H) a := (source ▸ ha).2
  have hsj : ∀ x, Child x a → HS (acceptable H) x → HS (acceptable H) (J x) :=
    fun x h _ => hsLift x (d.childHead ha h)
  refine ⟨val d.headFilter (imageGraphName top J a),
    ⟨_, admitGraph, hs_imageGraphName H hH top fixed J a comm hsj hasa, rfl⟩, ?_⟩
  intro v
  have he : J = fun x => tailSlice d.tailFilter (d.jName x) := funext J_def
  simpa only [he] using mem_liftGraph d a ha top ht v

#print axioms hs_imageGraphName
#print axioms mem_liftGraph
#print axioms amenableOnDomain

end FirstOrder
end KYForcingNames
