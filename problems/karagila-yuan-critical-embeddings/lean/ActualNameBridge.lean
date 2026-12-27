import UniformSupportChoice
import KYForcingNames

namespace UniformSupportChoice
namespace ActualNameBridge

open KYForcingNames

universe u v
variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {H : ℕ → Subgroup G}

def acceptable (H : ℕ → Subgroup G) : Set (Subgroup G) :=
  {K | ∃ n, H n ≤ K}

def child (a b : Name P) := Name.Child b a

theorem hs_child_iff (a : Name P) :
    HS H child a ↔ Name.HS (acceptable H) a := by
  constructor
  · induction a using Name.child_wf.induction with
    | h a ih =>
      intro h
      refine (Name.hs_iff _ _).mpr ⟨h a .refl,?_⟩
      intro b hb
      exact ih b hb (fun c hc => h c ((Relation.ReflTransGen.single (show child a b from hb)).trans hc))
  · intro h b hb
    have hh : Name.HS (acceptable H) b := by
      induction hb with
      | refl => exact h
      | tail _ hbc ih => exact ((Name.hs_iff _ _).mp ih).2 _ hbc
    exact ((Name.hs_iff _ _).mp hh).1

theorem ofEntries_hs {E : Set (P × Name P)} [Small.{u} E]
    (hm : ∃ n, ∀ g ∈ H n, ∀ p a, (g • p,g • a) ∈ E ↔ (p,a) ∈ E)
    (hsub : ∀ p a, (p,a) ∈ E → Name.HS (acceptable H) a) :
    Name.HS (acceptable H) (Name.ofEntries E) := by
  obtain ⟨n,hn⟩ := hm
  refine (Name.hs_iff _ _).mpr ⟨⟨n,?_⟩,?_⟩
  · intro g hg
    apply Name.eq_iff_entries.mpr
    rw [Name.entries_smul,Name.entries_ofEntries]
    ext ⟨p,a⟩
    constructor
    · rintro ⟨⟨q,b⟩,hb,he⟩
      rw [← he]
      exact (hn g hg q b).mpr hb
    · intro h
      refine ⟨(g⁻¹ • p,g⁻¹ • a), ?_,?_⟩
      · apply (hn g hg (g⁻¹ • p) (g⁻¹ • a)).mp
        simpa only [smul_inv_smul] using h
      · simp only [smul_inv_smul]
  · rintro a ⟨p,hp⟩
    rw [Name.entries_ofEntries] at hp
    exact hsub p a hp

theorem check_hs (top : P) (ht : ∀ g : G, g • top = top) (z : ZFSet.{u}) :
    Name.HS (acceptable H) (Name.check top z) := by
  induction z using Quotient.inductionOn with
  | _ z =>
    induction z with
    | mk J f ih =>
      refine (Name.hs_iff _ _).mpr ⟨⟨0,fun g _ => Name.smul_check g top (ht g) _⟩,?_⟩
      rintro a ⟨p, j, hj⟩
      have he : Name.mk (RawName.check top (f j)) = a := congrArg Prod.snd hj
      rw [← he]
      exact ih j

noncomputable def pairSetName (top : P) (x y : Name P) : Name P :=
  Name.ofEntries ({(top,x),(top,y)} : Set (P × Name P))

theorem smul_pairSetName (g : G) (top : P) (ht : g • top = top) (x y : Name P) :
    g • pairSetName top x y = pairSetName top (g • x) (g • y) := by
  apply Name.eq_iff_entries.mpr
  simp [pairSetName,Name.entries_smul,ht]

theorem pairSetName_hs (hH : Antitone H) (top : P) (ht : ∀ g : G, g • top = top)
    {x y : Name P} (hx : Name.HS (acceptable H) x) (hy : Name.HS (acceptable H) y) :
    Name.HS (acceptable H) (pairSetName top x y) := by
  obtain ⟨m,hm⟩ := (Name.hs_iff _ _).mp hx |>.1
  obtain ⟨n,hn⟩ := (Name.hs_iff _ _).mp hy |>.1
  refine (Name.hs_iff _ _).mpr ⟨⟨max m n,?_⟩,?_⟩
  · intro g hg
    change g • pairSetName top x y = pairSetName top x y
    rw [smul_pairSetName g _ (ht g)]
    have hxx : g • x = x := hm (hH (Nat.le_max_left _ _) hg)
    have hyy : g • y = y := hn (hH (Nat.le_max_right _ _) hg)
    rw [hxx,hyy]
  · rintro a ⟨p,hp⟩
    rw [pairSetName,Name.entries_ofEntries] at hp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at hp
    rcases hp with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact hx
    · exact hy

theorem val_pairSetName {Γ : Set P} {top : P} (ht : top ∈ Γ) (x y : Name P) :
    Name.val Γ (pairSetName top x y) = ({Name.val Γ x,Name.val Γ y} : ZFSet.{u}) := by
  ext b
  rw [Name.mem_val_iff,ZFSet.mem_pair]
  simp only [pairSetName,Name.entries_ofEntries, Set.mem_insert_iff,
    Set.mem_singleton_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨p,hp,a,(⟨_,rfl⟩|⟨_,rfl⟩),hb⟩
    · exact Or.inl hb.symm
    · exact Or.inr hb.symm
  · rintro (rfl | rfl)
    · exact ⟨top,ht,x,Or.inl ⟨rfl,rfl⟩,rfl⟩
    · exact ⟨top,ht,y,Or.inr ⟨rfl,rfl⟩,rfl⟩

/-- The actual Kuratowski-pair name. -/
noncomputable def kpairName (top : P) (x y : Name P) : Name P :=
  pairSetName top (pairSetName top x x) (pairSetName top x y)

theorem smul_kpairName (g : G) (top : P) (ht : g • top = top) (x y : Name P) :
    g • kpairName top x y = kpairName top (g • x) (g • y) := by
  simp only [kpairName,smul_pairSetName g top ht]

theorem val_kpairName {Γ : Set P} {top : P} (ht : top ∈ Γ) (x y : Name P) :
    Name.val Γ (kpairName top x y) = ZFSet.pair (Name.val Γ x) (Name.val Γ y) := by
  simp only [kpairName,val_pairSetName ht,ZFSet.pair,ZFSet.pair_eq_singleton]

theorem kpairName_hs (hH : Antitone H) (top : P) (ht : ∀ g : G, g • top = top)
    {x y : Name P} (hx : Name.HS (acceptable H) x) (hy : Name.HS (acceptable H) y) :
    Name.HS (acceptable H) (kpairName top x y) :=
  pairSetName_hs hH top ht (pairSetName_hs hH top ht hx hx) (pairSetName_hs hH top ht hx hy)

def setEntries (top : P) (idx : I → ZFSet.{u}) (N : Set (P × I)) : Set (P × Name P) :=
  (fun s : P × I => (s.1,Name.check top (idx s.2))) '' N

instance setEntries_small (top : P) (idx : I → ZFSet.{u}) (N : Set (P × I)) :
    Small.{u} (setEntries top idx N) := by
  unfold setEntries
  infer_instance

noncomputable def actualSetName (top : P) (idx : I → ZFSet.{u}) (N : Set (P × I)) : Name P :=
  Name.ofEntries (setEntries top idx N)

theorem actualSetName_hs (top : P) (ht : ∀ g : G, g • top = top)
    (idx : I → ZFSet.{u}) {N : Set (P × I)} (hN : ∃ m, GroundFixedAt H m N) :
    Name.HS (acceptable H) (actualSetName top idx N) := by
  obtain ⟨m,hm⟩ := hN
  apply ofEntries_hs
  · refine ⟨m,?_⟩
    intro g hg p a
    constructor
    · rintro ⟨⟨q,i⟩,hq,he⟩
      have hp : q = g • p := congrArg Prod.fst he
      have ha : Name.check top (idx i) = g • a := congrArg Prod.snd he
      have ha' : a = Name.check top (idx i) := by
        have hh := congrArg (fun t : Name P => g⁻¹ • t) ha.symm
        simpa only [inv_smul_smul,Name.smul_check g⁻¹ top (ht g⁻¹)] using hh
      exact ⟨(p,i),(hm g hg p i).mp (hp ▸ hq),Prod.ext rfl ha'.symm⟩
    · rintro ⟨⟨q,i⟩,hq,he⟩
      have hp : q = p := congrArg Prod.fst he
      have ha : Name.check top (idx i) = a := congrArg Prod.snd he
      exact ⟨(g • p,i),(hm g hg p i).mpr (hp ▸ hq),
        Prod.ext rfl ((Name.smul_check g top (ht g) (idx i)).symm.trans (congrArg (g • ·) ha))⟩
  · rintro p a ⟨⟨q,i⟩,hq,he⟩
    have ha : Name.check top (idx i) = a := congrArg Prod.snd he
    exact ha ▸ check_hs top ht (idx i)

theorem actualSetName_val {Γ : Set P} {top : P} (ht : top ∈ Γ)
    (idx : I → ZFSet.{u}) (hi : Function.Injective idx) (N : Set (P × I)) (i : I) :
    idx i ∈ Name.val Γ (actualSetName top idx N) ↔ i ∈ realize Γ N := by
  rw [Name.mem_val_iff]
  simp only [actualSetName,Name.entries_ofEntries]
  constructor
  · rintro ⟨p,hp,a,⟨⟨q,j⟩,hq,he⟩,ha⟩
    have hpq : q = p := congrArg Prod.fst he
    have hv : Name.check top (idx j) = a := congrArg Prod.snd he
    have hij : j = i := hi ((Name.val_check ht _).symm.trans ((congrArg (Name.val Γ) hv).trans ha))
    exact ⟨p,hp,hpq ▸ hij ▸ hq⟩
  · rintro ⟨p,hp,hN⟩
    exact ⟨p,hp,_,⟨(p,i),hN,rfl⟩,Name.val_check ht _⟩

noncomputable def graphEntries (top : P) (idx : I → ZFSet.{u}) (N : Set (P × (I × Name P))) :
    Set (P × Name P) :=
  (fun s : P × (I × Name P) => (s.1,kpairName top (Name.check top (idx s.2.1)) s.2.2)) '' N

instance graphEntries_small (top : P) (idx : I → ZFSet.{u}) (N : Set (P × (I × Name P)))
    [Small.{u} N] : Small.{u} (graphEntries top idx N) := by
  unfold graphEntries
  infer_instance

noncomputable def actualGraphName (top : P) (idx : I → ZFSet.{u})
    (N : Set (P × (I × Name P))) [Small.{u} N] : Name P :=
  Name.ofEntries (graphEntries top idx N)

theorem actualGraphName_hs (hH : Antitone H) (top : P) (ht : ∀ g : G, g • top = top)
    (idx : I → ZFSet.{u}) {N : Set (P × (I × Name P))} [Small.{u} N]
    (hN : ChoiceCodeHS H child N) :
    Name.HS (acceptable H) (actualGraphName top idx N) := by
  obtain ⟨⟨m,hm⟩,hN⟩ := hN
  have encode_smul (g : G) (i : I) (a : Name P) :
      g • kpairName top (Name.check top (idx i)) a =
        kpairName top (Name.check top (idx i)) (g • a) := by
    rw [smul_kpairName g _ (ht g),Name.smul_check g _ (ht g)]
  apply ofEntries_hs
  · refine ⟨m,?_⟩
    intro g hg p a
    constructor
    · rintro ⟨⟨q,i,b⟩,hq,he⟩
      have hp : q = g • p := congrArg Prod.fst he
      have ha : kpairName top (Name.check top (idx i)) b = g • a := congrArg Prod.snd he
      have hb := hm g hg p i (g⁻¹ • b)
      rw [smul_inv_smul] at hb
      have hv : kpairName top (Name.check top (idx i)) (g⁻¹ • b) = a := by
        rw [← encode_smul,ha,inv_smul_smul]
      exact ⟨(p,(i,g⁻¹ • b)),hb.mp (hp ▸ hq),Prod.ext rfl hv⟩
    · rintro ⟨⟨q,i,b⟩,hq,he⟩
      have hp : q = p := congrArg Prod.fst he
      have ha : kpairName top (Name.check top (idx i)) b = a := congrArg Prod.snd he
      exact ⟨(g • p,(i,g • b)),(hm g hg p i b).mpr (hp ▸ hq),
        Prod.ext rfl ((encode_smul g i b).symm.trans (congrArg (g • ·) ha))⟩
  · rintro p a ⟨⟨q,i,b⟩,hq,he⟩
    have ha : kpairName top (Name.check top (idx i)) b = a := congrArg Prod.snd he
    exact ha ▸ kpairName_hs hH top ht (check_hs top ht _) ((hs_child_iff b).mp (hN _ _ _ hq))

theorem actualGraphName_val {Γ : Set P} {top : P} (ht : top ∈ Γ) (idx : I → ZFSet.{u})
    (hi : Function.Injective idx) (N : Set (P × (I × Name P))) [Small.{u} N]
    (i : I) (v : ZFSet.{u}) :
    ZFSet.pair (idx i) v ∈ Name.val Γ (actualGraphName top idx N) ↔
      (i,v) ∈ evalChoiceGraph Γ (Name.val Γ) N := by
  rw [Name.mem_val_iff]
  simp only [actualGraphName,Name.entries_ofEntries]
  constructor
  · rintro ⟨p,hp,a,⟨⟨q,j,b⟩,hq,he⟩,ha⟩
    have hpq : q = p := congrArg Prod.fst he
    have hv : kpairName top (Name.check top (idx j)) b = a := congrArg Prod.snd he
    rw [← hv,val_kpairName ht,Name.val_check ht,ZFSet.pair_inj] at ha
    have hij := hi ha.1
    exact ⟨b,⟨p,hp,hpq ▸ hij ▸ hq⟩,ha.2⟩
  · rintro ⟨b,⟨p,hp,hN⟩,hb⟩
    refine ⟨p,hp,kpairName top (Name.check top (idx i)) b,⟨(p,(i,b)),hN,rfl⟩,?_⟩
    rw [val_kpairName ht,Name.val_check ht,hb]

theorem small_choiceName {J : Type*} [Small.{u} J] (e : J → Name P)
    (T : P → I → J → Prop) : Small.{u} (choiceName e T) := by
  let f : P × I × J → P × (I × Name P) := fun s => (s.1,(s.2.1,e s.2.2))
  refine small_subset (s := Set.range f) ?_
  rintro ⟨p,i,a⟩ ⟨j,_,he⟩
  change a = e j at he
  exact ⟨(p,i,j),Prod.ext rfl (Prod.ext rfl he.symm)⟩


/-- Lift the section's explicitly constructed choice graph to *actual*
hereditarily symmetric recursive names. The smallness requirement says
only that the one bounded-rank ground pool used as the enumeration is
set-sized in the forcing-name universe. The forcing interface still
provides the ordinary truth and symmetry lemmas for that enumeration. -/
theorem actual_u_choice {Γ : Set P} {top : P} {U : Set (Set I)}
    (ht : top ∈ Γ) (htop : ∀ g : G, g • top = top)
    (hH : Antitone H) (hU : InternalU H Γ U)
    (idx : I → ZFSet.{u}) (hidx : Function.Injective idx)
    {bounded : Name P → Prop} {D : I → Set ZFSet.{u}}
    (hsmall : ∀ n, Small.{u} (bucket H child bounded n))
    (hcover : ∀ i, ∃ a, bounded a ∧ Name.HS (acceptable H) a ∧ Name.val Γ a ∈ D i)
    {m : ℕ} (F : FormulaInterface H child bounded Γ (Name.val Γ) D m) :
    ∃ S N : Name P, Name.HS (acceptable H) S ∧ Name.HS (acceptable H) N ∧
      {i | idx i ∈ Name.val Γ S} ∈ U ∧
      (∀ i, idx i ∈ Name.val Γ S ↔ ∃ v, ZFSet.pair (idx i) v ∈ Name.val Γ N) ∧
      (∀ i v w, ZFSet.pair (idx i) v ∈ Name.val Γ N →
        ZFSet.pair (idx i) w ∈ Name.val Γ N → v = w) ∧
      (∀ i v, ZFSet.pair (idx i) v ∈ Name.val Γ N → v ∈ D i) := by
  let s := formulaSequence F.hit
  let t := formulaSequence F.miss
  have hs := formulaSequence_fixed F.hit m F.hit_symm
  have ht' := formulaSequence_fixed F.miss m F.miss_symm
  have es (n : ℕ) : realize Γ (groundSlice s n) = B H child bounded (Name.val Γ) D n := by
    ext i
    exact F.hit_truth n i
  have et (n : ℕ) : realize Γ (groundSlice t n) = (B H child bounded (Name.val Γ) D n)ᶜ := by
    ext i
    exact F.miss_truth n i
  have hc : ∀ i, ∃ a, bounded a ∧ HS H child a ∧ Name.val Γ a ∈ D i := by
    intro i
    obtain ⟨a,ha,hh,he⟩ := hcover i
    exact ⟨a,ha,(hs_child_iff a).mpr hh,he⟩
  obtain ⟨n,hn⟩ := some_large_hit hU (cover_B hc) s t ⟨m,hs⟩ ⟨m,ht'⟩ es et
  let e : bucket H child bounded n → Name P := Subtype.val
  let g := choiceName e (F.first n)
  let _ : Small.{u} (bucket H child bounded n) := hsmall n
  let _ : Small.{u} g := small_choiceName e (F.first n)
  have hg : ChoiceCodeHS H child g :=
    choiceName_hs hH e (fun j => j.property.2.2) (fun j => j.property.2.1)
      (F.first n) (F.first_symm n)
  refine ⟨actualSetName top idx (groundSlice s n),actualGraphName top idx g,
    actualSetName_hs top htop idx ⟨m,groundSlice_fixed hs n⟩,
    actualGraphName_hs hH top htop idx hg,?_,?_,?_,?_⟩
  · convert hn using 1
    ext i
    change idx i ∈ Name.val Γ (actualSetName top idx (groundSlice s n)) ↔ _
    rw [actualSetName_val ht idx hidx,es]
  · intro i
    simp only [actualSetName_val ht idx hidx,actualGraphName_val ht idx hidx,es]
    exact (evalChoiceGraph_dom (F.first_truth n) i).symm
  · intro i v w hv hw
    rw [actualGraphName_val ht idx hidx] at hv hw
    exact evalChoiceGraph_functional (F.first_truth n) hv hw
  · intro i v hv
    rw [actualGraphName_val ht idx hidx] at hv
    exact evalChoiceGraph_value (F.first_truth n) hv

#print axioms UniformSupportChoice.ActualNameBridge.actual_u_choice

#print axioms UniformSupportChoice.ActualNameBridge.actualSetName_val
#print axioms UniformSupportChoice.ActualNameBridge.actualGraphName_hs
#print axioms UniformSupportChoice.ActualNameBridge.actualGraphName_val
#print axioms UniformSupportChoice.ActualNameBridge.small_choiceName

end ActualNameBridge
end UniformSupportChoice

