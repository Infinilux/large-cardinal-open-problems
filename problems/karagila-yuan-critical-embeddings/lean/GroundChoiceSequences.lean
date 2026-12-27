import ActualNameBridge
import KYGroundModel

namespace UniformSupportChoice.ActualNameBridge
open KYForcingNames
open KYGroundModel
universe u v
variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {H : ℕ → Subgroup G} {Γ : Set P}

theorem actualSetName_fixedAt (top : P) (ht : ∀ g : G, g • top = top)
    (idx : I → ZFSet.{u}) {N : Set (P × I)} {m : ℕ} (hN : GroundFixedAt H m N) :
    FixedAt H m (actualSetName top idx N) := by
  intro g hg
  let enc : P × I → P × Name P := fun q => (q.1,Name.check top (idx q.2))
  let act : P × I → P × I := fun q => (g • q.1,q.2)
  let move : P × Name P → P × Name P := fun q => (g • q.1,g • q.2)
  have hcomp : move ∘ enc = enc ∘ act := by
    funext q
    change (g • q.1,g • Name.check top (idx q.2)) = (g • q.1,Name.check top (idx q.2))
    rw [Name.smul_check g top (ht g)]
  have hAct : act '' N = N := by
    ext ⟨p,i⟩
    constructor
    · rintro ⟨⟨q,j⟩,hq,he⟩
      have hp : g • q = p := congrArg Prod.fst he
      have hji : j = i := congrArg Prod.snd he
      rw [← hp,← hji]
      exact (hN g hg q j).mpr hq
    · intro hp
      have hq := hN g hg (g⁻¹ • p) i
      rw [smul_inv_smul] at hq
      exact ⟨(g⁻¹ • p,i),hq.mp hp,Prod.ext (smul_inv_smul _ _) rfl⟩
  apply Name.eq_iff_entries.mpr
  rw [Name.entries_smul]
  simp only [actualSetName,Name.entries_ofEntries]
  change move '' (enc '' N) = enc '' N
  rw [Set.image_image]
  change (move ∘ enc) '' N = enc '' N
  rw [hcomp]
  change (fun x => enc (act x)) '' N = enc '' N
  rw [← Set.image_image,hAct]

theorem actualSetName_val_exact {top : P} (ht : top ∈ Γ)
    (idx : I → ZFSet.{u}) (N : Set (P × I)) (z : ZFSet.{u}) :
    z ∈ Name.val Γ (actualSetName top idx N) ↔ ∃ i, i ∈ realize Γ N ∧ idx i = z := by
  rw [Name.mem_val_iff]
  simp only [actualSetName,Name.entries_ofEntries]
  constructor
  · rintro ⟨p,hp,a,⟨⟨q,j⟩,hq,he⟩,ha⟩
    have hpq : q = p := congrArg Prod.fst he
    have hv : Name.check top (idx j) = a := congrArg Prod.snd he
    exact ⟨j,⟨p,hp,hpq ▸ hq⟩,(Name.val_check ht _).symm.trans ((congrArg (Name.val Γ) hv).trans ha)⟩
  · rintro ⟨j,⟨p,hp,hN⟩,hz⟩
    exact ⟨p,hp,_,⟨(p,j),hN,rfl⟩,(Name.val_check ht _).trans hz⟩

/-- The explicit sequence table is indexed by ground natural numbers.
No existence of a sequence of representatives is inferred from the
existence of a name for each term. -/
def seqTable (top : P) (a : ℕ → Name P) : Set (P × (ULift.{u} ℕ × Name P)) :=
  Set.range (fun n : ULift.{u} ℕ => (top,(n,a n.down)))

instance seqTable_small (top : P) (a : ℕ → Name P) : Small.{u} (seqTable top a) := by
  unfold seqTable
  infer_instance

noncomputable def actualSeqName (top : P) (natIdx : ℕ → ZFSet.{u})
    (a : ℕ → Name P) : Name P :=
  actualGraphName top (fun n : ULift.{u} ℕ => natIdx n.down) (seqTable top a)

theorem actualSeqName_hs (hH : Antitone H) (top : P) (htop : ∀ g : G, g • top = top)
    (natIdx : ℕ → ZFSet.{u}) (a : ℕ → Name P)
    (hu : ∃ m, ∀ n, FixedAt H m (a n))
    (hh : ∀ n, Name.HS (acceptable H) (a n)) :
    Name.HS (acceptable H) (actualSeqName top natIdx a) := by
  apply actualGraphName_hs hH top htop
  obtain ⟨m,hm⟩ := hu
  refine ⟨⟨m,?_⟩,?_⟩
  · intro g hg p i b
    constructor
    · rintro ⟨j,he⟩
      have hp : top = g • p := congrArg Prod.fst he
      have hj : j = i := congrArg (fun q : P × (ULift.{u} ℕ × Name P) => q.2.1) he
      have hb : a j.down = g • b := congrArg (fun q : P × (ULift.{u} ℕ × Name P) => q.2.2) he
      have hp' : top = p := by
        have h := congrArg (g⁻¹ • ·) hp
        simpa only [inv_smul_smul,htop g⁻¹] using h
      have hb' : a j.down = b := by
        have h := congrArg (g⁻¹ • ·) hb
        simpa only [inv_smul_smul,hm j.down g⁻¹ ((H m).inv_mem hg)] using h
      exact ⟨j,Prod.ext hp' (Prod.ext hj hb')⟩
    · rintro ⟨j,he⟩
      have hp : top = p := congrArg Prod.fst he
      have hj : j = i := congrArg (fun q : P × (ULift.{u} ℕ × Name P) => q.2.1) he
      have hb : a j.down = b := congrArg (fun q : P × (ULift.{u} ℕ × Name P) => q.2.2) he
      exact ⟨j,Prod.ext (hp ▸ (htop g).symm) (Prod.ext hj (hb ▸ (hm j.down g hg).symm))⟩
  · rintro p i b ⟨j,he⟩
    have hb : a j.down = b := congrArg (fun q : P × (ULift.{u} ℕ × Name P) => q.2.2) he
    exact (hs_child_iff b).mpr (hb ▸ hh j.down)

theorem actualSeqName_val_exact {top : P} (ht : top ∈ Γ) (natIdx : ℕ → ZFSet.{u})
    (a : ℕ → Name P) (z : ZFSet.{u}) :
    z ∈ Name.val Γ (actualSeqName top natIdx a) ↔
      ∃ n, ZFSet.pair (natIdx n) (Name.val Γ (a n)) = z := by
  rw [Name.mem_val_iff]
  simp only [actualSeqName,actualGraphName,Name.entries_ofEntries]
  constructor
  · rintro ⟨p,_,b,⟨⟨q,i,c⟩,⟨j,he⟩,hv⟩,hb⟩
    have hJ : j = i := congrArg (fun e : P × (ULift.{u} ℕ × Name P) => e.2.1) he
    have hC : a j.down = c := congrArg (fun e : P × (ULift.{u} ℕ × Name P) => e.2.2) he
    have hB : kpairName top (Name.check top (natIdx i.down)) c = b := congrArg Prod.snd hv
    refine ⟨j.down,?_⟩
    rw [← hB,val_kpairName ht,Name.val_check ht,← hJ,← hC] at hb
    exact hb
  · rintro ⟨n,hn⟩
    let i : ULift.{u} ℕ := ⟨n⟩
    refine ⟨top,ht,kpairName top (Name.check top (natIdx n)) (a n),?_ ,?_⟩
    · exact ⟨(top,i,a n),⟨i,rfl⟩,rfl⟩
    · rwa [val_kpairName ht,Name.val_check ht]

/-- Countable completeness of U in the same evaluated W. Its premise is an
actual W object which is exactly the Kuratowski graph of the sequence. -/
structure WCountablyComplete (V : GroundArena P) (H : ℕ → Subgroup G) (Γ : Set P)
    (natIdx : ℕ → ZFSet.{u}) (U : WType V (acceptable H) Γ) : Prop where
  complete :
    ∀ (seq : WType V (acceptable H) Γ) (a : ℕ → WType V (acceptable H) Γ),
      (∀ z, z ∈ seq.val ↔ ∃ n, ZFSet.pair (natIdx n) (a n).val = z) →
      (∀ n, (a n).val ∈ U.val) →
      ∃ b : WType V (acceptable H) Γ, b.val ∈ U.val ∧
        ∀ z, z ∈ b.val ↔ ∀ n, z ∈ (a n).val

/-- Apply W's countable completeness to specifically constructed uniformly
supported set names. Ground admission is asked only for the actual names,
not for arbitrary ambient sequences or arbitrary check names. -/
theorem complete_uniform_actual_sequence (V : GroundArena P) (hH : Antitone H)
    {top : P} (ht : top ∈ Γ) (htop : ∀ g : G, g • top = top)
    (natIdx : ℕ → ZFSet.{u}) (U : WType V (acceptable H) Γ)
    (hU : WCountablyComplete V H Γ natIdx U) (a : ℕ → Name P)
    (hu : ∃ m, ∀ n, FixedAt H m (a n))
    (hh : ∀ n, Name.HS (acceptable H) (a n))
    (ha : ∀ n, V.admits (a n)) (haSeq : V.admits (actualSeqName top natIdx a))
    (hlarge : ∀ n, Name.val Γ (a n) ∈ U.val) :
    ∃ b : WType V (acceptable H) Γ, b.val ∈ U.val ∧
      ∀ z, z ∈ b.val ↔ ∀ n, z ∈ Name.val Γ (a n) := by
  let v (n : ℕ) : WType V (acceptable H) Γ := ⟨Name.val Γ (a n),a n,ha n,hh n,rfl⟩
  let seq : WType V (acceptable H) Γ :=
    ⟨Name.val Γ (actualSeqName top natIdx a),actualSeqName top natIdx a,haSeq,
      actualSeqName_hs hH top htop natIdx a hu hh,rfl⟩
  exact hU.complete seq v (actualSeqName_val_exact ht natIdx a) hlarge

#print axioms UniformSupportChoice.ActualNameBridge.actualSeqName_hs
#print axioms UniformSupportChoice.ActualNameBridge.complete_uniform_actual_sequence

end UniformSupportChoice.ActualNameBridge

