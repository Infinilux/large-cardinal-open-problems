import KYSyntacticRankedCollection
import KYSyntacticNativeSeparation

/-! The exact bounded witness pool used by Replacement. Rather than
choose an external family of witnesses, apply internal Collection to the
literal compiled formula on the owned product of conditions and children. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 360000
set_option linter.style.haveILetI false

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {k : ℕ} (hs : Formula (k+5)) (Q : A) (Z : Tags (A:=A)) (η : Fin k → A)
variable (cov : ChildCover R M Q)
local notation "S" => (codeLanguage hs)
local notation "V" => (codeValues Q Z η)
local notation "Laws" => (code_laws R M hs Q Z η cov)
local notation "P" => (Cond R S V)
local notation "H" => (HSCode R S V)
local notation "B" => (codeFrame R S V Laws)

def ReplacementWitness {n : ℕ} (φ : Formula (n+2)) (ρ : Fin n → H) (w t : A) : Prop :=
  letI := codePreorder R S V Laws
  ∃ q s : P, ∃ y z : H,
    w=pair R M s.val z.val ∧ t=pair R M q.val y.val ∧ s≤q ∧
    Force B φ s (extend z (extend y ρ))

private def rShift {n : ℕ} (i : Fin ((k+4)+n)) : Fin (((k+4)+n)+6) :=
  i.succ.succ.succ.succ.succ.succ
private def rVars (n : ℕ) (i : Fin (k+4)) : Fin (((k+4)+n)+6) :=
  rShift (k:=k) (Fin.castAdd n i)
private def rNames (n : ℕ) : Fin (n+2) → Fin (((k+4)+n)+6) :=
  extend 0 (extend 2 (fun i => rShift (k:=k) (Fin.natAdd (k+4) i)))

/-- Bound slots z,s,y,q followed by witness pair, test pair, then
forcing data and the original formula parameters. -/
def replacementWitnessAt {n : ℕ} (φ : Formula (n+2)) : Formula (((k+4)+n)+2) :=
  let v := rVars (k:=k) n
  .ex (.ex (.ex (.ex ((condAt S 3 v).and ((condAt S 1 v).and
    ((hsAt S 2 v).and ((hsAt S 0 v).and
      ((pairAt 4 1 0).and ((pairAt 5 3 2).and ((orderAt S 1 3 v).and
        (compile S φ 1 (rNames (k:=k) n) v)))))))))))

private def rEnv {n : ℕ} (ρ : Fin n → H) (w t q y s z : A) : Fin (((k+4)+n)+6) → A :=
  extend z (extend s (extend y (extend q (extend w (extend t (Fin.addCases V (Subtype.val ∘ ρ)))))))

theorem realize_replacementWitnessAt {n : ℕ} (φ : Formula (n+2)) (ρ : Fin n → H) (w t : A) :
    realize R (replacementWitnessAt hs φ) (extend w (extend t (Fin.addCases V (Subtype.val ∘ ρ)))) ↔
      ReplacementWitness R M hs Q Z η cov φ ρ w t := by
  letI := codePreorder R S V Laws
  have ev (q y s z : A) : rEnv R hs Q Z η ρ w t q y s z ∘ rVars (k:=k) n = V := by
    funext i
    change Fin.addCases V (Subtype.val ∘ ρ) (Fin.castAdd n i) = V i
    exact Fin.addCases_left i
  have run (s : P) (y z : H) (q : A) :=
    compile_correct R S V Laws φ 1 (rNames (k:=k) n) (rVars (k:=k) n)
      (rEnv R hs Q Z η ρ w t q y.val s.val z.val) (ev _ _ _ _) s rfl
      (extend z (extend y ρ)) (fun i => by
        refine Fin.cases rfl (fun j => ?_) i
        refine Fin.cases rfl (fun j' => ?_) j
        change Fin.addCases V (Subtype.val ∘ ρ) (Fin.natAdd (k+4) j') = (ρ j').val
        exact Fin.addCases_right j')
  simp only [replacementWitnessAt,realize,realize_condAt,realize_hsAt,realize_pairAt_any R M,
    realize_orderAt]
  change (∃ q y s z,
    realize R (CodeLanguage.condition S) (extend q (rEnv R hs Q Z η ρ w t q y s z ∘ rVars (k:=k) n)) ∧
    realize R (CodeLanguage.condition S) (extend s (rEnv R hs Q Z η ρ w t q y s z ∘ rVars (k:=k) n)) ∧
    realize R hs (extend y (rEnv R hs Q Z η ρ w t q y s z ∘ rVars (k:=k) n)) ∧
    realize R hs (extend z (rEnv R hs Q Z η ρ w t q y s z ∘ rVars (k:=k) n)) ∧
    w=pair R M s z ∧ t=pair R M q y ∧
    realize R (CodeLanguage.below S) (extend s (extend q (rEnv R hs Q Z η ρ w t q y s z ∘ rVars (k:=k) n))) ∧
    realize R (compile S φ 1 (rNames (k:=k) n) (rVars (k:=k) n))
      (rEnv R hs Q Z η ρ w t q y s z)) ↔ _
  simp only [ev]
  constructor
  · rintro ⟨q,y,s,z,hq,hs',hy,hz,hw,ht,hqs,hf⟩
    exact ⟨⟨q,hq⟩,⟨s,hs'⟩,⟨y,hy⟩,⟨z,hz⟩,hw,ht,hqs,(run ⟨s,hs'⟩ ⟨y,hy⟩ ⟨z,hz⟩ q).1 hf⟩
  · rintro ⟨q,s,y,z,hw,ht,hqs,hf⟩
    exact ⟨q.val,y.val,s.val,z.val,q.property,s.property,y.property,z.property,hw,ht,hqs,
      (run s y z q.val).2 hf⟩

def OwnedReplacementPool {n : ℕ} (φ : Formula (n+2)) (ρ : Fin n → H) (a : H) (Y : A) : Prop :=
  letI := codePreorder R S V Laws
  ∀ q : P, ∀ y : H, child R M Q y.val a.val →
    (∃ s : P, ∃ z : H, s≤q ∧ Force B φ s (extend z (extend y ρ))) →
    ∃ s : P, ∃ z : H, R z.val Y ∧ s≤q ∧ Force B φ s (extend z (extend y ρ))

/-- Every compatible test on a child of the input has a genuine witness
in a single owned set. The test considers all strengthening conditions,
not merely the original labels. -/
theorem exists_owned_replacement_pool {rank : Formula 2} (RB : RankBounds R rank)
    {n : ℕ} (φ : Formula (n+2)) (ρ : Fin n → H) (a : H) :
    ∃ Y, OwnedReplacementPool R M hs Q Z η cov φ ρ a Y := by
  letI := codePreorder R S V Laws
  obtain ⟨D,hD,ha,_⟩ := cov a.val a.val
  have collect := collection_of_rank_bounds R M RB (replacementWitnessAt (k:=k) (n:=n) hs φ)
    (Fin.addCases V (Subtype.val ∘ ρ)) (product R M Q D)
  obtain ⟨F,hF⟩ := collect
  let Y := sUnion R M (sUnion R M F)
  refine ⟨Y,?_⟩
  intro q y hy h
  obtain ⟨s,z,hs',hφ⟩ := h
  let t := pair R M q.val y.val
  have hm : R t (product R M Q D) := (pair_mem_product R M Q D q.val y.val).2
    ⟨q.property,hD a.val ha y.val hy⟩
  have wit : ∃ w, realize R (replacementWitnessAt hs φ)
      (extend w (extend t (Fin.addCases V (Subtype.val ∘ ρ)))) :=
    ⟨pair R M s.val z.val,(realize_replacementWitnessAt R M hs Q Z η cov φ ρ _ t).2
      ⟨q,s,y,z,rfl,rfl,hs',hφ⟩⟩
  obtain ⟨w,hw,hwit⟩ := hF t hm wit
  obtain ⟨q',s',y',z',he,ht,hle,hφ'⟩ :=
    (realize_replacementWitnessAt R M hs Q Z η cov φ ρ w t).1 hwit
  obtain ⟨e₁,e₂⟩ := pair_inj R M ht
  have eQ : q=q' := Subtype.ext e₁
  have eY : y=y' := Subtype.ext e₂
  have zY : R z'.val Y :=
    (mem_sUnion R M _ _).2 ⟨upair R M s'.val z'.val,(mem_sUnion R M _ _).2
      ⟨w,hw,he.symm ▸ (mem_upair R M _ _ _).2 (.inr rfl)⟩,
      (mem_upair R M _ _ _).2 (.inr rfl)⟩
  exact ⟨s',z',zY,eQ.symm ▸ hle,eY.symm ▸ hφ'⟩

#print axioms exists_owned_replacement_pool
end KaragilaYuan.SyntacticForcingModel.InternalAtomic
