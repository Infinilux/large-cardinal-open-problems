import Mitchell.FiniteInternal

/-! # Reading ordinal images and pairwise comparisons from finite measures -/
namespace Mitchell
open V
universe u

def SingleOver (K x : V.{u}) : Prop := ∃ t, t ∈ᵥ K ∧ sing t = x

theorem bd_singleOver : Binary.{u} SingleOver := by
  intro _ _ _ hK hx
  unfold SingleOver
  apply BD.some hK
  exact bd_duo .new .new hx.old

def OrdinalRead (E D a K : V.{u}) : Prop :=
  ∃ s, s ∈ᵥ D ∧ sing a = s ∧ ∃ S, S ∈ᵥ D ∧ op s S ∈ᵥ E ∧
    ∀ x, x ∈ᵥ S → SingleOver K x

theorem bd_ordinalRead : Quaternary.{u} OrdinalRead := by
  intro _ _ _ _ _ hE hD ha hK
  unfold OrdinalRead
  apply BD.some hD
  apply BD.and (bd_duo ha.old ha.old .new)
  apply BD.some hD.old
  apply BD.and (bd_edge Var.new.old .new hE.old.old)
  apply BD.all Var.new
  exact bd_singleOver hK.old.old.old .new

def MemReadDir (hl hr : Bool) (E D K R G a b : V.{u}) : Prop :=
  ∃ c, c ∈ᵥ D ∧ Select hl c a ∧ Select hr c b ∧
    ∃ S, S ∈ᵥ D ∧ op c S ∈ᵥ E ∧
      ∀ w, w ∈ᵥ S → CompareAt hl hr true w K R G K R G

theorem bd_memReadDir (hl hr : Bool) {n : Nat}
    {E D K R G a b : Env.{u} n → V.{u}}
    (hE : Var E) (hD : Var D) (hK : Var K) (hR : Var R) (hG : Var G)
    (ha : Var a) (hb : Var b) :
    BD (fun v => MemReadDir hl hr (E v) (D v) (K v) (R v) (G v) (a v) (b v)) := by
  unfold MemReadDir
  apply BD.some hD
  apply BD.and (bd_select hl .new ha.old)
  apply BD.and (bd_select hr .new hb.old)
  apply BD.some hD.old
  apply BD.and (bd_edge Var.new.old .new hE.old.old)
  apply BD.all Var.new
  exact bd_compareAt hl hr true .new hK.old.old.old hR.old.old.old hG.old.old.old
    hK.old.old.old hR.old.old.old hG.old.old.old

def MemRead (E D K R G a b : V.{u}) : Prop :=
  MemReadDir false false E D K R G a b ∨ MemReadDir false true E D K R G a b ∨
  MemReadDir true false E D K R G a b ∨ MemReadDir true true E D K R G a b

theorem bd_memRead {n : Nat} {E D K R G a b : Env.{u} n → V.{u}}
    (hE : Var E) (hD : Var D) (hK : Var K) (hR : Var R) (hG : Var G)
    (ha : Var a) (hb : Var b) :
    BD (fun v => MemRead (E v) (D v) (K v) (R v) (G v) (a v) (b v)) := by
  unfold MemRead
  exact (bd_memReadDir false false hE hD hK hR hG ha hb).or
    ((bd_memReadDir false true hE hD hK hR hG ha hb).or
    ((bd_memReadDir true false hE hD hK hR hG ha hb).or
    (bd_memReadDir true true hE hD hK hR hG ha hb)))

namespace Ladder
variable (A : Ladder.{u}) {f : A.Carrier → A.Carrier}

theorem ordinalRead_iff (hf : Good f) {a K : V.{u}}
    (ha : a ∈ᵥ A.height) (hK : K ∈ᵥ A.height) :
    OrdinalRead (A.finiteCode hf) A.D a K ↔ a ∈ᵥ J hf K := by
  have Kd := A.bridge_height_ordinal.self_sub _ hK
  have sa : Sub (sing a) A.height := fun _ e => (mem_sing.mp e).symm ▸ ha
  have sf := finite_sing a
  have sd := A.finite_seed_small sf sa
  have ordK := A.bridge_height_ordinal.member hK
  constructor
  · rintro ⟨s,_,rfl,S,_,hE,hS⟩
    have h : Sub S (A.finiteDomain 1 K) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := hS _ hx
      exact (A.finiteDomain_mem 1 Kd).mpr
        ⟨fun _ e => (mem_sing.mp e).symm ▸ hy,finite_sing _⟩
    have hcast := (Binary.move (elementary_J hf) (transitive hf) bd_sub S (A.finiteDomain 1 K)).mpr h
    have hin := hcast _ ((A.finiteCode_mem hf).mp hE).2
    rw [A.finiteDomain_image hf 1 hK] at hin
    have KJd : J hf K ∈ᵥ A.D := by
      rw [← A.J_height hf]
      exact ((elementary_J hf).mem (transitive hf) _ _).mpr Kd
    exact ((A.finiteDomain_mem 1 KJd).mp hin).1 _ (mem_sing.mpr rfl)
  · intro h
    obtain ⟨ν,hν⟩ := A.least_support_exists hf sf sa
    have hsub : Sub ν K := by
      rcases (A.bridge_height_ordinal.member hν.1).compare ordK with hlt | he | hgt
      · exact ordK.trans _ hlt
      · exact fun _ hm => he ▸ hm
      · exact False.elim (hν.2.2 K hgt (fun _ e => (mem_sing.mp e).symm ▸ h))
    have νd := A.bridge_height_ordinal.self_sub _ hν.1
    have hE := A.finiteCode_contains_domain hf sf sa hν
    refine ⟨sing a,sd,rfl,A.finiteDomain 1 ν,A.finiteDomain_small 1 νd,hE,?_⟩
    intro x hx
    obtain ⟨hs,hf1⟩ := (A.finiteDomain_mem 1 νd).mp hx
    obtain ⟨y,rfl⟩ := finite_one hf1
    exact ⟨y,hsub _ (hs _ (mem_sing.mpr rfl)),rfl⟩

theorem memRead_iff (hf : Good f) {a b u v K R G : V.{u}}
    (ha : a ∈ᵥ A.height) (hb : b ∈ᵥ A.height)
    (hG : FunGraph K R G)
    (hu : op (sing a) u ∈ᵥ J hf G) (hv : op (sing b) v ∈ᵥ J hf G) :
    MemRead (A.finiteCode hf) A.D K R G a b ↔ u ∈ᵥ v := by
  have backward (hl hr : Bool) :
      MemReadDir hl hr (A.finiteCode hf) A.D K R G a b → u ∈ᵥ v := by
    rintro ⟨c,_,hca,hcb,S,_,hS,hcomp⟩
    obtain ⟨⟨ν,m,hfin,hc,hν,hs⟩,hin⟩ := (A.finiteCode_mem hf).mp hS
    let T := comparisonSet hl hr true (A.finiteDomain m ν) K R G K R G
    have hsT : Sub S T := fun w hw => comparisonSet_mem.mpr ⟨hs _ hw,hcomp _ hw⟩
    have he := (Binary.move (elementary_J hf) (transitive hf) bd_sub S T).mpr hsT
    have hE : op c T ∈ᵥ A.finiteCode hf :=
      (A.finiteCode_test hf hfin hc hν (fun _ e => (comparisonSet_mem.mp e).1)).mpr (he _ hin)
    exact (A.singleton_comparison hf hl hr true hfin hc hν hca hcb hG hG hu hv).mp hE
  constructor
  · rintro (h|h|h|h)
    · exact backward false false h
    · exact backward false true h
    · exact backward true false h
    · exact backward true true h
  · intro h
    obtain ⟨c,ν,m,hl,hr,hfin,hcs,hν,hca,hcb⟩ := A.common_singleton_support hf ha hb
    let S := comparisonSet hl hr true (A.finiteDomain m ν) K R G K R G
    have hs : Sub S (A.finiteDomain m ν) := fun _ e => (comparisonSet_mem.mp e).1
    have hE : op c S ∈ᵥ A.finiteCode hf :=
      (A.singleton_comparison hf hl hr true hfin hcs hν hca hcb hG hG hu hv).mpr h
    have hd := A.finiteDomain_small m (A.bridge_height_ordinal.self_sub _ hν.1)
    have hdir : MemReadDir hl hr (A.finiteCode hf) A.D K R G a b :=
      ⟨c,A.finite_seed_small hfin hcs,hca,hcb,S,A.small_subset hd hs,hE,
        fun _ e => (comparisonSet_mem.mp e).2⟩
    cases hl <;> cases hr
    · exact .inl hdir
    · exact .inr (.inl hdir)
    · exact .inr (.inr (.inl hdir))
    · exact .inr (.inr (.inr hdir))

end Ladder
end Mitchell

#print axioms Mitchell.Ladder.ordinalRead_iff

#print axioms Mitchell.Ladder.memRead_iff
