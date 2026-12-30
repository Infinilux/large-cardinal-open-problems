import KYSyntacticLiteralEastonRows
import KYPriorEastonSupport

set_option Elab.async false
set_option maxHeartbeats 3550000

/-! Actual support incidence for the uniform H_n chain and the
non-Mahlo construction's bounded movement below κ. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "entry" => PortableCohen.tuple R M

def FixesBelow (g k : A) : Prop :=
  ¬ ∃ a n i d b, R n k ∧ R (entry a n i d b) g

theorem realize_fixesBelow {k} (g i : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonSupport.blocksAt g i) ρ ↔ FixesBelow R M (ρ g) (ρ i) := by
  simp only [PriorEastonSupport.blocksAt,FixesBelow,realize,
    PortableCohen.realize_hasTupleAt R M,PriorEastonConditions.up5]
  rfl

theorem fixesBelow_lower {g k m : A} (h : sub R k m) (f : FixesBelow R M g m) :
    FixesBelow R M g k := by
  rintro ⟨a,n,i,d,b,hn,hmove⟩
  exact f ⟨a,n,i,d,b,h n hn,hmove⟩

def Incidence (Inc G Ω : A) : Prop :=
  ∀ k g, R (pair R M k g) Inc ↔ R k Ω ∧ R g G ∧ FixesBelow R M g k

theorem exists_incidence (G Ω : A) : ∃ Inc, Incidence R M Inc G Ω := by
  let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and (PriorEastonSupport.blocksAt 0 1)))
  have hφ : Def R (fun t => ∃ k g, t=pair R M k g ∧ FixesBelow R M g k) :=
    ⟨0,φ,Fin.elim0,fun z => by
      simp only [φ,realize,realize_pairAt_any R M,realize_fixesBelow R M]
      rfl⟩
  let Inc := InternalZF.sep R M (product R M Ω G) hφ
  exact ⟨Inc,fun k g => by
    rw [mem_sep R M, pair_mem_product R M]
    constructor
    · rintro ⟨⟨hk,hg⟩,k',g',eq,h⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M eq
      exact ⟨hk,hg,h⟩
    · rintro ⟨hk,hg,h⟩
      exact ⟨⟨hk,hg⟩,k,g,rfl,h⟩⟩

theorem incidence_meet {Inc G Ω : A} (I : Incidence R M Inc G Ω)
    (hΩ : CodedOrdinal R Ω) : PortableSlice.MeetSupports R M G Ω Inc := by
  intro k m hk hm
  rcases hΩ.2 k m hk hm with e|h|h
  · subst m
    exact ⟨k,hk,fun _ _ hg => ⟨hg,hg⟩⟩
  · refine ⟨m,hm,fun g hg hInc => ⟨?_,hInc⟩⟩
    exact (I k g).mpr ⟨hk,hg,fixesBelow_lower R M
      (fun x hx => (CodedOrdinal.member R M hΩ hm).1 x k hx h) ((I m g).mp hInc).2.2⟩
  · refine ⟨k,hk,fun g hg hInc => ⟨hInc,?_⟩⟩
    exact (I m g).mpr ⟨hm,hg,fixesBelow_lower R M
      (fun x hx => (CodedOrdinal.member R M hΩ hk).1 x m hx h) ((I k g).mp hInc).2.2⟩

theorem rowValue_of_fixesBelow {g z₀ a n k i j : A} (h : FixesBelow R M g k) (hn : R n k) :
    RowValue R M g z₀ a n i j ↔ i=j := by
  constructor
  · rintro (hMove|⟨e,_⟩)
    · exact (h ⟨a,n,i,j,z₀,hn,hMove⟩).elim
    · exact e
  · intro e
    exact .inr ⟨e,fun ⟨d,hd⟩ => h ⟨a,n,i,d,z₀,hn,hd⟩⟩

theorem literalSwap_fixesBelow {a n ξ ζ z₀ k : A} (hn : ¬ R n k) :
    FixesBelow R M (PortableCohen.literalSwap R M a n ξ ζ z₀) k := by
  rintro ⟨s,m,i,j,b,hm,hMove⟩
  have e := ((PortableCohen.literalSwap_iff R M a n ξ ζ z₀ s m i j b).mp hMove).2.1
  exact hn (e ▸ hm)

theorem row_succ_support {Inc G g a n z₀ L : A}
    (I : Incidence R M Inc G (InternalOmega.omega R M)) ( _hG : R g G)
    (S : RowPerm R M g z₀ a n L) (i : {x : A // R x L})
    (hInc : R (pair R M (InternalOmega.succ R M n) g) Inc) :
    decodeColumn R M S i=i :=
  (decodeColumn_spec R M S i i).mpr ((rowValue_of_fixesBelow R M
    ((I _ g).mp hInc).2.2 ((InternalOmega.mem_succ R M n n).mpr (.inl rfl))).mpr rfl)

theorem exists_literal_group_identity {G Q D Ω C Bit Cuts z₀ : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (hCut : ∀ δ, R δ Cuts → R (InternalOmega.zero R M) δ)
    (hC : ∀ a, R a D → ∃ L, Edge R C a L ∧ R (InternalOmega.zero R M) L) :
    R (InternalOmega.zero R M) G := by
  apply (S _).mpr
  refine ⟨(pool_top R M P hCut hC).1,⟨?_,?_⟩⟩
  · exact fun x hx => (InternalOmega.not_mem_zero R M x hx).elim
  · intro a ha n hn L hL
    have read (i j : A) : RowValue R M (InternalOmega.zero R M) z₀ a n i j ↔ i=j :=
      ⟨fun h => h.elim (fun e => (InternalOmega.not_mem_zero R M _ e).elim) And.left,
        fun e => .inr ⟨e,fun ⟨d,hd⟩ => InternalOmega.not_mem_zero R M _ hd⟩⟩
    exact ⟨fun i hi => ⟨i,hi,(read i i).mpr rfl⟩,fun i hi => ⟨i,hi,(read i i).mpr rfl⟩,
      fun i _ j _ d _ h => ((read i j).mp h.1).symm.trans ((read i d).mp h.2),
      fun j _ i _ d _ h => ((read i j).mp h.1).trans ((read d j).mp h.2).symm⟩

theorem group_bounded_stage {G Q D Ω C Bit Cuts κ z₀ g : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (hκ : CodedInitial R M κ) (hωκ : R (InternalOmega.omega R M) κ)
    (hCut : R κ Cuts) (hD : sub R D κ) (hg : R g G) :
    ∃ γ, R γ κ ∧ ∀ a, R a D → (R γ a ∨ γ=a) → ¬ Active R M g a := by
  obtain ⟨β,hβ,hBelow⟩ := ((P g).mp ((S g).mp hg).1).support κ hCut
  let γ := InternalOmega.succ R M β
  have hγ : R γ κ := PortableCohen.internal_initial_succ_closed R M hκ hωκ hβ
  refine ⟨γ,hγ,fun a ha hγa hAct => ?_⟩
  have haκ := hD a ha
  have aOrd := CodedOrdinal.member R M hκ.1 haκ
  have bγ : R β γ := (InternalOmega.mem_succ R M β β).mpr (.inl rfl)
  have bA : R β a := hγa.elim (fun h => aOrd.1 β γ bγ h) (fun e => e ▸ bγ)
  rcases hBelow a ha haκ hAct with haB|e
  · exact InternalOmega.not_self R M a (aOrd.1 a β haB bA)
  · exact InternalOmega.not_self R M a (e.symm ▸ bA)

theorem rowValue_of_inactive {g z₀ a n i j : A} (h : ¬ Active R M g a) :
    RowValue R M g z₀ a n i j ↔ i=j := by
  exact ⟨fun h' => h'.elim (fun hMove => (h ⟨_,hMove⟩).elim) And.left,
    fun e => .inr ⟨e,fun ⟨d,hd⟩ => h ⟨_,hd⟩⟩⟩

#print axioms exists_incidence
#print axioms group_bounded_stage
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
