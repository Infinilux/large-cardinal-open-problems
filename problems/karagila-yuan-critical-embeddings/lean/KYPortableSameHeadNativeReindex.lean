import KYPortableSameHeadReindex
import KYPortableTailNativeSyntax
import KYPortableTailGenericSections
import KYPortableNativeGeneric

/-! Reindex the actual source head filter by the literal old head pool.
Endness gives every condition in the same source pool an old preimage;
bounded absoluteness reflects reverse inclusion. No new generic is chosen. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 1250000

noncomputable section
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (e : EndExtension S R)
variable (P : B) (Q G I C Act : A)

local notation "d" => nativeValues R M Q G I C Act
local notation "Laws" => native_code_laws R M Q G I C Act
local notation "Src" => Cond R nativeLanguage d
local notation "Bsrc" => codeFrame R nativeLanguage d Laws
local notation "Old" => LiteralCond S P
local instance : Preorder Src := codePreorder R nativeLanguage d Laws

theorem native_head_le (p q : Src) : p ≤ q ↔ sub R q.val p.val :=
  code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,C,Act,InternalOmega.zero R M] p q

def oldHeadToSource (same : e.map P=Q) (p : Old) : Src :=
  ⟨e.map p.val,same ▸ (e.mem_iff _ _).2 p.property⟩

def oldHeadSourceOrderIso (same : e.map P=Q) : Old ≃o Src where
  toEquiv := Equiv.ofBijective (oldHeadToSource R M S e P Q G I C Act same) ⟨
    fun _ _ h => Subtype.ext (e.map.injective (congrArg Subtype.val h)),
    fun p => by
      have hp : R p.val Q := p.property
      obtain ⟨x,hx,eq⟩ := e.lift_member P p.val (same.symm ▸ hp)
      exact ⟨⟨x,hx⟩,Subtype.ext eq⟩⟩
  map_rel_iff' := by
    intro p q
    rw [native_head_le]
    exact e.sub_iff S R q.val p.val

def sourceOldHeadOrderIso (same : e.map P=Q) : Src ≃o Old :=
  (oldHeadSourceOrderIso R M S e P Q G I C Act same).symm

variable (same : e.map P=Q)
local notation "i" => sourceOldHeadOrderIso R M S e P Q G I C Act same

theorem sourceOldHeadOrderIso_val (p : Src) : e.map (i p).val=p.val := by
  exact congrArg Subtype.val ((i).symm_apply_apply p)

theorem old_head_filter_reindex (F : Set Src) (f : GenericOver (obligations Bsrc) F) :
    GenericOver (obligations (reindexFrame Bsrc (i).symm)) (i '' F) := by
  apply generic_reindex_same_filter Bsrc (i).symm (i '' F)
  have eq : (i).symm '' (i '' F)=F := by
    ext p
    constructor
    · rintro ⟨q,⟨p',hp',rfl⟩,he⟩
      exact (((i).symm_apply_apply p').symm.trans he) ▸ hp'
    · intro hp
      exact ⟨i p,⟨p,hp,rfl⟩,(i).symm_apply_apply p⟩
  exact eq.symm ▸ f

theorem old_head_filter_structure (F : Set Src) (f : GenericOver (obligations Bsrc) F) :
    GenericOver (∅ : Set (Set Old)) (i '' F) := by
  have h := old_head_filter_reindex R M S e P Q G I C Act same F f
  exact ⟨h.nonempty,h.up,h.directed,fun _ _ _ hd _ => False.elim hd⟩

theorem old_head_meets_every_old_dense (F : Set Src)
    (meet : ∀ E : A, (∀ p : Src, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    ∀ E, CodedDenseSubset R (e.map P) E → ∃ p∈i '' F, R (e.map p.val) E := by
  intro E hE
  have hD (p : Src) : ∃ q≤p, R q.val E := by
    have hp : R p.val Q := p.property
    obtain ⟨q,hq,hqE,hpq⟩ := hE.2 p.val (same.symm ▸ hp)
    let q' : Src := ⟨q,same ▸ hq⟩
    exact ⟨q',(native_head_le R M Q G I C Act q' p).2 hpq,hqE⟩
  obtain ⟨q,hq,hqE⟩ := meet E hD
  exact ⟨i q,⟨q,hq,rfl⟩,(sourceOldHeadOrderIso_val R M S e P Q G I C Act same q).symm ▸ hqE⟩

theorem old_head_meets_target_dense (F : Set Src)
    (meet : ∀ E : A, (∀ p : Src, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    ∀ E, CodedDenseSubset S P E → ∃ p∈i '' F, S p.val E := by
  intro E hE
  have h := (end_dense_iff R S e P E).2 hE
  obtain ⟨p,hp,read⟩ := old_head_meets_every_old_dense R M S e P Q G I C Act same F meet _ h
  exact ⟨p,hp,(e.mem_iff _ _).1 read⟩

variable (N : WModelOfZF S)

theorem old_head_edge_iff (g a : B) (p : Src) :
    R (pair R M p.val (e.map a)) (e.map g) ↔ S (pair S N (i p).val a) g := by
  rw [← sourceOldHeadOrderIso_val R M S e P Q G I C Act same p]
  exact e.edge_iff S R N M g (i p).val a

#print axioms sourceOldHeadOrderIso_val
#print axioms old_head_filter_structure
#print axioms old_head_meets_every_old_dense
#print axioms old_head_meets_target_dense
#print axioms old_head_edge_iff
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
