import KYRemark32LabelUnion

/-! Empty and singleton row-key supports, and binary strengthening from
the two-element case of the owned-family intersection theorem. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundHS GroundDischarge
open InternalAtomic.Remark32 (CommonSupportOfLength)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 750000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z" => InternalOmega.zero R M
local notation "o" => InternalOmega.succ R M z
local notation "t" => InternalOmega.succ R M o
local notation "E" => InternalSeed.Edge R M

theorem empty_short_label {B I lam : A}
    (hI : ∀ m, R m I ↔ ShortRowKeys R M B lam m) (hz : R z lam) : R z I := by
  obtain ⟨J,hJ⟩ := coded_inclusion R M (show sub R z z from fun _ h => h)
  exact (hI z).2 ⟨fun x hx => (InternalOmega.not_mem_zero R M x hx).elim,z,J,hz,hJ⟩

private theorem mem_one_iff (x : A) : R x o ↔ x=z :=
  (InternalOmega.mem_succ R M z x).trans
    ⟨fun h => h.elim id (fun hx => (InternalOmega.not_mem_zero R M x hx).elim),Or.inl⟩

theorem singleton_short_label {B I lam x : A}
    (hI : ∀ m, R m I ↔ ShortRowKeys R M B lam m) (ho : R o lam)
    (hx : R x B) : R (single R M x) I := by
  let s := single R M x
  let F := product R M s o
  have hs : sub R s B := fun y hy => ((mem_single R M x y).1 hy).symm ▸ hx
  have hf : CodedInjection R M s o F := by
    refine ⟨?_,?_,?_,?_⟩
    · intro y hy
      have hz := (mem_one_iff R M z).2 rfl
      exact ⟨z,hz,(pair_mem_product R M s o y z).2 ⟨hy,hz⟩⟩
    · intro p hp
      exact (mem_product R M s o p).1 hp
    · intro y w w' he he'
      have h := (mem_one_iff R M w).1 ((pair_mem_product R M s o y w).1 he).2
      have h' := (mem_one_iff R M w').1 ((pair_mem_product R M s o y w').1 he').2
      exact h.trans h'.symm
    · intro y y' w he he'
      have h := (mem_single R M x y).1 ((pair_mem_product R M s o y w).1 he).1
      have h' := (mem_single R M x y').1 ((pair_mem_product R M s o y' w).1 he').1
      exact h.trans h'.symm
  exact (hI s).2 ⟨hs,o,F,ho,hf⟩

theorem short_label_atoms {D B I lam : A}
    (keys : RowKeyPool R M D B) (hI : ∀ m, R m I ↔ ShortRowKeys R M B lam m)
    (ho : R o lam) :
    ∀ a ξ, R a D → R ξ a → R (single R M (pair R M a ξ)) I :=
  fun a ξ ha hξ => singleton_short_label R M hI ho ((keys _).2 ⟨a,ξ,ha,hξ,rfl⟩)

theorem meetSupports_of_two {I G Inc : A} (common : CommonSupportOfLength R M t G I Inc) :
    PortableSlice.MeetSupports R M G I Inc := by
  intro a b ha hb
  let F := upair R M (pair R M z a) (pair R M o b)
  have read (i x : A) : E F i x ↔ (i=z ∧ x=a) ∨ (i=o ∧ x=b) := by
    change R (pair R M i x) F ↔ _
    rw [mem_upair R M]
    exact or_congr ⟨pair_inj R M,fun ⟨h,h'⟩ => congrArg₂ (pair R M) h h'⟩
      ⟨pair_inj R M,fun ⟨h,h'⟩ => congrArg₂ (pair R M) h h'⟩
  have hz : R z t := (InternalOmega.mem_succ R M o z).2 (.inr ((mem_one_iff R M z).2 rfl))
  have ho : R o t := (InternalOmega.mem_succ R M o o).2 (.inl rfl)
  have hF : FunctionCode R M F t I := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rcases (InternalOmega.mem_succ R M o i).1 hi with h|h
      · exact ⟨b,hb,(read i b).2 (.inr ⟨h,rfl⟩)⟩
      · exact ⟨a,ha,(read i a).2 (.inl ⟨(mem_one_iff R M i).1 h,rfl⟩)⟩
    · intro p hp
      rcases (mem_upair R M _ _ p).1 hp with h|h
      · exact ⟨z,a,hz,ha,h⟩
      · exact ⟨o,b,ho,hb,h⟩
    · intro i x y hx hy
      rcases (read i x).1 hx with ⟨h,e⟩|⟨h,e⟩ <;>
        rcases (read i y).1 hy with ⟨h',e'⟩|⟨h',e'⟩
      · exact e.trans e'.symm
      · exact (zero_ne_one R M (h.symm.trans h')).elim
      · exact (zero_ne_one R M (h'.symm.trans h)).elim
      · exact e.trans e'.symm
  obtain ⟨c,hc,hC⟩ := common F hF
  exact ⟨c,hc,fun g hg hgC => ⟨hC g hg hgC z a ((read z a).2 (.inl ⟨rfl,rfl⟩)),
    hC g hg hgC o b ((read o b).2 (.inr ⟨rfl,rfl⟩))⟩⟩

#print axioms empty_short_label
#print axioms short_label_atoms
#print axioms meetSupports_of_two
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
