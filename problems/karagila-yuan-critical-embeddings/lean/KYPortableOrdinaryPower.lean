import KYPortableOrdinaryUnion
import KYSyntacticPowerBound
import KYSyntacticSeparationValue

/-! Ordinary Power Set inside the actual collapse quotient: a subset of
a name is represented by its normalized intersection name. All such
names are bounded by one source-owned set of strengthened entries. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open PortableSlice (localOK_of_rows closedHS_of_local_children native_iff_closedHS)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (Q : A)
local notation "z₀" => InternalOmega.zero R M
local notation "η" => (![unitGroup R M,unitIndex R M,unitIncidence R M,identityAction R M Q,z₀])
local notation "Z" => canonicalTags R M
local notation "cov" => childCover_of_ZF R M Q
local notation "d" => ordinaryValues R M Q
local notation "Laws" => ordinaryLaws R M Q
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩

theorem ordinary_admit_labelled_root (t : A)
    (rows : ∀ w, R w t → ∃ q, R q Q ∧ ∃ y, w=pair R M q y)
    (children : ∀ q y, R q Q → R (pair R M q y) t →
      realize R nativeLanguage.hs (extend y d)) :
    realize R nativeLanguage.hs (extend t d) := by
  apply (native_iff_closedHS R M Q (unitGroup R M) (unitIndex R M)
    (unitIncidence R M) (identityAction R M Q) t).2
  apply closedHS_of_local_children R M
    (localOK_of_rows R M rows ⟨z₀,unitIndex_nonempty R M,
      fun g hg _ => identityAction_name_self R M Q g z₀ t hg⟩)
  rintro y ⟨q,hq,hy⟩
  exact (native_iff_closedHS R M Q (unitGroup R M) (unitIndex R M)
    (unitIncidence R M) (identityAction R M Q) y).1 (children q y hq hy)

theorem ordinary_intersection_name (a b : A₀) :
    ∃ t : A₀, ∀ u, R u t.val ↔ SeparationCell R M nativeHSGuard Q Z η cov
      (.mem 0 1 : Formula 2) (fun _ => b) a u := by
  obtain ⟨t,ht⟩ := exists_separation_root R M nativeHSGuard Q Z η cov
    (.mem 0 1 : Formula 2) (fun _ : Fin 1 => b) a
  have rows (u : A) (hu : R u t) : ∃ q, R q Q ∧ ∃ y, u=pair R M q y := by
    obtain ⟨p,_,y,he,_⟩ := (ht u).1 hu
    exact ⟨p.val,p.property,y.val,he⟩
  have child (q y : A) (_ : R q Q) (hy : R (pair R M q y) t) :
      realize R nativeLanguage.hs (extend y d) := by
    obtain ⟨_,_,y₀,h,_⟩ := (ht _).1 hy
    have hy₀ := (pair_inj R M h).2
    exact hy₀.symm ▸ y₀.property
  exact ⟨⟨t,ordinary_admit_labelled_root R M Q t rows child⟩,ht⟩

theorem eval_ordinary_intersection
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (a b t : A₀) (ht : ∀ u, R u t.val ↔ SeparationCell R M nativeHSGuard Q Z η cov
      (.mem 0 1 : Formula 2) (fun _ => b) a u) (v : GenericModel B₀ F hF) :
    genericMem B₀ F hF v (classOf B₀ F hF t) ↔
      genericMem B₀ F hF v (classOf B₀ F hF a) ∧
      genericMem B₀ F hF v (classOf B₀ F hF b) := by
  refine Quotient.inductionOn v (fun y => ?_)
  change genericMem B₀ F hF (classOf B₀ F hF y) (classOf B₀ F hF t) ↔
    genericMem B₀ F hF (classOf B₀ F hF y) (classOf B₀ F hF a) ∧
    genericMem B₀ F hF (classOf B₀ F hF y) (classOf B₀ F hF b)
  rw [class_mem, class_mem, class_mem]
  have memb (p : P₀) :
      MemAtom R nativeLanguage d p y t ↔
        MemAtom R nativeLanguage d p y a ∧ MemAtom R nativeLanguage d p y b :=
    force_separation_membership R M nativeHSGuard Q Z η cov
      (native_HSCode_child R M Q (unitGroup R M) (unitIndex R M)
        (unitIncidence R M) (identityAction R M Q)) (.mem 0 1 : Formula 2) (fun _ => b) a t ht p y
  constructor
  · rintro ⟨p,hp,hm⟩
    exact ⟨⟨p,hp,((memb p).1 hm).1⟩,⟨p,hp,((memb p).1 hm).2⟩⟩
  · rintro ⟨⟨p,hp,ha⟩,⟨q,hq,hb⟩⟩
    obtain ⟨s,hs,hsp,hsq⟩ := hF.directed hp hq
    exact ⟨s,hs,(memb s).2 ⟨(Laws).memMono s p y a hsp ha,(Laws).memMono s q y b hsq hb⟩⟩

theorem ordinary_generic_power [Countable A]
    (htop₀ : R z₀ Q) (htop : ∀ p, R p Q → le R p z₀)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ E : A, (∀ p : P₀, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    realize (genericMem B₀ F hF) PowerNames.Pure.axPower Axioms.emptyEnv := by
  let S := genericMem B₀ F hF
  let ev := classOf B₀ F hF
  obtain ⟨p,hp⟩ := hF.nonempty
  have hExt : realize S Axioms.axExtensionality Axioms.emptyEnv := by
    have he : classOf B₀ F hF ∘ (Axioms.emptyEnv : Fin 0 → A₀) = Axioms.emptyEnv := Subsingleton.elim _ _
    exact he ▸ (truth B₀ F hF Axioms.axExtensionality Axioms.emptyEnv).1
      ⟨p,hp,native_force_extensionality R M Q (unitGroup R M) (unitIndex R M)
        (unitIncidence R M) (identityAction R M Q) p⟩
  have extensional := (Axioms.realize_axExtensionality S).1 hExt
  apply (PowerNames.Pure.realize_axPower S).2
  intro a'
  refine Quotient.inductionOn a' (fun a => ?_)
  obtain ⟨E,hE⟩ := exists_strengthenedRoot R M nativeHSGuard Q Z η cov a
  obtain ⟨w,hw⟩ := exists_power_root R M nativeHSGuard Q Z η E z₀
  have hw' : realize R nativeLanguage.hs (extend w d) := by
    apply ordinary_admit_labelled_root R M Q w
    · intro u hu
      obtain ⟨y,_,_,he⟩ := (hw u).1 hu
      exact ⟨z₀,htop₀,y,he⟩
    · intro q y _ hy
      obtain ⟨b,_,hb,he⟩ := (hw _).1 hy
      exact ((pair_inj R M he).2).symm ▸ hb
  let w₀ : A₀ := ⟨w,hw'⟩
  have read (v : GenericModel B₀ F hF) :
      S v (ev w₀) ↔ ∃ p∈F, ∃ b : A₀, R (pair R M p.val b.val) w ∧ v=ev b :=
    @root_eval_atomic_ground A R M 5 nativeHSGuard Q Z η ⟨Laws⟩ w₀
      (fun p y h => native_HSCode_child R M Q (unitGroup R M) (unitIndex R M)
        (unitIncidence R M) (identityAction R M Q) w₀ y ⟨p.val,p.property,h⟩) F hF meet v
  refine ⟨ev w₀,fun b' => ?_⟩
  constructor
  · intro hb v hv
    obtain ⟨s,hs,b,hbRow,rfl⟩ := (read b').1 hb
    obtain ⟨y,hy,_,eq⟩ := (hw _).1 hbRow
    have hsub : sub R b.val E := ((pair_inj R M eq).2).symm ▸ hy
    refine Quotient.inductionOn v (fun x hx => ?_) hv
    obtain ⟨p,hp,h⟩ := (class_mem B₀ F hF x b).1 hx
    apply (class_mem B₀ F hF x a).2
    exact ⟨p,hp,subcode_forces_subset R M nativeHSGuard Q Z η cov a b hE hsub p x h⟩
  · refine Quotient.inductionOn b' (fun b hsub => ?_)
    obtain ⟨t,ht⟩ := ordinary_intersection_name R M Q a b
    have hs := separation_root_subset_bound R M nativeHSGuard Q Z η cov
      (.mem 0 1 : Formula 2) (fun _ : Fin 1 => b) a hE ht
    have he : ev b = ev t := extensional _ _ (fun v =>
      ⟨fun h => (eval_ordinary_intersection R M Q F hF a b t ht v).2 ⟨hsub _ h,h⟩,
       fun h => ((eval_ordinary_intersection R M Q F hF a b t ht v).1 h).2⟩)
    let p₀ : P₀ := ⟨z₀,htop₀⟩
    have hp₀ : p₀∈F := hF.up hp ((code_below R nativeHSGuard Q Z η p p₀).2 (htop p.val p.property))
    exact (read _).2 ⟨p₀,hp₀,t,(hw _).2 ⟨t.val,hs,t.property,rfl⟩,he⟩

theorem ordinary_force_power [Countable A]
    (htop₀ : R z₀ Q) (htop : ∀ p, R p Q → le R p z₀) (p : P₀) :
    Force B₀ PowerNames.Pure.axPower p Axioms.emptyEnv := by
  apply PortableCheck.native_force_of_all_ground_meeting R M Q (unitGroup R M)
    (unitIndex R M) (unitIncidence R M) (identityAction R M Q) PowerNames.Pure.axPower p _
  intro F hF _ meet
  have he : classOf B₀ F hF ∘ (Axioms.emptyEnv : Fin 0 → A₀) =
    Axioms.emptyEnv := Subsingleton.elim _ _
  exact he ▸ ordinary_generic_power R M Q htop₀ htop F hF meet

#print axioms ordinary_intersection_name
#print axioms ordinary_force_power
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
