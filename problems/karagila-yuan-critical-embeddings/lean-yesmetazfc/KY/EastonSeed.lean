import KY.EastonStages

/-! The new coordinate at the identity seed is inactive. This uses the
trace of an ultrapower club, without assuming external well-foundedness
or closure of the ground under external sequences. -/
namespace KY.Product
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel Guarded
universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {ω κ U : M.Domain}
open LargeCardinal
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))


set_predicate Approaches / approachesCode (B a) in M :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(a) ∧ ∀ i ∈ a, ∃ k ∈ B, k ∈ a ∧ i ∈ k⟫

set_predicate Avoids / avoidsCode (A T) in M :=
  ⟪∀ a ∈ A, NonMahlo(T,a)⟫

variable (m : Nm_measure_d κ U)
local_alias "N" => ultrapowerGround C m
local_alias "j" => diag C m


theorem approachLarge (lim : M.IsLimitOrdinal κ) (f : Nu_rep_m I κ)
    (id : Nu_identity_d Z f) (S : (N).Domain) (club : Club (M := N) (nu_class_l I (Nm_measure_d.ultra m).1 f) S) :
    ∃ B D, M.mem D U ∧ (∀ a, M.mem a D → M.mem a κ ∧ Approaches B a) ∧
      ∀ i, (N).mem i (nu_class_l I (Nm_measure_d.ultra m).1 f) → ((N).mem i (j B) ↔ (N).mem i S) := by
  have seed := nu_identity_seed_l Z lim.1 m.ultra m.nonprincipal m.complete m.normal id
  obtain ⟨B,_,tr⟩ := nu_trace_l C m.ultra κ S
  have trace i (hi : (N).mem i (nu_class_l I (Nm_measure_d.ultra m).1 f)) : (N).mem i (j B) ↔ (N).mem i S := by
    obtain ⟨x,hx,im⟩ := (seed i).mp hi
    exact (nu_image_member_l I m.ultra.1 m.ultra.2.1 im (diagSpec C m B)).trans
      (tr x i hx im).symm
  have h : Approaches (M := N) (j B) (nu_class_l I (Nm_measure_d.ultra m).1 f) := by
    refine ⟨nu_identity_limit_l C m.ultra lim m.nonprincipal m.complete m.normal id,?_⟩
    intro i hi
    obtain ⟨v,hv,iv⟩ := club.2.1 i hi
    have vk := club.1 v hv
    exact ⟨v,(trace v vk).mpr hv,vk,iv⟩
  let φ : Formula 1 2 := approachesCode (.bound 1) .newest
  let ρ : Env M 1 := ⟨fun _ => B,fun _ => B⟩
  let η : Env N 1 := ⟨fun _ => j B,fun _ => j B⟩
  obtain ⟨D,read,ref⟩ := nu_reflect_l C m.ultra φ (by simp -implicitDefEqProofs [φ])
    ρ η (fun _ => diagSpec C m B) id
  simp only [φ,approachesCode_sat_l] at read ref
  exact ⟨B,D,ref.mp h,fun a ha => (read a).mp ha,trace⟩

theorem seedMahlo (lim : M.IsLimitOrdinal κ) (f : Nu_rep_m I κ) (id : Nu_identity_d Z f)
    {T : M.Domain} (big : M.mem T U) : ¬ NonMahlo (M := N) (j T) (nu_class_l I (Nm_measure_d.ultra m).1 f) := by
  rintro ⟨S,club,avoid⟩
  obtain ⟨B,D,hu,read,tr⟩ := approachLarge C m lim f id S club
  obtain ⟨E,eu,et,ed⟩ := m.ultra.1.2.2.2 _ _ big hu
  obtain ⟨a,ae⟩ := m.ultra.2.1 E eu
  obtain ⟨ak,h⟩ := read a (ed a ae)
  have seed := nu_identity_seed_l Z lim.1 m.ultra m.nonprincipal m.complete m.normal id
  have below : (N).mem (j a) (nu_class_l I (Nm_measure_d.ultra m).1 f) := (seed _).mpr ⟨a,ak,diagSpec C m a⟩
  have inT : (N).mem (j a) (j T) :=
    (nu_image_member_l I m.ultra.1 m.ultra.2.1 (diagSpec C m a) (diagSpec C m T)).mpr (et a ae)
  have up : Approaches (M := N) (j B) (j a) := by
    let φ : Formula 1 2 := approachesCode (.bound 1) .newest
    let ρ : Env M 2 := ⟨Fin.cases a (fun _ => B),fun _ => B⟩
    have e := diagElementary C m φ (by simp -implicitDefEqProofs [φ]) ρ
    simp only [φ,approachesCode_sat_l] at e
    exact e.mp h
  apply avoid _ (club.2.2 _ below up.1 _) inT
  intro i hi
  obtain ⟨r,rb,ra,ir⟩ := up.2 i hi
  have o := nu_identity_limit_l C m.ultra lim m.nonprincipal m.complete m.normal id
  exact ⟨r,(tr r (o.1.transitive _ below r ra)).mp rb,ra,ir⟩

theorem skipSeed (lim : M.IsLimitOrdinal κ) (f : Nu_rep_m I κ) (id : Nu_identity_d Z f)
    {A T : M.Domain} (big : M.mem T U) (st : Stages T A) : ¬ (N).mem (nu_class_l I (Nm_measure_d.ultra m).1 f) (j A) := by
  let φ : Formula 1 2 := avoidsCode (.bound 1) .newest
  let ρ : Env M 2 := ⟨Fin.cases T (fun _ => A),fun _ => A⟩
  have e := diagElementary C m φ (by simp -implicitDefEqProofs [φ]) ρ
  simp only [φ,avoidsCode_sat_l] at e
  have h : Avoids (M := N) (j A) (j T) := e.mp (fun a ha => ((st a).mp ha).2)
  exact fun ha => seedMahlo C m lim f id big (h _ ha)

end KY.Product
