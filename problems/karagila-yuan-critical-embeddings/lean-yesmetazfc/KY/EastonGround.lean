import KY.EastonSeed

/-! Assemble the exact product in any prepared ground and obtain
symmetric ZF extensions through all its conditions. -/
namespace KY.Product
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel Guarded
universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {ω κ U : M.Domain}
open LargeCardinal
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))


structure Paper (C : M.Models ZFC) (s : Layout M) (U T : M.Domain) : Prop where
  measure : Nm_measure_d s.κ U
  big : M.mem T U
  points : Inaccessibles C s.ω s.κ T
  stages : Stages T s.A
  cofinal : Cof s.κ s.A
  cuts : Cuts C s.κ s.D
  width : ∀ a, M.mem a s.A → M.IsHartogsNumber I (s.width a) a ∧
    M.mem (s.width a) s.κ ∧ M.IsRegularCardinal I (s.width a)

theorem layout (hw : M.IsOmega ω) (wk : M.mem ω κ) (ok : M.IsOrdinal κ)
    (m : Nm_measure_d κ U) : ∃ (s : Layout M) (T : M.Domain), s.κ = κ ∧ s.ω = ω ∧ Paper C s U T := by
  have card := ed_cardinal_l I Z ok m.ultra m.nonprincipal m.complete
  have meas : Measurable_d I κ := ⟨card,ω,U,hw,wk,m.ultra,m.nonprincipal,m.complete⟩
  have reg := meas.regular_l I Z
  obtain ⟨T,big,pts,cof⟩ := nm_inaccessible_reflect_l C hw wk reg
    (meas.strong_limit_l I C) m.ultra m.nonprincipal m.complete m.normal
  obtain ⟨A,st,unb⟩ := stages C ok pts cof
  obtain ⟨f,W,graph,width⟩ := widths C hw pts ok cof st
  obtain ⟨D,dc⟩ := cuts C κ
  obtain ⟨O,empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  let s : Layout M := {
    κ,ω,O,A,W,D
    width := f
    empty := empty
    omega := hw
    limω := hw.isLimitOrdinal (ZF.modelsKP Z)
    small := wk
    stages := fun a ha => ((pts a).mp ((st a).mp ha).1).1
    graph := graph
    limit := fun a ha => (width a ha).2.2.isLimitOrdinal
    bound := fun a ha => ok.transitive _ (width a ha).2.1
    cut := fun d hd => ((dc d).mp hd).elim (fun k => k.2.isLimitOrdinal)
      (fun e => e ▸ reg.isLimitOrdinal)
    last := (dc _).mpr (.inr rfl) }
  exact ⟨s,T,rfl,rfl,m,big,pts,st,unb,dc,width⟩

variable {s : Layout M} {T : M.Domain} (h : Paper C s U T)
local_alias "N" => ultrapowerGround C (Paper.measure h)
local_alias "j" => diag C (Paper.measure h)

theorem Paper.gap :
    ∃ k : (N).Domain, (N).mem k (j s.κ) ∧ ¬ (N).mem k (j s.A) ∧
      ∀ i, (N).mem i k ↔ ∃ x, M.mem x s.κ ∧ j x = i := by
  let m := h.measure
  have lim := s.cut _ s.last
  obtain ⟨f,id⟩ := nu_identity_exists_l Z s.κ
  have seed := nu_identity_seed_l Z lim.1 m.ultra m.nonprincipal m.complete m.normal id
  refine ⟨nu_class_l I m.ultra.1 f,(nu_seed_measure_l Z m.ultra (fun _ hx => hx) id (diagSpec C m s.κ)).mpr
    m.ultra.1.2.1,skipSeed C m lim f id h.big h.stages,fun i => (seed i).trans ?_⟩
  constructor
  · rintro ⟨x,hx,im⟩
    exact ⟨x,hx,(nu_image_eq_l I m.ultra.1 m.ultra.2.1 (diagSpec C m x) im).mpr rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,diagSpec C m x⟩

structure Built (C : M.Models ZFC) (s : Layout M) (P : Order M) (H U T : M.Domain) : Prop where
  paper : Paper C s U T
  system : System s P H
  power : ∃ B θ, M.IsPowerSetOf B s.κ ∧ M.IsHartogsNumber I θ s.κ ∧ M.Equinumerous I B θ

theorem build (prepared : M.Models Prepared) :
    ∃ (C : M.Models ZFC) (s : Layout M) (P : Order M) (H U T : M.Domain), Built C s P H U T := by
  obtain ⟨C,ω,κ,U,B,θ,hw,wk,ok,m,pow,succ,card⟩ := preparedIff.mp prepared
  obtain ⟨s,T,eq,_,hp⟩ := layout C hw wk ok m
  obtain ⟨P,H,sys⟩ := system (ZFC.models_zf_l C) s
  subst κ
  exact ⟨C,s,P,H,U,T,hp,sys,B,θ,pow,succ,card⟩

theorem fromCon (con : Consistent Source) :
    ∃ (M : Structure.{0}) (C : M.Models ZFC) (s : Layout M) (P : Order M)
      (H U T : M.Domain) (b : Built C s P H U T),
      let Z := ZFC.models_zf_l C
      let A := (b.system.basis Z).pool Z
      (∃ e : Nat → M.Domain, Function.Surjective e) ∧
      (∃ p : P.Pos, ∀ q, P.pre.le q p) ∧
      ∀ p : P.Pos, ∃ G, Generic_d M P.B P.R P.z G ∧ G p.val ∧ (model A G).Models ZF := by
  obtain ⟨M,c,e,he⟩ := countablePrepared con
  obtain ⟨C,s,P,H,U,T,b⟩ := build c
  obtain ⟨p,top,_⟩ := (b.system.basis (ZFC.models_zf_l C)).top
  exact ⟨M,C,s,P,H,U,T,b,⟨e,he⟩,⟨p,top⟩,b.system.extension (ZFC.models_zf_l C) e he⟩

/-- All choices of forcing data are now internal constructions. It
suffices to find one condition forcing the additional sentence. -/
theorem upper (instances : ∀ (M : Structure.{0}) (C : M.Models ZFC)
    (s : Layout M) (P : Order M) (H U T : M.Domain), Built C s P H U T →
    ∀ e : Nat → M.Domain, Function.Surjective e →
      ∃ p : P.Pos, forcesSentence (hsGuard uniform) P constructionSentence p.val)
    (con : Consistent Source) : Consistent Target := by
  apply symmetricUpper _ con
  intro M prep e he
  obtain ⟨C,s,P,H,U,T,b⟩ := build prep
  obtain ⟨p,hp⟩ := instances M C s P H U T b e he
  exact ⟨P,uniform,H,Index s,b.system.basis (ZFC.models_zf_l C),p,hp⟩
end KY.Product
