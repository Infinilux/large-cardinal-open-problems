import Goldberg.RankedFiniteWitness

/-! # Directly reflecting coverage by the actual quotient

A graph that is full on the small parameter is full on its surjective
image Q.  At the upper end we use this to prove coverage *modulo the
actual filter* and reflect that bounded conclusion itself.  At the lower
end we need neither a separately assumed quotient nor a new right inverse.
We reflect simultaneously enough club witnesses to avoid all choices
from indexed families of nonempty sets. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}}

/-- The table covers the event set and members of any one class
are equivalent.  Only these bounded facts need to be transferred. -/
set_predicate ClassTable / classTable_m (P F Q) in M satisfies classTable_sat :=
  ⟪(∀ A ∈ P, ∃ q ∈ Q, A ∈ q) ∧
    ∀ q ∈ Q, ∀ A ∈ q, ∀ B ∈ q, Equivalent(F,A,B)⟫

theorem classTable_bdd {n : Nat} (P F Q : Term n) :
    Formula.IsDelta0 (classTable_m P F Q) :=
  .conj (.forallMem _ (.existsMem _ (.mem ..)))
    (.forallMem _ (.forallMem _ (.forallMem _ (equiv_bdd ..))))

/-- Coverage here directly names every target event and the actual
image event which agrees with it on a member of the target filter. -/
set_predicate GraphCover / graphCover_m (A P F g) in M satisfies graphCover_sat :=
  ⟪∀ B ∈ P, ∃ a ∈ A, ∃ b ∈ P, rd_entry0_sat_l(a,b,g) ∧ Equivalent(F,B,b)⟫

theorem graphCover_bdd {n : Nat} (A P F g : Term n) :
    Formula.IsDelta0 (graphCover_m A P F g) :=
  .forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (equiv_bdd ..))))

/-- For a family of countable samples X this says [C]^ω ⊆ u. -/
set_predicate UnderClub / underClub_m (X C u) in M satisfies underClub_sat :=
  ⟪∀ x ∈ X, x ⊆ C → x ∈ u⟫

theorem underClub_bdd {n : Nat} (X C u : Term n) :
    Formula.IsDelta0 (underClub_m X C u) :=
  .forallMem _ (.imp (.atom ..) (.mem ..))

/-- D is a named set of target clubs. No section of the witness
relation is asked for, merely one inverse image at a time. -/
set_predicate GraphClubLifts / graphClubLifts_m (V E X F D g) in M satisfies graphClubLifts_sat :=
  ⟪∀ e ∈ E, ∃ u ∈ F, rd_entry0_sat_l(e,u,g) ∧
      ∃ b ∈ V, ∃ C ∈ D, rd_entry0_sat_l(b,C,g) ∧ UnderClub(X,C,u)⟫

theorem graphClubLifts_bdd {n : Nat} (V E X F D g : Term n) :
    Formula.IsDelta0 (graphClubLifts_m V E X F D g) :=
  .forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (underClub_bdd ..))))))

set_predicate RankPower / rankPower_m (V Y A) in M satisfies rankPower_sat :=
  ⟪∀ a ∈ V, a ∈ A ↔ a ⊆ Y⟫

theorem rankPower_bdd {n : Nat} (V Y A : Term n) :
    Formula.IsDelta0 (rankPower_m V Y A) :=
  .forallMem _ (.iff (.mem ..) (.atom ..))

/-- This is a bounded extra matrix for rankedWitnessFormula. A single
restriction simultaneously supplies all four named parameters, witnesses
for coverage modulo F and witnesses for the club basis. -/
set_predicate DirectFrame / directFrame_m (g V X F P U D) in M satisfies directFrame_sat :=
  ⟪∃ Y ∈ V, ∃ E ∈ V, ∃ A ∈ V, ∃ R ∈ V,
    RankPower(V,Y,A) ∧ RankPower(V,A,R) ∧
    rd_entry0_sat_l(Y,X,g) ∧ rd_entry0_sat_l(E,F,g) ∧
    rd_entry0_sat_l(A,P,g) ∧ rd_entry0_sat_l(R,U,g) ∧
    GraphCover(A,P,F,g) ∧ GraphClubLifts(V,E,X,F,D,g)⟫

theorem directFrame_bdd {n : Nat} (g V X F P U D : Term n) :
    Formula.IsDelta0 (directFrame_m g V X F P U D) :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (rankPower_bdd ..) (.conj (rankPower_bdd ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (graphCover_bdd ..) (graphClubLifts_bdd ..)))))))))))

variable (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

theorem rankPower_absolute {β V Y A : M.Domain} (hv : V_d J β V)
    (yv : M.mem Y V) (av : M.mem A V) (pow : RankPower (M := M) V Y A) :
    M.IsPowerSetOf A Y := by
  intro a
  exact ⟨fun m => (pow a (v_transitive_l J hv A av a m)).mp m,
    fun s => (pow a (v_subset_mem_l J hv yv s)).mpr s⟩

include z in
theorem classTable_of_quotient {X P F Q : M.Domain} (hf : IsFilter_d (ℳ := M) X F)
    (hq : FilterQuotient (M := M) P F Q) : ClassTable (M := M) P F Q := by
  refine ⟨fun A ha => class_exists_and_mem z hq ha ⟨X,hf.2.1,fun _ _ => Iff.rfl⟩,?_⟩
  intro q qQ A aq B bq
  obtain ⟨_,_,cl⟩ := (hq q).mp qQ
  exact compose hf (turn ((cl A).mp aq).2) ((cl B).mp bq).2

include z in
/-- Pointwise coverage of the *actual* quotient implies agreement
coverage on the target powerset.  No target filter or target quotient
assumption is input: the bounded class table is transferred from the source. -/
theorem graphCover_of_full_quotient
    {L H W h r X P F Q P' F' Q' : M.Domain}
    (hf : IsFilter_d (ℳ := M) X F) (hq : FilterQuotient (M := M) P F Q)
    (pw : M.mem P W) (tr : M.TransitiveSet W) (trL : M.TransitiveSet L)
    (fn : Fn0_d L H h) (bd : GraphDelta0 h)
    (p : Rd_entry_d P P' h) (f : Rd_entry_d F F' h) (q : Rd_entry_d Q Q' h)
    (full : GraphFull (M := M) Q Q' h)
    (read : ∀ a b, Rd_entry_d a b r ↔ M.mem a W ∧ Rd_entry_d a b h) :
    GraphCover (M := M) P P' F' r := by
  have move := bd (classTable_m (.bound 0) (.bound 1) (.bound 2))
    (classTable_bdd ..) (by decide) (triple M P F Q) (triple M P' F' Q')
    (Fin.cases p (Fin.cases f (Fin.cases q (fun i => Fin.elim0 i))))
  rw [classTable_sat,classTable_sat] at move
  have tab := move.mp (classTable_of_quotient z hf hq)
  intro B bp
  obtain ⟨t,tq,bt⟩ := tab.1 B bp
  obtain ⟨s,sq,st⟩ := full t tq
  obtain ⟨a,ap,cl⟩ := (hq s).mp sq
  have ma := (cl a).mpr ⟨ap,⟨X,hf.2.1,fun _ _ => Iff.rfl⟩⟩
  obtain ⟨b,_,ab⟩ := fn.2.1 a (trL P (fn.bound_l p).1 a ap)
  exact ⟨a,ap,b,graph_maps_members bd p a b ap ab,
    (read a b).mpr ⟨tr P pw a ap,ab⟩,
    tab.2 t tq B bt b (graph_maps_members bd st a b ma ab)⟩

theorem graphClubLifts_of_basis
    {L H W h r X F D X' F' D' : M.Domain}
    (basis : ∀ e, M.mem e F → ∃ b, M.mem b D ∧ UnderClub (M := M) X b e)
    (dw : M.mem D W) (trW : M.TransitiveSet W) (trL : M.TransitiveSet L)
    (fn : Fn0_d L H h) (bd : GraphDelta0 h)
    (x : Rd_entry_d X X' h) (f : Rd_entry_d F F' h) (d : Rd_entry_d D D' h)
    (fw : M.mem F W)
    (read : ∀ a b, Rd_entry_d a b r ↔ M.mem a W ∧ Rd_entry_d a b h) :
    GraphClubLifts (M := M) W F X' F' D' r := by
  intro e ef
  obtain ⟨b,bd₀,under⟩ := basis e ef
  obtain ⟨u,_,eu⟩ := fn.2.1 e (trL F (fn.bound_l f).1 e ef)
  obtain ⟨C,_,bc⟩ := fn.2.1 b (trL D (fn.bound_l d).1 b bd₀)
  have move := bd (underClub_m (.bound 0) (.bound 1) (.bound 2))
    (underClub_bdd ..) (by decide) (triple M X b e) (triple M X' C u)
    (Fin.cases x (Fin.cases bc (Fin.cases eu (fun i => Fin.elim0 i))))
  rw [underClub_sat,underClub_sat] at move
  have bw := trW D dw b bd₀
  exact ⟨u,graph_maps_members bd f e u ef eu,(read e u).mpr ⟨trW F fw e ef,eu⟩,
    b,bw,C,graph_maps_members bd d b C bd₀ bc,(read b C).mpr ⟨bw,bc⟩,move.mp under⟩

noncomputable def directMatrix : Formula 1 10 :=
  directFrame_m (.bound 0) (.bound 1) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)

include z in
theorem directMatrix_iff (g V β θ W X F P U D : M.Domain) :
    Formula.satisfies (rankMatrixEnv M g V β θ W X F P U D) directMatrix ↔
      DirectFrame (M := M) g V X F P U D := by
  unfold directMatrix
  rw [directFrame_sat z.1]
  exact Iff.rfl

/-- End-to-end downward reflection. The only fullness required of the
large map is on a set B with an internal surjection onto the quotient Q.
The output simultaneously binds the rank, tests, and both kinds of
coverage to one and the same set graph. -/
theorem direct_frame_from_smap
    {ω c d R S h ν ρ L H α W θ X F P U D θ' W' B B' Q t : M.Domain}
    (hw : M.IsOmega ω)
    (rankL : V_d J ν L) (limL : M.IsLimitOrdinal ν)
    (rankH : V_d J ρ H) (limH : M.IsLimitOrdinal ρ)
    (src : Smem_d J c L R) (dst : Smem_d J d H S) (map : Smap_d J ω c d L H h)
    (rankW : V_d J α W) (limW : M.IsLimitOrdinal α)
    (above : M.mem α θ') (eθ : Rd_entry_d θ θ' h) (eW : Rd_entry_d W W' h)
    (xw : M.mem X W) (fw : M.mem F W) (dw : M.mem D W)
    (hp : M.IsPowerSetOf P X) (hu : M.IsPowerSetOf U P)
    (hf : IsFilter_d (ℳ := M) X F) (hq : FilterQuotient (M := M) P F Q)
    (basis : ∀ e, M.mem e F → ∃ b, M.mem b D ∧ UnderClub (M := M) X b e)
    (tL : M.mem t L) (surj : M.IsSetFunctionFromTo J t B Q)
    (onto : M.IsSetSurjectiveOnto J t B Q)
    (b : Rd_entry_d B B' h) (full : GraphFull (M := M) B B' h) :
    ∃ β V g : M.Domain, M.mem β θ ∧ M.IsLimitOrdinal β ∧ V_d J β V ∧
      M.mem V L ∧ M.mem g L ∧ Fn0_d V W g ∧ GraphFrameTests (M := M) V W g ∧
      DirectFrame (M := M) g V X F P U D := by
  have tl := v_transitive_l J rankL
  have th := v_transitive_l J rankH
  have tw := v_transitive_l J rankW
  have wl := map.1.1.input_mem_of_pairMember eW
  have pw := v_power_mem_l J rankW limW xw hp
  have uw := v_power_mem_l J rankW limW pw hu
  have qw := v_subset_mem_l J rankW uw ((boundedQuotient_iff hu).mpr hq).1
  have move (a : M.Domain) (ha : M.mem a W) := map.1.1.2.2 a (tl W wl a ha)
  obtain ⟨X',_,x⟩ := move X xw
  obtain ⟨F',_,f⟩ := move F fw
  obtain ⟨P',_,p⟩ := move P pw
  obtain ⟨U',_,u⟩ := move U uw
  obtain ⟨D',_,dd⟩ := move D dw
  obtain ⟨Q',_,q⟩ := move Q qw
  obtain ⟨t',_,tt⟩ := map.1.1.2.2 t tL
  have bd : GraphDelta0 h := fun φ bounded closed =>
    smap_delta_l J z hw tl th src dst map φ closed bounded
  have fn := fn0_of_function_l (ZF.modelsKP z) map.1.1
  have fq := graphFull_of_smap_surjection z tl map bd b q tt
    (fn0_of_function_l (ZF.modelsKP z) surj) onto full
  have hi (r : M.Domain) (read : ∀ a b, Rd_entry_d a b r ↔ M.mem a W ∧ Rd_entry_d a b h) :
      Formula.satisfies (rankMatrixEnv M r W α θ' W' X' F' P' U' D') directMatrix :=
    (directMatrix_iff z ..).mpr ⟨X,xw,F,fw,P,pw,U,uw,(fun a _ => hp a),(fun a _ => hu a),
      (read _ _).mpr ⟨xw,x⟩,(read _ _).mpr ⟨fw,f⟩,(read _ _).mpr ⟨pw,p⟩,
      (read _ _).mpr ⟨uw,u⟩,graphCover_of_full_quotient z hf hq pw tw tl fn bd p f q fq read,
      graphClubLifts_of_basis basis dw tw tl fn bd x f dd fw read⟩
  obtain ⟨β,V,g,bθ,lb,hv,vl,gl,fn₀,tests,data⟩ := reflect_ranked_from_smap z hw rankL limL
    rankH limH src dst map rankW limW above eθ eW x f p u dd
    (extra := directMatrix) (by decide) (directFrame_bdd ..) hi
  exact ⟨β,V,g,bθ,lb,hv,vl,gl,fn₀,tests,(directMatrix_iff z ..).mp data⟩

end Goldberg.Internal

