import Goldberg.MahloEmbedding
import Goldberg.CriticalRegular
import Goldberg.CommonThetaAnswer

/-! An affirmative answer to Goldberg's Question 5.2 for every non-last
rank Berkeley cardinal. This does not assume there are two rank Berkeley
cardinals when stating the stronger, local cofinality theorem. All
regularity, clubs and embeddings are calculated in the given ZF model. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- The critical points witnessing rank Berkeley on a single sufficiently
high limit rank give weakly Mahlos cofinally below the rank Berkeley ordinal. -/
theorem weaklyMahlo_cofinal_below_rankBerkeley {ω μ : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω μ) :
    ∀ b, M.mem b μ → ∃ k, M.mem b k ∧ M.mem k μ ∧ WeaklyMahlo z ω k := by
  intro b hb
  let kp := ZF.modelsKP z
  have upper : ∃ γ, M.mem γ μ ∧ M.MemberSubset b γ ∧ M.MemberSubset ω γ := by
    rcases KP.ordinal_trichotomy_l kp (rb.1.mem hb) (hw.isOrdinal kp) with eq | bw | wb
    · subst b
      exact ⟨ω,rb.2.1,fun _ h => h,fun _ h => h⟩
    · exact ⟨ω,rb.2.1,(hw.isOrdinal kp).transitive b bw,fun _ h => h⟩
    · exact ⟨b,hb,fun _ h => h,(rb.1.mem hb).transitive ω wb⟩
  obtain ⟨γ,hγ,bγ,ωγ⟩ := upper
  obtain ⟨α,V,rank,lim,μV,_,_,_⟩ := limit_rank_for_parameters z (A := μ) (ρ := μ) (lam := μ) (ζ := μ)
  have μα := ZF.v_ordinal_height_l z rank rb.1 μV
  obtain ⟨c,R,j,k,k',src,emap,γk,kμ,ke,jump,ok,fix⟩ := rb.2.2 γ hγ α V μα rank
  have bk : M.mem b k := ordinal_down_l kp (rb.1.mem hb) ok bγ γk
  have wk : M.mem ω k := ordinal_down_l kp (hw.isOrdinal kp) ok ωγ γk
  have reg := critical_regular z hw rank lim src emap ok ⟨γ,γk⟩ ke jump fix
  refine ⟨k,bk,kμ,weaklyMahlo_of_regular_closure_jump z hw wk reg rank lim rank lim src src emap ke jump ?_⟩
  intro a a' ak ae
  have eq := emap.1.1.1.2 a a' a ae (fix a ak)
  exact eq.symm ▸ ak

/-- It suffices that there is a rank Berkeley above the original parameter;
the parameter itself need not be rank Berkeley for this implication. -/
theorem question52_below_rankBerkeley {ω lam μ : M.Domain}
    (hw : M.IsOmega ω) (rbμ : RankBerkeley z ω μ) (lt : M.mem lam μ) :
    Question52 z ω lam := by
  obtain ⟨k,hk,_,hm⟩ := weaklyMahlo_cofinal_below_rankBerkeley z hw
    (ordinary_of_rankBerkeley z hw rbμ) lam lt
  exact ⟨k,hk,hm⟩

/-- A hypothetical counterexample is the last rank Berkeley and the
supremum of the weakly Mahlos in the original model. We neither assert
that this supremum is regular nor assume an embedding moves it. -/
theorem question52_counterexample_last_and_sup {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (bad : ¬ Question52 z ω lam) :
    (∀ μ, OrdinaryRankBerkeley J ω μ → μ = lam ∨ M.mem μ lam) ∧
    (∀ k, WeaklyMahlo z ω k → k = lam ∨ M.mem k lam) ∧
    (∀ b, M.mem b lam → ∃ k, M.mem b k ∧ M.mem k lam ∧ WeaklyMahlo z ω k) := by
  refine ⟨?_,?_,weaklyMahlo_cofinal_below_rankBerkeley z hw rb⟩
  · intro μ rμ
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rμ.1 rb.1 with eq | a | b
    · exact .inl eq
    · exact .inr a
    · obtain ⟨k,hk,_,hm⟩ := weaklyMahlo_cofinal_below_rankBerkeley z hw rμ lam b
      exact (bad ⟨k,hk,hm⟩).elim
  · intro k hm
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) hm.2.1.1.1 rb.1 with eq | a | b
    · exact .inl eq
    · exact .inr a
    · exact (bad ⟨k,b,hm⟩).elim

#print axioms weaklyMahlo_cofinal_below_rankBerkeley
#print axioms question52_below_rankBerkeley
#print axioms question52_counterexample_last_and_sup
open YesMetaZFC.SetTheory.Ideal

/-- A formula for true regularity usable even when the rank segment does
not itself satisfy KP. The witnesses to failure are short cofinal maps. -/
set_predicate AltRegular / altRegular_m (a) in M :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(a) ∧ ¬ ∃ i f, ShortCofinalMap(a,i,f)⟫

set_predicate AltMahlo / altMahlo_m (ω k) in M :=
  ⟪ω ∈ k ∧ AltRegular(k) ∧ ∀ C, oc_club_sat_l(k,C) → ∃ a ∈ C, AltRegular(a)⟫

set_predicate AltMahloLimit / altMahloLimit_m (ω l) in M :=
  ⟪∀ b ∈ l, ∃ k ∈ l, b ∈ k ∧ AltMahlo(ω,k)⟫

private theorem altShort_abs {α V : M.Domain}
    (rank : V_d J α V) (nv : Nonempty {x : M.Domain // M.mem x V})
    (a i f : (rt_model_l V nv).Domain) :
    ShortCofinalMap (M := rt_model_l V nv) a i f ↔
      ShortCofinalMap (M := M) a.val i.val f.val := by
  have tr := v_transitive_l J rank
  have h := rt_model_delta_l tr nv (shortCofinalMap_delta (.bound 0) (.bound 1) (.bound 2))
    (triple (rt_model_l V nv) a i f)
  rw [shortCofinalMap_sat (rt_model_ext_l z.1 tr nv),shortCofinalMap_sat z.1] at h
  exact h

theorem altRegular_limitRank_iff {α V : M.Domain}
    (rank : V_d J α V) (lim : M.IsLimitOrdinal α) (nv : Nonempty {x : M.Domain // M.mem x V})
    (a : (rt_model_l V nv).Domain) :
    AltRegular (M := rt_model_l V nv) a ↔ M.IsRegularCardinal J a.val := by
  have tr := v_transitive_l J rank
  constructor
  · rintro ⟨al,no⟩
    have al' := (rt_limit_l tr nv (ZF.modelsKP z) a).mp al
    apply Classical.byContradiction
    intro nr
    obtain ⟨i,f,h⟩ := shortMap_of_nonregular z al' nr
    have iv := tr a.val a.property i h.1
    have ff := fn0_function_l (ZF.modelsKP z) h.2.1
    obtain ⟨B,hB,iB,aB⟩ := v_joint_bound_l J rank iv a.property
    have fv := v_relation_mem_l J rank lim hB (fun t ht => by
      obtain ⟨j,v,jv⟩ := ff.1.1 t ht
      have e : M.PairMember J j v f := ⟨t,jv,ht⟩
      exact ⟨j,iB j (ff.input_mem_of_pairMember e),v,aB v (ff.output_mem_of_pairMember e),jv⟩)
    exact no ⟨⟨i,iv⟩,⟨f,fv⟩,(altShort_abs z rank nv a ⟨i,iv⟩ ⟨f,fv⟩).mpr h⟩
  · intro reg
    refine ⟨(rt_limit_l tr nv (ZF.modelsKP z) a).mpr reg.isLimitOrdinal,?_⟩
    rintro ⟨i,f,h⟩
    exact shortMap_not_regular z reg ((altShort_abs z rank nv a i f).mp h)

private theorem altClub_abs {α V : M.Domain}
    (rank : V_d J α V) (nv : Nonempty {x : M.Domain // M.mem x V})
    (k C : (rt_model_l V nv).Domain) :
    Oc_club_d k C ↔ Oc_club_d k.val C.val := by
  let ρ : Env (rt_model_l V nv) 2 := ⟨Fin.cases k (fun _ => C),fun _ => k⟩
  have h := rt_model_delta_l (v_transitive_l J rank) nv (oc_club_delta_l (.bound 0) (.bound 1)) ρ
  rw [oc_club_sat_l,oc_club_sat_l] at h
  exact h

/-- All clubs on a member ordinal and all short cofinal maps for a member
ordinal belong to the limit rank. This is absolute for the actual ZF model,
with no well-foundedness assumption on that model. -/
theorem weaklyMahlo_limitRank_iff {α V : M.Domain}
    (rank : V_d J α V) (lim : M.IsLimitOrdinal α) (nv : Nonempty {x : M.Domain // M.mem x V})
    (ω k : (rt_model_l V nv).Domain) :
    AltMahlo (M := rt_model_l V nv) ω k ↔ WeaklyMahlo z ω.val k.val := by
  have tr := v_transitive_l J rank
  constructor
  · rintro ⟨wk,r,stationary⟩
    refine ⟨wk,(altRegular_limitRank_iff z rank lim nv k).mp r,?_⟩
    intro C club
    have cV := v_subset_mem_l J rank k.property club.1.1
    obtain ⟨a,ah,ar⟩ := stationary ⟨C,cV⟩ ((altClub_abs z rank nv k ⟨C,cV⟩).mpr club)
    exact ⟨a.val,ah,(altRegular_limitRank_iff z rank lim nv a).mp ar⟩
  · rintro ⟨wk,r,stationary⟩
    refine ⟨wk,(altRegular_limitRank_iff z rank lim nv k).mpr r,?_⟩
    intro C club
    obtain ⟨a,ah,ar⟩ := stationary C.val ((altClub_abs z rank nv k C).mp club)
    have av := tr C.val C.property a ah
    exact ⟨⟨a,av⟩,ah,(altRegular_limitRank_iff z rank lim nv ⟨a,av⟩).mpr ar⟩

private theorem altMahloLimit_iff {α V : M.Domain}
    (rank : V_d J α V) (lim : M.IsLimitOrdinal α) (nv : Nonempty {x : M.Domain // M.mem x V})
    (ω l : (rt_model_l V nv).Domain) :
    AltMahloLimit (M := rt_model_l V nv) ω l ↔
      ∀ b, M.mem b l.val → ∃ k, M.mem b k ∧ M.mem k l.val ∧ WeaklyMahlo z ω.val k := by
  have tr := v_transitive_l J rank
  constructor
  · intro cofinal b hb
    obtain ⟨k,kl,bk,r⟩ := cofinal ⟨b,tr l.val l.property b hb⟩ hb
    exact ⟨k.val,bk,kl,(weaklyMahlo_limitRank_iff z rank lim nv ω k).mp r⟩
  · intro cofinal b hb
    obtain ⟨k,bk,kl,r⟩ := cofinal b.val hb
    let q : (rt_model_l V nv).Domain := ⟨k,tr l.val l.property k kl⟩
    exact ⟨q,kl,bk,(weaklyMahlo_limitRank_iff z rank lim nv ω q).mpr r⟩

/-- Moving the rank Berkeley ordinal itself between any two limit ranks is
already sufficient; no regularity or closure-point assumption on that ordinal
is needed. The moving embedding is not asserted by rank Berkeley itself. -/
theorem question52_of_moving_rankBerkeley {ω lam l' α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (hv : V_d J α V) (lv : M.IsLimitOrdinal α) (hx : V_d J β W) (lw : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (le : Rd_entry_d lam l' g) (move : M.mem lam l') : Question52 z ω lam := by
  have tv := v_transitive_l J hv
  have tw := v_transitive_l J hx
  have lV := map.1.1.input_mem_of_pairMember le
  have lW := map.1.1.output_mem_of_pairMember le
  have wV := tv lam lV ω rb.2.1
  have we := map.omega_l J z hw tv tw src dst wV
  have wW := map.1.1.output_mem_of_pairMember we
  let vn : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨lam,lV⟩⟩
  let wn : Nonempty {x : M.Domain // M.mem x W} := ⟨⟨l',lW⟩⟩
  let ρ : Env (rt_model_l V vn) 2 := ⟨Fin.cases ⟨ω,wV⟩ (fun _ => ⟨lam,lV⟩),fun _ => ⟨ω,wV⟩⟩
  let η : Env (rt_model_l W wn) 2 := ⟨Fin.cases ⟨ω,wW⟩ (fun _ => ⟨l',lW⟩),fun _ => ⟨ω,wW⟩⟩
  obtainₛ empty,he := ⟪∅[M]⟫
  have transfer := spred_source_l J z hw
      ⟨c,R,d,T,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩ vn wn
      (altMahloLimit_m (.bound 0) (.bound 1)) (by decide) ρ η (Fin.cases we (fun _ => le))
  rw [altMahloLimit_sat_l (rt_model_ext_l z.1 tv vn),altMahloLimit_sat_l (rt_model_ext_l z.1 tw wn)] at transfer
  have h := (altMahloLimit_iff z hx lw wn ⟨ω,wW⟩ ⟨l',lW⟩).mp
    (transfer.mp ((altMahloLimit_iff z hv lv vn ⟨ω,wV⟩ ⟨lam,lV⟩).mpr
      (weaklyMahlo_cofinal_below_rankBerkeley z hw rb)))
  obtain ⟨k,lk,_,r⟩ := h lam move
  exact ⟨k,lk,r⟩

#print axioms weaklyMahlo_limitRank_iff
#print axioms question52_of_moving_rankBerkeley

/-- A counterexample is fixed, not just bounded, by every elementary graph
between limit ranks whose source contains it. -/
theorem question52_counterexample_fixed {ω lam l' α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (bad : ¬ Question52 z ω lam)
    (hv : V_d J α V) (lv : M.IsLimitOrdinal α) (hx : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (le : Rd_entry_d lam l' g) : l' = lam := by
  have lw := limit_height_of_smap z hw hv lv hx src dst map
  have tv := v_transitive_l J hv
  have tw := v_transitive_l J hx
  have ol' := map.ordinal_l z hw tv tw src dst le rb.1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ol' rb.1 with eq | down | up
  · exact eq
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) l'
      (map.ordinal_le_l z hw tv tw src dst le rb.1 l' down)).elim
  · exact (bad (question52_of_moving_rankBerkeley z hw rb hv lv hx lw src dst map le up)).elim

/-- An ordinal at or below lam with the previously defined upward crossing
property suffices. This is only a sufficient condition: club many crossing
ordinals above lam do not supply one at or below it. -/
theorem question52_of_low_crossing {ω lam θ B : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ot : M.IsOrdinal θ)
    (low : θ = lam ∨ M.mem θ lam) (cross : ClosedCrossing z ω θ B) : Question52 z ω lam := by
  obtain ⟨α,V,rank,lv,bV,θV,lV,_⟩ := limit_rank_for_parameters z
    (A := B) (ρ := θ) (lam := lam) (ζ := ω)
  have θα := ZF.v_ordinal_height_l z rank ot θV
  have lα := ZF.v_ordinal_height_l z rank rb.1 lV
  obtain ⟨β,W,c,d,R,T,g,θ',B',rankW,src,dst,map,θe,αθ',_,_⟩ := cross α V θα lv rank bV
  obtain ⟨l',_,le⟩ := map.1.1.2.2 lam lV
  have oθ' := map.ordinal_l z hw (v_transitive_l J rank) (v_transitive_l J rankW) src dst θe ot
  have ol' := map.ordinal_l z hw (v_transitive_l J rank) (v_transitive_l J rankW) src dst le rb.1
  have lθ' := oθ'.transitive α αθ' lam lα
  have ll' : M.mem lam l' := by
    rcases low with rfl | tl
    · have eq := map.1.1.1.2 θ θ' l' θe le
      exact eq ▸ lθ'
    · have up := (map.member_l J z hw src dst θe le).mp tl
      exact ol'.transitive θ' up lam lθ'
  exact question52_of_moving_rankBerkeley z hw rb rank lv rankW
    (limit_height_of_smap z hw rank lv rankW src dst map) src dst map le ll'

#print axioms question52_counterexample_fixed
#print axioms question52_of_low_crossing
end Goldberg.Internal
