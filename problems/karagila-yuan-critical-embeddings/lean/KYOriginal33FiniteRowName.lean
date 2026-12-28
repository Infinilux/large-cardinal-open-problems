import KYOriginal33ProtectedValues

/-! A finite support's labels can be read by an actual hereditarily
symmetric partial graph, using any ground numbered injection on the
support. The numbering is already a set in the ground. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalOmega InternalFoundation
open KYGroundModel ZFSyntax GroundHS GroundDischarge
open PortableCohen PortableCohen.Original31 PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => zero R M
local notation "z₁" => succ R M z₀

def NumberedRowItem (Q a G key w : A) : Prop :=
  ∃ ξ l c r, key=pair R M a ξ ∧ ordEdge R M G key l ∧ Check R z₀ l c ∧
    RowName R M Q a z₀ a z₀ ξ z₁ r ∧
    w=pair R M z₀ (PortableSlice.pairName R M z₀ c r)

private def numberedRowAt {n} (Q a G key w z o : Fin n) : Formula n :=
  let up (i : Fin n) := i.succ.succ.succ.succ.succ
  .ex (.ex (.ex (.ex (.ex ((pairAt (up key) (up a) 4).and
    ((pairMemAt (up G) (up key) 3).and ((checkAt (up z) 3 2).and
    ((rowNameAt (up Q) (up a) (up z) (up a) (up z) 4 (up o) 1).and
    ((PortableSlice.pairNameAt (up z) 2 1 0).and (pairAt (up w) (up z) 0))))))))))

private theorem realize_numberedRowAt {n} (Q a G key w z o : Fin n) (ρ : Fin n → A)
    (hz : ρ z=z₀) (ho : ρ o=z₁) :
    realize R (numberedRowAt Q a G key w z o) ρ ↔ NumberedRowItem R M (ρ Q) (ρ a) (ρ G) (ρ key) (ρ w) := by
  simp only [numberedRowAt,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,realize_checkAt R,
    realize_rowNameAt R M,PortableSlice.realize_pairNameAt R M,NumberedRowItem]
  change (∃ ξ l c r v, ρ key=pair R M (ρ a) ξ ∧ ordEdge R M (ρ G) (ρ key) l ∧
      Check R (ρ z) l c ∧ RowName R M (ρ Q) (ρ a) (ρ z) (ρ a) (ρ z) ξ (ρ o) r ∧
      v=PortableSlice.pairName R M (ρ z) c r ∧ ρ w=pair R M (ρ z) v) ↔ _
  rw [hz,ho]
  exact ⟨fun ⟨i,l,c,r,v,hk,hG,hC,hR,e,hw⟩ => ⟨i,l,c,r,hk,hG,hC,hR,e ▸ hw⟩,
    fun ⟨i,l,c,r,hk,hG,hC,hR,hw⟩ => ⟨i,l,c,r,_,hk,hG,hC,hR,rfl,hw⟩⟩

variable {D Cuts : A} (Y : ExactSystem R M D Cuts)
local notation "d" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "L" => nativeLanguage
local notation "P" => Cond R L d
local notation "Af" => HSCode R L d
local notation "BP" => codeFrame R L d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Preorder P := codePreorder R L d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Y.action.Q (canonicalTags R M) ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀])) :=
  ⟨native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act⟩
local notation "orb" => Y.orbit R M
local notation "rs" => Y.emptySupport R M
local notation "S₀" => Y.action.stageActions R M Y.keyRead Y.supportRead Y.incidenceRead orb
local notation "ck" => literalCheck R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
  (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed
local notation "row" => singleRow R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ S₀
local notation "join" => PortableSlice.pairHS R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
  (Y.orbit R M).topCondition (Y.orbit R M).topFixed Y.commonSupport

theorem ExactSystem.numbered_fixed_row_name {a m n G : A} (ha : R a D) (hm : R m Y.I)
    (labels : CodedInjection R M m n G) :
    ∃ W : Af, ∀ p v, R (pair R M p v) W.val ↔ p=z₀ ∧
      ∃ (ξ : {s : A // R s a}) (l : A),
        R (pair R M a ξ.val) m ∧ ordEdge R M G (pair R M a ξ.val) l ∧
        v=(join (ck l) (row a ha ξ)).val := by
  let η : Def R (fun p => ∃ i, p=pair R M a i) :=
    ⟨1,.ex (pairAt 1 2 0),fun _ => a,fun p => by simp only [realize,realize_pairAt_any R M]; rfl⟩
  let E := sep R M m η
  have eRead (x : A) : R x E ↔ R x m ∧ ∃ i, x=pair R M a i := mem_sep R M m η x
  let φ : Formula 7 := numberedRowAt 2 3 4 1 0 5 6
  let env : Fin 5 → A := ![Y.action.Q,a,G,z₀,z₁]
  have read (w key : A) : realize R φ (extend w (extend key env)) ↔
      NumberedRowItem R M Y.action.Q a G key w :=
    realize_numberedRowAt R M 2 3 4 1 0 5 6 (extend w (extend key env)) rfl rfl
  have total (key : A) (hk : R key E) : ∃! w, realize R φ (extend w (extend key env)) := by
    obtain ⟨hm',ξ,rfl⟩ := (eRead key).1 hk
    obtain ⟨l,_,he⟩ := labels.total _ hm'
    obtain ⟨c,hC,hCu⟩ := existsUnique_check R M z₀ l
    obtain ⟨r,hR,hRu⟩ := existsUnique_rowName R M Y.action.Q a z₀ a z₀ ξ z₁
    refine ⟨pair R M z₀ (PortableSlice.pairName R M z₀ c r),
      (read _ _).2 ⟨ξ,l,c,r,rfl,he,hC,hR,rfl⟩,?_⟩
    intro w hw
    obtain ⟨j,l',c',r',hJ,hG,hC',hR',e⟩ := (read w _).1 hw
    have eqI := (pair_inj R M hJ).2
    subst j
    obtain rfl : l'=l := labels.single _ _ _ hG he
    exact e.trans (congrArg (pair R M z₀)
      (congrArg₂ (PortableSlice.pairName R M z₀) (hCu c' hC') (hRu r' hR')))
  obtain ⟨T,hT,_⟩ := existsUnique_graph_root R M φ env E total
  have hT' (w : A) : R w T ↔ ∃ (ξ : {s : A // R s a}) (l : A),
      R (pair R M a ξ.val) m ∧ ordEdge R M G (pair R M a ξ.val) l ∧
      w=pair R M z₀ (join (ck l) (row a ha ξ)).val := by
    constructor
    · intro hx
      obtain ⟨k,hk,hw⟩ := (hT w).1 hx
      obtain ⟨ξ,l,c,r,rfl,hl,hc,hr,ew⟩ := (read w k).1 hw
      have km := ((eRead _).1 hk).1
      obtain ⟨s,i,_,hi,ei⟩ := (Y.keyRead _).1 (((Y.supportRead m).1 hm).1 _ km)
      obtain ⟨rfl,rfl⟩ := pair_inj R M ei
      let u : {s : A // R s a} := ⟨ξ,hi⟩
      have cc := check_unique R M hc (literalCheck_exact R M Y.action.Q Y.action.G Y.I Y.Inc
        Y.action.Act z₀ (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed l)
      obtain ⟨_,_,ru⟩ := existsUnique_rowName R M Y.action.Q a z₀ a z₀ ξ z₁
      have eqR := (ru r hr).trans
        (ru (row a ha u).val (singleRow_exact R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ S₀ a ha u)).symm
      exact ⟨u,l,km,hl,by
        simpa only [cc,eqR,PortableSlice.pairHS,PortableSlice.pairHS2,PortableSlice.pairName] using ew⟩
    · rintro ⟨ξ,l,hm',hl,rfl⟩
      exact (hT _).2 ⟨_,(eRead _).2 ⟨hm',ξ.val,rfl⟩,(read _ _).2
        ⟨ξ.val,l,_,_,rfl,hl,
          literalCheck_exact R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
            (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed l,
          singleRow_exact R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ S₀ a ha ξ,rfl⟩⟩
  have entries (p v : A) : R (pair R M p v) T ↔ p=z₀ ∧
      ∃ (ξ : {s : A // R s a}) (l : A), R (pair R M a ξ.val) m ∧
        ordEdge R M G (pair R M a ξ.val) l ∧ v=(join (ck l) (row a ha ξ)).val := by
    exact (hT' _).trans ⟨fun ⟨ξ,l,hm',hl,e⟩ =>
      let ⟨ep,ev⟩ := pair_inj R M e
      ⟨ep,ξ,l,hm',hl,ev⟩,
      by
        rintro ⟨ep,ξ,l,hm',hl,ev⟩
        exact ⟨ξ,l,hm',hl,congrArg₂ (pair R M) ep ev⟩⟩
  have moves (g : A) (hg : R g Y.action.G) (hgI : R (pair R M m g) Y.Inc) :
      Moves R M Y.action.Q Y.action.Act g z₀ T T := by
    have fixed : FixKeys R M m g := ((Y.incidenceRead m g).1 hgI).2.2
    let Ss := S₀
    have move (ξ : {s : A // R s a}) (l : A) (hx : R (pair R M a ξ.val) m) :
        Moves R M Y.action.Q Y.action.Act g z₀ (join (ck l) (row a ha ξ)).val
          (join (ck l) (row a ha ξ)).val := by
      have fix : (Ss.rows a ha).column g hg ξ=ξ := by
        apply (decodeColumn_spec R M (Y.action.rowPerm R M ha hg) ξ ξ).2
        exact .inr ⟨rfl,fun ⟨j,hj⟩ => fixed a ξ.val j hx hj⟩
      have mr := (Ss.rows a ha).moves g hg ξ
      rw [fix] at mr
      have checkL := literalCheck_exact R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
        (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed l
      have hr := singleRow_exact R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ S₀ a ha ξ
      exact PortableSlice.pairName_move R M (Y.orbit R M).topCondition ((Y.orbit R M).topFixed g hg)
        (check_moves R M checkL (Y.orbit R M).topCondition ((Y.orbit R M).topFixed g hg))
        (rowName_move R M hr hr mr (Y.orbit R M).topCondition ((Y.orbit R M).topFixed g hg))
    have localMove (p v : A) (hp : R (pair R M p v) T) :
        CondMove R M Y.action.Act g p p ∧
        Moves R M Y.action.Q Y.action.Act g z₀ v v := by
      obtain ⟨rfl,ξ,l,hm',_,rfl⟩ := (entries p v).1 hp
      exact ⟨(Y.orbit R M).topFixed g hg,move ξ l hm'⟩
    apply (moves_iff_steps R M Y.action.Q Y.action.Act g z₀ T T).2
    exact ⟨fun p v hp h => ⟨p,v,hp,h,(localMove p v h).1,(localMove p v h).2⟩,
      fun p v hp h => ⟨p,v,hp,h,(localMove p v h).1,(localMove p v h).2⟩⟩
  have hs : ClosedHS R M T Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀ := by
    apply closedHS_of_children R M
    · refine PortableSlice.localOK_of_rows R M (fun w hw => ?_) ⟨m,hm,moves⟩
      obtain ⟨ξ,l,_,_,rfl⟩ := (hT' _).1 hw
      exact ⟨z₀,(Y.orbit R M).topCondition,(join (ck l) (row a ha ξ)).val,rfl⟩
    · rintro v ⟨p,_,hp⟩
      obtain ⟨_,ξ,l,_,_,rfl⟩ := (entries p v).1 hp
      exact (PortableSlice.native_iff_closedHS R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act _).1
        (join (ck l) (row a ha ξ)).property
  exact ⟨⟨T,(PortableSlice.native_iff_closedHS R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act T).2 hs⟩,entries⟩

#print axioms ExactSystem.numbered_fixed_row_name
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
