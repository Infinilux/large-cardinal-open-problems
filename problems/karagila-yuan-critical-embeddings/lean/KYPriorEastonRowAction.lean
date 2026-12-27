import KYPriorEastonFamilyAdmission
import KYPriorEastonMerge

set_option maxHeartbeats 900000
set_option Elab.async false

/-! Exact literal row action and syntactic supported-choice obstruction.
The group carrier/instance may be any realization of the admitted
literal sparse-row pool and its verified condition-image relation. -/
namespace KYGroundModel.PriorEastonRowAction

open KYForcingNames KYForcingNames.Atomic GroundDischarge GroundHS
open PriorEastonConditions PriorEastonForcingCodes PriorEastonAtomicRows
open PriorEastonAction PriorEastonTransposition PriorEastonOpposingBits
open PriorEastonRows (Rows RowValue)
open PriorEastonSupport (FixesBelow)
open PriorEastonAssembly (zero one bits StageData)
open CriticalSentenceParts (GraphFunction)
open UniformSupportChoice.ActualNameBridge (kpairName smul_kpairName)
open scoped Classical
noncomputable section
universe u v
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val

def asGround (p : ℙ) : T := ⟨code p,C.transitive (code_mem p) Q.property⟩

include M in
theorem writes_iff_image {g p q A W L B R K a n i j α b : T}
    (hL : GraphFunction L.val A.val K.val)
    (hRows : Rows C g A W L (zero C M))
    (hP : Condition C p A W L B R) (img : Image C g (zero C M) p q)
    (ha : a.val∈A.val) (hn : n.val∈W.val) (hLα : ZFSet.pair a.val α.val∈L.val)
    (hi : i.val∈α.val) (hj : j.val∈α.val) (hr : RowValue C g (zero C M) a n i j) (d : T) :
    tuple a.val n.val j.val d.val b.val∈q.val ↔ tuple a.val n.val i.val d.val b.val∈p.val := by
  constructor
  · intro hq
    obtain ⟨x,hx,a',n',i',j',d',b',hx',hy',hr'⟩ := (img (entry C M a n j d b)).mp hq
    obtain ⟨ha',hn',hj',hd',hb'⟩ := tuple_inj C hy'
    subst a'; subst n'; subst j'; subst d'; subst b'
    obtain ⟨_,_,_,α',hl,hBound,_⟩ := legal_of_tuple C hP (hx' ▸ hx)
    have hα' : α'=α := Subtype.ext (hL.single _ _ _ hl hLα)
    have hii' := (hRows.permutation a ha n hn α hLα).injective j hj i hi i'
      (hα' ▸ hBound) ⟨hr,hr'⟩
    exact hii'.symm ▸ hx' ▸ hx
  · intro hp
    exact (img (entry C M a n j d b)).mpr
      ⟨entry C M a n i d b,hp,a,n,i,j,d,b,rfl,rfl,hr⟩

variable {G : Type v} [Group G] [MulAction G (Typed Q.val)]

/-- Match the actual typed action to the literal prior-ground row code.
No stronger compatibility or equivariance property is an input. -/
structure LiteralAction (G : Type v) [Group G] [MulAction G (Typed Q.val)]
    (A W L R : T) where
  codeOf : G → T
  legal : ∀ g, Condition C (codeOf g) A W L (bits C M) R
  rows : ∀ g, Rows C (codeOf g) A W L (zero C M)
  all_codes : ∀ g : T, Condition C g A W L (bits C M) R →
    Rows C g A W L (zero C M) → ∃ x, codeOf x=g
  image : ∀ g (p : ℙ), Image C (codeOf g) (zero C M) (asGround C p) (asGround C (g • p))

variable {A W L R K : GroundType C}

theorem literal_action_order
    (S : LiteralAction C M G (Q:=Q) A W L R)
    (hL : GraphFunction L.val A.val K.val)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A W L (bits C M) R)
    (g : G) (p q : ℙ) :
    g • p ≤ g • q ↔ p ≤ q :=
  image_order_iff C M hL (S.legal g) (S.rows g) ((pool (asGround C q)).mp (code_mem q)) ((pool (asGround C p)).mp (code_mem p))
    (S.image g q) (S.image g p)

theorem smul_literal_rowName
    (S : LiteralAction C M G (Q:=Q) A W L R)
    (hL : GraphFunction L.val A.val K.val)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A W L (bits C M) R)
    (g : G) (top : ℙ) (htop : g • top=top)
    {a n i j α : T} (ha : a.val∈A.val) (hn : n.val∈W.val)
    (hLα : ZFSet.pair a.val α.val∈L.val) (hi : i.val∈α.val) (hj : j.val∈α.val)
    (hr : RowValue C (S.codeOf g) (zero C M) a n i j) :
    g • rowName C M top a n i α = rowName C M top a n j α := by
  have move (p : ℙ) (d : ZFSet.{u}) (hd : d∈α.val) :
      WritesBit C (g • p) a n j d (one C M) ↔ WritesBit C p a n i d (one C M) :=
    writes_iff_image C M hL (S.rows g) ((pool (asGround C p)).mp (code_mem p)) (S.image g p)
      ha hn hLα hi hj hr ⟨d,C.transitive hd α.property⟩
  apply Name.eq_iff_entries.mpr
  rw [Name.entries_smul]
  ext ⟨p,x⟩
  constructor
  · rintro ⟨⟨q,y⟩,h,he⟩
    obtain ⟨d,hd,hw,rfl⟩ := (rowName_entries C M).mp h
    have hqp : g • q=p := congrArg Prod.fst he
    have hx : g • Name.check top d=x := congrArg Prod.snd he
    exact (rowName_entries C M).mpr ⟨d,hd,hqp ▸ (move q d hd).mpr hw,
      hx.symm.trans (Name.smul_check g top htop d)⟩
  · intro h
    obtain ⟨d,hd,hw,rfl⟩ := (rowName_entries C M).mp h
    let q := g⁻¹ • p
    have hqp : g • q=p := smul_inv_smul g p
    have hw' := (move q d hd).mp (hqp.symm ▸ hw)
    exact ⟨(q,Name.check top d),(rowName_entries C M).mpr ⟨d,hd,hw',rfl⟩,
      Prod.ext hqp (Name.smul_check g top htop d)⟩

def choiceValue (top : ℙ) (f : Name ℙ) (p : ℙ) (a n i α : T) : Prop :=
  MemForce p (kpairName top (Name.check top n.val) (rowName C M top a n i α)) f

theorem smul_choiceValue
    (S : LiteralAction C M G (Q:=Q) A W L R)
    (hL : GraphFunction L.val A.val K.val)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A W L (bits C M) R)
    (g : G) (top : ℙ) (htop : g • top=top)
    {a n i j α : T} (ha : a.val∈A.val) (hn : n.val∈W.val)
    (hLα : ZFSet.pair a.val α.val∈L.val) (hi : i.val∈α.val) (hj : j.val∈α.val)
    (hr : RowValue C (S.codeOf g) (zero C M) a n i j) (f : Name ℙ) (p : ℙ)
    (h : choiceValue C M top f p a n i α) :
    choiceValue C M top (g • f) (g • p) a n j α := by
  have hm := (atomic_equivariant (literal_action_order C M S hL pool) g p
    (kpairName top (Name.check top n.val) (rowName C M top a n i α)) f).2.1.mpr h
  simpa only [choiceValue,smul_kpairName g top htop,Name.smul_check g top htop,
    smul_literal_rowName C M S hL pool g top htop ha hn hLα hi hj hr] using hm

theorem no_supported_row_choice
    (hΩ : W.val=KYFinalRank.ωSet) (hK : K.val.IsOrdinal) (stages : StageData C W K A L R)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A W L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A W L R)
    (top : ℙ) (hTop : ∀ p, p≤top) (fixedTop : ∀ g : G, g • top=top)
    (p : ℙ) (f : Name ℙ) (a α n : T)
    (ha : a.val∈A.val) (hLα : ZFSet.pair a.val α.val∈L.val) (hn : n.val∈W.val)
    (supported : ∀ g : G, FixesBelow C (S.codeOf g) n → g • f=f)
    (functional : ∀ q≤p, ∀ i j : T, i.val∈α.val → j.val∈α.val →
      choiceValue C M top f q a n i α → choiceValue C M top f q a n j α →
        EqForce q (rowName C M top a n i α) (rowName C M top a n j α))
    (decides : ∃ q≤p, ∃ i : T, i.val∈α.val ∧ choiceValue C M top f q a n i α) : False := by
  have merge : ExactCompatibleUnion C A W L (bits C M) R :=
    fun _ _ hp hq hCompat => PriorEastonFiniteJoin.merge_compatible C (M:=M) hΩ stages hp hq hCompat
  obtain ⟨q,hqp,i,hi,hselected⟩ := decides
  obtain ⟨j,d,g,q',r,hj,hnj,hd,hg,hgP,hgRows,hgFix,hq',img,hr,hrq,hrq',hfalse,htrue⟩ :=
    two_row_opposing_extension C M hΩ hK stages merge ((pool (asGround C q)).mp (code_mem q)) ha hLα hn hi
      (ZFSet.mem_wf.irrefl.irrefl _)
  obtain ⟨s,hs⟩ := S.all_codes g hgP hgRows
  have hfix := supported s (hs.symm ▸ hgFix)
  have hAction : asGround C (s • q)=q' := by
    exact image_unique C (hs ▸ S.image s q) img
  have hRow : RowValue C (S.codeOf s) (zero C M) a n i j := by
    rw [hs,hg,swapCode_rowValue C M hnj.symm]
    simp [swapVal]
  have hSwapped := smul_choiceValue C M S stages.graph pool s top (fixedTop s)
    ha hn hLα hi hj hRow f q hselected
  rw [hfix] at hSwapped
  obtain ⟨r',hr'⟩ := code_surjective ((pool r).mpr hr)
  have hz : r'≤q := by
    change code q⊆code r'
    rw [hr']
    exact hrq
  have ho : r'≤s • q := by
    change (asGround C (s • q)).val⊆code r'
    rw [hAction,hr']
    exact hrq'
  have hw₀ : WritesBit C r' a n i d.val (zero C M) := by
    unfold WritesBit
    rw [hr']
    exact hfalse
  have hw₁ : WritesBit C r' a n j d.val (one C M) := by
    unfold WritesBit
    rw [hr']
    exact htrue
  have hneg := not_eqForce_of_opposite_writes C M pool top hTop (p:=r') hd hw₀ hw₁
  exact hneg (functional r' (hz.trans hqp) i j hi hj (memForce_mono hz hselected) (memForce_mono ho hSwapped))

#print axioms smul_literal_rowName
#print axioms no_supported_row_choice

end
end KYGroundModel.PriorEastonRowAction
