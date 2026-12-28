import StarRoutes

open SimpleGraph Set
open scoped Classical Sym2
namespace ThreeStarFactorization
noncomputable section

abbrev Demand := {d : Row × Point // d.2 ∉ centres d.1}
abbrev Edge := {e : Sym2 Point // ¬ e.IsDiag}

def IsShort (e : Sym2 Point) : Prop := ∃ r : Row, ∀ x ∈ e, x ∈ centres r
abbrev LongEdge := {e : Edge // ¬ IsShort e.val}
abbrev ShortEdge := {e : Edge // IsShort e.val}

theorem short_pair_iff (x y : Point) : IsShort s(x,y) ↔ ∃ r : Row, x ∈ centres r ∧ y ∈ centres r := by
  simp [IsShort,Sym2.mem_iff]

def rowCode : Row ↪ ℕ := (nonempty_embedding_nat Row).some

def chooseCentre (r s : Row) (h : r≠s) (b : Away s r) : Away r s :=
  (awayBool r s h).symm
    (if rowCode r < rowCode s then awayBool s r h.symm b else !(awayBool s r h.symm b))

/-- The two-bit matching table: exactly one of the two possible orientations
of an away-to-away edge is assigned by the four-demand table. -/
theorem table_xor {r s : Row} (h : r≠s) (a : Away r s) (b : Away s r) :
    chooseCentre r s h b = a ↔ chooseCentre s r h.symm a ≠ b := by
  have hn : rowCode r ≠ rowCode s := rowCode.injective.ne h
  constructor <;> intro hh
  · intro hh'
    have he := congrArg (awayBool r s h) hh
    have he' := congrArg (awayBool s r h.symm) hh'
    simp only [chooseCentre,Equiv.apply_symm_apply] at he he'
    rcases lt_or_gt_of_ne hn with hl|hl
    · simp [hl,not_lt_of_gt hl] at he he'
      cases ha : awayBool r s h a <;> cases hb : awayBool s r h.symm b <;> simp_all
    · simp [hl,not_lt_of_gt hl] at he he'
      cases ha : awayBool r s h a <;> cases hb : awayBool s r h.symm b <;> simp_all
  · apply (awayBool r s h).injective
    by_contra hn'
    apply hh
    apply (awayBool s r h.symm).injective
    simp only [chooseCentre,Equiv.apply_symm_apply] at hn' ⊢
    rcases lt_or_gt_of_ne hn with hl|hl
    · simp [hl,not_lt_of_gt hl] at hn' ⊢
      cases ha : awayBool r s h a <;> cases hb : awayBool s r h.symm b <;> simp_all
    · simp [hl,not_lt_of_gt hl] at hn' ⊢
      cases ha : awayBool r s h a <;> cases hb : awayBool s r h.symm b <;> simp_all

def lastRow (d : Demand) : Row := nextRow d.val.2 (.inr d.val.1)

theorem last_ne (d : Demand) : d.val.1 ≠ lastRow d := by
  have h := nextRow_spec (x:=d.val.2) (v:=.inr d.val.1) (by simp)
  intro he; exact d.property (he.symm ▸ h.2)

def leafAway (d : Demand) : Away (lastRow d) d.val.1 where
  val := d.val.2
  property := by
    have h := nextRow_spec (x:=d.val.2) (v:=.inr d.val.1) (by simp)
    have hstep := toward_step (u := .inl d.val.2) (v:=.inr d.val.1) (by simp)
    change _ ∈ centres (lastRow d) ∧ _
    refine ⟨h.2,?_⟩
    intro he
    have hstep' := toward_step (Sum.inr_injective.ne (last_ne d).symm)
    rw [(port_spec (last_ne d).symm).1,←he] at hstep'
    have hother := hstep'.2
    change T.dist (.inl d.val.2) (.inr d.val.1)+1 = T.dist (.inr (lastRow d)) (.inr d.val.1) at hother
    have hh := hstep.2
    rw [h.1] at hh
    change T.dist (.inr (lastRow d)) (.inr d.val.1)+1 = T.dist (.inl d.val.2) (.inr d.val.1) at hh
    omega

def centre (d : Demand) : Point := (chooseCentre d.val.1 (lastRow d) (last_ne d) (leafAway d)).val

theorem centre_mem (d : Demand) : centre d ∈ centres d.val.1 :=
  (chooseCentre _ _ (last_ne d) (leafAway d)).property.1

theorem centre_ne_port (d : Demand) : centre d ≠ port d.val.1 (lastRow d) :=
  (chooseCentre _ _ (last_ne d) (leafAway d)).property.2

theorem centre_ne_leaf (d : Demand) : centre d ≠ d.val.2 :=
  fun h => d.property (h ▸ centre_mem d)

theorem centre_route (d : Demand) :
    (∀ q : Row, ¬(centre d ∈ centres q ∧ d.val.2 ∈ centres q)) ∧
    nextRow (centre d) (.inl d.val.2) = d.val.1 ∧
    nextRow d.val.2 (.inl (centre d)) = lastRow d :=
  (two_away_route (last_ne d) (chooseCentre _ _ (last_ne d) (leafAway d)) (leafAway d)).2

def A0 (d : Demand) : LongEdge :=
  ⟨⟨s(centre d,d.val.2),Sym2.mk_isDiag_iff.not.mpr (centre_ne_leaf d)⟩,
   by rw [short_pair_iff]; rintro ⟨q,hq⟩; exact (centre_route d).1 q hq⟩

theorem A0_val (d : Demand) : (A0 d).val.val = s(centre d,d.val.2) := rfl

/-- The demand whose exterior point lies in the other row's away set. -/
def mkDemand (r s : Row) (h : r≠s) (b : Away s r) : Demand :=
  ⟨(r,b.val),away_not_in_other h.symm b⟩

theorem mkDemand_last (r s : Row) (h : r≠s) (b : Away s r) : lastRow (mkDemand r s h b) = s := by
  have h' := away_step (Sum.inr_injective.ne h.symm) (row_point_adj _ _ |>.mpr b.property.1)
    (by rw [(port_spec h.symm).1]; exact Sum.inl_injective.ne b.property.2)
  unfold lastRow nextRow
  change Sum.elim (fun _ => ([],0,0)) id (toward (.inl b.val) (.inr r)) = s
  rw [h'.2.1]
  rfl

theorem centre_eq_of_last (d : Demand) (r s : Row) (hr : d.val.1 = r) (hs : lastRow d = s)
    (h : r ≠ s) (b : Away s r) (hb : d.val.2 = b.val) :
    centre d = (chooseCentre r s h b).val := by
  subst r
  subst s
  have he : leafAway d = b := Subtype.ext hb
  unfold centre
  rw [he]

theorem mkDemand_centre (r s : Row) (h : r≠s) (b : Away s r) :
    centre (mkDemand r s h b) = (chooseCentre r s h b).val := by
  exact centre_eq_of_last _ _ _ rfl (mkDemand_last r s h b) h b rfl

/-- The A0 matching is injective: same orientation has the same row;
reversed orientations contradict the exact four-entry table. -/
theorem A0_injective : Function.Injective A0 := by
  intro d e h
  have he := congrArg (fun z : LongEdge => z.val.val) h
  rw [A0_val,A0_val] at he
  rcases Sym2.eq_iff.mp he with ⟨hc,hx⟩ | ⟨hc,hx⟩
  · have hr : d.val.1=e.val.1 := by
      rw [← (centre_route d).2.1,hc,hx,(centre_route e).2.1]
    exact Subtype.ext (Prod.ext hr hx)
  · have hr : d.val.1=lastRow e := by rw [← (centre_route d).2.1,hc,hx,(centre_route e).2.2]
    have hs : e.val.1=lastRow d := by rw [← (centre_route e).2.1,←hx,←hc,(centre_route d).2.2]
    let r := d.val.1
    let s := e.val.1
    have hne : r≠s := (last_ne d).trans_eq hs.symm
    have ha : d.val.2 ∈ centres s ∧ d.val.2 ≠ port s r := by
      have hh := (leafAway d).property
      change d.val.2 ∈ centres (lastRow d) ∧ d.val.2 ≠ port (lastRow d) d.val.1 at hh
      rwa [← hs] at hh
    have hb : e.val.2 ∈ centres r ∧ e.val.2 ≠ port r s := by
      have hh := (leafAway e).property
      change e.val.2 ∈ centres (lastRow e) ∧ e.val.2 ≠ port (lastRow e) e.val.1 at hh
      rwa [← hr] at hh
    let a : Away r s := ⟨e.val.2,hb⟩
    let b : Away s r := ⟨d.val.2,ha⟩
    have hD : mkDemand r s hne b = d := rfl
    have hE : mkDemand s r hne.symm a = e := rfl
    have htab1 : chooseCentre r s hne b = a := by
      apply Subtype.ext
      rw [← mkDemand_centre,hD]
      exact hc
    have htab2 : chooseCentre s r hne.symm a = b := by
      apply Subtype.ext
      rw [← mkDemand_centre,hE]
      exact hx.symm
    exact ((table_xor hne a b).mp htab1 htab2).elim

/-- Every long unordered point pair has a unique pair of away endpoints. -/
theorem long_converse (x y : Point) (hne : x≠y)
    (hl : ∀ r : Row, ¬(x ∈ centres r ∧ y ∈ centres r)) :
    ∃ (r s : Row) (_h : r≠s) (a : Away r s) (b : Away s r), a.val=x ∧ b.val=y := by
  let r := nextRow x (.inl y)
  let s := nextRow y (.inl x)
  have hx := nextRow_spec (Sum.inl_injective.ne hne)
  have hy := nextRow_spec (Sum.inl_injective.ne hne.symm)
  have hrs : r≠s := by
    intro he; exact hl r ⟨hx.2,he.symm ▸ hy.2⟩
  have hdx := (toward_step (Sum.inl_injective.ne hne)).2
  have hdy := (toward_step (Sum.inl_injective.ne hne.symm)).2
  rw [hx.1] at hdx
  rw [hy.1] at hdy
  change T.dist (.inr r) (.inl y) + 1 = T.dist (.inl x) (.inl y) at hdx
  change T.dist (.inr s) (.inl x) + 1 = T.dist (.inl y) (.inl x) at hdy
  have hyaway : (Sum.inl y : Vertex) ≠ toward (.inr s) (.inl x) := by
    intro he
    have hc := (toward_step (u:=.inr s) (v:=.inl x) (by simp)).2
    rw [← he] at hc; omega
  have hxaway : (Sum.inl x : Vertex) ≠ toward (.inr r) (.inl y) := by
    intro he
    have hc := (toward_step (u:=.inr r) (v:=.inl y) (by simp)).2
    rw [← he] at hc; omega
  have hxr := away_step (u:=.inr s) (v:=.inl x) (w:=.inl y) (by simp) (row_point_adj _ _ |>.mpr hy.2) hyaway
  have hyr := away_step (u:=.inr r) (v:=.inl y) (w:=.inl x) (by simp) (row_point_adj _ _ |>.mpr hx.2) hxaway
  have hxstep := (toward_step (u:=.inl x) (v:=.inr s) (by simp)).2
  rw [← hxr.2.2,hx.1] at hxstep
  change T.dist (.inr r) (.inr s) + 1 = T.dist (.inl x) (.inr s) at hxstep
  have hystep := (toward_step (u:=.inl y) (v:=.inr r) (by simp)).2
  rw [← hyr.2.2,hy.1] at hystep
  change T.dist (.inr s) (.inr r) + 1 = T.dist (.inl y) (.inr r) at hystep
  have hxa : x ≠ port r s := by
    intro he
    have hs := (toward_step (Sum.inr_injective.ne hrs)).2
    rw [(port_spec hrs).1,←he] at hs
    change T.dist (.inl x) (.inr s)+1 = T.dist (.inr r) (.inr s) at hs
    omega
  have hya : y ≠ port s r := by
    intro he
    have hs := (toward_step (Sum.inr_injective.ne hrs.symm)).2
    rw [(port_spec hrs.symm).1,←he] at hs
    change T.dist (.inl y) (.inr r)+1 = T.dist (.inr s) (.inr r) at hs
    omega
  exact ⟨r,s,hrs,⟨x,hx.2,hxa⟩,⟨y,hy.2,hya⟩,rfl,rfl⟩

theorem A0_surjective : Function.Surjective A0 := by
  rintro ⟨⟨e,hne⟩,hl⟩
  induction e using Sym2.ind with
  | _ x y =>
      have hxy := Sym2.mk_isDiag_iff.not.mp hne
      have hlong : ∀ r : Row, ¬(x ∈ centres r ∧ y ∈ centres r) := by
        intro r h; exact hl ((short_pair_iff _ _).mpr ⟨r,h⟩)
      obtain ⟨r,s,h,a,b,ha,hb⟩ := long_converse x y hxy hlong
      by_cases ht : chooseCentre r s h b = a
      · refine ⟨mkDemand r s h b,Subtype.ext (Subtype.ext ?_)⟩
        rw [A0_val,mkDemand_centre,ht,ha]
        exact congrArg (Sym2.mk x) hb
      · have ht' : chooseCentre s r h.symm a = b := by
          by_contra hh; exact ht ((table_xor h a b).mpr hh)
        refine ⟨mkDemand s r h.symm a,Subtype.ext (Subtype.ext ?_)⟩
        rw [A0_val,mkDemand_centre,ht',hb]
        exact (congrArg (Sym2.mk y) ha).trans Sym2.eq_swap

def A0equiv : Demand ≃ LongEdge := Equiv.ofBijective A0 ⟨A0_injective,A0_surjective⟩

#print axioms A0_injective
#print axioms A0_surjective
end
end ThreeStarFactorization
