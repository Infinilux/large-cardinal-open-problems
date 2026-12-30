import KYOriginalRudinKeisler
import KYOriginalSpectorOwned
import KYSyntacticLeastOwnedOrdinal
import KYSyntacticOwnedInjection

/-! Actual model-owned Rudin–Keisler operations. The least point of
each nonempty fiber uses the model's ordinal order, not external
well-foundedness or a choice principle inside it. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel ZFSyntax GroundHS GroundDischarge
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (K : A)
local notation "Ix" => Index R K
local notation "edge" => ordEdge R M

private theorem set_of_def (P : A → Prop) (h : Def R P) :
    (data R M K).SetOK (fun i => P i.val) :=
  ⟨sep R M K h,fun _ hb => ((mem_sep R M K h _).1 hb).1,
    fun i => (mem_sep R M K h i.val).trans (and_iff_right i.property)⟩

private theorem graph_of_def (B : A) (P : A → A → Prop)
    (h : Def R (fun z => ∃ i x, z=pair R M i x ∧ P i x))
    (hb : ∀ i x, R i K → P i x → R x B) :
    (data R M K).GraphOK (fun i x => P i.val x) := by
  obtain ⟨L,hL,rows⟩ := owned_graph_trace R M K B P h
  refine ⟨L,fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨i,x,hi,hx,he⟩ := rows z hz
    have ed : edge L i x := by
      change R (pair R M i x) L
      rw [← he]
      exact hz
    exact ⟨⟨i,hi⟩,x,he,((hL i x).1 ed).2.2⟩
  · rintro ⟨i,x,rfl,hx⟩
    exact (hL i.val x).2 ⟨i.property,hb _ _ i.property hx,hx⟩

private def leastFiberAt {n} (i j d f : Fin n) : Formula n :=
  (Formula.mem j d).and ((pairMemAt f j i).and
    (Axioms.all (Axioms.imp (.mem 0 j.succ)
      (.not ((Formula.mem 0 d.succ).and (pairMemAt f.succ 0 i.succ))))))

private theorem realize_leastFiberAt {n} (i j d f : Fin n) (ρ : Fin n → A) :
    realize R (leastFiberAt i j d f) ρ ↔
      R (ρ j) (ρ d) ∧ edge (ρ f) (ρ j) (ρ i) ∧
      ∀ t, R t (ρ j) → ¬ (R t (ρ d) ∧ edge (ρ f) t (ρ i)) := by
  simp only [leastFiberAt,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_pairMemAt_any R M]
  rfl

theorem rkCodec_of_owned (r : Ix → Ix) (f : A)
    (hf : ∀ i : Ix, ∀ j, edge f i.val j ↔ j=(r i).val)
    (hK : CodedOrdinal R K) :
    Spector.RKCodec (data R M K) r := by
  constructor
  · rintro P ⟨d,hd,rd⟩
    let φ : Formula 3 := .ex ((pairMemAt 3 1 0).and (.mem 0 2))
    have hp : Def R (fun i => ∃ j, edge f i j ∧ R j d) := by
      refine ⟨2,φ,![d,f],fun i => ?_⟩
      simp only [φ,realize,realize_pairMemAt_any R M]
      rfl
    have H := set_of_def R M K _ hp
    have he : (fun i : Ix => ∃ j, edge f i.val j ∧ R j d) = P ∘ r := by
      funext i
      apply propext
      exact ⟨fun ⟨j,hj,hjd⟩ => (rd (r i)).1 ((hf i j).1 hj ▸ hjd),
        fun h => ⟨(r i).val,(hf i _).2 rfl,(rd (r i)).2 h⟩⟩
    exact he ▸ H
  · rintro P ⟨g,hg⟩
    let φ : Formula 3 := .ex (.ex ((pairAt 2 1 0).and
      (.ex ((pairMemAt 5 2 0).and (pairMemAt 4 0 1)))))
    have hdef : Def R (fun z => ∃ i x, z=pair R M i x ∧
        ∃ j, edge f i j ∧ edge g j x) := by
      refine ⟨2,φ,![g,f],fun z => ?_⟩
      simp only [φ,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
      rfl
    have H := graph_of_def R M K (sUnion R M (sUnion R M g)) _ hdef
      (fun _ _ _ ⟨_,_,hx⟩ => second_mem_doubleUnion R M hx)
    have eq : (fun (i : Ix) x => ∃ j, edge f i.val j ∧ edge g j x) =
        fun i x => P (r i) x := by
      funext i x
      apply propext
      exact ⟨fun ⟨j,hj,hx⟩ => (graphCode_edges R M K hg (r i) x).1 ((hf i j).1 hj ▸ hx),
        fun h => ⟨_,(hf i _).2 rfl,(graphCode_edges R M K hg (r i) x).2 h⟩⟩
    exact eq ▸ H
  · rintro P ⟨d,hd,rd⟩
    let φ : Formula 3 := .ex ((Formula.mem 0 2).and (pairMemAt 3 0 1))
    have hdef : Def R (fun i => ∃ j, R j d ∧ edge f j i) := by
      refine ⟨2,φ,![d,f],fun i => ?_⟩
      simp only [φ,realize,realize_pairMemAt_any R M]
      rfl
    have H := set_of_def R M K _ hdef
    have eq : (fun i : Ix => ∃ j, R j d ∧ edge f j i.val) =
        fun i => ∃ j, P j ∧ r j=i := by
      funext i
      apply propext
      constructor
      · rintro ⟨j,hj,he⟩
        let j' : Ix := ⟨j,hd j hj⟩
        exact ⟨j',(rd j').1 hj,Subtype.ext ((hf j' i.val).1 he).symm⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨j.val,(rd j).2 hj,(hf j _).2 rfl⟩
    exact eq ▸ H
  · rintro P ⟨d,hd,rd⟩
    let B := fun i : Ix => ∃ j, P j ∧ r j=i
    let L := fun (i : Ix) (j : A) => R j d ∧ edge f j i.val ∧
      ∀ t, R t j → ¬ (R t d ∧ edge f t i.val)
    have inhabited (i : Ix) (hi : B i) : ∃! j, L i j := by
      have defn : Def R (fun j => R j d ∧ edge f j i.val) :=
        ⟨3,(Formula.mem 0 1).and (pairMemAt 3 0 2),![d,i.val,f],fun j => by
          simp only [realize,realize_pairMemAt_any R M]; rfl⟩
      obtain ⟨j,hj,rfl⟩ := hi
      have ex : ∃ a, R a d ∧ edge f a (r j).val := ⟨j.val,(rd j).2 hj,(hf j _).2 rfl⟩
      obtain ⟨a,ha,uni⟩ := unique_least_owned_ordinal R M defn
        (fun a ha => CodedOrdinal.member R M hK (hd a ha.1)) ex
      refine ⟨a,⟨ha.1.1,ha.1.2,ha.2⟩,?_⟩
      intro b hb
      exact uni b ⟨⟨hb.1,hb.2.1⟩,hb.2.2⟩
    have witness (i : Ix) (hi : B i) : ∃ j, L i j ∧ ∀ t, L i t → t=j := inhabited i hi
    let s (i : Ix) : Ix := if hi : B i then
      ⟨(witness i hi).choose,hd _ (witness i hi).choose_spec.1.1⟩ else i
    have hs (i : Ix) (hi : B i) : L i (s i).val := by
      simpa only [s,dite_eq_left hi] using (witness i hi).choose_spec.1
    have rel (i : Ix) (j : A) : L i j ↔ B i ∧ j=(s i).val := by
      constructor
      · intro h
        let j' : Ix := ⟨j,hd j h.1⟩
        have hi : B i := ⟨j',(rd j').1 h.1,Subtype.ext ((hf j' i.val).1 h.2.1).symm⟩
        exact ⟨hi,((witness i hi).choose_spec.2 j h).trans
          ((witness i hi).choose_spec.2 _ (hs i hi)).symm⟩
      · rintro ⟨hi,rfl⟩
        exact hs i hi
    refine ⟨s,fun i hi => ⟨(rd (s i)).1 (hs i hi).1,
      Subtype.ext ((hf (s i) i.val).1 (hs i hi).2.1).symm⟩,?_⟩
    rintro G ⟨g,hg⟩
    let φ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and
      (.ex ((leastFiberAt 2 0 4 5).and (pairMemAt 6 0 1)))))
    have hdef : Def R (fun z => ∃ i x, z=pair R M i x ∧
        ∃ j, (R j d ∧ edge f j i ∧ ∀ t, R t j → ¬ (R t d ∧ edge f t i)) ∧
          edge g j x) := by
      refine ⟨3,φ,![d,f,g],fun z => ?_⟩
      simp only [φ,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,
        realize_leastFiberAt R M]
      rfl
    have H := graph_of_def R M K (sUnion R M (sUnion R M g)) _ hdef
      (fun _ _ _ ⟨_,_,hx⟩ => second_mem_doubleUnion R M hx)
    have eq : (fun (i : Ix) x => ∃ j, L i j ∧ edge g j x) =
        fun i x => B i ∧ G (s i) x := by
      funext i x
      apply propext
      constructor
      · rintro ⟨j,hi,hx⟩
        obtain ⟨hI,rfl⟩ := (rel i j).1 hi
        exact ⟨hI,(graphCode_edges R M K hg (s i) x).1 hx⟩
      · rintro ⟨hi,hx⟩
        exact ⟨_,hs i hi,(graphCode_edges R M K hg (s i) x).2 hx⟩
    exact eq ▸ H

theorem theorem_2_7_owned (r : Ix → Ix) (f : A)
    (hf : ∀ i : Ix, ∀ j, edge f i.val j ↔ j=(r i).val)
    (hK : CodedOrdinal R K) {U₀ U₁ : A}
    (m₀ : SpectorUltrafilter R K U₀) (m₁ : SpectorUltrafilter R K U₁)
    (h : Spector.RKLaw (r:=r) (properOwnedMeasure R M K m₀) (properOwnedMeasure R M K m₁))
    (uc : UChoice (properOwnedMeasure R M K m₁)) :
    UChoice (properOwnedMeasure R M K m₀) :=
  Spector.choice_of_rk _ _ (rkCodec_of_owned R M K r f hf hK) h uc

#print axioms rkCodec_of_owned
#print axioms theorem_2_7_owned
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
