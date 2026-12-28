import OrdinaryLocalSemantics

/-!
The full premise of Iovino--Tall §10 (1), over every countable
model of the fragment-theory and every elementary extension.
The local formula is the transposed predicate P.
-/
namespace LocalStability
open Set Function Filter
open scoped Topology
noncomputable section

def Form.freeX : Form → Finset ℕ
  | .P i _ | .B _ i | .W i => {i}
  | .one | .I _ _ | .U _ => ∅
  | .scale _ f | .supY _ f => f.freeX
  | .supX i f => f.freeX.erase i
  | .add f g => f.freeX ∪ g.freeX
  | .max f g => f.freeX ∪ g.freeX
  | .min f g => f.freeX ∪ g.freeX

def Form.freeY : Form → Finset ℕ
  | .P _ j | .I _ j | .U j => {j}
  | .one | .B _ _ | .W _ => ∅
  | .scale _ f | .supX _ f => f.freeY
  | .supY j f => f.freeY.erase j
  | .add f g => f.freeY ∪ g.freeY
  | .max f g => f.freeY ∪ g.freeY
  | .min f g => f.freeY ∪ g.freeY

def Sentence (f : Form) : Prop := f.freeX=∅ ∧ f.freeY=∅

/-- Equality of the values of every closed formula of the countable fragment. -/
def SameTheory (S T : RVModel) : Prop :=
  ∀ f : Form, Sentence f → ∀ (u : ℕ→S.X) (v : ℕ→S.Y)
    (u' : ℕ→T.X) (v' : ℕ→T.Y), eval S u v f=eval T u' v' f


/-- Formula evaluation depends only on the actual free variables. -/
theorem eval_free_congr (S : RVModel) (f : Form) :
    ∀ (u u' : ℕ→S.X) (v v' : ℕ→S.Y),
      (∀ i∈f.freeX, u i=u' i) → (∀ j∈f.freeY, v j=v' j) →
      eval S u v f=eval S u' v' f := by
  classical
  induction f with
  | one => intros; rfl
  | P i j =>
    intro u u' v v' hu hv
    simp only [eval,hu i (by simp [Form.freeX]),hv j (by simp [Form.freeY])]
  | I c j =>
    intro u u' v v' hu hv
    simp only [eval,hv j (by simp [Form.freeY])]
  | B c i =>
    intro u u' v v' hu hv
    simp only [eval,hu i (by simp [Form.freeX])]
  | U j =>
    intro u u' v v' hu hv
    simp only [eval,hv j (by simp [Form.freeY])]
  | W i =>
    intro u u' v v' hu hv
    simp only [eval,hu i (by simp [Form.freeX])]
  | scale q f ih =>
    intro u u' v v' hu hv
    simp only [eval,ih u u' v v' hu hv]
  | add f g ihf ihg
  | min f g ihf ihg
  | max f g ihf ihg =>
    intro u u' v v' hu hv
    have hf := ihf u u' v v' (fun i hi => hu i (Finset.mem_union_left _ hi))
      (fun j hj => hv j (Finset.mem_union_left _ hj))
    have hg := ihg u u' v v' (fun i hi => hu i (Finset.mem_union_right _ hi))
      (fun j hj => hv j (Finset.mem_union_right _ hj))
    simp only [eval,hf,hg]
  | supX i f ih =>
    intro u u' v v' hu hv
    simp only [eval]
    congr 1
    congr 1
    funext a
    apply ih _ _ _ _ ?_ hv
    intro j hj
    by_cases he : j=i
    · subst j; simp
    · rw [Function.update_of_ne he,Function.update_of_ne he]
      exact hu j (Finset.mem_erase.2 ⟨he,hj⟩)
  | supY j f ih =>
    intro u u' v v' hu hv
    simp only [eval]
    congr 1
    congr 1
    funext b
    apply ih _ _ _ _ hu ?_
    intro i hi
    by_cases he : i=j
    · subst i; simp
    · rw [Function.update_of_ne he,Function.update_of_ne he]
      exact hv i (Finset.mem_erase.2 ⟨he,hi⟩)

theorem SameTheory.refl (S : RVModel) : SameTheory S S := by
  intro f hf u v u' v'
  apply eval_free_congr S f _ _ _ _
  · simp [hf.1]
  · simp [hf.2]

def signSent (c : Column) : Form := .supY 0 (neg (ab (.I c 0)))
def coverSent : Form := .supY 0 (neg (.U 0))
def existsSent (c : Column) : Form := .supY 0 (.I c 0)
def compatSent (c : Column) : Form :=
  .supX 0 (.supY 0 (.min (.I c 0) (ab (.add (.P 0 0) (neg (.B c 0))))))

lemma signSent_closed (c : Column) : Sentence (signSent c) := by
  simp [Sentence,signSent,neg,ab,Form.freeX,Form.freeY]
lemma coverSent_closed : Sentence coverSent := by
  simp [Sentence,coverSent,neg,Form.freeX,Form.freeY]
lemma existsSent_closed (c : Column) : Sentence (existsSent c) := by
  simp [Sentence,existsSent,Form.freeX,Form.freeY]
lemma compatSent_closed (c : Column) : Sentence (compatSent c) := by
  simp [Sentence,compatSent,neg,ab,Form.freeX,Form.freeY]

lemma signSent_eval (S : RVModel) (u : ℕ→S.X) (v : ℕ→S.Y) (c : Column) :
    eval S u v (signSent c)=sSup (range fun b : S.Y => -|S.I c b|) := by
  simp only [signSent,eval,eval_neg,eval_ab,Function.update_self]
lemma coverSent_eval (S : RVModel) (u : ℕ→S.X) (v : ℕ→S.Y) :
    eval S u v coverSent=sSup (range fun b : S.Y => -Uval S b) := by
  simp only [coverSent,eval,eval_neg,Function.update_self]
lemma existsSent_eval (S : RVModel) (u : ℕ→S.X) (v : ℕ→S.Y) (c : Column) :
    eval S u v (existsSent c)=sSup (range fun b : S.Y => S.I c b) := by
  simp only [existsSent,eval,Function.update_self]
lemma compatSent_eval (S : RVModel) (u : ℕ→S.X) (v : ℕ→S.Y) (c : Column) :
    eval S u v (compatSent c)=
      sSup (range fun a : S.X => sSup (range fun b : S.Y =>
        min (S.I c b) |S.P a b-S.B c a|)) := by
  simp only [compatSent,eval,eval_ab,eval_neg,Function.update_self,sub_eq_add_neg]

/-- Numerical evaluations of the four actual closed formulas. -/
structure LabelSentences (S : RVModel) : Prop where
  signed : ∀ c, sSup (range fun b : S.Y => -|S.I c b|) = -1
  covered : sSup (range fun b : S.Y => -Uval S b) = -1
  existsLabel : ∀ c, sSup (range fun b : S.Y => S.I c b) = 1
  compatibility : ∀ c,
    sSup (range fun a : S.X => sSup (range fun b : S.Y =>
      min (S.I c b) |S.P a b-S.B c a|)) = 0

private lemma pure_compat (c : Column) (a : Points false) :
    sSup (range fun b : Column =>
      min (Base.I c b) |Base.P a b-Base.B c a|) = 0 := by
  classical
  have hle : ∀ b : Column, min (Base.I c b) |Base.P a b-Base.B c a|≤0 := by
    intro b
    by_cases he : c=b
    · subst b
      change min (sign (decide (c=c))) |sign (bit (ordinary a.val) c)-sign (bit (ordinary a.val) c)|≤0
      simp [sign]
    · apply (min_le_left _ _).trans
      change sign (decide (c=b))≤0
      simp [he,sign]
  apply le_antisymm (csSup_le (range_nonempty _) (by rintro _ ⟨b,rfl⟩; exact hle b))
  have hh := le_csSup (⟨0,by rintro _ ⟨b,rfl⟩; exact hle b⟩ :
      BddAbove (range fun b : Column => min (Base.I c b) |Base.P a b-Base.B c a|))
    (mem_range_self c)
  simpa [pureModel,sign] using hh

theorem pureLabelSentences : LabelSentences Base := by
  classical
  constructor
  · intro c; simp [sign_abs]
  · simp [pure_U]
  · intro c
    apply le_antisymm (csSup_le (range_nonempty _) (by rintro _ ⟨b,rfl⟩; exact (Base.iBound c b).2))
    have hbb : BddAbove (range fun b => Base.I c b) :=
      ⟨1,by rintro _ ⟨b,rfl⟩; exact (Base.iBound c b).2⟩
    simpa [pureModel,sign] using le_csSup hbb (mem_range_self c)
  · intro c; simp [pure_compat]

private def pointAssign (S : RVModel) : ℕ→S.X := fun _ => Classical.choice inferInstance
private def colAssign (S : RVModel) : ℕ→S.Y := fun _ => Classical.choice inferInstance

theorem LabelSentences.of_theory {S : RVModel} (h : SameTheory Base S) : LabelSentences S := by
  have hF : ∀ f, Sentence f → eval Base (pointAssign Base) (colAssign Base) f =
        eval S (pointAssign S) (colAssign S) f := fun f hf => h f hf _ _ _ _
  constructor
  · intro c
    have hh := (hF _ (signSent_closed c)).symm
    rw [signSent_eval,signSent_eval,pureLabelSentences.signed] at hh
    exact hh
  · have hh := (hF _ coverSent_closed).symm
    rw [coverSent_eval,coverSent_eval,pureLabelSentences.covered] at hh
    exact hh
  · intro c
    have hh := (hF _ (existsSent_closed c)).symm
    rw [existsSent_eval,existsSent_eval,pureLabelSentences.existsLabel] at hh
    exact hh
  · intro c
    have hh := (hF _ (compatSent_closed c)).symm
    rw [compatSent_eval,compatSent_eval,pureLabelSentences.compatibility] at hh
    exact hh

theorem LabelSentences.of_elementary {S T : RVModel} {e : Embedding S T}
    (h : LabelSentences S) (he : Elementary e) : LabelSentences T := by
  have hF := fun f => (he (pointAssign S) (colAssign S) f).symm
  constructor
  · intro c
    have hh := hF (signSent c)
    rw [signSent_eval,signSent_eval,h.signed] at hh
    exact hh
  · have hh := hF coverSent
    rw [coverSent_eval,coverSent_eval,h.covered] at hh
    exact hh
  · intro c
    have hh := hF (existsSent c)
    rw [existsSent_eval,existsSent_eval,h.existsLabel] at hh
    exact hh
  · intro c
    have hh := hF (compatSent c)
    rw [compatSent_eval,compatSent_eval,h.compatibility] at hh
    exact hh

lemma LabelSentences.sign {S : RVModel} (h : LabelSentences S) (c : Column) (b : S.Y) :
    S.I c b=1 ∨ S.I c b= -1 := by
  have hu : BddAbove (range fun b : S.Y => -|S.I c b|) :=
    ⟨0,by rintro _ ⟨b,rfl⟩; linarith [abs_nonneg (S.I c b)]⟩
  have hh := le_csSup hu (mem_range_self b)
  rw [h.signed] at hh
  have h' := abs_le.2 (S.iBound c b)
  have he : |S.I c b|=1 := by linarith
  by_cases hf : 0≤S.I c b
  · exact Or.inl (by rwa [abs_of_nonneg hf] at he)
  · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge hf)] at he; linarith)

private lemma U_bound (S : RVModel) (b : S.Y) : -1≤Uval S b ∧ Uval S b≤1 := by
  have hbb : BddAbove (range fun c => S.I c b) :=
    ⟨1,by rintro _ ⟨c,rfl⟩; exact (S.iBound c b).2⟩
  obtain ⟨c⟩ := (inferInstance : Nonempty Column)
  exact ⟨(S.iBound c b).1.trans (le_csSup hbb (mem_range_self c)),
    csSup_le (range_nonempty _) (by rintro _ ⟨d,rfl⟩; exact (S.iBound d b).2)⟩

lemma LabelSentences.all_labeled {S : RVModel} (h : LabelSentences S) (b : S.Y) :
    ∃ c, S.I c b=1 := by
  have hh := le_csSup (⟨1,by rintro _ ⟨b,rfl⟩; linarith [(U_bound S b).1]⟩ :
      BddAbove (range fun b : S.Y => -Uval S b)) (mem_range_self b)
  rw [h.covered] at hh
  have hu : Uval S b=1 := by linarith [(U_bound S b).2]
  by_contra hn
  push Not at hn
  have he : ∀ c, S.I c b= -1 := fun c => (h.sign c b).resolve_left (hn c)
  unfold Uval at hu
  simp [he] at hu
  norm_num at hu

lemma LabelSentences.all_labels_present {S : RVModel} (h : LabelSentences S) (c : Column) :
    ∃ b, S.I c b=1 := by
  by_contra hn
  push Not at hn
  have he : ∀ b, S.I c b= -1 := fun b => (h.sign c b).resolve_left (hn b)
  have hh := h.existsLabel c
  simp [he] at hh
  norm_num at hh

lemma LabelSentences.compat {S : RVModel} (h : LabelSentences S) (c : Column) (a : S.X)
    (b : S.Y) (hb : S.I c b=1) : S.P a b=S.B c a := by
  let g := fun a : S.X => sSup (range fun b : S.Y => min (S.I c b) |S.P a b-S.B c a|)
  have hinner : ∀ a, BddAbove (range fun b : S.Y => min (S.I c b) |S.P a b-S.B c a|) :=
    fun a => ⟨1,by rintro _ ⟨b,rfl⟩; exact (min_le_left _ _).trans (S.iBound c b).2⟩
  have hg : BddAbove (range g) := ⟨1,by
    rintro _ ⟨a,rfl⟩
    exact csSup_le (range_nonempty _) (by rintro _ ⟨b,rfl⟩; exact (min_le_left _ _).trans (S.iBound c b).2)⟩
  have hi := le_csSup (hinner a) (mem_range_self b)
  have ho := le_csSup hg (mem_range_self a)
  have hs : sSup (range g)=0 := h.compatibility c
  have hm : min (S.I c b) |S.P a b-S.B c a|≤0 := hi.trans (ho.trans hs.le)
  rw [hb,min_le_iff] at hm
  have hz : |S.P a b-S.B c a|≤0 := hm.resolve_left (by norm_num)
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hz (abs_nonneg _)))

def RealizedRows (S : RVModel) : Set (S.X→ℝ) :=
  {p | ∃ (T : RVModel) (e : Embedding S T), Elementary e ∧ ∃ b : T.Y,
    ∀ a : S.X, p a=T.P (e.x a) b}
def RealizedColumns (S : RVModel) : Set (S.Y→ℝ) :=
  {q | ∃ (T : RVModel) (e : Embedding S T), Elementary e ∧ ∃ a : T.X,
    ∀ b : S.Y, q b=T.P a (e.y b)}

def identityEmbedding (S : RVModel) : Embedding S S := ⟨id,id,injective_id,injective_id⟩
lemma identityElementary (S : RVModel) : Elementary (identityEmbedding S) := by
  intro u v f; rfl

def columnType (S : RVModel) (a : S.X) : RealizedColumns S :=
  ⟨fun b => S.P a b,⟨S,identityEmbedding S,identityElementary S,a,fun _ => rfl⟩⟩

/-- A stronger conclusion than mere continuous definability: every realized
row type is already a row, and the induced evaluation on the realized
dual types is continuous in the source's pointwise topology. -/
theorem every_row_single_instance {S : RVModel} (h : SameTheory Base S) :
    ∀ p∈RealizedRows S, ∃ b : S.Y, (∀ a, p a=S.P a b) ∧
      Continuous (fun q : RealizedColumns S => q.val b) ∧
        (∀ a, (columnType S a).val b=p a) := by
  intro p hp
  obtain ⟨T,e,he,b,hb⟩ := hp
  have hS := LabelSentences.of_theory h
  have hT := hS.of_elementary he
  obtain ⟨c,hc⟩ := hT.all_labeled b
  obtain ⟨d,hd⟩ := hS.all_labels_present c
  have hrow : ∀ a, p a=S.P a d := by
    intro a
    have hat : T.B c (e.x a)=S.B c a :=
      (he (fun _ => a) (colAssign S) (.B c 0)).symm
    rw [hb,hT.compat c _ _ hc,hat,hS.compat c _ _ hd]
  exact ⟨d,hrow,(continuous_apply d).comp continuous_subtype_val,
    fun a => (hrow a).symm⟩

#print axioms every_row_single_instance
end
end LocalStability
