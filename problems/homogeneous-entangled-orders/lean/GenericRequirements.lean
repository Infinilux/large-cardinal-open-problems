import GenericMixing

noncomputable section
open Set Filter Function Topology TopologicalSpace
open scoped BigOperators Cardinal Ordinal Pointwise

namespace HomogeneousEntanglement

def consHomeo (n : ℕ) : K × Tup n ≃ₜ Tup (n+1) :=
  Continuous.homeoOfEquivCompactToT2 (f := Fin.consEquiv (fun _ => K)) (by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (continuous_fst : Continuous (Prod.fst : K × Tup n → K))
    · simpa using (show Continuous (fun p : K × Tup n => p.2 j) from (continuous_apply j).comp continuous_snd))

@[simp] theorem consHomeo_apply (n : ℕ) (x : K) (y : Tup n) :
    consHomeo n (x,y) = Fin.cons x y := rfl

structure Req where
  n : ℕ
  val : Set (Tup n)

def Req.OD (D : Req) : Prop := IsOpen D.val ∧ Dense D.val

def Req.section : Req → K → Req
  | ⟨0,D⟩, _ => ⟨0,D⟩
  | ⟨n+1,D⟩, x => ⟨n,(fun y : Tup n => Fin.cons x y) ⁻¹' D⟩

def Req.sections (D : Req) (l : List K) : Req := l.foldl Req.section D

theorem Req.section_residual (D : Req) (hD : D.OD) :
    {x : K | (D.section x).OD} ∈ residual K := by
  rcases D with ⟨n,D⟩
  cases n with
  | zero =>
    have he : {x : K | (Req.section ⟨0,D⟩ x).OD} = univ := by
      ext x
      change (Req.mk 0 D).OD ↔ True
      exact iff_true_intro hD
    rw [he]
    exact univ_mem
  | succ n =>
    let E := (consHomeo n) ⁻¹' D
    have ho : IsOpen E := (consHomeo n).continuous.isOpen_preimage _ hD.1
    have hd : Dense E := hD.2.preimage (consHomeo n).isOpenMap
    have he := residual_sections (D := E) ho hd
    exact he

theorem Req.sections_append (D : Req) (l l' : List K) :
    D.sections (l++l') = (D.sections l).sections l' := by simp [Req.sections,List.foldl_append]

/-- After processing a complete finite tuple, dense zero-ary section
means membership of the original tuple. -/
theorem Req.sections_mem (l : List K) (D : Req) (hn : D.n=l.length)
    (h : (D.sections l).OD) :
    (fun i : Fin D.n => l[i.val]'(by rw [←hn]; exact i.isLt)) ∈ D.val := by
  induction l generalizing D with
  | nil =>
    rcases D with ⟨n,D⟩
    change n=0 at hn
    subst n
    have hd : Dense D := h.2
    obtain ⟨x,hx⟩ := hd.nonempty
    convert hx using 1
  | cons x l ih =>
    rcases D with ⟨n,D⟩
    have hn' : n=l.length+1 := hn
    subst n
    have ht : ((Req.section ⟨l.length+1,D⟩ x).sections l).OD := h
    have hm := ih (Req.section ⟨l.length+1,D⟩ x) rfl ht
    change Fin.cons x (fun i : Fin l.length => l[i.val]) ∈ D at hm
    convert hm using 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

abbrev DenseReq := {D : Req // D.OD}

instance : Nonempty DenseReq := ⟨⟨⟨0,univ⟩,isOpen_univ,dense_univ⟩⟩

abbrev BaseCode := Σ n : ℕ, countableBasis (Tup n)
instance (n : ℕ) : Countable (countableBasis (Tup n)) := countable_countableBasis _
instance : Countable BaseCode := inferInstanceAs (Countable (Sigma _))

def Req.code (D : Req) : Set (ℕ ⊕ BaseCode) :=
  {Sum.inl D.n} ∪ (fun b : countableBasis (Tup D.n) => Sum.inr ⟨D.n,b⟩) ''
    {b | b.val ⊆ D.val}

theorem Req.code_inj : Injective (fun D : DenseReq => D.val.code) := by
  intro a b h
  have ha : Sum.inl a.val.n ∈ a.val.code := Or.inl rfl
  change a.val.code=b.val.code at h
  rw [h] at ha
  have hn : a.val.n=b.val.n := by
    rcases ha with h'|⟨_,_,hh⟩
    · exact Sum.inl.inj h'
    · cases hh
  rcases a with ⟨⟨m,A⟩,hA⟩
  rcases b with ⟨⟨n,B⟩,hB⟩
  change m=n at hn
  subst n
  have hA' : IsOpen A := hA.1
  have hB' : IsOpen B := hB.1
  have sub (a b : Set (Tup m)) (ha : IsOpen a) (hc : (Req.mk m a).code=(Req.mk m b).code) :
      a⊆b := by
    intro x hx
    obtain ⟨U,hU,hxU,hUa⟩ := (isBasis_countableBasis (Tup m)).exists_subset_of_mem_open hx ha
    let u : countableBasis (Tup m) := ⟨U,hU⟩
    have hmem : Sum.inr ⟨m,u⟩ ∈ (Req.mk m a).code := Or.inr ⟨u,hUa,rfl⟩
    rw [hc] at hmem
    rcases hmem with hh|⟨v,hv,heq⟩
    · cases hh
    · have huv : v=u := by
        have heq' := Sum.inr.inj heq
        exact eq_of_heq (Sigma.mk.inj_iff.mp heq').2
      subst v
      exact hv hxU
  have heq : A=B := Subset.antisymm (sub A B hA' h) (sub B A hB' h.symm)
  subst B
  rfl

abbrev Index := (ω₁ : Ordinal.{0}).ToType

theorem index_card : #Index = ℵ₁ := by
  rw [Cardinal.mk_toType,Ordinal.card_omega]

instance indexPriorCountable (α : Index) : Countable (Set.Iio α) := by
  have hh := Cardinal.countable_Iio_of_lt_omega_one α.toOrd.property
  have : Countable (Set.Iio α.toOrd.val) := hh
  let f : Set.Iio α → Set.Iio α.toOrd.val :=
    fun β => ⟨β.val.toOrd.val, Ordinal.ToType.mk.symm.strictMono β.property⟩
  exact (show Injective f from fun x y h => by
    apply Subtype.ext
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    exact congrArg (fun z : Set.Iio α.toOrd.val => z.val) h).countable

instance indexLeCountable (α : Index) : Countable (Set.Iic α) := by
  have h : (Iio α : Set Index).Countable := Set.to_countable _
  have h' : (Iic α : Set Index).Countable := (h.insert α).mono (by intro x hx; exact le_iff_lt_or_eq.mp hx |>.elim Or.inr (fun he => Or.inl he))
  exact h'

theorem denseReq_card_le : #DenseReq ≤ 𝔠 := by
  refine (Cardinal.mk_le_of_injective Req.code_inj).trans ?_
  rw [Cardinal.mk_set]
  exact Cardinal.power_le_power_left (by norm_num) (Cardinal.mk_le_aleph0 (α := ℕ ⊕ BaseCode))

/-- CH enumerates every dense open set in every finite power, not just the
countable starting family. -/
theorem exists_enumeration (CH : Cardinal.continuum.{0}=Cardinal.aleph (1:Ordinal.{0})) :
    ∃ e : Index → DenseReq, Surjective e := by
  have hc : #DenseReq≤#Index := by rw [index_card,←CH]; exact denseReq_card_le
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hc
  exact ⟨invFun f,(leftInverse_invFun f.injective).surjective⟩

#print axioms Req.section_residual
#print axioms exists_enumeration

end HomogeneousEntanglement
