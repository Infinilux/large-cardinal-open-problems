import SyndeticSeparation
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Data.Nat.Pairing

/-!
# Krupiński--Lee--Moconja Question 3.37
Every infinite discrete group fails separately finite definable Ramsey
degree on its actual Stone--Čech ambit. Source arXiv:2609.25132v1,
Definitions 3.1, 3.15, 3.16 and Question 3.37.
-/
namespace InfiniteGroupRamsey
open Set Finset Function Filter
open scoped Topology
noncomputable section
attribute [local instance] Classical.decEq

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

def betaAction (g : G) : StoneCech G → StoneCech G :=
  stoneCechExtend (g:=fun a : G => stoneCechUnit (g*a)) (continuous_of_discreteTopology)

lemma betaContinuous (g : G) : Continuous (betaAction g) :=
  continuous_stoneCechExtend _

@[simp] lemma betaUnit (g a : G) :
    betaAction g (stoneCechUnit a)=stoneCechUnit (g*a) :=
  stoneCechExtend_stoneCechUnit _ _

lemma betaOne : betaAction (1:G)=id := by
  apply stoneCech_hom_ext (betaContinuous _) continuous_id
  funext a
  simp [Function.comp_apply]

lemma betaMul (g h : G) : betaAction (g*h)=betaAction g ∘ betaAction h := by
  apply stoneCech_hom_ext (betaContinuous _) ((betaContinuous _).comp (betaContinuous _))
  funext a
  simp [Function.comp_apply,mul_assoc]

lemma betaInverse (g : G) (x : StoneCech G) : betaAction g⁻¹ (betaAction g x)=x := by
  change (betaAction g⁻¹ ∘ betaAction g) x=x
  rw [← betaMul,inv_mul_cancel,betaOne,id_eq]

/-- The actual group action of the discrete group on its Stone--Čech
compactification, not an abstract assumed action. -/
@[instance_reducible] def betaMulAction : MulAction G (StoneCech G) where
  smul := betaAction
  one_smul x := congrFun betaOne x
  mul_smul g h x := congrFun (betaMul g h) x

lemma betaJointContinuous : Continuous (fun p : G×StoneCech G => betaAction p.1 p.2) :=
  continuous_prod_of_discrete_left.2 betaContinuous

lemma betaOrbitDense : DenseRange (fun g : G => betaAction g (stoneCechUnit (1:G))) := by
  simpa using (denseRange_stoneCechUnit : DenseRange (stoneCechUnit : G→StoneCech G))

/-- The Stone--Čech space of a discrete group is the actual compact
ultrafilter space. This verifies the ambient zero-dimensional setting,
rather than postulating a separate abstract ambit. -/
def betaToUltrafilter : StoneCech G → Ultrafilter G :=
  stoneCechExtend (g:=pure) continuous_of_discreteTopology

def ultrafilterToBeta : Ultrafilter G → StoneCech G :=
  Ultrafilter.extend stoneCechUnit

def betaUltrafilterHomeo : StoneCech G ≃ₜ Ultrafilter G where
  toFun := betaToUltrafilter
  invFun := ultrafilterToBeta
  left_inv := by
    have h : (ultrafilterToBeta ∘ betaToUltrafilter : StoneCech G→StoneCech G)=id := by
      apply stoneCech_hom_ext ((continuous_ultrafilter_extend _).comp
        (continuous_stoneCechExtend _)) continuous_id
      funext a; simp [Function.comp_apply]
    intro a; exact congrFun h a
  right_inv := by
    have h : (betaToUltrafilter ∘ ultrafilterToBeta : Ultrafilter G→Ultrafilter G)=id := by
      apply ((continuous_stoneCechExtend _).comp (continuous_ultrafilter_extend _)).ext_on
        denseRange_pure continuous_id
      rintro _ ⟨a,rfl⟩
      simp [Function.comp_apply]
    intro a; exact congrFun h a
  continuous_toFun := continuous_stoneCechExtend _
  continuous_invFun := continuous_ultrafilter_extend _

lemma orbit_mem_translate (g a : G) (C : Set (StoneCech G)) :
    stoneCechUnit a ∈ betaAction g '' C ↔ stoneCechUnit (g⁻¹*a)∈C := by
  constructor
  · rintro ⟨z,hz,he⟩
    have he' := congrArg (betaAction g⁻¹) he
    rw [betaInverse,betaUnit] at he'
    exact he' ▸ hz
  · intro hz
    refine ⟨_,hz,?_⟩
    rw [betaUnit]
    congr 1
    group

def betaBit (z : G→Bool) : StoneCech G→Bool :=
  stoneCechExtend (g:=z) continuous_of_discreteTopology

def betaClopen (z : G→Bool) : Set (StoneCech G) := betaBit z ⁻¹' {true}

omit [Group G] in
lemma betaClopen_isClopen (z : G→Bool) : IsClopen (betaClopen z) :=
  ⟨isClosed_singleton.preimage (continuous_stoneCechExtend _),
    (isOpen_discrete {true}).preimage (continuous_stoneCechExtend _)⟩

omit [Group G] in
lemma betaClopen_mem (z : G→Bool) (a : G) : stoneCechUnit a∈betaClopen z ↔ z a=true := by
  unfold betaClopen betaBit
  simp

/-- Exactly source Definitions 3.1 and 3.15, for a color with nonempty
finite coordinate set and with parameters in the principal orbit. -/
def DefinableSigmaColoring (SigmaFamily : Finset (Set (StoneCech G))) {n : ℕ}
    (c : G→Fin n→Bool) : Prop :=
  ∃ U : Fin n→Set (StoneCech G), ∃ y : Fin n→G,
    (∀ i,U i∈SigmaFamily) ∧ (∀ g i,c g i=true ↔ stoneCechUnit (y i)∈betaAction g '' U i)

/-- Source Definition 3.16 specialized to the actual principal orbit. -/
def SeparatelyFiniteDRdeg : Prop :=
  ∀ SigmaFamily : Finset (Set (StoneCech G)), (∀ C∈SigmaFamily,IsClopen C) →
    ∃ l : ℕ, 1≤l ∧ ∀ (n : ℕ), 1≤n → ∀ c : G→Fin n→Bool,
      DefinableSigmaColoring SigmaFamily c → ∀ A : Finset G, A.Nonempty →
        ∃ h : G, ((A.image (h*·)).image c).card≤l
-- The definition uses the classical decidability inherent in finite color counts.

variable [Infinite G]

def seq : ℕ ↪ G := Infinite.natEmbedding G

def mults (k : ℕ) : G :=
  let p := Nat.unpair k
  if p.1=p.2 then (seq (G:=G) 1)⁻¹*(seq (G:=G) 0) else
    (seq (G:=G) p.2)⁻¹*(seq (G:=G) p.1)

omit [TopologicalSpace G] [DiscreteTopology G] in
lemma mults_ne_one (k : ℕ) : mults (G:=G) k≠1 := by
  classical
  simp only [mults]
  split_ifs with he
  · intro h
    have h' := seq.injective (inv_mul_eq_one.1 h)
    omega
  · intro h
    exact he (seq.injective (inv_mul_eq_one.1 h)).symm

omit [TopologicalSpace G] [DiscreteTopology G] in
lemma mults_pair {i j : ℕ} (hne : i≠j) :
    mults (G:=G) (Nat.pair i j)=(seq (G:=G) j)⁻¹*(seq (G:=G) i) := by
  classical
  simp [mults,hne]

/-- The same clopen supports arbitrarily many different colors on every
translate of one appropriate finite set. -/
theorem fixed_clopen_unbounded :
    ∃ C : Set (StoneCech G), IsClopen C ∧ ∀ l : ℕ, 1≤l →
      ∃ (n : ℕ) (c : G→Fin n→Bool) (A : Finset G),
      1≤n ∧ A.Nonempty ∧ DefinableSigmaColoring {C} c ∧
      ∀ h : G,l<((A.image (h*·)).image c).card := by
  classical
  obtain ⟨z,F,hz⟩ := syndetic_binary_labeling (G:=G) mults mults_ne_one
  refine ⟨betaClopen z,betaClopen_isClopen _,?_⟩
  intro l hl
  let L := Finset.range (l+1)
  let A := L.map (seq (G:=G))
  let B := insert (1:G) ((L.product L).biUnion (fun p => F (Nat.pair p.1 p.2)))
  let n := B.card
  let e : Fin n ≃ B := (B.equivFinOfCardEq (show B.card=n from rfl)).symm
  let c : G→Fin n→Bool := fun g k => z (g⁻¹*(e k).val)
  have hn : 1≤n := Finset.card_pos.2 ⟨1,Finset.mem_insert_self _ _⟩
  have hA : A.Nonempty := ⟨seq 0,Finset.mem_map.2 ⟨0,Finset.mem_range.2 (by omega),rfl⟩⟩
  refine ⟨n,c,A,hn,hA,?_,?_⟩
  · refine ⟨fun _ => betaClopen z,fun k => (e k).val,fun _ => Finset.mem_singleton_self _,?_⟩
    intro g k
    rw [orbit_mem_translate,betaClopen_mem]
  · intro h
    have hdistinct : ∀ i∈L, ∀ j∈L, i≠j → c (h*seq i) ≠ c (h*seq j) := by
      intro i hi j hj hne
      obtain ⟨f,hf,h1,h2⟩ := hz (Nat.pair i j) ((seq i)⁻¹*h⁻¹)
      have hB : f∈B := Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨(i,j),Finset.mem_product.2 ⟨hi,hj⟩,hf⟩)
      let k := e.symm ⟨f,hB⟩
      have hf' : (e k).val=f := congrArg Subtype.val (e.apply_symm_apply _)
      have hci : c (h*seq i) k=true := by
        change z ((h*seq i)⁻¹*(e k).val)=true
        rw [hf',mul_inv_rev]
        exact h1
      have hcj : c (h*seq j) k=false := by
        change z ((h*seq j)⁻¹*(e k).val)=false
        rw [hf',mul_inv_rev]
        rw [mults_pair hne] at h2
        have he : (seq j)⁻¹*(seq i)*((seq i)⁻¹*h⁻¹*f)=(seq j)⁻¹*h⁻¹*f := by group
        rwa [he] at h2
      intro he
      have hh : true=false := hci.symm.trans ((congrFun he k).trans hcj)
      cases hh
    have hc : L.card ≤ ((A.image (h*·)).image c).card := by
      apply Finset.card_le_card_of_injOn (fun i => c (h*seq i))
      · intro i hi
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
          (Finset.mem_map.2 ⟨i,hi,rfl⟩))
      · intro i hi j hj he
        by_contra hne
        exact hdistinct i hi j hj hne he
    have hL : L.card=l+1 := Finset.card_range _
    omega

theorem question337 : ¬ SeparatelyFiniteDRdeg (G:=G) := by
  classical
  intro h
  obtain ⟨C,hC,hbad⟩ := fixed_clopen_unbounded (G:=G)
  obtain ⟨l,hl,hh⟩ := h {C} (by simpa)
  obtain ⟨n,c,A,hn,hA,hc,hall⟩ := hbad l hl
  obtain ⟨g,hg⟩ := hh n hn c hc A hA
  exact (not_lt_of_ge hg) (hall g)

#print axioms betaMulAction
#print axioms betaJointContinuous
#print axioms betaUltrafilterHomeo
#print axioms fixed_clopen_unbounded
#print axioms question337
end
end InfiniteGroupRamsey
