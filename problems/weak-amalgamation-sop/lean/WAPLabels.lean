import WAPCertificate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Basic.Denumerable

open Set Function
open scoped Classical
namespace HiddenClique
noncomputable section
variable {A : Type}

/-- Relabel a whole hidden structure by a permutation. -/
def permute (d : Data A) (e : Equiv.Perm A) : Data A where
  G := fun x y => d.G (e.symm x) (e.symm y)
  S := fun x y => d.S (e.symm x) (e.symm y)
  T := fun x y => d.T (e.symm x) (e.symm y)
  U := fun x => d.U (e.symm x)
  P := fun R => d.P (e.symm '' R)

theorem permute_supported {d : Data A} {D : Set A} (h : Supported d D) (e : Equiv.Perm A) :
    Supported (permute d e) (e '' D) := by
  constructor
  · intro x y hg; exact ⟨⟨e.symm x,(h.G hg).1,e.apply_symm_apply x⟩,⟨e.symm y,(h.G hg).2,e.apply_symm_apply y⟩⟩
  · intro x y hg; exact ⟨⟨e.symm x,(h.S hg).1,e.apply_symm_apply x⟩,⟨e.symm y,(h.S hg).2,e.apply_symm_apply y⟩⟩
  · intro x y hg; exact ⟨⟨e.symm x,(h.T hg).1,e.apply_symm_apply x⟩,⟨e.symm y,(h.T hg).2,e.apply_symm_apply y⟩⟩
  · intro x hg; exact ⟨e.symm x,h.U hg,e.apply_symm_apply x⟩
  · intro R hp x hx; exact ⟨e.symm x,h.P hp (mem_image_of_mem _ hx),e.apply_symm_apply x⟩

theorem valid_permute {d : Data A} (h : Valid d) (e : Equiv.Perm A) : Valid (permute d e) := by
  refine ⟨fun {_ _} hG => h.symm hG,fun x hg => h.irrefl (e.symm x) hg,?_ ,?_⟩
  · intro R hp
    obtain ⟨hf,hn,hcl⟩ := h.support _ hp
    have hf' : R.Finite := hf.of_finite_image e.symm.injective.injOn
    refine ⟨hf',?_,?_⟩
    · rwa [Set.ncard_image_of_injective _ e.symm.injective] at hn
    · exact fun x hx y hy hne => hcl _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) (fun he => hne (e.symm.injective he))
  · intro n r z b hc
    let r' := r.trans e.symm.toEmbedding
    let z' := z.trans e.symm.toEmbedding
    have hr : range r' = e.symm '' range r := by ext x; simp [r',range_comp]
    have hz : range z' = e.symm '' range z := by ext x; simp [z',range_comp]
    have hsep : Disjoint (range r') (range z') := by
      rw [hr,hz]
      exact Set.disjoint_image_of_injective e.symm.injective hc.separate
    have hcl : Clique d (range r' ∪ range z') := by
      rw [hr,hz,←Set.image_union]
      intro x hx y hy hne
      obtain ⟨x',hx',rfl⟩ := hx; obtain ⟨y',hy',rfl⟩ := hy
      exact hc.clique x' hx' y' hy' (fun he => hne (congrArg e.symm he))
    have hc' : Cert d r' z' b := ⟨hc.size,hsep,hcl,hc.cycle,hc.matching,hc.sign⟩
    change d.P (e.symm '' range r) ↔ b=true
    rw [←hr]
    exact h.rule r' z' b hc'

theorem agree_permute {d f : Data A} {D : Set A} (h : Agree d f D) (e : Equiv.Perm A) :
    Agree (permute d e) (permute f e) (e '' D) := by
  have he (x : A) (hx : x∈e '' D) : e.symm x∈D := by obtain ⟨y,hy,rfl⟩ := hx; simpa using hy
  exact ⟨fun x hx y hy => h.G _ (he x hx) _ (he y hy),fun x hx y hy => h.S _ (he x hx) _ (he y hy),
    fun x hx y hy => h.T _ (he x hx) _ (he y hy),fun x hx => h.U _ (he x hx),fun R hR => h.P _ (by
      rintro _ ⟨x,hx,rfl⟩; exact he x (hR hx))⟩

theorem permute_agree_fixed (d : Data A) {D : Set A} (e : Equiv.Perm A) (he : ∀ x∈D, e x=x) : Agree (permute d e) d D := by
  have hs (x : A) (hx : x∈D) : e.symm x=x := by rw [← he x hx, Equiv.symm_apply_apply,he x hx]
  constructor
  · intro x hx y hy; change d.G (e.symm x) (e.symm y) ↔ d.G x y; rw [hs x hx,hs y hy]
  · intro x hx y hy; change d.S (e.symm x) (e.symm y) ↔ d.S x y; rw [hs x hx,hs y hy]
  · intro x hx y hy; change d.T (e.symm x) (e.symm y) ↔ d.T x y; rw [hs x hx,hs y hy]
  · intro x hx; change d.U (e.symm x) ↔ d.U x; rw [hs x hx]
  · intro R hR; change d.P (e.symm '' R) ↔ d.P R
    have h : e.symm '' R=R := by
      ext x; constructor
      · rintro ⟨y,hy,rfl⟩; rwa [hs y (hR hy)]
      · intro hx; exact ⟨x,hx,hs x (hR hx)⟩
    rw [h]

/-- Finite labelled legal structures with no positive information
outside the finite domain. -/
structure Condition where
  dom : Finset ℕ
  data : Data ℕ
  supported : Supported data dom
  valid : Valid data

namespace Condition

def Extends (q p : Condition) : Prop := p.dom ⊆ q.dom ∧ Agree q.data p.data p.dom

theorem extends_refl (p : Condition) : Extends p p := ⟨Subset.rfl,agree_refl p.data _⟩

theorem extends_trans {p q r : Condition} (h : Extends r q) (k : Extends q p) : Extends r p :=
  ⟨k.1.trans h.1,(h.2.mono (show (↑p.dom : Set ℕ) ⊆ q.dom from k.1)).trans k.2⟩

def restrictTo (d : Data ℕ) (hv : Valid d) (D : Finset ℕ) : Condition :=
  ⟨D,restrict d D,restrict_supported _ _,valid_restrict hv _⟩

def enlarge (p : Condition) (x : ℕ) : Condition :=
  ⟨insert x p.dom,p.data,
    ⟨fun h => ⟨Finset.mem_insert_of_mem (p.supported.G h).1,Finset.mem_insert_of_mem (p.supported.G h).2⟩,
      fun h => ⟨Finset.mem_insert_of_mem (p.supported.S h).1,Finset.mem_insert_of_mem (p.supported.S h).2⟩,
      fun h => ⟨Finset.mem_insert_of_mem (p.supported.T h).1,Finset.mem_insert_of_mem (p.supported.T h).2⟩,
      fun h => Finset.mem_insert_of_mem (p.supported.U h),fun h _ hx => Finset.mem_insert_of_mem (p.supported.P h hx)⟩,
    p.valid⟩

theorem enlarge_extends (p : Condition) (x : ℕ) : Extends (enlarge p x) p :=
  ⟨Finset.subset_insert _ _,agree_refl p.data _⟩

def emptyData : Data ℕ := ⟨fun _ _ => False,fun _ _ => False,fun _ _ => False,fun _ => False,fun _ => False⟩

theorem empty_valid : Valid emptyData := by
  refine ⟨fun {_ _} h => h,fun _ h => h,fun _ h => h.elim,?_⟩
  intro n r z b hc
  have hn : 0<n := by have := hc.size; omega
  exact (hc.cycle ⟨0,hn⟩).elim

def empty : Condition := restrictTo emptyData empty_valid ∅
instance : Inhabited Condition := ⟨empty⟩

/-- Integer block relabeling transports a valid condition. -/
def perm (p : Condition) (e : Equiv.Perm ℕ) : Condition :=
  ⟨p.dom.image e,permute p.data e,by simpa only [Finset.coe_image] using permute_supported p.supported e,
    valid_permute p.valid e⟩

theorem perm_dom (p : Condition) (e : Equiv.Perm ℕ) : (↑(perm p e).dom : Set ℕ) = e '' ↑p.dom := Finset.coe_image

def join (p q : Condition) (h : Agree p.data q.data (↑p.dom ∩ ↑q.dom)) : Condition :=
  ⟨p.dom∪q.dom,union p.data q.data,by simpa only [Finset.coe_union] using union_supported p.supported q.supported,
    valid_union p.valid q.valid p.supported q.supported h⟩

theorem join_extends_left (p q : Condition) (h : Agree p.data q.data (↑p.dom ∩ ↑q.dom)) : Extends (join p q h) p :=
  ⟨Finset.subset_union_left,union_agree_left q.supported h⟩

theorem join_extends_right (p q : Condition) (h : Agree p.data q.data (↑p.dom ∩ ↑q.dom)) : Extends (join p q h) q :=
  ⟨Finset.subset_union_right,union_agree_right p.supported h⟩

/-- Fresh relabeling: fix the common base and move every new point of q
outside the current finite condition c. -/
theorem fresh_relabel {p q c : Condition} (hqp : Extends q p) (hcp : Extends c p) :
    ∃ e : Equiv.Perm ℕ, (∀ x∈p.dom,e x=x) ∧ (↑c.dom ∩ ↑(perm q e).dom : Set ℕ)=↑p.dom := by
  let N := c.dom.sup id + 1
  let f : ↥q.dom → ℕ := fun x => x.val
  let g : ↥q.dom → ℕ := fun x => if x.val∈p.dom then x.val else N+x.val
  have hlt (x : ℕ) (hx : x∈c.dom) : x<N := Nat.lt_succ_of_le (Finset.le_sup (f:=id) hx)
  have hg : Function.Injective g := by
    intro x y he
    by_cases hx : x.val∈p.dom <;> by_cases hy : y.val∈p.dom
    · apply Subtype.ext; simpa only [g,hx,hy,ite_true] using he
    · have h := hlt x.val (hcp.1 hx)
      simp only [g,hx,hy,ite_true,ite_false] at he; omega
    · have h := hlt y.val (hcp.1 hy)
      simp only [g,hx,hy,ite_true,ite_false] at he; omega
    · apply Subtype.ext; simp only [g,hx,hy,ite_false] at he; omega
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f g Subtype.val_injective hg
  have hep (x : ℕ) (hx : x∈p.dom) : e x=x := by simpa [f,g,hx] using he ⟨x,hqp.1 hx⟩
  refine ⟨e,hep,?_⟩
  rw [perm_dom]
  ext x
  constructor
  · rintro ⟨hx,⟨y,hy,hyx⟩⟩
    by_cases hp : y∈p.dom
    · rw [hep y hp] at hyx; exact hyx ▸ hp
    · have h := hlt x hx
      have h' : e y=N+y := by simpa [f,g,hp] using he ⟨y,hy⟩
      omega
  · intro hx
    exact ⟨hcp.1 hx,⟨x,hqp.1 hx,hep x hx⟩⟩

/-- Amalgamate a requested extension q over a base p into an arbitrary
current condition c containing p. -/
theorem extend_over {p q c : Condition} (hqp : Extends q p) (hcp : Extends c p) :
    ∃ t e, Extends t c ∧ Extends t (perm q e) ∧ ∀ x∈p.dom, e x=x := by
  obtain ⟨e,he,hint⟩ := fresh_relabel hqp hcp
  have hq := permute_agree_fixed q.data e he
  have h : Agree c.data (perm q e).data (↑c.dom ∩ ↑(perm q e).dom) := by
    rw [hint]
    exact hcp.2.trans (hqp.2.symm.trans hq.symm)
  exact ⟨join c (perm q e) h,e,join_extends_left _ _ _,join_extends_right _ _ _,he⟩

end Condition

#print axioms valid_permute
#print axioms Condition.extend_over
end
end HiddenClique
