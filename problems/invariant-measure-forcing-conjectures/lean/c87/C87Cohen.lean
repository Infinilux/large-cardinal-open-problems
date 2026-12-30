import C87Amalgam

open FirstOrder FirstOrder.Language CategoryTheory Set
open scoped Classical
namespace InvariantMeasureSeparator
noncomputable section
universe u v w
variable {L : Language.{u,v}} [L.IsRelational] {X : Type w}
variable {K : Class L} {m k : ℕ}

/-- Compatibility of a total Boolean structure with an actual finite
condition. The exact relation instances on its labelled domain agree. -/
def Realizes (M : Space L X) (p : Condition K X) : Prop :=
  ∀ n (r : L.Relations n) (v : Fin n → ↥p.dom),
    M ⟨n,r,Subtype.val ∘ v⟩ = true ↔ @Structure.RelMap L ↥p.dom p.str n r v

omit [L.IsRelational] in
theorem realizes_mono {M : Space L X} {p q : Condition K X} (h : Extends q p) (hq : Realizes M q) : Realizes M p := by
  let _ := p.str
  let _ := q.str
  obtain ⟨e,he⟩ := h
  intro n r v
  have hh : Subtype.val ∘ (e ∘ v) = Subtype.val ∘ v := funext (fun i => he (v i))
  have hr := hq n r (e ∘ v)
  rw [hh] at hr
  exact hr.trans (e.map_rel r v)

variable (labels : Labels m ↪ X)

def blockDom (n : ℕ) (i : Fin (n+1)) (b : Bool) : Finset X :=
  Finset.univ.image (block labels n i b)

def blockEquiv (n : ℕ) (i : Fin (n+1)) (b : Bool) : Fin m ≃ ↥(blockDom labels n i b) :=
  Equiv.ofBijective (fun j => (⟨block labels n i b j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩ : ↥(blockDom labels n i b)))
    ⟨fun j l h => by
      have he := labels.injective (congrArg Subtype.val h)
      exact congrArg Prod.snd he,
      fun x => by
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp x.property
        exact ⟨j,Subtype.ext hj⟩⟩

@[simp] theorem blockEquiv_val (n : ℕ) (i : Fin (n+1)) (b : Bool) (j : Fin m) :
    (blockEquiv labels n i b j).val = block labels n i b j := rfl

theorem block_disjoint (n : ℕ) (p q : Fin (n+1) × Bool) (h : p≠q) :
    Disjoint (blockDom labels n p.1 p.2) (blockDom labels n q.1 q.2) := by
  apply Finset.disjoint_left.mpr
  intro x hp hq
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hq
  have he := labels.injective (hi.trans hj.symm)
  have he' := congrArg Prod.fst he
  apply h
  change (⟨n,p⟩ : PacketIndex) = ⟨n,q⟩ at he'
  simpa using he'

omit [L.IsRelational] in
theorem fresh_packet (p : Condition K X) (N : ℕ) :
    ∃ n≥N, ∀ i b, Disjoint p.dom (blockDom labels n i b) := by
  have hf : (labels ⁻¹' (↑p.dom : Set X)).Finite := p.dom.finite_toSet.preimage_embedding labels
  obtain ⟨M,hM⟩ := (hf.image (fun j : Labels m => j.1.1)).exists_le
  refine ⟨max N (M+1),le_max_left ..,?_⟩
  intro i b
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hy
  have hle := hM (max N (M+1)) ⟨(⟨max N (M+1),i,b⟩,j),by change block labels _ _ _ _ ∈ p.dom; rwa [hj],rfl⟩
  omega

variable (hh : HP K) (A : Bool → Bundled.{w} L.Structure) (roots : ∀ b, Fin m → A b)
variable (hA : ∀ b, A b ∈ K) (hroot : ∀ b, Function.Injective (roots b))

def rootMap (n : ℕ) (i : Fin (n+1)) (b : Bool) : ↥(blockDom labels n i b) ↪ A b :=
  ⟨roots b ∘ (blockEquiv labels n i b).symm, (hroot b).comp (blockEquiv labels n i b).symm.injective⟩

def blockCondition (n : ℕ) (i : Fin (n+1)) (b : Bool) : Condition K X := by
  let g := rootMap labels A roots hroot n i b
  let _ : L.Structure ↥(blockDom labels n i b) := pull g
  exact ⟨blockDom labels n i b,pull g,hh (Bundled.of _) (A b)
    (inferInstanceAs (Finite ↥(blockDom labels n i b))) (hA b) ⟨pullEmbedding g⟩⟩

variable (r : L.Relations k) (slot : Fin k → Fin m)
variable (ht : ∀ b, @Structure.RelMap L (A b) inferInstance k r (roots b ∘ slot) ↔ b=true)

include ht in
theorem block_condition_read (M : Space L X) (n : ℕ) (i : Fin (n+1)) (b : Bool)
    (h : Realizes M (blockCondition labels hh A roots hA hroot n i b)) : bit r slot labels M n i b=b := by
  let E := blockEquiv labels n i b
  have he := h k r (E ∘ slot)
  have hleft : (Subtype.val : ↥(blockDom labels n i b) → X) ∘ (E ∘ slot) = block labels n i b ∘ slot := rfl
  change M ⟨k,r,Subtype.val ∘ (E ∘ slot)⟩=true ↔
    @Structure.RelMap L (A b) inferInstance k r (rootMap labels A roots hroot n i b ∘ (E ∘ slot)) at he
  rw [hleft] at he
  have hright : rootMap labels A roots hroot n i b ∘ (E ∘ slot) = roots b ∘ slot := by
    funext j
    change roots b (E.symm (E (slot j))) = roots b (slot j)
    rw [Equiv.symm_apply_apply]
  rw [hright] at he
  exact Bool.eq_iff_iff.mpr (he.trans (ht b))

variable (hj : JEP K) (hs : SAP K)

def ForcesPacket (p : Condition K X) (n : ℕ) : Prop :=
  ∀ M : Space L X, Realizes M p → M ∈ packet r slot labels n

def PacketDense (N : ℕ) (p : Condition K X) : Prop :=
  ∃ n≥N, ForcesPacket labels r slot p n

include hh A roots hA hroot ht hj hs in
/-- Every finite Cohen condition can be strengthened to realize the assigned
pattern on a wholly fresh packet, beyond any requested index. -/
theorem packet_dense (p : Condition K X) (N : ℕ) :
    ∃ q : Condition K X, Extends q p ∧ PacketDense labels r slot N q := by
  obtain ⟨n,hn,hfresh⟩ := fresh_packet labels p N
  let q : Fin (n+1) × Bool → Condition K X := fun ib => blockCondition labels hh A roots hA hroot n ib.1 ib.2
  have hd (i : Fin (n+1) × Bool) (_ : i ∈ Finset.univ) : Disjoint p.dom (q i).dom := hfresh i.1 i.2
  have hdd (i : Fin (n+1) × Bool) (_ : i ∈ Finset.univ) (j : Fin (n+1) × Bool) (_ : j ∈ Finset.univ)
      (h : i≠j) : Disjoint (q i).dom (q j).dom := block_disjoint labels n i j h
  obtain ⟨t,_,htp,htq⟩ := combine_many hh hj hs p q Finset.univ hd hdd
  refine ⟨t,htp,n,hn,?_⟩
  intro M hM i b
  rw [flip_false]
  exact block_condition_read labels hh A roots hA hroot r slot ht M n i b
    (realizes_mono (htq (i,b) (Finset.mem_univ _)) hM)

#print axioms packet_dense
end
end InvariantMeasureSeparator
