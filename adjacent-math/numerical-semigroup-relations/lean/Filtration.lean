import Cutoff

namespace TangentCone.Generators
variable {e : Nat} (S : Generators e)

abbrev Face (e : Nat) := Word e
def valid (F : Face e) : Prop := F.Sublist (List.finRange (e+1))

def nu (s : Nat) (F : Face e) : Nat := S.ord (s-S.weight F)+F.length

def delta (s d : Nat) (F : Face e) : Prop :=
  valid F ∧ S.weight F≤s ∧ S.Representable (s-S.weight F) ∧ d≤S.nu s F

def active (s d : Nat) (F : Face e) : Prop :=
  valid F ∧ S.weight F≤s ∧ S.Representable (s-S.weight F) ∧ S.nu s F=d

theorem active_relative (s d : Nat) (F : Face e) :
    S.active s d F ↔ S.delta s d F ∧ ¬ S.delta s (d+1) F := by
  unfold active delta
  constructor
  · rintro ⟨hv,hw,hr,he⟩
    exact ⟨⟨hv,hw,hr,by omega⟩,fun h => by have := h.2.2.2; omega⟩
  · rintro ⟨⟨hv,hw,hr,hν⟩,hn⟩
    refine ⟨hv,hw,hr,?_⟩
    by_cases he : S.nu s F=d
    · exact he
    · exact False.elim (hn ⟨hv,hw,hr,by omega⟩)

theorem delta_nested {s d : Nat} {F : Face e} (h : S.delta s (d+1) F) : S.delta s d F :=
  ⟨h.1,h.2.1,h.2.2.1,by have := h.2.2.2; omega⟩

theorem weight_sublist {F K : Face e} (h : F.Sublist K) : S.weight F≤S.weight K := by
  induction h with
  | slnil => simp [weight]
  | cons i h ih => simp [weight]; omega
  | cons_cons i h ih => simp [weight]; omega

/-- Removing one vertex increases the order-plus-cardinality filtration
value, preserving the outer complex. -/
theorem delete_data {s : Nat} (u v : Face e) (i : Fin (e+1))
    (hw : S.weight (u++i::v)≤s)
    (hr : S.Representable (s-S.weight (u++i::v))) :
    S.weight (u++v)≤s ∧ S.Representable (s-S.weight (u++v)) ∧
      S.nu s (u++i::v)≤S.nu s (u++v) := by
  have he : S.weight (u++i::v)=S.weight (u++v)+S.g i := by
    simp [S.weight_append,weight]; omega
  have hres : s-S.weight (u++v)=s-S.weight (u++i::v)+S.g i := by omega
  refine ⟨by omega,by rw [hres]; exact S.rep_add hr (S.rep_gen i),?_⟩
  unfold nu
  rw [hres]
  have h := S.ord_generator_add hr i
  simp only [List.length_append,List.length_cons]
  omega

theorem delta_delete {s d : Nat} (u v : Face e) (i : Fin (e+1))
    (h : S.delta s d (u++i::v)) : S.delta s d (u++v) := by
  obtain ⟨hv,hw,hr,hν⟩ := h
  have hs : (u++v).Sublist (u++i::v) :=
    List.Sublist.append (List.Sublist.refl u) (List.sublist_cons_self i v)
  obtain ⟨hw',hr',hν'⟩ := S.delete_data u v i hw hr
  exact ⟨hs.trans hv,hw',hr',by omega⟩

/-- Simplicial downward closure for every subface, not only a single
deletion. The semigroup residual grows by a factorization whose length
is exactly the number of removed vertices. -/
theorem sublist_complement {F K : Face e} (h : F.Sublist K) :
    ∃ W : Word e,S.weight K=S.weight F+S.weight W ∧ K.length=F.length+W.length := by
  induction h with
  | slnil => exact ⟨[],rfl,rfl⟩
  | cons i h ih =>
    obtain ⟨W,hw,hl⟩ := ih
    exact ⟨i::W,by simp [weight,hw]; omega,by simp [hl]; omega⟩
  | cons_cons i h ih =>
    obtain ⟨W,hw,hl⟩ := ih
    exact ⟨W,by simp [weight,hw,Nat.add_assoc],by simp [hl]; omega⟩

theorem delta_down {s d : Nat} {F K : Face e} (hF : F.Sublist K) (hK : S.delta s d K) :
    S.delta s d F := by
  obtain ⟨hv,hw,hr,hν⟩ := hK
  obtain ⟨W,hW,hL⟩ := S.sublist_complement hF
  have he : s-S.weight F=s-S.weight K+S.weight W := by omega
  have hrep : S.Representable (S.weight W) := ⟨W,rfl⟩
  have ho := S.ord_add hr hrep
  have hwo := S.ord_upper W rfl
  refine ⟨hF.trans hv,by omega,by rw [he]; exact S.rep_add hr hrep,?_⟩
  unfold nu at *
  rw [he]
  omega

def threshold : Nat := (S.m-1)*S.maxGen
def cutoff : Nat := S.threshold+S.weight (List.finRange (e+1))

theorem zero_prepend_valid {F : Face e} (hv : valid F) (hn : (0:Fin (e+1))∉F) :
    valid (0::F) := by
  unfold valid at *
  rw [List.finRange_succ] at hv ⊢
  cases hv with
  | cons i h => exact List.Sublist.cons_cons _ h
  | cons_cons i h => exact False.elim (hn (by simp))

theorem valid_head_zero {F : Face e} (hv : valid F) (h : (0:Fin (e+1))∈F) :
    ∃ U,F=0::U ∧ (0:Fin (e+1))∉U := by
  unfold valid at hv
  rw [List.finRange_succ] at hv
  cases hv with
  | cons i hsub =>
    have hh := hsub.subset h
    obtain ⟨j,_,he⟩ := List.mem_map.mp hh
    have := congrArg Fin.val he
    simp at this
  | cons_cons i hsub =>
    refine ⟨_,rfl,?_⟩
    intro hm
    have hh := hsub.subset hm
    obtain ⟨j,_,he⟩ := List.mem_map.mp hh
    have := congrArg Fin.val he
    simp at this

/-- Beyond the explicit cutoff, every admissible face omitting the
smallest generator can be paired with its cone face at vertex 0;
both belong to the same exact filtration level. -/
theorem cutoff_cone (h : S.Numerical) {s : Nat} (hs : S.cutoff≤s) (F : Face e)
    (hv : valid F) (hn : (0:Fin (e+1))∉F) :
    S.Representable (s-S.weight F) ∧ S.Representable (s-S.weight (0::F)) ∧
      S.weight (0::F)≤s ∧ S.nu s (0::F)=S.nu s F := by
  have hv' := zero_prepend_valid hv hn
  have hweight := S.weight_sublist hv'
  have hres : S.threshold≤s-S.weight (0::F) := by unfold cutoff at hs; omega
  have hws : S.weight (0::F)≤s := by unfold cutoff at hs; omega
  obtain ⟨hrep,hrep',hord⟩ := S.order_stable h hres
  have he : s-S.weight F=s-S.weight (0::F)+S.m := by
    change S.g 0+S.weight F≤s at hws
    change s-S.weight F=s-(S.g 0+S.weight F)+S.g 0
    omega
  refine ⟨he ▸ ?_,hrep,hws,?_⟩
  · exact hrep'
  · unfold nu
    rw [he,hord]
    simp
    omega

theorem cutoff_delta_cone (h : S.Numerical) {s : Nat} (hs : S.cutoff≤s) (d : Nat)
    (F : Face e) (hv : valid F) (hn : (0:Fin (e+1))∉F) :
    S.delta s d (0::F) ↔ S.delta s d F := by
  obtain ⟨hr,hr',hw,hν⟩ := S.cutoff_cone h hs F hv hn
  have hw' : S.weight F≤s := by change S.g 0+S.weight F≤s at hw; omega
  constructor
  · intro hh; exact ⟨hv,hw',hr,by rw [← hν]; exact hh.2.2.2⟩
  · intro hh; exact ⟨zero_prepend_valid hv hn,hw,hr',hν ▸ hh.2.2.2⟩

theorem cutoff_active_cone (h : S.Numerical) {s : Nat} (hs : S.cutoff≤s) (d : Nat)
    (F : Face e) (hv : valid F) (hn : (0:Fin (e+1))∉F) :
    S.active s d (0::F) ↔ S.active s d F := by
  rw [S.active_relative,S.active_relative,S.cutoff_delta_cone h hs d F hv hn,
    S.cutoff_delta_cone h hs (d+1) F hv hn]

/-- Finite truncation in the second grading and finite support at fixed d. -/
theorem active_bounds {s d : Nat} {F : Face e} (h : S.active s d F) :
    S.m*d≤s ∧ s≤S.maxGen*d := by
  obtain ⟨_,hw,hr,hν⟩ := h
  obtain ⟨w,hw',ho⟩ := S.ord_witness hr
  have he : S.weight (F++w)=s := by rw [S.weight_append,hw']; omega
  have hl : (F++w).length=d := by
    unfold nu at hν
    simp [ho]; omega
  have h₁ := S.weight_lower (F++w)
  have h₂ := S.weight_upper (F++w)
  rw [hl,he] at h₁ h₂
  exact ⟨h₁,h₂⟩

#print axioms cutoff_active_cone
#print axioms delta_down
end TangentCone.Generators
