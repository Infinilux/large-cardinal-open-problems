import Std

namespace AffineWidth

structure Graph (V : Type) where
  adj : V → V → Prop
  sym : ∀ {u v},adj u v → adj v u
  loopless : ∀ u,¬adj u u

structure Mode where
  left : Bool
  right : Bool
  deriving DecidableEq

def mim : Mode := ⟨false,false⟩
def upperLeft : Mode := ⟨true,false⟩
def upperRight : Mode := ⟨false,true⟩
def sim : Mode := ⟨true,true⟩

abbrev Edge (V : Type) := V × V
abbrev Cut (V : Type) := V → Bool

variable {V W : Type}

def Cross (G : Graph V) (A : Cut V) (e : Edge V) : Prop :=
  A e.1=true ∧ A e.2=false ∧ G.adj e.1 e.2

/-- Cut-induced means no cross-edge interference. The two optional
same-side conditions give all four elementary source cut measures. -/
def Compatible (G : Graph V) (m : Mode) (e f : Edge V) : Prop :=
  ¬G.adj e.1 f.2 ∧ ¬G.adj f.1 e.2 ∧
  (m.left=true → ¬G.adj e.1 f.1) ∧ (m.right=true → ¬G.adj e.2 f.2)

def Matching (G : Graph V) (A : Cut V) (m : Mode) (l : List (Edge V)) : Prop :=
  (∀ e∈l,Cross G A e) ∧ l.Pairwise (Compatible G m)

theorem compatible_symm {G : Graph V} {m : Mode} {e f : Edge V}
    (h : Compatible G m e f) : Compatible G m f e :=
  ⟨h.2.1,h.1,fun hm he => h.2.2.1 hm (G.sym he),fun hm he => h.2.2.2 hm (G.sym he)⟩

theorem matching_nil (G : Graph V) (A : Cut V) (m : Mode) :
    Matching G A m [] := ⟨fun _ h => False.elim (List.not_mem_nil h),.nil⟩

theorem matching_single {G : Graph V} {A : Cut V} (m : Mode) {e : Edge V}
    (h : Cross G A e) : Matching G A m [e] := by
  refine ⟨?_,?_⟩
  · intro f hf; have he : f=e := List.mem_singleton.mp hf; exact he ▸ h
  · exact .cons (fun _ hn => False.elim (List.not_mem_nil hn)) .nil

theorem matching_sublist {G : Graph V} {A : Cut V} {m : Mode} {l l' : List (Edge V)}
    (h : Matching G A m l) (hs : l'.Sublist l) : Matching G A m l' :=
  ⟨fun e he => h.1 e (hs.subset he),h.2.sublist hs⟩

theorem matching_append {G : Graph V} {A : Cut V} {m : Mode} {l r : List (Edge V)}
    (hl : Matching G A m l) (hr : Matching G A m r)
    (hc : ∀ e∈l,∀ f∈r,Compatible G m e f) : Matching G A m (l++r) := by
  refine ⟨fun e he => (List.mem_append.mp he).elim (hl.1 e) (hr.1 e),?_⟩
  exact List.pairwise_append.mpr ⟨hl.2,hr.2,hc⟩

theorem pairwise_map_on {R : V → V → Prop} {S : W → W → Prop} (f : V → W)
    (l : List V) (h : l.Pairwise R)
    (hm : ∀ a∈l,∀ b∈l,R a b → S (f a) (f b)) : (l.map f).Pairwise S := by
  induction h with
  | nil => exact .nil
  | @cons a l ha hl ih =>
    constructor
    · intro b hb
      obtain ⟨b,hmem,rfl⟩ := List.mem_map.mp hb
      exact hm a (by simp) b (by simp [hmem]) (ha b hmem)
    · exact ih (fun b hb c hc he => hm b (by simp [hb]) c (by simp [hc]) he)

theorem matching_map {G : Graph V} {H : Graph W} {A : Cut V} {B : Cut W} {m : Mode}
    (f : Edge V → Edge W) {l : List (Edge V)} (h : Matching G A m l)
    (he : ∀ e∈l,Cross G A e → Cross H B (f e))
    (hc : ∀ e∈l,∀ d∈l,Compatible G m e d → Compatible H m (f e) (f d)) :
    Matching H B m (l.map f) := by
  refine ⟨?_,pairwise_map_on f l h.2 hc⟩
  intro e he'
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he'
  exact he d hd (h.1 d hd)

theorem matching_left_nodup {G : Graph V} {A : Cut V} {m : Mode} {l : List (Edge V)}
    (h : Matching G A m l) : (l.map Prod.fst).Nodup := by
  apply pairwise_map_on Prod.fst l h.2
  intro a ha b hb hc he
  exact hc.1 (he ▸ (h.1 b hb).2.2)

theorem matching_right_nodup {G : Graph V} {A : Cut V} {m : Mode} {l : List (Edge V)}
    (h : Matching G A m l) : (l.map Prod.snd).Nodup := by
  apply pairwise_map_on Prod.snd l h.2
  intro a ha b hb hc he
  exact hc.1 (he ▸ (h.1 a ha).2.2)

theorem matching_bound {n : Nat} {G : Graph (Fin n)} {A : Cut (Fin n)} {m : Mode}
    {l : List (Edge (Fin n))} (h : Matching G A m l) : l.length≤n := by
  have hs : l.map Prod.fst ⊆ List.finRange n := fun a _ => List.mem_finRange a
  have hc := (matching_left_nodup h).length_le_of_subset hs
  simpa using hc

/-- An actual attained maximum, not an assumed cut-width parameter. -/
def Optimal (G : Graph V) (A : Cut V) (m : Mode) (n : Nat) : Prop :=
  (∃ l, Matching G A m l ∧ l.length=n) ∧
    ∀ l,Matching G A m l → l.length≤n

theorem optimal_unique {G : Graph V} {A : Cut V} {m : Mode} {u v : Nat}
    (hu : Optimal G A m u) (hv : Optimal G A m v) : u=v := by
  obtain ⟨l,hl,rfl⟩ := hu.1
  obtain ⟨r,hr,rfl⟩ := hv.1
  exact Nat.le_antisymm (hv.2 l hl) (hu.2 r hr)

theorem finite_optimal (G : Graph V) (A : Cut V) (m : Mode) (N : Nat)
    (h : ∀ l,Matching G A m l → l.length≤N) : ∃ n,Optimal G A m n := by
  classical
  induction N with
  | zero =>
    exact ⟨0,⟨[],matching_nil G A m,rfl⟩,h⟩
  | succ N ih =>
    by_cases he : ∃ l,Matching G A m l ∧ l.length=N+1
    · exact ⟨N+1,he,h⟩
    · apply ih
      intro l hl
      have hh := h l hl
      have hn : l.length≠N+1 := fun e => he ⟨l,hl,e⟩
      omega

noncomputable def value {n : Nat} (G : Graph (Fin n)) (A : Cut (Fin n)) (m : Mode) : Nat :=
  Classical.choose (finite_optimal G A m n (fun _ => matching_bound))

theorem value_optimal {n : Nat} (G : Graph (Fin n)) (A : Cut (Fin n)) (m : Mode) :
    Optimal G A m (value G A m) :=
  Classical.choose_spec (finite_optimal G A m n (fun _ => matching_bound))

def completeGraph (V : Type) : Graph V :=
  ⟨fun u v => u≠v,fun h e => h e.symm,fun _ h => h rfl⟩

def NontrivialCut (A : Cut V) : Prop := (∃ u,A u=true) ∧ ∃ v,A v=false

theorem complete_value {n : Nat} (A : Cut (Fin n)) (m : Mode) (h : NontrivialCut A) :
    value (completeGraph (Fin n)) A m=1 := by
  apply optimal_unique (value_optimal _ _ _)
  obtain ⟨⟨u,hu⟩,v,hv⟩ := h
  refine ⟨⟨[(u,v)],matching_single m ⟨hu,hv,fun he => by change u=v at he; rw [he,hv] at hu; contradiction⟩,rfl⟩,?_⟩
  intro l hl
  cases l with
  | nil => simp
  | cons e l =>
    cases l with
    | nil => simp
    | cons f l =>
      have hc := (List.pairwise_cons.mp hl.2).1 f (by simp)
      have he := hl.1 e (by simp)
      have hf := hl.1 f (by simp)
      have hn : e.1≠f.2 := fun hh => by have he' := he.1; rw [hh,hf.2.1] at he'; contradiction
      exact False.elim (hc.1 hn)

theorem value_pos_of_edge {n : Nat} {G : Graph (Fin n)} {A : Cut (Fin n)}
    (m : Mode) {e : Edge (Fin n)} (h : Cross G A e) : 1≤value G A m :=
  (value_optimal G A m).2 [e] (matching_single m h)

#print axioms value_optimal
#print axioms complete_value
end AffineWidth
