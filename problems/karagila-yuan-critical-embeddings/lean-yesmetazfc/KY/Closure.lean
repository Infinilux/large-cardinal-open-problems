import KY.Easton

/-! Limits of descending chains, including limit stages of the diagonal
construction. Regularity is stated as a bound on a family of ordinals, not
as closure of a forcing. -/
namespace KY.Easton
open YesMetaZFC.SetTheory
open YesMetaZFC.Model.Forcing
open KY.TailForcing
universe u v w z
variable {M : Structure.{u}} (p : Easton M)

abbrev Cond := {q : Bits M.Domain // p.Legal q}

def order : PO_pre p.Cond where
  le r q := Bits.Extends r.val q.val
  le_refl _ := fun _ _ _ _ _ h => h
  le_trans h k := fun a n x y b hb => h a n x y b (k a n x y b hb)

variable {I : Type v} (lt : I → I → Prop)

/-- The relevant cofinality inequality for each tail width and regular cut.
Below the start of the tail the support is empty and no bound is needed. -/
def Short (d : M.Domain) : Prop :=
  ∀ i (t : ∀ j, lt j i → M.Domain), (∀ j h, M.mem (t j h) d) →
    ∃ b, M.mem b d ∧ ∀ j h, M.MemberSubset (t j h) b

def RegularTail : Prop :=
  (∀ a, p.A a → Short (M := M) lt (p.width a)) ∧
  (∀ d, p.cut d → (∃ a, p.A a ∧ M.mem a d) → Short (M := M) lt d)

variable {p : Easton M} {lt : I → I → Prop}
theorem shortUnion {d : M.Domain} (small : Short (M := M) lt d) (i : I)
    (F : ∀ j, lt j i → M.Domain → Prop)
    (bd : ∀ j h, ∃ t, M.mem t d ∧ ∀ x, F j h x → M.mem x t) :
    ∃ b, M.mem b d ∧ ∀ j h x, F j h x → M.mem x b := by
  let t j h := Classical.choose (bd j h)
  have spec j h := Classical.choose_spec (bd j h)
  obtain ⟨b,hb,sub⟩ := small i t (fun j h => (spec j h).1)
  exact ⟨b,hb,fun j h x hx => sub j h x ((spec j h).2 x hx)⟩

theorem closed (total : ∀ i j, i = j ∨ lt i j ∨ lt j i) (reg : p.RegularTail lt) :
    Closed p.order lt := by
  classical
  intro i s chain
  let appear a n x y b := ∃ j, ∃ h : lt j i, (s j h).val a n x y = some b
  let q : Bits M.Domain := fun a n x y =>
    if h : ∃ b, appear a n x y b then some (Classical.choose h) else none
  have read a n x y b : q a n x y = some b ↔ appear a n x y b := by
    unfold q
    split
    · rename_i h
      have value := Classical.choose_spec h
      constructor
      · intro e
        exact Option.some.inj e ▸ value
      · rintro ⟨j,hj,bit⟩
        obtain ⟨k,hk,bit'⟩ := value
        rcases total j k with rfl | jk | kj
        · exact bit'.symm.trans bit
        · exact bit'.symm.trans (chain j k hj hk jk a n x y b bit)
        · exact (chain k j hk hj kj a n x y _ bit').symm.trans bit
    · rename_i h
      exact iff_of_false (by simp) (fun hb => h ⟨b,hb⟩)
  have loc a n x y b (h : q a n x y = some b) : p.A a ∧ p.block n := by
    obtain ⟨j,hj,bit⟩ := (read a n x y b).mp h
    exact (s j hj).property.location a n x y b bit
  have legal : p.Legal q := by
    refine ⟨loc,?_,?_⟩
    · intro a
      by_cases ha : p.A a
      · let F j (h : lt j i) t := ∃ n x y b, (s j h).val a n x y = some b ∧ (t = x ∨ t = y)
        have bd j h : ∃ t, M.mem t (p.width a) ∧ ∀ x, F j h x → M.mem x t := by
          obtain ⟨t,ht,bound⟩ := (s j h).property.size a
          refine ⟨t,ht,?_⟩
          rintro _ ⟨n,x,y,b,bit,rfl | rfl⟩
          · exact (bound n _ _ b bit).1
          · exact (bound n _ _ b bit).2
        obtain ⟨t,ht,all⟩ := shortUnion (reg.1 a ha) i F bd
        refine ⟨t,ht,fun n x y b bit => ?_⟩
        obtain ⟨j,hj,h⟩ := (read a n x y b).mp bit
        exact ⟨all j hj x ⟨n,x,y,b,h,.inl rfl⟩,all j hj y ⟨n,x,y,b,h,.inr rfl⟩⟩
      · obtain ⟨x,hx⟩ := (p.limit a).2.1
        exact ⟨x,hx,fun n u v b h => (ha (loc a n u v b h).1).elim⟩
    · intro d hd
      by_cases ne : ∃ a, p.A a ∧ M.mem a d
      · let F j (h : lt j i) a := M.mem a d ∧ Active (s j h).val a
        have bd j h : ∃ t, M.mem t d ∧ ∀ x, F j h x → M.mem x t := by
          obtain ⟨t,ht,bound⟩ := (s j h).property.support d hd
          exact ⟨t,ht,fun x hx => bound x hx.1 hx.2⟩
        obtain ⟨t,ht,all⟩ := shortUnion (reg.2 d hd ne) i F bd
        refine ⟨t,ht,?_⟩
        rintro a ha ⟨n,x,y,b,bit⟩
        obtain ⟨j,hj,h⟩ := (read a n x y b).mp bit
        exact all j hj a ⟨ha,n,x,y,b,h⟩
      · obtain ⟨t,ht⟩ := (p.cutLimit d hd).2.1
        refine ⟨t,ht,?_⟩
        rintro a ha ⟨n,x,y,b,bit⟩
        exact (ne ⟨a,(loc a n x y b bit).1,ha⟩).elim
  exact ⟨⟨q,legal⟩,fun j hj a n x y b hb => (read a n x y b).mpr ⟨j,hj,hb⟩⟩

/-- Compress κ → P(P) to P(κ) using an injection κ × P ↪ κ. -/
theorem encodeFamily {K : Type w} {B : Type z}
    (pair : K × B → K) (inj : Function.Injective pair)
    {I : Type v} (list : I → K → Prop) (all : Function.Surjective list) :
    ∃ enum : I → K → B → Prop, Function.Surjective enum := by
  refine ⟨fun i k b => list i (pair (k,b)),fun f => ?_⟩
  obtain ⟨i,hi⟩ := all (fun x => ∃ kb : K × B, pair kb = x ∧ f kb.1 kb.2)
  refine ⟨i,?_⟩
  funext k b
  change list i (pair (k,b)) = f k b
  rw [hi]
  exact propext ⟨fun ⟨kb,h,v⟩ => by obtain rfl := inj h; exact v,fun h => ⟨(k,b),rfl,h⟩⟩

theorem genericTail {K : Type w} {B Q : Type z}
    (wf : WellFounded lt) (total : ∀ i j, i = j ∨ lt i j ∨ lt j i) (start : I)
    (reg : p.RegularTail lt) (pair : K × B → K) (inj : Function.Injective pair)
    (list : I → K → Prop) (all : Function.Surjective list)
    (π : Q → p.Cond) (onto : Function.Surjective π)
    (decode : (K → B → Prop) → Q → Prop) (family : (p.Cond → Prop) → Prop)
    (codes : ∀ D, family D → p.order.Dense_l D → ∃ c, ∀ q, decode c q ↔ D (π q)) :
    ∃ G : PO_filter p.order, G.Generic_l family := by
  obtain ⟨enum,surj⟩ := encodeFamily pair inj list all
  exact meetPullbacks _ lt wf total start (closed total reg) π onto enum surj decode family codes

end KY.Easton
