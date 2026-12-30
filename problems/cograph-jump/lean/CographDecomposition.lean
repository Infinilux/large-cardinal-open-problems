import CographTreeWQO
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.NatCard

open Function Set SimpleGraph
open scoped Classical
namespace CographJump
noncomputable section

/-- The exact forbidden induced four-vertex path, all distinct. -/
def P4Free {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
    G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj a c → ¬G.Adj a d → ¬G.Adj b d → False

theorem P4Free.compl {V : Type} {G : SimpleGraph V} (h : P4Free G) : P4Free Gᶜ := by
  intro a b c d hab hac had hbc hbd hcd ab bc cd ac ad bd
  simp only [SimpleGraph.compl_adj] at ab bc cd ac ad bd
  exact h b d a c hbd hab.symm hbc had.symm hcd.symm hac
    (by by_contra hn; exact bd ⟨hbd,hn⟩)
    (by by_contra hn; exact ad ⟨had,fun h => hn h.symm⟩)
    (by by_contra hn; exact ac ⟨hac,hn⟩)
    (fun h => ab.2 h.symm) bc.2 (fun h => cd.2 h.symm)

theorem P4Free.induce {V : Type} {G : SimpleGraph V} (h : P4Free G) (S : Set V) : P4Free (G.induce S) := by
  intro a b c d hab hac had hbc hbd hcd ab bc cd ac ad bd
  exact h a.val b.val c.val d.val (fun he => hab (Subtype.ext he)) (fun he => hac (Subtype.ext he))
    (fun he => had (Subtype.ext he)) (fun he => hbc (Subtype.ext he))
    (fun he => hbd (Subtype.ext he)) (fun he => hcd (Subtype.ext he)) ab bc cd ac ad bd

/-- A path crossing a predicate has an edge crossing it, with its
initial endpoint still reachable from the starting point. -/
theorem crossing {V : Type} {G : SimpleGraph V} {x y : V} (h : G.Reachable x y)
    (P : V→Prop) (hx : P x) (hy : ¬ P y) :
    ∃ a b, G.Reachable x a ∧ P a ∧ ¬ P b ∧ G.Adj a b := by
  have ht := (G.reachable_iff_reflTransGen x y).mp h
  induction ht with
  | refl => exact (hy hx).elim
  | @tail z w hpath hzw ih =>
    by_cases hp : P z
    · exact ⟨z,w,(G.reachable_iff_reflTransGen x z).mpr hpath,hp,hy,hzw⟩
    · exact ih ((G.reachable_iff_reflTransGen x z).mpr hpath) hp

abbrev Rest {V : Type} (v : V) := {x : V // x≠v}
abbrev remainder {V : Type} (G : SimpleGraph V) (v : V) : SimpleGraph (Rest v) :=
  G.induce ({x | x≠v} : Set V)

/-- If the full complement is connected, every component of the
complement away from v has a vertex nonadjacent to v in the original. -/
theorem component_nonadj {V : Type} {G : SimpleGraph V} (h : Gᶜ.Connected)
    (v : V) (x : Rest v) : ∃ y : Rest v, (remainder G v)ᶜ.Reachable x y ∧ ¬G.Adj v y.val := by
  let J := (remainder G v)ᶜ
  let P (w : V) := ∃ hw : w≠v, J.Reachable x ⟨w,hw⟩
  have hp : P x.val := ⟨x.property,Reachable.rfl⟩
  have hv : ¬P v := fun ⟨hw,_⟩ => hw rfl
  obtain ⟨a,b,_,⟨ha,hxa⟩,hnb,hab⟩ := crossing (h x.val v) P hp hv
  have hb : b=v := by
    by_contra hn
    apply hnb
    refine ⟨hn,hxa.trans (Adj.reachable ?_)⟩
    exact ⟨fun he => (hab.1 (congrArg Subtype.val he)),hab.2⟩
  subst b
  exact ⟨⟨a,ha⟩,hxa,fun h' => hab.2 h'.symm⟩

/-- The nontrivial finite P4-free graph is disconnected or has disconnected
complement. The proof uses induction, an ordinary removable vertex of
a connected graph, and the explicit crossing argument. -/
theorem split_aux (n : ℕ) : ∀ (V : Type) [Finite V], Nat.card V≤n → (G : SimpleGraph V) →
    P4Free G → G.Connected → Gᶜ.Connected → Subsingleton V := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hc G hp hG hGc
    by_contra hn
    have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hn
    obtain ⟨v,hv⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
    have hrest : (remainder G v).Connected := hv
    have hncard : Nat.card (Rest v)<Nat.card V := Finite.card_subtype_lt (x:=v) (fun he => he rfl)
    let J := (remainder G v)ᶜ
    by_cases hj : J.Connected
    · have hss : Subsingleton (Rest v) := ih _ (lt_of_lt_of_le hncard hc) (Rest v) le_rfl _ (hp.induce _) hrest hj
      -- If v has just one other vertex, the graph and complement cannot both be connected.
      obtain ⟨x,hx⟩ : ∃ x, G.Adj v x := by
        have hs := G.mem_support.mp (hG.preconnected.support_eq_univ ▸ Set.mem_univ v)
        exact hs
      obtain ⟨y,hy⟩ : ∃ y, Gᶜ.Adj v y := by
        have hs := Gᶜ.mem_support.mp (hGc.preconnected.support_eq_univ ▸ Set.mem_univ v)
        exact hs
      have he : (⟨x,hx.ne.symm⟩ : Rest v)=⟨y,hy.ne.symm⟩ := Subsingleton.elim _ _
      have he' : x=y := congrArg Subtype.val he
      exact hy.2 (he' ▸ hx)
    · have he : ∃ x, G.Adj v x := G.mem_support.mp (hG.preconnected.support_eq_univ ▸ Set.mem_univ v)
      obtain ⟨x,hx⟩ := he
      let xx : Rest v := ⟨x,hx.ne.symm⟩
      obtain ⟨yy,hxy,hy⟩ := component_nonadj hGc v xx
      obtain ⟨aa,bb,hxa,ha,hb,hab⟩ := crossing hxy (fun w : Rest v => G.Adj v w.val) hx hy
      have hxb : J.Reachable xx bb := hxa.trans hab.reachable
      have hz0 : ∃ z0 : Rest v, ¬J.Reachable xx z0 := by
        by_contra! hz
        exact hj (J.connected_iff_exists_forall_reachable.mpr ⟨xx,hz⟩)
      obtain ⟨z0,hz0⟩ := hz0
      obtain ⟨zz,hzz,hz⟩ := component_nonadj hGc v z0
      have naz : ¬J.Reachable aa zz := fun hh => hz0 (hxa.trans (hh.trans hzz.symm))
      have nbz : ¬J.Reachable bb zz := fun hh => hz0 (hxb.trans (hh.trans hzz.symm))
      have az : G.Adj aa.val zz.val := by
        have h := (J.reachable_or_compl_adj aa zz).resolve_left naz
        simpa [J] using h
      have bz : G.Adj bb.val zz.val := by
        have h := (J.reachable_or_compl_adj bb zz).resolve_left nbz
        simpa [J] using h
      exact hp v aa.val zz.val bb.val aa.property.symm zz.property.symm bb.property.symm
        az.ne (fun he => hab.ne (Subtype.ext he)) bz.ne.symm ha az bz.symm hz hb hab.2

theorem disconnected_or_compl {V : Type} [Finite V] [Nontrivial V] (G : SimpleGraph V)
    (h : P4Free G) : ¬G.Connected ∨ ¬Gᶜ.Connected := by
  by_contra! hh
  exact not_subsingleton _ (split_aux (Nat.card V) V le_rfl G h hh.1 hh.2)

/-- A disconnected graph splits into two nonempty parts without cross
edges. The two complementary subtypes have strictly smaller sizes. -/
theorem disconnected_partition {V : Type} [Nonempty V] (G : SimpleGraph V)
    (h : ¬G.Connected) : ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧
    ∀ x∈S, ∀ y∈Sᶜ, ¬G.Adj x y := by
  let x : V := Classical.choice inferInstance
  let S := {y | G.Reachable x y}
  have hne : S.Nonempty := ⟨x,Reachable.rfl⟩
  have hco : Sᶜ.Nonempty := by
    by_contra hn
    apply h
    exact G.connected_iff_exists_forall_reachable.mpr ⟨x,fun y => by by_contra hy; exact hn ⟨y,hy⟩⟩
  exact ⟨S,hne,hco,fun a ha b hb he => hb (ha.trans he.reachable)⟩

#print axioms disconnected_or_compl
#print axioms disconnected_partition
end
end CographJump
