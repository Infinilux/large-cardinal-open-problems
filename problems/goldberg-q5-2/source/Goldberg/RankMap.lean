import Goldberg.Internal
import YesMetaZFC.SetTheory.Kuratowski

/- An alternative to the derived ultrafilter argument. Reflect the existence
of a transversal, then reflect a basic set avoiding a proposed pattern. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

/-- A finite list of facts needed from the two rank segments. Both segments
are viewed in the same ambient model of ZF. j is used only on the indicated
low-rank sets. Its restriction to the lower events has an internal graph. -/
structure RankMap (M : Structure.{u}) (Y E X F K : M.Domain) where
  j : M.Domain → M.Domain
  graph : M.Domain
  graph_spec : ∀ A, M.MemberSubset A Y → ∀ B,
    (∃ t, M.mem t graph ∧ KPair_d M t A B) ↔ j A = B
  map_event : ∀ A, M.MemberSubset A Y → M.MemberSubset (j A) X
  cover : ∀ B, M.MemberSubset B X →
    ∃ A, M.MemberSubset A Y ∧ Same M F B (j A)
  common : ∀ C, M.mem C E → M.MemberSubset K (j C)
  congr : ∀ A B, M.MemberSubset A Y → M.MemberSubset B Y →
    (Same M E A B ↔ Same M F (j A) (j B))
  on_set : ∀ A B C, M.MemberSubset A Y → M.MemberSubset B Y → M.mem C E →
    (∀ x, M.mem x C → (M.mem x A ↔ M.mem x B)) →
    ∀ x, M.mem x (j C) → (M.mem x (j A) ↔ M.mem x (j B))
  down : (∃ R, Section M X F R) → ∃ S, Section M Y E S
  up : ∀ S, Section M Y E S → Section M X F (j S)
  mem : ∀ S, (∀ A, M.mem A S → M.MemberSubset A Y) →
    ∀ A, M.MemberSubset A Y → (M.mem (j A) (j S) ↔ M.mem A S)
  reflect_miss : ∀ S D, (∀ A, M.mem A S → M.MemberSubset A Y) →
    M.MemberSubset D S → (∃ C, M.mem C F ∧ Miss M (j S) (j D) C) →
    ∃ C, M.mem C E ∧ Miss M S D C
  push_miss : ∀ S D C, (∀ A, M.mem A S → M.MemberSubset A Y) →
    M.MemberSubset D S → M.mem C E → Miss M S D C → Miss M (j S) (j D) (j C)

namespace RankMap
variable {Y E X F K : M.Domain} (p : RankMap M Y E X F K)
variable (z : M.Models ZF) (hf : IsFilter_d (ℳ := M) X F) (hk : M.mem K F)

include p z hf hk in
theorem lower_section : ∃ S, Section M Y E S := by
  obtainₛ P, hp := ⟪𝒫(Y)⟫
  let g := p.graph
  obtainₛ R, hr := ⟪B ∈ 𝒫(X) | ∃ A ∈ P, ∃ t ∈ g, KPair_d(t, A, B)⟫
  have read (B) : M.mem B R ↔ ∃ A, M.MemberSubset A Y ∧ p.j A = B := by
    constructor
    · intro h
      obtain ⟨_,A,ha,k⟩ := (hr B).mp h
      exact ⟨A,(hp _).mp ha,(p.graph_spec A ((hp _).mp ha) B).mp k⟩
    · rintro ⟨A,ha,rfl⟩
      exact (hr _).mpr ⟨p.map_event _ ha,A,(hp _).mpr ha,
        (p.graph_spec A ha _).mpr rfl⟩
  have cv : Covers M X F R := by
    intro B sub
    obtain ⟨A,ha,e⟩ := p.cover B sub
    exact ⟨_,(read _).mpr ⟨A,ha,rfl⟩,e⟩
  apply p.down
  apply transversal z hf hk cv
  intro B C hb hc e
  obtain ⟨A,ha,rfl⟩ := (read _).mp hb
  obtain ⟨A',ha',rfl⟩ := (read _).mp hc
  obtain ⟨D,hd,k⟩ := (p.congr A A' ha ha').mpr e
  exact fun x hx => p.on_set A A' D ha ha' hd k x (p.common D hd x hx)

/- Every upper representative is the image of a lower representative.
It is the uniqueness of representatives, not surjectivity on events, that
upgrades coverage modulo the filter to equality. -/
include hf in
theorem onto_section {S} (s : Section M Y E S) (B) (hb : M.mem B (p.j S)) :
    ∃ A, M.mem A S ∧ p.j A = B := by
  have t := p.up S s
  obtain ⟨C,hc,e⟩ := p.cover B (t.bound B hb)
  obtain ⟨A,ha,d⟩ := s.cover C hc
  have h := (p.congr C A hc (s.bound A ha)).mp d
  have m := (p.mem S s.bound A (s.bound A ha)).mpr ha
  exact ⟨A,ha,t.unique _ _ m hb (turn (compose hf e h))⟩

include z hf in
theorem patterns (em : ∀ P : Prop, P ∨ ¬P) {S} (s : Section M Y E S)
    (x) (hx : M.mem x K) (C) (hc : M.mem C F) :
    ∃ y, M.mem y C ∧ ∀ B, M.mem B (p.j S) → (M.mem x B ↔ M.mem y B) := by
  let g := p.graph
  obtainₛ D, hd := ⟪A ∈ S | ∃ B, (∃ t ∈ g, KPair_d(t, A, B)) ∧ x ∈ B⟫
  have ds : M.MemberSubset D S := fun A ha => ((hd A).mp ha).1
  have pat : Pattern M (p.j S) (p.j D) x := by
    intro B hb
    obtain ⟨A,ha,rfl⟩ := p.onto_section hf s B hb
    have ay := s.bound A ha
    rw [p.mem D (fun V hv => s.bound V (ds V hv)) A ay]
    constructor
    · intro h
      obtain ⟨_,V,entry,xv⟩ := (hd A).mp h
      have e := (p.graph_spec A ay V).mp entry
      exact e.symm ▸ xv
    · exact fun xA => (hd A).mpr ⟨ha,_,(p.graph_spec A ay _).mpr rfl,xA⟩
  rcases em (∃ y, M.mem y C ∧ Pattern M (p.j S) (p.j D) y) with yes | no
  · obtain ⟨y,hy,k⟩ := yes
    exact ⟨y,hy,fun B hb => (pat B hb).symm.trans (k B hb)⟩
  · obtain ⟨U,hu,miss⟩ := p.reflect_miss S D s.bound ds
      ⟨C,hc,fun y hy py' => no ⟨y,hy,py'⟩⟩
    exact False.elim (p.push_miss S D U s.bound ds hu miss x (p.common _ hu _ hx) pat)

include p z hf hk in
theorem atomic (em : ∀ P : Prop, P ∨ ¬P) : Atomic M X F := by
  obtain ⟨S,s⟩ := p.lower_section z hf hk
  exact atomic_of_patterns z em hf hk (p.up S s).cover (p.patterns z hf em s)

end RankMap
end Goldberg.Internal
