import KYSyntacticInternalZF

/-! Bounded absoluteness and transport of "no new subsets" for an
arbitrary model of set theory. An end embedding of the membership relations
does not require either membership relation to be externally well-founded. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)

structure EndExtension where
  map : A ↪ B
  mem_iff : ∀ x y, S (map x) (map y) ↔ R x y
  lift_member : ∀ y z, S z (map y) → ∃ x, R x y ∧ map x = z

variable (e : EndExtension R S)

theorem EndExtension.sub_iff (x y : A) : sub S (e.map x) (e.map y) ↔ sub R x y := by
  constructor
  · intro h z hz
    exact (e.mem_iff _ _).1 (h _ ((e.mem_iff _ _).2 hz))
  · intro h b hb
    obtain ⟨a,ha,rfl⟩ := e.lift_member _ _ hb
    exact (e.mem_iff _ _).2 (h _ ha)

variable (M : WModelOfZF R) (N : WModelOfZF S)

theorem EndExtension.upair_map (x y : A) :
    e.map (upair R M x y) = upair S N (e.map x) (e.map y) := by
  apply ext S N
  intro b
  rw [mem_upair S N]
  constructor
  · intro hb
    obtain ⟨a,ha,rfl⟩ := e.lift_member _ _ hb
    exact ((mem_upair R M x y a).1 ha).elim
      (fun h => Or.inl (congrArg e.map h)) (fun h => Or.inr (congrArg e.map h))
  · rintro (rfl | rfl)
    · exact (e.mem_iff _ _).2 ((mem_upair R M x y x).2 (Or.inl rfl))
    · exact (e.mem_iff _ _).2 ((mem_upair R M x y y).2 (Or.inr rfl))

theorem EndExtension.pair_map (x y : A) :
    e.map (pair R M x y) = pair S N (e.map x) (e.map y) := by
  rw [pair, pair, e.upair_map R S M N, single, single,
    e.upair_map R S M N, e.upair_map R S M N]

theorem EndExtension.edge_iff (g x y : A) :
    S (pair S N (e.map x) (e.map y)) (e.map g) ↔ R (pair R M x y) g := by
  rw [← e.pair_map R S M N, e.mem_iff]

theorem EndExtension.product_map (x y : A) :
    e.map (product R M x y) = product S N (e.map x) (e.map y) := by
  apply ext S N
  intro b
  rw [mem_product S N]
  constructor
  · intro hb
    obtain ⟨a,ha,rfl⟩ := e.lift_member _ _ hb
    obtain ⟨s,t,hs,ht,rfl⟩ := (mem_product R M x y a).1 ha
    exact ⟨e.map s, e.map t, (e.mem_iff _ _).2 hs, (e.mem_iff _ _).2 ht, e.pair_map R S M N _ _⟩
  · rintro ⟨c,d,hc,hd,rfl⟩
    obtain ⟨a,ha,rfl⟩ := e.lift_member _ _ hc
    obtain ⟨b,hb,rfl⟩ := e.lift_member _ _ hd
    rw [← e.pair_map R S M N, e.mem_iff]
    exact (pair_mem_product R M x y a b).2 ⟨ha,hb⟩

/-- No new subsets are asserted at a *particular old object*, not
for all extension subsets in the ambient Lean type. -/
def NoNewSubsetsAt (d : A) : Prop :=
  ∀ z, sub S z (e.map d) → ∃ x, e.map x = z

private def imageF : Formula 3 :=
  .ex (.and (.mem 0 3) (pairMemAt 2 0 1))

private def preimageF : Formula 3 :=
  .ex (.and (.mem 0 3) (pairMemAt 2 1 0))

include N in
/-- If the extension adds no subsets of κ, it adds no subsets of any
old set having an old coded injective map into κ. The bounds are
computed internally; neither ordinal externality nor Choice is needed. -/
theorem EndExtension.noNewSubsetsAt_of_old_injection
    {d κ g : A} (hκ : NoNewSubsetsAt R S e κ) (f : A → A)
    (hcod : ∀ x, R x d → R (f x) κ)
    (hgraph : ∀ x y, R x d → R y κ → (R (pair R M x y) g ↔ y = f x))
    (hinj : ∀ x y, R x d → R y d → f x = f y → x = y) :
    NoNewSubsetsAt R S e d := by
  intro z hz
  have hIm : Def S (fun b => ∃ c, S c z ∧ S (pair S N c b) (e.map g)) :=
    ⟨2,imageF,extend (e.map g) (extend z Axioms.emptyEnv),by
      intro b
      simp only [imageF,realize,realize_pairMemAt_any S N]
      rfl⟩
  let w := sep S N (e.map κ) hIm
  have hw : sub S w (e.map κ) := fun b hb => ((mem_sep S N _ hIm _).1 hb).1
  obtain ⟨old, hold⟩ := hκ w hw
  have hPre : Def R (fun a => ∃ b, R b old ∧ R (pair R M a b) g) :=
    ⟨2,preimageF,extend g (extend old Axioms.emptyEnv),by
      intro a
      simp only [preimageF,realize,realize_pairMemAt_any R M]
      rfl⟩
  let oldz := sep R M d hPre
  refine ⟨oldz,ext S N _ _ ?_⟩
  intro b
  constructor
  · intro hb
    obtain ⟨a,ha,rfl⟩ := e.lift_member _ _ hb
    obtain ⟨had,c,hc,hcg⟩ := (mem_sep R M _ hPre _).1 ha
    have hcκ : R c κ := (e.mem_iff _ _).1 (hw _ (hold ▸ (e.mem_iff _ _).2 hc))
    have hcf := (hgraph _ _ had hcκ).1 hcg
    have hcW : S (e.map c) w := hold ▸ (e.mem_iff _ _).2 hc
    obtain ⟨_,b,hbz,hbg⟩ := (mem_sep S N _ hIm _).1 hcW
    obtain ⟨b,hbd,rfl⟩ := e.lift_member _ _ (hz _ hbz)
    have hcb := (hgraph _ _ hbd hcκ).1 ((e.edge_iff R S M N g b c).1 hbg)
    have hab := hinj _ _ had hbd (hcf.symm.trans hcb)
    exact hab.symm ▸ hbz
  · intro hb
    obtain ⟨a,ha,rfl⟩ := e.lift_member _ _ (hz _ hb)
    have hc := hcod a ha
    have hcg := (hgraph a (f a) ha hc).2 rfl
    have hcW : S (e.map (f a)) w :=
      (mem_sep S N _ hIm _).2 ⟨(e.mem_iff _ _).2 hc,e.map a,hb,
        (e.edge_iff R S M N g a _).2 hcg⟩
    have hcOld : R (f a) old := (e.mem_iff _ _).1 (hold.symm ▸ hcW)
    exact (e.mem_iff _ _).2 ((mem_sep R M _ hPre _).2 ⟨ha,f a,hcOld,hcg⟩)

/-- A well-order relation presented by an old internal graph is
well-founded in the old model if the extension sees well-foundedness.
Only old subsets are tested in the conclusion. -/
theorem EndExtension.reflect_setWF_of_graph {d g : A}
    (h : SetWF S (e.map d) (fun x y => S (pair S N x y) (e.map g))) :
    SetWF R d (fun x y => R (pair R M x y) g) := by
  intro a ha hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨b,hba,hmin⟩ := h (e.map a) ((e.sub_iff R S a d).2 ha)
    ⟨e.map x,(e.mem_iff _ _).2 hx⟩
  obtain ⟨b,hba,rfl⟩ := e.lift_member _ _ hba
  exact ⟨b,(e.mem_iff _ _).1 hba,fun y hy hlt => hmin _ ((e.mem_iff _ _).2 hy) ((e.edge_iff R S M N g y b).2 hlt)⟩

private def pullbackEntry : Formula 2 :=
  .ex (.ex (.ex (.ex
    (.and (pairAt 4 3 2)
      (.and (pairMemAt 5 3 1) (.and (pairMemAt 5 2 0) (.mem 1 0)))))))

private theorem realize_pullbackEntry (z f : B) :
    realize S pullbackEntry (extend z (extend f Axioms.emptyEnv)) ↔
      ∃ x y s t, z = pair S N x y ∧ S (pair S N x s) f ∧ S (pair S N y t) f ∧ S s t := by
  simp only [pullbackEntry, realize, realize_pairMemAt_any S N, realize_pairAt_any S N]
  rfl

/-- Form the old pulled-back order when the extension exhibits a coded
map into an internally well-founded ordinal. It suffices to know that the
extension has no new subsets of the old domain's square. -/
theorem EndExtension.owned_pullback_order {d : A} {ell f : B} (g : B → B)
    (hold : NoNewSubsetsAt R S e (product R M d d))
    (hcod : ∀ x, S x (e.map d) → S (g x) ell)
    (hgraph : ∀ x y, S x (e.map d) → (S (pair S N x y) f ↔ y = g x))
    (hell : SetWF S ell S) :
    ∃ r : A, sub R r (product R M d d) ∧
      (∀ x y, R x d → R y d → (R (pair R M x y) r ↔ S (g (e.map x)) (g (e.map y)))) ∧
      SetWF R d (fun x y => R (pair R M x y) r) := by
  let D := product S N (e.map d) (e.map d)
  let P : Def S (fun z => ∃ x y s t, z = pair S N x y ∧ S (pair S N x s) f ∧
      S (pair S N y t) f ∧ S s t) :=
    ⟨1, pullbackEntry, extend f Axioms.emptyEnv, fun z => realize_pullbackEntry S N z f⟩
  let r' := sep S N D P
  have hSub' : sub S r' D := fun z hz => ((mem_sep S N D P z).1 hz).1
  obtain ⟨r, hr⟩ := hold r' (by simpa only [e.product_map R S M N] using hSub')
  have hExact (x y : B) (hx : S x (e.map d)) (hy : S y (e.map d)) :
      S (pair S N x y) r' ↔ S (g x) (g y) := by
    rw [mem_sep S N D P]
    constructor
    · rintro ⟨_, x', y', s, t, he, hs, ht, hst⟩
      obtain ⟨rfl,rfl⟩ := pair_inj S N he
      exact ((hgraph _ _ hx).1 hs) ▸ ((hgraph _ _ hy).1 ht) ▸ hst
    · intro hxy
      exact ⟨(pair_mem_product S N _ _ _ _).2 ⟨hx,hy⟩,x,y,g x,g y,rfl,
        (hgraph _ _ hx).2 rfl,(hgraph _ _ hy).2 rfl,hxy⟩
  have hWF' : SetWF S (e.map d) (fun x y => S (pair S N x y) (e.map r)) := by
    intro a ha hne
    let image : Def S (fun y => ∃ x, S x a ∧ S (pair S N x y) f) :=
      ⟨2,imageF,extend f (extend a Axioms.emptyEnv),by
        intro z
        simp only [imageF,realize,realize_pairMemAt_any S N]
        rfl⟩
    let b := sep S N ell image
    have hb : sub S b ell := fun y hy => ((mem_sep S N ell image y).1 hy).1
    obtain ⟨x,hx⟩ := hne
    have hxb : S (g x) b := (mem_sep S N ell image _).2
      ⟨hcod _ (ha _ hx),x,hx,(hgraph _ _ (ha _ hx)).2 rfl⟩
    obtain ⟨v,hv,hmin⟩ := hell b hb ⟨g x,hxb⟩
    obtain ⟨_, y, hy, hyf⟩ := (mem_sep S N ell image _).1 hv
    refine ⟨y,hy,fun w hw hwlt => ?_⟩
    have hwb : S (g w) b := (mem_sep S N ell image _).2
      ⟨hcod _ (ha _ hw),w,hw,(hgraph _ _ (ha _ hw)).2 rfl⟩
    have hey := (hgraph _ _ (ha _ hy)).1 hyf
    exact hmin _ hwb (hey.symm ▸ (hExact w y (ha _ hw) (ha _ hy)).1 (hr ▸ hwlt))
  refine ⟨r,(e.sub_iff R S _ _).1 ?_,?_,e.reflect_setWF_of_graph R S M N hWF'⟩
  · simpa only [hr, e.product_map R S M N] using hSub'
  · intro x y hx hy
    rw [← e.edge_iff R S M N,hr]
    exact hExact _ _ ((e.mem_iff _ _).2 hx) ((e.mem_iff _ _).2 hy)

#print axioms EndExtension.product_map
#print axioms EndExtension.noNewSubsetsAt_of_old_injection
#print axioms EndExtension.reflect_setWF_of_graph
#print axioms EndExtension.owned_pullback_order
end KaragilaYuan.SyntacticForcingModel.InternalZF
