import KYSyntacticInternalZF

/-! Bounded Boolean recursion inside arbitrary membership models.
Correct partial tables are collected by internal Power Set and Separation.
All induction is on model-owned definable subsets. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalTables
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax InternalZF
open GroundOrbit (relabel realize_relabel)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1400000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

structure Rule (k : ℕ) where
  nodes : A
  keys : A
  env : Fin k → A
  lowerF : Formula (k+2)
  bitF : Formula (k+3)

variable {k : ℕ} (B : Rule (A:=A) k)

def lower (b a : A) : Prop := realize R B.lowerF (extend b (extend a B.env))
def bit (a t i : A) : Prop := realize R B.bitF (extend a (extend t (extend i B.env)))

def lowerAt {n} (b a : Fin n) (v : Fin k → Fin n) : Formula n :=
  relabel (Fin.cons b (Fin.cons a v)) B.lowerF

def bitAt {n} (a t i : Fin n) (v : Fin k → Fin n) : Formula n :=
  relabel (Fin.cons a (Fin.cons t (Fin.cons i v))) B.bitF

theorem realize_lowerAt {n} (b a : Fin n) (v : Fin k → Fin n) (ρ : Fin n → A) (h : ρ ∘ v = B.env) :
    realize R (lowerAt B b a v) ρ ↔ lower R B (ρ b) (ρ a) := by
  rw [lowerAt,lower,realize_relabel]
  have e : ρ ∘ Fin.cons b (Fin.cons a v) = extend (ρ b) (extend (ρ a) B.env) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun l => congrFun h l) j) i
  rw [e]

theorem realize_bitAt {n} (a t i : Fin n) (v : Fin k → Fin n) (ρ : Fin n → A) (h : ρ ∘ v = B.env) :
    realize R (bitAt B a t i v) ρ ↔ bit R B (ρ a) (ρ t) (ρ i) := by
  rw [bitAt,bit,realize_relabel]
  have e : ρ ∘ Fin.cons a (Fin.cons t (Fin.cons i v)) = extend (ρ a) (extend (ρ t) (extend (ρ i) B.env)) := by
    funext q
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.cases rfl (fun s => congrFun h s) l) j) q
  rw [e]

def Good (d t : A) : Prop :=
  sub R d B.nodes ∧ sub R t (product R M d B.keys) ∧
    (∀ a, R a d → ∀ b, R b B.nodes → lower R B b a → R b d) ∧
    ∀ a, R a d → ∀ i, R i B.keys → (R (pair R M a i) t ↔ bit R B a t i)

def LocalRule : Prop :=
  ∀ a, R a B.nodes → ∀ i, R i B.keys → ∀ T U,
    (∀ b, R b B.nodes → lower R B b a → ∀ j, R j B.keys → (R (pair R M b j) T ↔ R (pair R M b j) U)) →
    (bit R B a T i ↔ bit R B a U i)

def productBoundAt {n} (t d keys : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (.mem 0 t.succ)
    (.ex (.ex ((Formula.mem 1 d.succ.succ.succ).and
      ((Formula.mem 0 keys.succ.succ.succ).and (pairAt 2 1 0))))))

theorem realize_productBoundAt {n} (t d keys : Fin n) (ρ : Fin n → A) :
    realize R (productBoundAt t d keys) ρ ↔ sub R (ρ t) (product R M (ρ d) (ρ keys)) := by
  simp only [productBoundAt,Axioms.realize_all,Axioms.realize_imp,realize,realize_pairAt_any R M]
  exact forall_congr' (fun z => imp_congr_right (fun _ => (mem_product R M _ _ z).symm))

def goodAt {n} (d t nodes keys : Fin n) (v : Fin k → Fin n) : Formula n :=
  (subAt d nodes).and ((productBoundAt t d keys).and
    ((Axioms.all (Axioms.imp (.mem 0 d.succ)
      (Axioms.all (Axioms.imp
        ((Formula.mem 0 nodes.succ.succ).and
          (lowerAt B 0 1 (fun i => (v i).succ.succ))) (.mem 0 d.succ.succ))))).and
    (Axioms.all (Axioms.imp (.mem 0 d.succ)
      (Axioms.all (Axioms.imp (.mem 0 keys.succ.succ)
        (Axioms.equiv (pairMemAt t.succ.succ 1 0) (bitAt B 1 t.succ.succ 0 (fun i => (v i).succ.succ)))))))))

theorem realize_goodAt {n} (d t nodes keys : Fin n) (v : Fin k → Fin n) (ρ : Fin n → A)
    (hn : ρ nodes = B.nodes) (hk : ρ keys=B.keys) (h : ρ ∘ v = B.env) :
    realize R (goodAt B d t nodes keys v) ρ ↔ Good R M B (ρ d) (ρ t) := by
  simp only [goodAt,Good,realize_subAt,realize_productBoundAt R M,realize,Axioms.realize_all,
    Axioms.realize_imp,Axioms.realize_equiv,realize_pairMemAt_any R M]
  change (sub R (ρ d) (ρ nodes) ∧ sub R (ρ t) (product R M (ρ d) (ρ keys)) ∧
    (∀ a, R a (ρ d) → ∀ b, (R b (ρ nodes) ∧ realize R
      (lowerAt B 0 1 (fun i => (v i).succ.succ)) (extend b (extend a ρ))) → R b (ρ d)) ∧
    (∀ a, R a (ρ d) → ∀ i, R i (ρ keys) → (R (pair R M a i) (ρ t) ↔ realize R
      (bitAt B 1 t.succ.succ 0 (fun j => (v j).succ.succ)) (extend i (extend a ρ))))) ↔ _
  rw [hn,hk]
  refine Iff.rfl.and (Iff.rfl.and (and_congr ?_ ?_))
  · exact forall_congr' fun a => imp_congr_right (fun _ => (forall_congr' fun b =>
      ⟨fun H hb hl => H ⟨hb,(realize_lowerAt R B 0 1 (fun i => (v i).succ.succ) (extend b (extend a ρ)) h).2 hl⟩,
       fun H hh => H hh.1 ((realize_lowerAt R B 0 1 (fun i => (v i).succ.succ) (extend b (extend a ρ)) h).1 hh.2)⟩))
  · exact forall_congr' fun a => imp_congr_right (fun _ => (forall_congr' fun i =>
      imp_congr_right (fun _ => iff_congr Iff.rfl
        (realize_bitAt R B 1 t.succ.succ 0 (fun j => (v j).succ.succ) (extend i (extend a ρ)) h))))

/-- Pair of rows cannot disagree on a common domain. Minimality is
applied only to the internally separated set of counterexamples. -/
theorem good_agree (hWF : SetWF R B.nodes (lower R B)) (hLocal : LocalRule R M B)
    {d t e u : A} (g : Good R M B d t) (h : Good R M B e u) :
    ∀ a, R a d → R a e → ∀ i, R i B.keys → (R (pair R M a i) t ↔ R (pair R M a i) u) := by
  let disagreement (a : A) := R a d ∧ R a e ∧ ∃ i, R i B.keys ∧
    ¬ (R (pair R M a i) t ↔ R (pair R M a i) u)
  let φ : Formula 6 :=
    (Formula.mem 0 1).and ((Formula.mem 0 2).and
      (.ex ((Formula.mem 0 4).and (.not
        (Axioms.equiv (pairMemAt 5 1 0) (pairMemAt 6 1 0))))))
  let test : Def R disagreement := ⟨5,φ,![d,e,B.keys,t,u],by
    intro a
    simp only [φ,disagreement,realize,Axioms.realize_equiv,realize_pairMemAt_any R M]
    rfl⟩
  let bad := sep R M B.nodes test
  have hb (a : A) : R a bad ↔ R a B.nodes ∧ disagreement a := mem_sep R M _ _ a
  have hsub : sub R bad B.nodes := fun a ha => ((hb a).1 ha).1
  intro a ha he i hi
  by_contra hf
  obtain ⟨x,hx,hmin⟩ := hWF bad hsub ⟨a,(hb a).2 ⟨g.1 a ha,ha,he,i,hi,hf⟩⟩
  obtain ⟨hxn,hxd,hxe,j,hj,hd⟩ := (hb x).1 hx
  apply hd
  refine (g.2.2.2 x hxd j hj).trans ((hLocal x hxn j hj t u ?_).trans (h.2.2.2 x hxe j hj).symm)
  intro b hbn hbx l hl
  by_contra hh
  exact hmin b ((hb b).2 ⟨hbn,g.2.2.1 x hxd b hbn hbx,h.2.2.1 x hxe b hbn hbx,l,hl,hh⟩) hbx

#print axioms good_agree

private def projectionAt {n} (second : Bool) (z families : Fin n) : Formula n :=
  .ex (.ex ((pairMemAt families.succ.succ 1 0).and (.mem z.succ.succ (if second then 0 else 1))))

private theorem realize_projectionAt {n} (second : Bool) (z families : Fin n) (ρ : Fin n → A) :
    realize R (projectionAt second z families) ρ ↔
      ∃ d t, R (pair R M d t) (ρ families) ∧ R (ρ z) (if second then t else d) := by
  cases second <;> simp only [projectionAt,realize,realize_pairMemAt_any R M,Bool.false_eq_true,
    ↓reduceIte] <;> rfl

noncomputable def projected (second : Bool) (families bound : A) : A :=
  sep R M bound (show Def R (fun z => ∃ d t, R (pair R M d t) families ∧
    R z (if second then t else d)) from
    ⟨1,projectionAt second 0 1,fun _ => families,fun z => realize_projectionAt R M second 0 1 (extend z (fun _ => families))⟩)

theorem mem_projected (second : Bool) (families bound z : A) :
    R z (projected R M second families bound) ↔ R z bound ∧
      ∃ d t, R (pair R M d t) families ∧ R z (if second then t else d) :=
  mem_sep R M _ _ z

def familyEntryAt {n} (x nodes keys : Fin n) (v : Fin k → Fin n) : Formula n :=
  .ex (.ex ((pairAt x.succ.succ 1 0).and
    (goodAt B 1 0 nodes.succ.succ keys.succ.succ (fun i => (v i).succ.succ))))

theorem realize_familyEntryAt {n} (x nodes keys : Fin n) (v : Fin k → Fin n) (ρ : Fin n → A)
    (hn : ρ nodes=B.nodes) (hk : ρ keys=B.keys) (h : ρ ∘ v=B.env) :
    realize R (familyEntryAt B x nodes keys v) ρ ↔ ∃ d t, ρ x=pair R M d t ∧ Good R M B d t := by
  simp only [familyEntryAt,realize,realize_pairAt_any R M]
  exact exists_congr (fun d => exists_congr fun t =>
    Iff.rfl.and (realize_goodAt R M B 1 0 _ _ _ (extend t (extend d ρ)) hn hk h))

private def eBase (nodes keys : A) (η : Fin k → A) : Fin (k+2) → A :=
  extend nodes (extend keys η)

private def shift3 (i : Fin k) : Fin (k+3) := i.succ.succ.succ

/-- Internal total recursion on a set-bounded Boolean table. It uses no
external well-foundedness and no external family of model sets. -/
theorem total_table (hWF : SetWF R B.nodes (lower R B)) (hLocal : LocalRule R M B) :
    ∃ t, Good R M B B.nodes t := by
  let K := product R M B.nodes B.keys
  let bound := product R M (power R M B.nodes) (power R M K)
  let goodPair : Def R (fun x => ∃ d t, x=pair R M d t ∧ Good R M B d t) :=
    ⟨k+2,familyEntryAt B 0 1 2 shift3,eBase B.nodes B.keys B.env,
      fun x => realize_familyEntryAt R M B 0 1 2 _ (extend x (eBase B.nodes B.keys B.env)) rfl rfl rfl⟩
  let S := sep R M bound goodPair
  have hS (d t : A) : R (pair R M d t) S ↔ Good R M B d t := by
    rw [mem_sep R M]
    constructor
    · rintro ⟨_,e,u,he,h⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M he
      exact h
    · intro h
      have hsub : sub R t K := by
        intro x hx
        obtain ⟨a,i,ha,hi,rfl⟩ := (mem_product R M _ _ _).1 (h.2.1 x hx)
        exact (pair_mem_product R M _ _ _ _).2 ⟨h.1 a ha,hi⟩
      exact ⟨(pair_mem_product R M _ _ _ _).2
        ⟨(mem_power R M _ _).2 h.1,(mem_power R M _ _).2 hsub⟩,d,t,rfl,h⟩
  let D := projected R M false S B.nodes
  let T := projected R M true S K
  have hD (a : A) : R a D ↔ ∃ d t, Good R M B d t ∧ R a d := by
    rw [mem_projected R M]
    simp only [Bool.false_eq_true, ↓reduceIte, hS]
    exact ⟨And.right,fun ⟨d,t,h,ha⟩ => ⟨h.1 a ha,d,t,h,ha⟩⟩
  have hT (x : A) : R x T ↔ ∃ d t, Good R M B d t ∧ R x t := by
    rw [mem_projected R M]
    simp only [↓reduceIte,hS]
    refine ⟨And.right,fun ⟨d,t,h,hx⟩ => ⟨?_,d,t,h,hx⟩⟩
    obtain ⟨a,i,ha,hi,rfl⟩ := (mem_product R M _ _ _).1 (h.2.1 x hx)
    exact (pair_mem_product R M _ _ _ _).2 ⟨h.1 a ha,hi⟩
  have same {d t : A} (g : Good R M B d t) (a : A) (ha : R a d) (i : A) (hi : R i B.keys) :
      R (pair R M a i) T ↔ R (pair R M a i) t := by
    constructor
    · intro ht
      obtain ⟨e,u,h,hu⟩ := (hT _).1 ht
      have hae := ((pair_mem_product R M _ _ _ _).1 (h.2.1 _ hu)).1
      exact (good_agree R M B hWF hLocal h g a hae ha i hi).1 hu
    · exact fun ht => (hT _).2 ⟨d,t,g,ht⟩
  have gT : Good R M B D T := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a ha
      obtain ⟨d,t,g,had⟩ := (hD a).1 ha
      exact g.1 a had
    · intro x hx
      obtain ⟨d,t,g,ht⟩ := (hT x).1 hx
      obtain ⟨a,i,ha,hi,rfl⟩ := (mem_product R M _ _ _).1 (g.2.1 x ht)
      exact (pair_mem_product R M _ _ _ _).2 ⟨(hD a).2 ⟨d,t,g,ha⟩,hi⟩
    · intro a ha b hb hba
      obtain ⟨d,t,g,had⟩ := (hD a).1 ha
      exact (hD b).2 ⟨d,t,g,g.2.2.1 a had b hb hba⟩
    · intro a ha i hi
      obtain ⟨d,t,g,had⟩ := (hD a).1 ha
      exact (same g a had i hi).trans ((g.2.2.2 a had i hi).trans
        (hLocal a (g.1 a had) i hi t T (fun b hb hl j hj => (same g b (g.2.2.1 a had b hb hl) j hj).symm)))
  let NotD : Def R (fun a => ¬ R a D) :=
    ⟨1,.not (.mem 0 1),fun _ => D,fun _ => Iff.rfl⟩
  let missing := sep R M B.nodes NotD
  have hmiss (a : A) : R a missing ↔ R a B.nodes ∧ ¬R a D := mem_sep R M _ _ a
  have all (a : A) (ha : R a B.nodes) : R a D := by
    by_contra hm
    obtain ⟨a',ha',hmin⟩ := hWF missing (fun z hz => ((hmiss z).1 hz).1)
      ⟨a,(hmiss a).2 ⟨ha,hm⟩⟩
    obtain ⟨han,hna⟩ := (hmiss a').1 ha'
    have lower_old (b : A) (hb : R b B.nodes) (hl : lower R B b a') : R b D := by
      by_contra hnb
      exact hmin b ((hmiss b).2 ⟨hb,hnb⟩) hl
    let RB := product R M (single R M a') B.keys
    let rowDef : Def R (fun z => ∃ i, z=pair R M a' i ∧ bit R B a' T i) :=
      ⟨k+2,.ex ((pairAt 1 2 0).and (bitAt B 2 3 0 (fun i => (i.succ.succ.succ).succ))),
        extend a' (extend T B.env),fun z => by
          simp only [realize,realize_pairAt_any R M]
          exact exists_congr (fun i => Iff.rfl.and (realize_bitAt R B 2 3 0 _
            (extend i (extend z (extend a' (extend T B.env)))) rfl))⟩
    let row := sep R M RB rowDef
    have hr (i : A) : R (pair R M a' i) row ↔ R i B.keys ∧ bit R B a' T i := by
      rw [mem_sep R M,pair_mem_product R M,mem_single R M]
      constructor
      · rintro ⟨⟨_,hi⟩,j,he,hj⟩
        exact ⟨hi,(pair_inj R M he).2.symm ▸ hj⟩
      · rintro ⟨hi,hb⟩
        exact ⟨⟨rfl,hi⟩,i,rfl,hb⟩
    let D' := union R M D (single R M a')
    let T' := union R M T row
    have hd' (x : A) : R x D' ↔ R x D ∨ x=a' := by rw [mem_union R M,mem_single R M]
    have ht' (z : A) : R z T' ↔ R z T ∨ R z row := mem_union R M _ _ _
    have oldBits (x : A) (hx : R x D) (i : A) :
        R (pair R M x i) T' ↔ R (pair R M x i) T := by
      rw [ht']
      refine ⟨fun h => h.elim id (fun hp => ?_),Or.inl⟩
      have he := (mem_single R M _ _).1 ((pair_mem_product R M _ _ _ _).1 ((mem_sep R M _ _ _).1 hp).1).1
      exact (hna (he ▸ hx)).elim
    have newBits (i : A) (hi : R i B.keys) :
        R (pair R M a' i) T' ↔ bit R B a' T i := by
      rw [ht',hr]
      refine ⟨fun h => h.elim (fun hh => ?_) And.right,fun hh => .inr ⟨hi,hh⟩⟩
      exact (hna ((pair_mem_product R M _ _ _ _).1 (gT.2.1 _ hh)).1).elim
    have newGood : Good R M B D' T' := by
      refine ⟨?_,?_,?_,?_⟩
      · intro x hx
        rcases (hd' x).1 hx with hx|rfl
        · exact gT.1 x hx
        · exact han
      · intro z hz
        rcases (ht' z).1 hz with hz|hz
        · obtain ⟨x,i,hx,hi,rfl⟩ := (mem_product R M _ _ _).1 (gT.2.1 z hz)
          exact (pair_mem_product R M _ _ _ _).2 ⟨(hd' x).2 (.inl hx),hi⟩
        · obtain ⟨x,i,hx,hi,rfl⟩ := (mem_product R M _ _ _).1 ((mem_sep R M _ _ _).1 hz).1
          exact (pair_mem_product R M _ _ _ _).2 ⟨(hd' x).2 (.inr ((mem_single R M _ _).1 hx)),hi⟩
      · intro x hx b hb hl
        rcases (hd' x).1 hx with hx|rfl
        · exact (hd' b).2 (.inl (gT.2.2.1 x hx b hb hl))
        · exact (hd' b).2 (.inl (lower_old b hb hl))
      · intro x hx i hi
        rcases (hd' x).1 hx with hx|he
        · exact (oldBits x hx i).trans ((gT.2.2.2 x hx i hi).trans
            (hLocal x (gT.1 x hx) i hi T T'
              (fun b hb hl j _ => (oldBits b (gT.2.2.1 x hx b hb hl) j).symm)))
        · subst x
          exact (newBits i hi).trans (hLocal a' han i hi T T'
            (fun b hb hl j _ => (oldBits b (lower_old b hb hl) j).symm))
    exact hna ((hD a').2 ⟨D',T',newGood,(hd' a').2 (.inr rfl)⟩)
  have he : D=B.nodes := ext R M _ _ (fun a => ⟨gT.1 a,all a⟩)
  exact ⟨T,he ▸ gT⟩

#print axioms total_table

end KaragilaYuan.SyntacticForcingModel.InternalTables

