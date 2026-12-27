import KYUltrapowerSentence
import KYTarskiFormation
import KYInternalHierarchy

/-! Uniform pure-membership syntax codebook. The syntax is formed inside the
set model from its own ω and V_ω. No predicate for external standardness. -/

namespace KYGroundModel.TarskiSyntax

open GroundDischarge GroundHS GroundOrbit KaragilaYuan.InternalLos
open UltrapowerSentence TarskiCertificate
open scoped Classical
noncomputable section
universe u

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def naturalCode (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

theorem naturalCode_mem_omega (n : ℕ) :
    naturalCode.{u} n∈Ordinal.omega0.{u}.toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)

theorem naturalCode_injective : Function.Injective (naturalCode.{u}) := by
  intro i j h
  exact_mod_cast (Ordinal.toZFSet_injective h)

theorem exists_naturalCode {x : ZFSet.{u}} (h : x∈Ordinal.omega0.{u}.toZFSet) :
    ∃ n : ℕ, x=naturalCode.{u} n := by
  obtain ⟨α,hα,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hα
  exact ⟨n,rfl⟩

def tagged (tag : ℕ) (x : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (naturalCode tag) x

def taggedTwo (tag : ℕ) (x y : ZFSet.{u}) : ZFSet.{u} := tagged tag (ZFSet.pair x y)

theorem tagged_eq {t s : ℕ} {x y : ZFSet.{u}} :
    tagged t x=tagged s y ↔ t=s ∧ x=y := by
  rw [tagged,tagged,ZFSet.pair_inj]
  exact and_congr_left' ⟨fun h => naturalCode_injective h,congrArg naturalCode⟩

theorem taggedTwo_eq {t s : ℕ} {a b c d : ZFSet.{u}} :
    taggedTwo t a b=taggedTwo s c d ↔ t=s ∧ a=c ∧ b=d := by
  rw [taggedTwo,taggedTwo,tagged_eq,ZFSet.pair_inj]

def code : Expr → ZFSet.{u}
  | .eq i j => taggedTwo 0 (naturalCode i) (naturalCode j)
  | .mem i j => taggedTwo 1 (naturalCode i) (naturalCode j)
  | .neg a => tagged 2 (code a)
  | .conj a b => taggedTwo 3 (code a) (code b)
  | .ex a => tagged 4 (code a)

theorem code_injective : Function.Injective code.{u} := by
  intro a
  induction a with
  | eq i j =>
    intro b h
    cases b <;> simp only [code,taggedTwo,tagged_eq,ZFSet.pair_inj] at h
    · exact congrArg₂ Expr.eq (naturalCode_injective h.2.1) (naturalCode_injective h.2.2)
    all_goals omega
  | mem i j =>
    intro b h
    cases b <;> simp only [code,taggedTwo,tagged_eq,ZFSet.pair_inj] at h
    · omega
    · exact congrArg₂ Expr.mem (naturalCode_injective h.2.1) (naturalCode_injective h.2.2)
    all_goals omega
  | neg a ih =>
    intro b h
    cases b <;> simp only [code,taggedTwo,tagged_eq] at h
    · omega
    · omega
    · exact congrArg Expr.neg (ih h.2)
    all_goals omega
  | conj a b iha ihb =>
    intro c h
    cases c <;> simp only [code,taggedTwo,tagged_eq,ZFSet.pair_inj] at h
    · omega
    · omega
    · omega
    · exact congrArg₂ Expr.conj (iha h.2.1) (ihb h.2.2)
    · omega
  | ex a ih =>
    intro b h
    cases b <;> simp only [code,taggedTwo,tagged_eq] at h
    · omega
    · omega
    · omega
    · omega
    · exact congrArg Expr.ex (ih h.2)

theorem left_rank_lt_pair (a b : ZFSet.{u}) : a.rank<(ZFSet.pair a b).rank := by
  exact (ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.mpr rfl :
    a∈({a} : ZFSet.{u}))).trans (ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (.inl rfl) :
      ({a} : ZFSet.{u})∈ZFSet.pair a b))

theorem right_rank_lt_pair (a b : ZFSet.{u}) : b.rank<(ZFSet.pair a b).rank := by
  exact (ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (.inr rfl) : b∈({a,b} : ZFSet.{u}))).trans
    (ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (.inr rfl) : ({a,b} : ZFSet.{u})∈ZFSet.pair a b))

private theorem pair_rank_lt_omega {a b : ZFSet.{u}}
    (ha : a.rank<Ordinal.omega0) (hb : b.rank<Ordinal.omega0) :
    (ZFSet.pair a b).rank<Ordinal.omega0 := by
  have hs {r : Ordinal.{u}} (h : r<Ordinal.omega0) : Order.succ r<Ordinal.omega0 := by
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp h
    rw [Order.succ_eq_add_one,←Nat.cast_succ]
    exact Ordinal.natCast_lt_omega0 _
  unfold ZFSet.pair
  rw [ZFSet.rank_pair,ZFSet.rank_singleton,ZFSet.rank_pair]
  exact max_lt (hs (hs ha)) (hs (max_lt (hs ha) (hs hb)))

theorem code_rank_lt_omega (a : Expr) : (code.{u} a).rank<Ordinal.omega0 := by
  have hn (i : ℕ) : (naturalCode.{u} i).rank<Ordinal.omega0 := by
    simpa only [naturalCode,Ordinal.rank_toZFSet] using Ordinal.natCast_lt_omega0.{u} i
  induction a with
  | eq i j | mem i j =>
    exact pair_rank_lt_omega (hn _) (pair_rank_lt_omega (hn i) (hn j))
  | neg a ih | ex a ih => exact pair_rank_lt_omega (hn _) ih
  | conj a b iha ihb => exact pair_rank_lt_omega (hn _) (pair_rank_lt_omega iha ihb)

include M in
theorem naturalCode_ground (n : ℕ) : naturalCode.{u} n∈C.ground :=
  C.transitive (naturalCode_mem_omega n) (CriticalSentenceParts.actual_omega_ground C M)

include M in
theorem code_ground (a : Expr) : code.{u} a∈C.ground := by
  induction a with
  | eq i j | mem i j =>
    exact rawPair_ground C M (naturalCode_ground C M _)
      (rawPair_ground C M (naturalCode_ground C M i) (naturalCode_ground C M j))
  | neg a ih | ex a ih => exact rawPair_ground C M (naturalCode_ground C M _) ih
  | conj a b iha ihb =>
    exact rawPair_ground C M (naturalCode_ground C M _) (rawPair_ground C M iha ihb)

noncomputable def atom (n : ℕ) : GroundType C := ⟨_,naturalCode_ground C M n⟩

noncomputable def node (a : Expr) : GroundType C := ⟨_,code_ground C M a⟩

theorem node_injective : Function.Injective (node C M) :=
  fun _ _ h => code_injective (congrArg Subtype.val h)


def doubleAt {n} (f tag x y : Fin n) : Formula n :=
  .ex (.and (pairAt 0 x.succ y.succ) (pairAt f.succ tag.succ 0))

include M in
theorem realize_doubleAt {n} (f tag x y : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (doubleAt f tag x y) ρ ↔
      (ρ f).val=ZFSet.pair (ρ tag).val (ZFSet.pair (ρ x).val (ρ y).val) := by
  simp only [doubleAt,realize,ground_realize_pairAt C M]
  change (∃ z : GroundType C, z.val=ZFSet.pair (ρ x).val (ρ y).val ∧
    (ρ f).val=ZFSet.pair (ρ tag).val z.val) ↔ _
  exact ⟨fun ⟨z,h₁,h₂⟩ => h₁ ▸ h₂,fun h =>
    ⟨⟨_,rawPair_ground C M (ρ x).property (ρ y).property⟩,rfl,h⟩⟩

def unaryAt {n} (f B tag : Fin n) : Formula n :=
  boundedEx B (pairAt f.succ tag.succ 0)

def binaryAt {n} (f B tag : Fin n) : Formula n :=
  boundedEx B (boundedEx B.succ (doubleAt f.succ.succ tag.succ.succ 1 0))

def localSyntaxAt {n} (f Ω B : Fin n) (τ : Fin 5 → Fin n) : Formula n :=
  Axioms.disj (binaryAt f Ω (τ 0))
    (Axioms.disj (binaryAt f Ω (τ 1))
      (Axioms.disj (unaryAt f B (τ 2))
        (Axioms.disj (binaryAt f B (τ 3)) (unaryAt f B (τ 4)))))

def Unary (f B tag : GroundType C) : Prop :=
  ∃ a : GroundType C, a.val∈B.val ∧ f.val=ZFSet.pair tag.val a.val

def Binary (f B tag : GroundType C) : Prop :=
  ∃ a : GroundType C, a.val∈B.val ∧
    ∃ b : GroundType C, b.val∈B.val ∧ f.val=ZFSet.pair tag.val (ZFSet.pair a.val b.val)

def Constructor (f Ω B : GroundType C) (τ : Fin 5 → GroundType C) : Prop :=
  Binary C f Ω (τ 0) ∨ Binary C f Ω (τ 1) ∨ Unary C f B (τ 2) ∨
    Binary C f B (τ 3) ∨ Unary C f B (τ 4)

include M in
theorem realize_unaryAt {n} (f B tag : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (unaryAt f B tag) ρ ↔ Unary C (ρ f) (ρ B) (ρ tag) := by
  simp only [unaryAt,Unary,realize_boundedEx C,ground_realize_pairAt C M]
  rfl

include M in
theorem realize_binaryAt {n} (f B tag : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (binaryAt f B tag) ρ ↔ Binary C (ρ f) (ρ B) (ρ tag) := by
  simp only [binaryAt,Binary,realize_boundedEx C,realize_doubleAt C M]
  rfl

include M in
theorem realize_localSyntaxAt {n} (f Ω B : Fin n) (τ : Fin 5 → Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (localSyntaxAt f Ω B τ) ρ ↔ Constructor C (ρ f) (ρ Ω) (ρ B) (ρ ∘ τ) := by
  simp only [localSyntaxAt,Constructor,Axioms.realize_disj,realize_unaryAt C M,realize_binaryAt C M]
  rfl

def closedSyntaxAt {n} (B Ω : Fin n) (τ : Fin 5 → Fin n) : Formula n :=
  boundedAll B (localSyntaxAt 0 Ω.succ B.succ (fun i => (τ i).succ))

def validSyntaxAt {n} (f Ω : Fin n) (τ : Fin 5 → Fin n) : Formula n :=
  .ex (.and (.mem f.succ 0) (closedSyntaxAt 0 Ω.succ (fun i => (τ i).succ)))

def ClosedSyntax (B Ω : GroundType C) (τ : Fin 5 → GroundType C) : Prop :=
  ∀ f : GroundType C, f.val∈B.val → Constructor C f Ω B τ

def ValidSyntax (f Ω : GroundType C) (τ : Fin 5 → GroundType C) : Prop :=
  ∃ B : GroundType C, f.val∈B.val ∧ ClosedSyntax C B Ω τ

include M in
theorem realize_closedSyntaxAt {n} (B Ω : Fin n) (τ : Fin 5 → Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (closedSyntaxAt B Ω τ) ρ ↔ ClosedSyntax C (ρ B) (ρ Ω) (ρ ∘ τ) := by
  simp only [closedSyntaxAt,ClosedSyntax,realize_boundedAll C,realize_localSyntaxAt C M]
  rfl

include M in
theorem realize_validSyntaxAt {n} (f Ω : Fin n) (τ : Fin 5 → Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (validSyntaxAt f Ω τ) ρ ↔ ValidSyntax C (ρ f) (ρ Ω) (ρ ∘ τ) := by
  simp only [validSyntaxAt,ValidSyntax,realize,realize_closedSyntaxAt C M]
  rfl

noncomputable def omegaObj : GroundType C :=
  ⟨_,CriticalSentenceParts.actual_omega_ground C M⟩

noncomputable def canonicalTags : Fin 5 → GroundType C :=
  fun i => atom C M i.val

theorem valid_sound (f : GroundType C) (h : ValidSyntax C f (omegaObj C M) (canonicalTags C M)) :
    ∃ a : Expr, f=node C M a := by
  obtain ⟨B,hf,hB⟩ := h
  let R (p q : GroundType C) := p.val.rank<q.val.rank
  have wf : WellFounded R := InvImage.wf (fun p : GroundType C => p.val.rank) Ordinal.lt_wf
  induction f using wf.induction with
  | h f ih =>
    rcases hB f hf with he | hm | hn | hc | hx
    · obtain ⟨i,hi,j,hj,hf⟩ := he
      obtain ⟨a,ha⟩ := exists_naturalCode hi
      obtain ⟨b,hb⟩ := exists_naturalCode hj
      exact ⟨.eq a b,Subtype.ext (hf.trans (by rw [ha,hb]; rfl))⟩
    · obtain ⟨i,hi,j,hj,hf⟩ := hm
      obtain ⟨a,ha⟩ := exists_naturalCode hi
      obtain ⟨b,hb⟩ := exists_naturalCode hj
      exact ⟨.mem a b,Subtype.ext (hf.trans (by rw [ha,hb]; rfl))⟩
    · obtain ⟨a,ha,hf⟩ := hn
      have hr : R a f := by
        change a.val.rank<f.val.rank
        rw [hf]
        exact right_rank_lt_pair _ _
      obtain ⟨p,hp⟩ := ih a hr ha
      exact ⟨.neg p,Subtype.ext (hf.trans (by rw [hp]; rfl))⟩
    · obtain ⟨a,ha,b,hb,hf⟩ := hc
      have hr := right_rank_lt_pair ((canonicalTags C M 3).val) (ZFSet.pair a.val b.val)
      have h₁ : R a f := by
        change a.val.rank<f.val.rank
        rw [hf]
        exact (left_rank_lt_pair a.val b.val).trans hr
      have h₂ : R b f := by
        change b.val.rank<f.val.rank
        rw [hf]
        exact (right_rank_lt_pair a.val b.val).trans hr
      obtain ⟨p,hp⟩ := ih a h₁ ha
      obtain ⟨q,hq⟩ := ih b h₂ hb
      exact ⟨.conj p q,Subtype.ext (hf.trans (by rw [hp,hq]; rfl))⟩
    · obtain ⟨a,ha,hf⟩ := hx
      have hr : R a f := by
        change a.val.rank<f.val.rank
        rw [hf]
        exact right_rank_lt_pair _ _
      obtain ⟨p,hp⟩ := ih a hr ha
      exact ⟨.ex p,Subtype.ext (hf.trans (by rw [hp]; rfl))⟩

theorem constructor_mono {f Ω B D : GroundType C} {τ : Fin 5 → GroundType C}
    (h : B.val⊆D.val) : Constructor C f Ω B τ → Constructor C f Ω D τ := by
  rintro (a|b|⟨p,hp,e⟩|⟨p,hp,q,hq,e⟩|⟨p,hp,e⟩)
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl ⟨p,h hp,e⟩))
  · exact .inr (.inr (.inr (.inl ⟨p,h hp,q,h hq,e⟩)))
  · exact .inr (.inr (.inr (.inr ⟨p,h hp,e⟩)))


include M in
private noncomputable def singletonObj (f : GroundType C) : GroundType C :=
  ⟨{f.val},singleton_ground C M f.property⟩

include M in
private noncomputable def unionObj (x y : GroundType C) : GroundType C :=
  ⟨x.val∪y.val,by
    simpa only [ZFSet.sUnion_pair] using sUnion_ground C M (pair_ground C M x.property y.property)⟩

private theorem mem_unionObj {x y : GroundType C} {z : ZFSet.{u}} :
    z∈(unionObj C M x y).val ↔ z∈x.val ∨ z∈y.val :=
  ZFSet.mem_union

theorem closed_union {A B Ω : GroundType C} {τ : Fin 5 → GroundType C}
    (hA : ClosedSyntax C A Ω τ) (hB : ClosedSyntax C B Ω τ) :
    ClosedSyntax C (unionObj C M A B) Ω τ := by
  intro f h
  rcases (mem_unionObj C M).mp h with ha|hb
  · exact constructor_mono C (fun _ hz => (mem_unionObj C M).mpr (.inl hz)) (hA f ha)
  · exact constructor_mono C (fun _ hz => (mem_unionObj C M).mpr (.inr hz)) (hB f hb)

include M in
theorem valid_intro {f B Ω : GroundType C} {τ : Fin 5 → GroundType C}
    (hB : ClosedSyntax C B Ω τ) (hf : Constructor C f Ω B τ) :
    ValidSyntax C f Ω τ := by
  refine ⟨unionObj C M (singletonObj C M f) B,(mem_unionObj C M).mpr (.inl
    (ZFSet.mem_singleton.mpr rfl)),?_⟩
  intro g hg
  have hsub : B.val⊆(unionObj C M (singletonObj C M f) B).val :=
    fun _ hz => (mem_unionObj C M).mpr (.inr hz)
  apply constructor_mono C hsub
  rcases (mem_unionObj C M).mp hg with hs|hb
  · have he : g=f := Subtype.ext (ZFSet.mem_singleton.mp hs)
    exact he.symm ▸ hf
  · exact hB g hb

theorem valid_complete (a : Expr) : ValidSyntax C (node C M a) (omegaObj C M)
    (canonicalTags C M) := by
  let E : GroundType C := ⟨∅,empty_ground C M⟩
  have hE : ClosedSyntax C E (omegaObj C M) (canonicalTags C M) :=
    fun f h => (ZFSet.notMem_empty f.val h).elim
  induction a with
  | eq i j =>
    exact valid_intro C M hE (.inl ⟨atom C M i,naturalCode_mem_omega i,atom C M j,
      naturalCode_mem_omega j,rfl⟩)
  | mem i j =>
    exact valid_intro C M hE (.inr (.inl ⟨atom C M i,naturalCode_mem_omega i,atom C M j,
      naturalCode_mem_omega j,rfl⟩))
  | neg a ih =>
    obtain ⟨B,h,hB⟩ := ih
    exact valid_intro C M hB (.inr (.inr (.inl ⟨node C M a,h,rfl⟩)))
  | conj a b iha ihb =>
    obtain ⟨A,ha,hA⟩ := iha
    obtain ⟨B,hb,hB⟩ := ihb
    exact valid_intro C M (closed_union C M hA hB) (.inr (.inr (.inr (.inl ⟨node C M a,
      (mem_unionObj C M).mpr (.inl ha),node C M b,(mem_unionObj C M).mpr (.inr hb),rfl⟩))))
  | ex a ih =>
    obtain ⟨B,h,hB⟩ := ih
    exact valid_intro C M hB (.inr (.inr (.inr (.inr ⟨node C M a,h,rfl⟩))))

theorem valid_iff_node (f : GroundType C) :
    ValidSyntax C f (omegaObj C M) (canonicalTags C M) ↔ ∃ a : Expr, f=node C M a :=
  ⟨valid_sound C M f,fun ⟨a,h⟩ => h.symm ▸ valid_complete C M a⟩

def syntaxNodesAt {n} (Ω H S : Fin n) (τ : Fin 5 → Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 S.succ)
    (.and (.mem 0 H.succ) (validSyntaxAt 0 Ω.succ (fun i => (τ i).succ))))

include M in
theorem realize_syntaxNodesAt {n} (Ω H S : Fin n) (τ : Fin 5 → Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (syntaxNodesAt Ω H S τ) ρ ↔
      ∀ f : GroundType C, f.val∈(ρ S).val ↔
        f.val∈(ρ H).val ∧ ValidSyntax C f (ρ Ω) (ρ ∘ τ) := by
  simp only [syntaxNodesAt,Axioms.realize_all,Axioms.realize_equiv,realize,realize_validSyntaxAt C M]
  rfl

theorem exists_nodes :
    ∃ H S : GroundType C, InternalHierarchy.Stage C (omegaObj C M) H ∧
      (∀ f : GroundType C, f.val∈S.val ↔
        f.val∈H.val ∧ ValidSyntax C f (omegaObj C M) (canonicalTags C M)) ∧
      ∀ f : GroundType C, f.val∈S.val ↔ ∃ a : Expr, f=node C M a := by
  let Ω := omegaObj C M
  obtain ⟨H,hH⟩ := InternalHierarchy.exists_hierarchy_stage C M Ω (ZFSet.isOrdinal_toZFSet _)
  let pred (z : ZFSet.{u}) := ∃ f : GroundType C, f.val=z ∧ ValidSyntax C f Ω (canonicalTags C M)
  let ρ : Fin 6 → GroundType C := extend Ω (canonicalTags C M)
  have hg := sep_ground_of_definable C M H.property (R:=pred)
    ⟨6,validSyntaxAt 0 1 (fun i => i.succ.succ),ρ,?_⟩
  · let S : GroundType C := ⟨_,hg⟩
    have hS (f : GroundType C) : f.val∈S.val ↔ f.val∈H.val ∧ ValidSyntax C f Ω (canonicalTags C M) := by
      change f.val∈H.val.sep pred ↔ _
      rw [ZFSet.mem_sep]
      exact and_congr_right' ⟨fun ⟨a,h,ha⟩ => (Subtype.ext h : a=f) ▸ ha,
        fun h => ⟨f,rfl,h⟩⟩
    refine ⟨H,S,hH,hS,fun f => ?_⟩
    rw [hS,valid_iff_node C M]
    refine and_iff_right_of_imp ?_
    rintro ⟨a,rfl⟩
    exact (hH _).mpr (by simpa only [Ω,omegaObj,node,Ordinal.rank_toZFSet] using code_rank_lt_omega a)
  · intro z hz
    rw [realize_validSyntaxAt C M]
    change pred z.val ↔ ValidSyntax C z Ω (canonicalTags C M)
    exact ⟨fun ⟨f,h,hf⟩ => (Subtype.ext h : f=z) ▸ hf,fun h => ⟨z,rfl,h⟩⟩

#print axioms KYGroundModel.TarskiSyntax.exists_nodes
#print axioms KYGroundModel.TarskiSyntax.valid_iff_node


theorem naturalCode_succ (n : ℕ) :
    naturalCode.{u} (n+1)=insert (naturalCode.{u} n) (naturalCode.{u} n) := by
  unfold naturalCode
  rw [Nat.cast_succ,Ordinal.toZFSet_add_one]

def tagsAt {n} (τ : Fin 5 → Fin n) : Formula n :=
  .and (CriticalSentenceParts.emptyAt (τ 0))
    (.and (CriticalSentenceParts.succAt (τ 0) (τ 1))
      (.and (CriticalSentenceParts.succAt (τ 1) (τ 2))
        (.and (CriticalSentenceParts.succAt (τ 2) (τ 3))
          (CriticalSentenceParts.succAt (τ 3) (τ 4)))))

theorem realize_tagsAt {n} (τ : Fin 5 → Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (tagsAt τ) ρ ↔ ρ ∘ τ=canonicalTags C M := by
  simp only [tagsAt,realize,CriticalSentenceParts.realize_emptyAt C,
    CriticalSentenceParts.realize_succAt C]
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃,h₄⟩
    have he₀ : (ρ (τ 0)).val=naturalCode.{u} 0 := by
      simpa [naturalCode] using h₀
    have hs (i : Fin 5) (j : Fin 5) (hij : j.val=i.val+1)
        (hi : (ρ (τ i)).val=naturalCode.{u} i.val)
        (hj : (ρ (τ j)).val=insert (ρ (τ i)).val (ρ (τ i)).val) :
        (ρ (τ j)).val=naturalCode.{u} j.val := by
      rw [hj,hi,hij,naturalCode_succ]
    have he₁ := hs 0 1 rfl he₀ h₁
    have he₂ := hs 1 2 rfl he₁ h₂
    have he₃ := hs 2 3 rfl he₂ h₃
    have he₄ := hs 3 4 rfl he₃ h₄
    funext i
    apply Subtype.ext
    fin_cases i
    · exact he₀
    · exact he₁
    · exact he₂
    · exact he₃
    · exact he₄
  · intro h
    have he (i : Fin 5) : (ρ (τ i)).val=naturalCode.{u} i.val :=
      congrArg (fun q : Fin 5 → GroundType C => (q i).val) h
    simp only [he]
    exact ⟨by simp [naturalCode],naturalCode_succ 0,naturalCode_succ 1,
      naturalCode_succ 2,naturalCode_succ 3⟩

def hierarchyValueAt {n} (α H : Fin n) : Formula n :=
  .ex (.and (InternalHierarchy.hierarchyAt α.succ 0) (pairMemAt 0 α.succ H.succ))

include M in
theorem realize_hierarchyValueAt {n} (α H : Fin n) (ρ : Fin n → GroundType C)
    (hα : (ρ α).val.IsOrdinal) :
    realize GroundMem (hierarchyValueAt α H) ρ ↔ InternalHierarchy.Stage C (ρ α) (ρ H) := by
  simp only [hierarchyValueAt,realize,realize_pairMemAt C M]
  change (∃ f : GroundType C, realize GroundMem (InternalHierarchy.hierarchyAt α.succ 0)
    (extend f ρ) ∧ ZFSet.pair (ρ α).val (ρ H).val∈f.val) ↔ _
  have he (f : GroundType C) := InternalHierarchy.realize_hierarchyAt C M α.succ 0 (extend f ρ) hα
  constructor
  · rintro ⟨f,hf,hp⟩
    obtain ⟨a,v,_,hv,ht⟩ := ((he f).mp hf).entries _ hp
    obtain ⟨ha,hv'⟩ := ZFSet.pair_injective ht
    have ha' : ρ α=a := Subtype.ext ha
    have hH : ρ H=v := Subtype.ext hv'
    exact ha'.symm ▸ hH.symm ▸ hv
  · intro h
    obtain ⟨f,hf⟩ := InternalHierarchy.exists_hierarchy_graph C M (ρ α) hα
    obtain ⟨v,hp⟩ := hf.total (ρ α) (.inr rfl)
    obtain ⟨a,w,_,hw,ht⟩ := hf.entries _ hp
    obtain ⟨ha,hw'⟩ := ZFSet.pair_injective ht
    have ha' : ρ α=a := Subtype.ext ha
    have hv' : v=w := Subtype.ext hw'
    have hv : InternalHierarchy.Stage C (ρ α) v := ha'.symm ▸ hv'.symm ▸ hw
    have hsame : v=ρ H := by
      apply Subtype.ext
      ext z
      constructor
      · intro hz
        let z' : GroundType C := ⟨z,C.transitive hz v.property⟩
        exact (h z').mpr ((hv z').mp hz)
      · intro hz
        let z' : GroundType C := ⟨z,C.transitive hz (ρ H).property⟩
        exact (hv z').mpr ((h z').mp hz)
    exact ⟨f,(he f).mpr hf,hsame ▸ hp⟩

def syntaxBookAt {n} (Ω H S : Fin n) (τ : Fin 5 → Fin n) : Formula n :=
  .and (CriticalSentenceParts.omegaAt Ω) (.and (tagsAt τ)
    (.and (hierarchyValueAt Ω H) (syntaxNodesAt Ω H S τ)))

include M in
theorem realize_syntaxBookAt {n} (Ω H S : Fin n) (τ : Fin 5 → Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (syntaxBookAt Ω H S τ) ρ ↔
      ρ Ω=omegaObj C M ∧ ρ ∘ τ=canonicalTags C M ∧
      InternalHierarchy.Stage C (omegaObj C M) (ρ H) ∧
      (∀ f : GroundType C, f.val∈(ρ S).val ↔ ∃ a : Expr, f=node C M a) := by
  simp only [syntaxBookAt,realize,CriticalSentenceParts.realize_omegaAt C M,realize_tagsAt C M,
    realize_syntaxNodesAt C M]
  have he : (ρ Ω).val=Ordinal.omega0.{u}.toZFSet ↔ ρ Ω=omegaObj C M :=
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [he]
  apply and_congr_right
  intro hΩ
  apply and_congr_right
  intro ht
  have hω : (ρ Ω).val.IsOrdinal := hΩ.symm ▸ ZFSet.isOrdinal_toZFSet _
  change (realize GroundMem (hierarchyValueAt Ω H) ρ ∧ _) ↔ _
  rw [realize_hierarchyValueAt C M Ω H ρ hω,hΩ,ht]
  apply and_congr_right
  intro hH
  apply forall_congr'
  intro f
  rw [valid_iff_node C M]
  have hfinite (hf : ∃ a : Expr, f=node C M a) : f.val∈(ρ H).val := by
    obtain ⟨a,rfl⟩ := hf
    exact (hH _).mpr (by simpa only [omegaObj,node,Ordinal.rank_toZFSet] using code_rank_lt_omega a)
  exact iff_congr Iff.rfl (and_iff_right_of_imp hfinite)

#print axioms KYGroundModel.TarskiSyntax.realize_syntaxBookAt


def unaryDeclarationAt {n} (p S B t : Fin n) : Formula n :=
  boundedEx S (boundedEx B.succ (.and (pairAt p.succ.succ 1 0) (pairAt 1 t.succ.succ 0)))

def binaryDeclarationAt {n} (p S B t : Fin n) : Formula n :=
  boundedEx S (boundedEx B.succ (boundedEx B.succ.succ
    (.and (doubleAt p.succ.succ.succ 2 1 0) (doubleAt 2 t.succ.succ.succ 1 0))))

def UnaryEntry (p S B t : GroundType C) : Prop :=
  ∃ f : GroundType C, f.val∈S.val ∧ ∃ a : GroundType C, a.val∈B.val ∧
    p.val=ZFSet.pair f.val a.val ∧ f.val=ZFSet.pair t.val a.val

def BinaryEntry (p S B t : GroundType C) : Prop :=
  ∃ f : GroundType C, f.val∈S.val ∧ ∃ a : GroundType C, a.val∈B.val ∧
    ∃ b : GroundType C, b.val∈B.val ∧
      p.val=ZFSet.pair f.val (ZFSet.pair a.val b.val) ∧
      f.val=ZFSet.pair t.val (ZFSet.pair a.val b.val)

include M in
theorem realize_unaryDeclarationAt {n} (p S B t : Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (unaryDeclarationAt p S B t) ρ ↔ UnaryEntry C (ρ p) (ρ S) (ρ B) (ρ t) := by
  simp only [unaryDeclarationAt,UnaryEntry,realize_boundedEx C,ground_realize_pairAt C M,realize]
  rfl

include M in
theorem realize_binaryDeclarationAt {n} (p S B t : Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (binaryDeclarationAt p S B t) ρ ↔ BinaryEntry C (ρ p) (ρ S) (ρ B) (ρ t) := by
  simp only [binaryDeclarationAt,BinaryEntry,realize_boundedEx C,realize_doubleAt C M,realize]
  rfl

def UnaryTable (D S B t : GroundType C) : Prop :=
  ∀ p : GroundType C, p.val∈D.val ↔ UnaryEntry C p S B t

def BinaryTable (D S B t : GroundType C) : Prop :=
  ∀ p : GroundType C, p.val∈D.val ↔ BinaryEntry C p S B t

def unaryTableAt {n} (D S B t : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 D.succ) (unaryDeclarationAt 0 S.succ B.succ t.succ))

def binaryTableAt {n} (D S B t : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 D.succ) (binaryDeclarationAt 0 S.succ B.succ t.succ))

include M in
theorem realize_unaryTableAt {n} (D S B t : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (unaryTableAt D S B t) ρ ↔ UnaryTable C (ρ D) (ρ S) (ρ B) (ρ t) := by
  simp only [unaryTableAt,UnaryTable,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_unaryDeclarationAt C M]
  rfl

include M in
theorem realize_binaryTableAt {n} (D S B t : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (binaryTableAt D S B t) ρ ↔ BinaryTable C (ρ D) (ρ S) (ρ B) (ρ t) := by
  simp only [binaryTableAt,BinaryTable,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_binaryDeclarationAt C M]
  rfl

include M in
theorem exists_unaryTable (S B t : GroundType C) :
    ∃ D : GroundType C, UnaryTable C D S B t := by
  let bound := ZFSet.prod S.val B.val
  let pred (z : ZFSet.{u}) := ∃ p : GroundType C, p.val=z ∧ UnaryEntry C p S B t
  have hg := sep_ground_of_definable C M (prod_ground C M S.property B.property) (R:=pred)
    ⟨3,unaryDeclarationAt 0 1 2 3,vec3 S B t,?_⟩
  · refine ⟨⟨_,hg⟩,fun p => ?_⟩
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨_,q,hq,h⟩
      exact (Subtype.ext hq : q=p) ▸ h
    · rintro ⟨f,hf,a,ha,hp,he⟩
      exact ⟨hp ▸ ZFSet.pair_mem_prod.mpr ⟨hf,ha⟩,p,rfl,⟨f,hf,a,ha,hp,he⟩⟩
  · intro z hz
    rw [realize_unaryDeclarationAt C M]
    exact ⟨fun ⟨p,hp,h⟩ => (Subtype.ext hp : p=z) ▸ h,fun h => ⟨z,rfl,h⟩⟩

include M in
theorem exists_binaryTable (S B t : GroundType C) :
    ∃ D : GroundType C, BinaryTable C D S B t := by
  let pred (z : ZFSet.{u}) := ∃ p : GroundType C, p.val=z ∧ BinaryEntry C p S B t
  have hg := sep_ground_of_definable C M (prod_ground C M S.property
    (prod_ground C M B.property B.property)) (R:=pred)
    ⟨3,binaryDeclarationAt 0 1 2 3,vec3 S B t,?_⟩
  · refine ⟨⟨_,hg⟩,fun p => ?_⟩
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨_,q,hq,h⟩
      exact (Subtype.ext hq : q=p) ▸ h
    · rintro ⟨f,hf,a,ha,b,hb,hp,he⟩
      exact ⟨hp ▸ ZFSet.pair_mem_prod.mpr ⟨hf,ZFSet.pair_mem_prod.mpr ⟨ha,hb⟩⟩,
        p,rfl,⟨f,hf,a,ha,b,hb,hp,he⟩⟩
  · intro z hz
    rw [realize_binaryDeclarationAt C M]
    exact ⟨fun ⟨p,hp,h⟩ => (Subtype.ext hp : p=z) ▸ h,fun h => ⟨z,rfl,h⟩⟩

def declarationBookAt {n} (Ω S : Fin n) (τ R : Fin 5 → Fin n) : Formula n :=
  .and (binaryTableAt (R 0) S Ω (τ 0))
    (.and (binaryTableAt (R 1) S Ω (τ 1))
      (.and (unaryTableAt (R 2) S S (τ 2))
        (.and (binaryTableAt (R 3) S S (τ 3)) (unaryTableAt (R 4) S S (τ 4)))))

structure Declarations (Ω S : GroundType C) (τ R : Fin 5 → GroundType C) : Prop where
  eq : BinaryTable C (R 0) S Ω (τ 0)
  mem : BinaryTable C (R 1) S Ω (τ 1)
  neg : UnaryTable C (R 2) S S (τ 2)
  and : BinaryTable C (R 3) S S (τ 3)
  ex : UnaryTable C (R 4) S S (τ 4)

include M in
theorem realize_declarationBookAt {n} (Ω S : Fin n) (τ R : Fin 5 → Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (declarationBookAt Ω S τ R) ρ ↔
      Declarations C (ρ Ω) (ρ S) (ρ ∘ τ) (ρ ∘ R) := by
  simp only [declarationBookAt,realize,realize_binaryTableAt C M,realize_unaryTableAt C M]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.eq,h.mem,h.neg,h.and,h.ex⟩⟩

include M in
theorem exists_declarations (Ω S : GroundType C) (τ : Fin 5 → GroundType C) :
    ∃ R : Fin 5 → GroundType C, Declarations C Ω S τ R := by
  obtain ⟨a,ha⟩ := exists_binaryTable C M S Ω (τ 0)
  obtain ⟨b,hb⟩ := exists_binaryTable C M S Ω (τ 1)
  obtain ⟨c,hc⟩ := exists_unaryTable C M S S (τ 2)
  obtain ⟨d,hd⟩ := exists_binaryTable C M S S (τ 3)
  obtain ⟨e,he⟩ := exists_unaryTable C M S S (τ 4)
  exact ⟨![a,b,c,d,e],⟨ha,hb,hc,hd,he⟩⟩

/-- Entire syntax half of the satisfaction codebook exists in a transitive
ZF ground: an actual language, with all five exact declaration sets. -/
theorem exists_syntax_declaration_book :
    ∃ H S : GroundType C, ∃ R : Fin 5 → GroundType C,
      InternalHierarchy.Stage C (omegaObj C M) H ∧
      (∀ f : GroundType C, f.val∈S.val ↔ ∃ a : Expr, f=node C M a) ∧
      Declarations C (omegaObj C M) S (canonicalTags C M) R := by
  obtain ⟨H,S,hH,_,hS⟩ := exists_nodes C M
  obtain ⟨R,hR⟩ := exists_declarations C M (omegaObj C M) S (canonicalTags C M)
  exact ⟨H,S,R,hH,hS,hR⟩

#print axioms KYGroundModel.TarskiSyntax.exists_syntax_declaration_book

end
end KYGroundModel.TarskiSyntax
