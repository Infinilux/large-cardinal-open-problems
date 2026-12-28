import KYOriginal33TarskiTruthRun

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

inductive Instance (A : Type u) where
  | eq : A → A → Instance A
  | mem : A → A → Instance A
  | neg : A → Instance A
  | conj : A → A → Instance A
  | ex : A → Instance A

def Instance.kind : Instance A → Fin 5
  | .eq _ _ => 0
  | .mem _ _ => 1
  | .neg _ => 2
  | .conj _ _ => 3
  | .ex _ => 4

noncomputable def Instance.payload : Instance A → A
  | .eq a b | .mem a b | .conj a b => pair R M a b
  | .neg a | .ex a => a

noncomputable def Instance.code (τ : Fin 5 → A) (c : Instance A) : A :=
  pair R M (τ c.kind) (Instance.payload R M c)

theorem Instance.code_injective (τ : Fin 5 → A) (hτ : Function.Injective τ) :
    Function.Injective (Instance.code R M τ) := by
  intro a b he
  obtain ⟨hk,hp⟩ := pair_inj R M he
  have hk' : a.kind=b.kind := hτ hk
  cases a <;> cases b <;> simp [Instance.kind] at hk'
  case eq.eq =>
    obtain ⟨rfl,rfl⟩ := pair_inj R M hp
    rfl
  case mem.mem =>
    obtain ⟨rfl,rfl⟩ := pair_inj R M hp
    rfl
  case neg.neg => exact congrArg Instance.neg hp
  case conj.conj =>
    obtain ⟨rfl,rfl⟩ := pair_inj R M hp
    rfl
  case ex.ex => exact congrArg Instance.ex hp

def Declares (B : Fin 5 → A) (f : A) : Instance A → Prop
  | .eq i j => Triple R M (B 0) f i j
  | .mem i j => Triple R M (B 1) f i j
  | .neg a => Edge R M (B 2) f a
  | .conj a b => Triple R M (B 3) f a b
  | .ex a => Edge R M (B 4) f a

def RuleValue (T : A → A → Prop) (D E L P r : A) : Instance A → Prop
  | .eq i j => ∃ a b, Triple R M L r i a ∧ Triple R M L r j b ∧ a=b
  | .mem i j => ∃ a b, Triple R M L r i a ∧ Triple R M L r j b ∧ R a b
  | .neg a => ¬ T a r
  | .conj a b => T a r ∧ T b r
  | .ex a => ∃ x t, R x D ∧ R t E ∧ Triple R M P r x t ∧ T a t

theorem rhs_iff_instance {T : A → A → Prop} (D E L P : A) (B : Fin 5 → A) (f r : A) :
    RHSWith R M T D E L P B f r ↔ ∃ c, Declares R M B f c ∧ RuleValue R M T D E L P r c := by
  constructor
  · rintro (⟨i,j,a,b,h,h₁,h₂,h₃⟩|⟨i,j,a,b,h,h₁,h₂,h₃⟩|⟨a,h,hh⟩|⟨a,b,h,ha,hb⟩|⟨a,x,t,h,hx,ht,hp,hm⟩)
    · exact ⟨.eq i j,h,a,b,h₁,h₂,h₃⟩
    · exact ⟨.mem i j,h,a,b,h₁,h₂,h₃⟩
    · exact ⟨.neg a,h,hh⟩
    · exact ⟨.conj a b,h,ha,hb⟩
    · exact ⟨.ex a,h,x,t,hx,ht,hp,hm⟩
  · rintro ⟨c,h,hh⟩
    cases c with
    | eq i j =>
      obtain ⟨a,b,h₁,h₂,h₃⟩ := hh
      exact .inl ⟨i,j,a,b,h,h₁,h₂,h₃⟩
    | mem i j =>
      obtain ⟨a,b,h₁,h₂,h₃⟩ := hh
      exact .inr (.inl ⟨i,j,a,b,h,h₁,h₂,h₃⟩)
    | neg a => exact .inr (.inr (.inl ⟨a,h,hh⟩))
    | conj a b => exact .inr (.inr (.inr (.inl ⟨a,b,h,hh.1,hh.2⟩)))
    | ex a =>
      obtain ⟨x,t,hx,ht,hp,hm⟩ := hh
      exact .inr (.inr (.inr (.inr ⟨a,x,t,h,hx,ht,hp,hm⟩)))

def ChildrenIn (S : A) : Instance A → Prop
  | .eq _ _ | .mem _ _ => True
  | .neg a | .ex a => R a S
  | .conj a b => R a S ∧ R b S

structure SyntaxTable (S : A) (τ B : Fin 5 → A) : Prop where
  tags : Function.Injective τ
  clean : ∀ f c, Declares R M B f c → R f S ∧ f=Instance.code R M τ c ∧ ChildrenIn R S c

theorem rhs_selected {S : A} {τ B : Fin 5 → A} {T : A → A → Prop}
    (table : SyntaxTable R M S τ B) (D E L P f r : A)
    (c : Instance A) (hc : Declares R M B f c) :
    RHSWith R M T D E L P B f r ↔ RuleValue R M T D E L P r c := by
  rw [rhs_iff_instance R M]
  constructor
  · rintro ⟨c',hd,hm⟩
    have h := Instance.code_injective R M τ table.tags
      (((table.clean f c hc).2.1).symm.trans (table.clean f c' hd).2.1)
    exact h.symm ▸ hm
  · exact fun h => ⟨c,hc,h⟩

theorem run_gives_Tarski_rules
    {H Fh S D E L P F V : A} {τ B : Fin 5 → A}
    (hist : LiteralHistory R M (omega R M) H) (hFh : Edge R M H (omega R M) Fh)
    (bounded : sub R S Fh) (table : SyntaxTable R M S τ B)
    (run : TruthRun R M H S D E L P B F)
    (marks : ∀ p, R p V ↔ ∃ f r, p=pair R M f r ∧ Prior R M F f r) :
    Rules R M ![D,E,L,P,V,B 0,B 1,B 2,B 3,B 4] := by
  have hm (f r : A) : Edge R M V f r ↔ Prior R M F f r := by
    change R (pair R M f r) V ↔ _
    rw [marks]
    constructor
    · rintro ⟨f',r',he,h⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M he
      exact h
    · exact fun h => ⟨f,r,rfl,h⟩
  have eval (f r : A) (c : Instance A) (hc : Declares R M B f c)
      (hr : R r E) : Edge R M V f r ↔ RuleValue R M (Edge R M V) D E L P r c := by
    obtain ⟨hf,he,hchildren⟩ := table.clean f c hc
    obtain ⟨i,hi,hlev⟩ := exists_exact_level R M hist hFh (bounded f hf)
    obtain ⟨box,hbox⟩ := run.ledger
    obtain ⟨q,_,hq⟩ := hbox.total i hi
    obtain ⟨G,hG,hq'⟩ := run.step i q hi hq
    have hread (a z : A) (hbelow : ∃ j, R j (omega R M) ∧ R j i ∧ ExactLevel R M H a j) :
        Prior R M G a z ↔ Edge R M V a z := by
      obtain ⟨j,hj,hji,hl⟩ := hbelow
      exact (prior_cut_iff_of_lower R M hist run hG hj hji hl).trans (hm a z).symm
    have hunary (a k : A) (hf' : f=pair R M k a) (ha : R a S) :
        ∃ j, R j (omega R M) ∧ R j i ∧ ExactLevel R M H a j := by
      obtain ⟨j,hj,hl⟩ := exists_exact_level R M hist hFh (bounded a ha)
      exact ⟨j,hj,exact_level_pair_decrease R M (coded_omega R M) hist hi hj hf' hlev hl,hl⟩
    have hbinary (a b k : A) (hf' : f=pair R M k (pair R M a b)) (hab : R a S ∧ R b S) :
        (∃ j, R j (omega R M) ∧ R j i ∧ ExactLevel R M H a j) ∧
        (∃ j, R j (omega R M) ∧ R j i ∧ ExactLevel R M H b j) := by
      obtain ⟨j,hj,hl⟩ := exists_exact_level R M hist hFh (bounded a hab.1)
      obtain ⟨k',hk',hl'⟩ := exists_exact_level R M hist hFh (bounded b hab.2)
      exact ⟨⟨j,hj,exact_level_double_decrease R M (coded_omega R M) hist hi hj hf' hlev (.inl hl),hl⟩,
        ⟨k',hk',exact_level_double_decrease R M (coded_omega R M) hist hi hk' hf' hlev (.inr hl'),hl'⟩⟩
    refine (hm f r).trans ((truth_at_level R M hist run hi hq hq' hf hr hlev).trans
      ((rhs_selected R M table D E L P f r c hc).trans ?_))
    cases c with
    | eq => exact Iff.rfl
    | mem => exact Iff.rfl
    | neg a => exact not_congr (hread a r (hunary a (τ 2) he hchildren))
    | conj a b =>
      obtain ⟨h₁,h₂⟩ := hbinary a b (τ 3) he hchildren
      exact (hread a r h₁).and (hread b r h₂)
    | ex a =>
      have hl := hunary a (τ 4) he hchildren
      exact exists_congr (fun _ => exists_congr (fun t =>
        and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => hread a t hl)))))
  exact ⟨fun f i j r h hr => eval f r (.eq i j) h hr,
    fun f i j r h hr => eval f r (.mem i j) h hr,
    fun f a r h hr => eval f r (.neg a) h hr,
    fun f a b r h hr => eval f r (.conj a b) h hr,
    fun f a r h hr => eval f r (.ex a) h hr⟩

theorem exists_internal_truth {H Fh S D E L P : A} {τ B : Fin 5 → A}
    (hist : LiteralHistory R M (omega R M) H) (hFh : Edge R M H (omega R M) Fh)
    (bound : sub R S Fh) (table : SyntaxTable R M S τ B) :
    ∃ V, Rules R M ![D,E,L,P,V,B 0,B 1,B 2,B 3,B 4] ∧
      (∀ p, R p V → ∃ f, R f S ∧ ∃ r, R r E ∧ p=pair R M f r) := by
  obtain ⟨F,hF⟩ := exists_truthRun R M H S D E L P B
  obtain ⟨V,hV⟩ := exists_globalMarks R M hF
  refine ⟨V,run_gives_Tarski_rules R M hist hFh bound table hF hV,?_⟩
  intro p hp
  obtain ⟨f,r,he,hm⟩ := (hV p).1 hp
  obtain ⟨_,_,_,_,hf,hr,_,_⟩ := prior_witness_level R M hF hm
  exact ⟨f,hf,r,hr,he⟩

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
