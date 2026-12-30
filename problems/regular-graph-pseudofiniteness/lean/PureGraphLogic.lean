import CorrespondenceCount
import FiveRegularGadget

/-! Finitary pure graph formulas, all free-variable arities and
parameters allowed. This is the usual equality/binary-relation grammar
with last-variable binding. Definable sets and correspondences will be
interpreted by these actual syntactic formulas. -/
namespace GarciaRegular
set_option linter.unusedSectionVars false
open scoped Classical
universe v w
inductive GraphFormula (P : Type v) : ℕ → Type v where
  | falsum : GraphFormula P n
  | eq : (Fin n ⊕ P) → (Fin n ⊕ P) → GraphFormula P n
  | adj : (Fin n ⊕ P) → (Fin n ⊕ P) → GraphFormula P n
  | neg : GraphFormula P n → GraphFormula P n
  | disj : GraphFormula P n → GraphFormula P n → GraphFormula P n
  | ex : GraphFormula P (n+1) → GraphFormula P n
namespace GraphFormula
variable {P : Type v} {D : Type w}

def read (ρ : P → D) (x : Fin n → D) : Fin n ⊕ P → D := Sum.elim x ρ
def eval (E : SimpleGraph D) (ρ : P → D) (x : Fin n → D) : GraphFormula P n → Prop
  | .falsum => False
  | .eq a b => read ρ x a=read ρ x b
  | .adj a b => E.Adj (read ρ x a) (read ρ x b)
  | .neg p => ¬eval E ρ x p
  | .disj p q => eval E ρ x p ∨ eval E ρ x q
  | .ex p => ∃ z, eval E ρ (Fin.snoc x z) p

def conj (p q : GraphFormula P n) : GraphFormula P n := .neg (.disj (.neg p) (.neg q))
def impl (p q : GraphFormula P n) : GraphFormula P n := .disj (.neg p) q
def iffF (p q : GraphFormula P n) : GraphFormula P n := conj (impl p q) (impl q p)
def truth : GraphFormula P n := .neg .falsum
def all (p : GraphFormula P (n+1)) : GraphFormula P n := .neg (.ex (.neg p))
def disjList : List (GraphFormula P n) → GraphFormula P n
  | [] => .falsum
  | p::ps => .disj p (disjList ps)
def conjList : List (GraphFormula P n) → GraphFormula P n
  | [] => truth
  | p::ps => conj p (conjList ps)
@[simp] lemma eval_conj (E : SimpleGraph D) (ρ : P → D) (x : Fin n → D) (p q : GraphFormula P n) :
    (conj p q).eval E ρ x ↔ p.eval E ρ x ∧ q.eval E ρ x := by simp [conj,eval]
@[simp] lemma eval_impl (E : SimpleGraph D) (ρ : P → D) (x : Fin n → D) (p q : GraphFormula P n) :
    (impl p q).eval E ρ x ↔ (p.eval E ρ x → q.eval E ρ x) := by
  classical
  simp [impl,eval,imp_iff_not_or]
@[simp] lemma eval_iffF (E : SimpleGraph D) (ρ : P → D) (x : Fin n → D) (p q : GraphFormula P n) :
    (iffF p q).eval E ρ x ↔ (p.eval E ρ x ↔ q.eval E ρ x) := by simp [iffF,iff_def]
@[simp] lemma eval_all (E : SimpleGraph D) (ρ : P → D) (x : Fin n → D) (p : GraphFormula P (n+1)) :
    (all p).eval E ρ x ↔ ∀ z, p.eval E ρ (Fin.snoc x z) := by simp [all,eval]
@[simp] lemma eval_disjList (E : SimpleGraph D) (ρ : P → D) (x : Fin n → D) (ps : List (GraphFormula P n)) :
    (disjList ps).eval E ρ x ↔ ∃ p∈ps,p.eval E ρ x := by
  induction ps with
  | nil => simp [disjList,eval]
  | cons p ps ih => simp [disjList,eval,ih]
@[simp] lemma eval_conjList (E : SimpleGraph D) (ρ : P → D) (x : Fin n → D) (ps : List (GraphFormula P n)) :
    (conjList ps).eval E ρ x ↔ ∀ p∈ps,p.eval E ρ x := by
  induction ps with
  | nil => simp [conjList,truth,eval]
  | cons p ps ih => simp [conjList,ih]

noncomputable def disjFin {I : Type*} [Fintype I] (f : I → GraphFormula P n) : GraphFormula P n :=
  disjList (Finset.univ.toList.map f)
noncomputable def conjFin {I : Type*} [Fintype I] (f : I → GraphFormula P n) : GraphFormula P n :=
  conjList (Finset.univ.toList.map f)
@[simp] lemma eval_disjFin {I : Type*} [Fintype I] (E : SimpleGraph D) (ρ : P → D) (x : Fin n → D)
    (f : I → GraphFormula P n) : (disjFin f).eval E ρ x ↔ ∃ i,(f i).eval E ρ x := by simp [disjFin]
@[simp] lemma eval_conjFin {I : Type*} [Fintype I] (E : SimpleGraph D) (ρ : P → D) (x : Fin n → D)
    (f : I → GraphFormula P n) : (conjFin f).eval E ρ x ↔ ∀ i,(f i).eval E ρ x := by simp [conjFin]

def liftRename (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.lastCases (Fin.last m) (Fin.castSucc ∘ f)
lemma snoc_liftRename (f : Fin n → Fin m) (x : Fin m → D) (z : D) :
    Fin.snoc x z ∘ liftRename f=Fin.snoc (x∘f) z := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [liftRename]

def rename : {n m : ℕ} → (Fin n → Fin m) → GraphFormula P n → GraphFormula P m
  | _,_,_,.falsum => .falsum
  | _,_,f,.eq a b => .eq (a.map f id) (b.map f id)
  | _,_,f,.adj a b => .adj (a.map f id) (b.map f id)
  | _,_,f,.neg p => .neg (rename f p)
  | _,_,f,.disj p q => .disj (rename f p) (rename f q)
  | _,_,f,.ex p => .ex (rename (liftRename f) p)
lemma read_rename (ρ : P → D) (x : Fin m → D) (f : Fin n → Fin m) (a : Fin n ⊕ P) :
    read ρ x (a.map f id)=read ρ (x∘f) a := by cases a <;> rfl
@[simp] lemma eval_rename (E : SimpleGraph D) (ρ : P → D) (p : GraphFormula P n) :
    ∀ {m} (f : Fin n → Fin m) (x : Fin m → D), (p.rename f).eval E ρ x ↔ p.eval E ρ (x∘f) := by
  induction p with
  | falsum => intros; rfl
  | eq a b => intros; simp [rename,eval,read_rename]
  | adj a b => intros; simp [rename,eval,read_rename]
  | neg p ih => intro m f x; exact not_congr (ih f x)
  | disj p q ihp ihq => intro m f x; exact or_congr (ihp f x) (ihq f x)
  | ex p ih => intro m f x; exact exists_congr (fun z => (ih (liftRename f) (Fin.snoc x z)).trans (by rw [snoc_liftRename]))

def exBlock : (k : ℕ) → GraphFormula P (n+k) → GraphFormula P n
  | 0,p => p
  | k+1,p => exBlock k (.ex p)
def allBlock (k : ℕ) (p : GraphFormula P (n+k)) : GraphFormula P n := .neg (exBlock k (.neg p))
@[simp] lemma eval_exBlock (E : SimpleGraph D) (ρ : P → D) (x : Fin n → D) (k : ℕ) (p : GraphFormula P (n+k)) :
    (exBlock k p).eval E ρ x ↔ ∃ y : Fin k → D,p.eval E ρ (Fin.append x y) := by
  induction k with
  | zero =>
    change p.eval E ρ x ↔ _
    constructor
    · intro h
      refine ⟨Fin.elim0,?_⟩
      have e : Fin.append x (Fin.elim0 : Fin 0 → D)=x := by
        rw [Fin.append_right_nil _ _ rfl]
        rfl
      simpa only [e] using h
    · rintro ⟨y,h⟩
      have e : Fin.append x y=x := by
        rw [Fin.append_right_nil _ _ rfl]
        rfl
      simpa only [e] using h
  | succ k ih =>
    rw [exBlock,ih]
    constructor
    · rintro ⟨y,z,h⟩
      exact ⟨Fin.snoc y z,by simpa only [Fin.append_snoc] using h⟩
    · rintro ⟨y,h⟩
      refine ⟨Fin.init y,y (Fin.last k),?_⟩
      rw [←Fin.append_snoc,Fin.snoc_init_self]
      exact h
@[simp] lemma eval_allBlock (E : SimpleGraph D) (ρ : P → D) (x : Fin n → D) (k : ℕ) (p : GraphFormula P (n+k)) :
    (allBlock k p).eval E ρ x ↔ ∀ y : Fin k → D,p.eval E ρ (Fin.append x y) := by
  simp [allBlock,eval_exBlock,eval]
end GraphFormula

/- Syntactic interpretation of the graph inside the regular action.
No first-order definability assumption on the graph is taken. -/
namespace GraphFormula
variable {G : Type*} [Group G] {P : Type*} {J : Type*}

noncomputable def ActionFormula.disjTag (a : Tag → ActionFormula G P n) : ActionFormula G P n :=
  (Finset.univ.toList.map a).foldr ActionFormula.disj ActionFormula.falsum
lemma eval_disjTag (ρ : P → G×J) (x : Fin n → G×J) (f : Tag→ActionFormula G P n) :
    (ActionFormula.disjTag f).eval ρ x ↔ ∃ s,(f s).eval ρ x := by
  have aux (l : List (ActionFormula G P n)) :
      (l.foldr ActionFormula.disj ActionFormula.falsum).eval ρ x ↔ ∃ p∈l,p.eval ρ x := by
    induction l with
    | nil => simp [ActionFormula.eval]
    | cons p l ih => simp [ActionFormula.eval,ih]
  rw [ActionFormula.disjTag,aux]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨f i,List.mem_map.mpr ⟨i,by simp,rfl⟩,h⟩

noncomputable def translate (a t : G) (η : P → Tag) :
    {n : ℕ} → (Fin n → Tag) → GraphFormula P n → ActionFormula G P n
  | _,_,.falsum => .falsum
  | _,τ,.eq i j => if Sum.elim τ η i=Sum.elim τ η j then .atom ⟨1,i⟩ ⟨1,j⟩ else .falsum
  | _,τ,.adj i j => if tagAdj (Sum.elim τ η i) (Sum.elim τ η j) then
      .atom ⟨step a t (Sum.elim τ η i) (Sum.elim τ η j),i⟩ ⟨1,j⟩ else .falsum
  | _,τ,.neg p => .neg (translate a t η τ p)
  | _,τ,.disj p q => .disj (translate a t η τ p) (translate a t η τ q)
  | _,τ,.ex p => ActionFormula.disjTag (fun s => .ex (translate a t η (Fin.snoc τ s) p))

lemma read_fst (ρ : P → Vertex G J) (x : Fin n → Vertex G J) (i : Fin n ⊕ P) :
    (read ρ x i).1 = ActTerm.value (fun p => (ρ p).1) (fun j => (x j).1) i := by cases i <;> rfl
lemma read_snd (ρ : P → Vertex G J) (x : Fin n → Vertex G J) (i : Fin n ⊕ P) :
    (read ρ x i).2 = Sum.elim (fun j => (x j).2) (fun p => (ρ p).2) i := by cases i <;> rfl

lemma snoc_fst {r : ℕ} (x : Fin r → Vertex G J) (v : Vertex G J) :
    (fun i : Fin (r+1) => (Fin.snoc (α:=fun _ => Vertex G J) x v i).1)=Fin.snoc (fun i => (x i).1) v.1 := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
lemma snoc_snd {r : ℕ} (x : Fin r → Vertex G J) (v : Vertex G J) :
    (fun i : Fin (r+1) => (Fin.snoc (α:=fun _ => Vertex G J) x v i).2)=Fin.snoc (fun i => (x i).2) v.2 := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem eval_translate (a t : G) (ρ : P → Vertex G J) (p : GraphFormula P n) (x : Fin n → Vertex G J) :
    (translate a t (fun i => (ρ i).2) (fun i => (x i).2) p).eval (fun i => (ρ i).1) (fun i => (x i).1) ↔
      p.eval (graph a t) ρ x := by
  induction p with
  | falsum => rfl
  | eq i j =>
    simp only [translate,←read_snd,eval]
    split <;> simp [ActionFormula.eval,ActTerm.eval,ActTerm.act,←read_fst,Prod.ext_iff, *]
  | adj i j =>
    simp only [translate,←read_snd,eval]
    change _ ↔
      tagAdj (read ρ x i).2 (read ρ x j).2 ∧ (read ρ x j).1 = action (step a t (read ρ x i).2 (read ρ x j).2) (read ρ x i).1
    split <;> simp [ActionFormula.eval,ActTerm.eval,ActTerm.act,←read_fst,action, * ,eq_comm]
  | neg p ih => exact not_congr (ih x)
  | disj p q ihp ihq => exact or_congr (ihp x) (ihq x)
  | ex p ih =>
    rw [translate,eval_disjTag]
    change (∃ s z, (translate a t (fun i => (ρ i).2) (Fin.snoc (fun i => (x i).2) s) p).eval _ (Fin.snoc (fun i => (x i).1) z)) ↔ ∃ v, p.eval (graph a t) ρ (Fin.snoc x v)
    constructor
    · rintro ⟨s,z,h⟩
      refine ⟨(z,s),(ih (Fin.snoc x (z,s))).mp ?_⟩
      simpa only [snoc_fst,snoc_snd] using h
    · rintro ⟨v,h⟩
      refine ⟨v.2,v.1,?_⟩
      simpa only [snoc_fst,snoc_snd] using (ih (Fin.snoc x v)).mpr h

def copyMap {K : Type*} (f : J → K) (z : G×J) : G×K := (z.1,f z.2)
def vertexMap {K : Type*} (f : J → K) (z : Vertex G J) : Vertex G K := (copyMap f z.1,z.2)
lemma eval_term_copy {K : Type*} (f : J → K) (ρ : P → G×J) (x : Fin n → G×J)
    (p : ActTerm G P n) : p.eval (copyMap f ∘ ρ) (copyMap f ∘ x) = copyMap f (p.eval ρ x) := by
  rcases p with ⟨g,i|p⟩ <;> rfl
lemma copyMap_inj {K : Type*} {f : J → K} (hf : Function.Injective f) : Function.Injective (copyMap (G:=G) f) := by
  intro x y e
  exact Prod.ext (congrArg (fun z : G×K => z.1) e) (hf (congrArg (fun z : G×K => z.2) e))
lemma eval_qf_copy {K : Type*} {f : J → K} (hf : Function.Injective f) (ρ : P → G×J) (x : Fin n → G×J)
    (q : ActionQF G P n) : q.eval (copyMap f ∘ ρ) (copyMap f ∘ x) ↔ q.eval ρ x := by
  induction q with
  | falsum => rfl
  | atom i j => simp [ActionQF.eval,eval_term_copy,(copyMap_inj (G:=G) hf).eq_iff]
  | neg p ih => exact not_congr ih
  | disj p q ihp ihq => exact or_congr ihp ihq

theorem elementary_copy [Infinite G] [Nonempty J] {K : Type*} [Nonempty K] {f : J → K}
    (hf : Function.Injective f) (a t : G) (ρ : P → Vertex G J) (p : GraphFormula P n) (x : Fin n → Vertex G J) :
    p.eval (graph a t) (vertexMap f ∘ ρ) (vertexMap f ∘ x) ↔ p.eval (graph a t) ρ x := by
  rw [←eval_translate a t,←eval_translate a t,←ActionFormula.eval_qe,←ActionFormula.eval_qe]
  exact eval_qf_copy hf _ _ _

theorem actual_graph_definable [Infinite G] (a t : G) (ρ : P → Vertex G ℕ) (p : GraphFormula P n) :
    TaggedDefinable (fun i => (ρ i).1) {x | p.eval (graph a t) ρ x} := by
  intro τ
  refine ⟨(translate a t (fun i => (ρ i).2) τ p).qe,?_⟩
  intro x
  exact (ActionFormula.eval_qe _ _ _).trans (eval_translate a t ρ p (tuple x τ)) |>.symm

#print axioms eval_translate
#print axioms elementary_copy
#print axioms actual_graph_definable
end GraphFormula
end GarciaRegular
