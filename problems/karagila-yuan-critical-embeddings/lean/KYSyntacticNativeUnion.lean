import KYSyntacticNativePower

/-! Symmetric Union reuses the ordinary definition of a literal union
entry. Its two successive child edges move together with the refinements;
therefore the original name's support already fixes the new root. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS GroundNameAction
open KYForcingNames.Atomic (GenericOver)
open PortableTrivial (UnionEntry)
open Set
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I C Act : A)
local notation "zero" => (InternalOmega.zero R M)
local notation "cTags" => (canonicalTags R M)
local notation "η" => (![G,I,C,Act,zero])
local notation "V" => (nativeValues R M Q G I C Act)
local notation "Laws" => (native_code_laws R M Q G I C Act)
local notation "P" => (Cond R nativeLanguage V)
local notation "H" => (HSCode R nativeLanguage V)
local notation "B" => (codeFrame R nativeLanguage V Laws)
local instance : Preorder P := codePreorder R nativeLanguage V Laws

private def twoEntryAt : Formula 3 :=
  .ex (.ex (.ex (.ex (.ex ((pairAt 5 4 3).and ((Formula.mem 4 6).and
    ((Formula.mem 2 6).and ((Formula.mem 0 6).and ((pairMemAt 7 2 1).and
      ((pairMemAt 1 0 3).and ((subAt 2 4).and (subAt 0 4))))))))))))

private theorem read_twoEntryAt (w x : A) :
    realize R twoEntryAt (extend w (extend Q (extend x Axioms.emptyEnv))) ↔
      ∃ q b, w=pair R M q b ∧ UnionEntry R M Q x q b := by
  simp only [twoEntryAt,UnionEntry,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,realize_subAt R]
  exact ⟨by rintro ⟨q,b,r,y,s,h,hq,hr,hs,hx,hy,hqr,hqs⟩
            exact ⟨q,b,h,hq,r,y,s,hr,hs,hx,hy,hqr,hqs⟩,
         by rintro ⟨q,b,h,hq,r,y,s,hr,hs,hx,hy,hqr,hqs⟩
            exact ⟨q,b,r,y,s,h,hq,hr,hs,hx,hy,hqr,hqs⟩⟩

theorem union_entry_moves {x x' : A} (g : A) (iso : ConditionIso R M Q Act g)
    (hm : Moves R M Q Act g zero x x') :
    (∀ q b, UnionEntry R M Q x q b →
      ∃ q' b', UnionEntry R M Q x' q' b' ∧ CondMove R M Act g q q' ∧ Moves R M Q Act g zero b b') ∧
    (∀ q' b', UnionEntry R M Q x' q' b' →
      ∃ q b, UnionEntry R M Q x q b ∧ CondMove R M Act g q q' ∧ Moves R M Q Act g zero b b') := by
  have e := (moves_iff_steps R M Q Act g zero x x').1 hm
  constructor
  · rintro q b ⟨hq,r,y,s,hr,hs,hy,hb,hqr,hqs⟩
    obtain ⟨q',hq',hqq'⟩ := iso.send q hq
    obtain ⟨r',y',hr',hy',hrr',hyy'⟩ := e.1 r y hr hy
    obtain ⟨s',b',hs',hb',hss',hbb'⟩ := ((moves_iff_steps R M Q Act g zero y y').1 hyy').1 s b hs hb
    exact ⟨q',b',⟨hq',r',y',s',hr',hs',hy',hb',
      (iso.order q q' r r' hq hq' hr hr' hqq' hrr').1 hqr,
      (iso.order q q' s s' hq hq' hs hs' hqq' hss').1 hqs⟩,hqq',hbb'⟩
  · rintro q' b' ⟨hq',r',y',s',hr',hs',hy',hb',hqr',hqs'⟩
    obtain ⟨q,hq,hqq'⟩ := iso.receive q' hq'
    obtain ⟨r,y,hr,hy,hrr',hyy'⟩ := e.2 r' y' hr' hy'
    obtain ⟨s,b,hs,hb,hss',hbb'⟩ := ((moves_iff_steps R M Q Act g zero y y').1 hyy').2 s' b' hs' hb'
    exact ⟨q,b,⟨hq,r,y,s,hr,hs,hy,hb,
      (iso.order q q' r r' hq hq' hr hr' hqq' hrr').2 hqr',
      (iso.order q q' s s' hq hq' hs hs' hqq' hss').2 hqs'⟩,hqq',hbb'⟩

theorem exists_native_union_name (actions : NativeConditionActions R M Q G I C Act) (x : H) :
    ∃ u : H, ∀ q b, R (pair R M q b) u.val ↔ UnionEntry R M Q x.val q b := by
  obtain ⟨D,hD,hxD,_⟩ := childCover_of_ZF R M Q x.val x.val
  let p : Def R (fun w => ∃ q b, w=pair R M q b ∧ UnionEntry R M Q x.val q b) :=
    ⟨2,twoEntryAt,extend Q (extend x.val Axioms.emptyEnv),fun w => read_twoEntryAt R M Q w x.val⟩
  let u := InternalZF.sep R M (product R M Q D) p
  have entry (q b : A) : R (pair R M q b) u ↔ UnionEntry R M Q x.val q b := by
    rw [mem_sep R M,pair_mem_product R M]
    constructor
    · rintro ⟨_,q',b',he,he'⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M he
      exact he'
    · intro he
      have hh := he
      obtain ⟨hq,r,y,s,hr,hs,hx,hy,_,_⟩ := he
      have hyD := hD x.val hxD y ⟨r,hr,hx⟩
      exact ⟨⟨hq,hD y hyD b ⟨s,hs,hy⟩⟩,q,b,rfl,hh⟩
  have read (y : A) : realize R nativeLanguage.hs (extend y V) ↔ ClosedHS R M y Q G I C Act zero :=
    realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend y V)
  have loc := (closedHS_iff_every_internal_descendant R M x.val Q G I C Act zero).1
    ((read x.val).1 x.property) x.val (fun _ h _ => h)
  obtain ⟨i,hi,hI⟩ := (uniformSym_exact R M x.val Q G I C Act zero).1 loc.2
  have fix (g : A) (hg : R g G) (hig : R (pair R M i g) C) : Moves R M Q Act g zero u u := by
    obtain ⟨_,iso,_,_,_,_,_⟩ := actions.groupMove g hg
    have en := union_entry_moves R M Q Act g iso (hI g hg hig)
    apply (moves_iff_steps R M Q Act g zero u u).2
    constructor
    · intro q b _ he
      obtain ⟨q',b',he',hm,hb⟩ := en.1 q b ((entry q b).1 he)
      exact ⟨q',b',he'.1,(entry q' b').2 he',hm,hb⟩
    · intro q' b' _ he'
      obtain ⟨q,b,he,hm,hb⟩ := en.2 q' b' ((entry q' b').1 he')
      exact ⟨q,b,he.1,(entry q b).2 he,hm,hb⟩
  have hU : LocalNameOK R u Q G I C Act zero := by
    refine ⟨(realize_labelled R M 0 1 (![u,Q,G,I,C,Act,zero] : Fin 7 → A)).2 ?_,
      (uniformSym_exact R M u Q G I C Act zero).2 ⟨i,hi,fix⟩⟩
    intro z hz
    obtain ⟨_,q,b,h,hq,_⟩ := (mem_sep R M _ p z).1 hz
    exact ⟨q,b,hq,h⟩
  have hChildren (b : A) (hb : child R M Q b u) : ClosedHS R M b Q G I C Act zero := by
    obtain ⟨q,_,h⟩ := hb
    obtain ⟨_,r,y,s,hr,hs,hx,hy,_,_⟩ := (entry q b).1 h
    let y' : H := ⟨y,native_HSCode_child R M Q G I C Act x y ⟨r,hr,hx⟩⟩
    exact (read b).1 (native_HSCode_child R M Q G I C Act y' b ⟨s,hs,hy⟩)
  exact ⟨⟨u,(read u).2 (closedHS_of_children R M hU hChildren)⟩,entry⟩

theorem native_generic_union (actions : NativeConditionActions R M Q G I C Act)
    (F : Set P) (hF : GenericOver (obligations B) F)
    (meet : ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E) :
    realize (genericMem B F hF) Axioms.axUnion Axioms.emptyEnv := by
  let S := genericMem B F hF
  let ev := classOf B F hF
  have le_iff (p q : P) : p≤q ↔ sub R q.val p.val :=
    code_below R nativeHSGuard Q cTags η p q
  have read (a : H) (z : GenericModel B F hF) :
      S z (ev a) ↔ ∃ r∈F, ∃ b : H, R (pair R M r.val b.val) a.val ∧ z=ev b :=
    @root_eval_atomic_ground A R M 5 nativeHSGuard Q cTags η ⟨Laws⟩ a
      (fun r b h => native_HSCode_child R M Q G I C Act a b ⟨r.val,r.property,h⟩) F hF meet z
  apply (Axioms.realize_axUnion S).2
  intro a
  refine Quotient.inductionOn a ?_
  intro x
  obtain ⟨u,hu⟩ := exists_native_union_name R M Q G I C Act actions x
  refine ⟨ev u,fun v => ?_⟩
  constructor
  · intro hv
    obtain ⟨q,hq,b,hb,rfl⟩ := (read u v).1 hv
    obtain ⟨_,r,y,s,hr,hs,hx,hy,hqr,hqs⟩ := (hu _ _).1 hb
    let r₀ : P := ⟨r,hr⟩
    let s₀ : P := ⟨s,hs⟩
    let y₀ : H := ⟨y,native_HSCode_child R M Q G I C Act x y ⟨r,hr,hx⟩⟩
    exact ⟨ev y₀,(read x _).2 ⟨r₀,hF.up hq ((le_iff q r₀).2 hqr),y₀,hx,rfl⟩,
      (read y₀ _).2 ⟨s₀,hF.up hq ((le_iff q s₀).2 hqs),b,hy,rfl⟩⟩
  · rintro ⟨w,hw,hv⟩
    obtain ⟨r,hr,y,hx,rfl⟩ := (read x w).1 hw
    obtain ⟨s,hs,b,hy,rfl⟩ := (read y v).1 hv
    obtain ⟨q,hq,hqr,hqs⟩ := hF.directed hr hs
    exact (read u _).2 ⟨q,hq,b,(hu _ _).2 ⟨q.property,r.val,y.val,s.val,
      r.property,s.property,hx,hy,(le_iff q r).1 hqr,(le_iff q s).1 hqs⟩,rfl⟩

theorem native_force_union [Countable A] (actions : NativeConditionActions R M Q G I C Act) (p : P) :
    Force B Axioms.axUnion p Axioms.emptyEnv := by
  apply PortableCheck.native_force_of_all_ground_meeting R M Q G I C Act Axioms.axUnion p _
  intro F hF _ meet
  have he : classOf B F hF ∘ (Axioms.emptyEnv : Fin 0 → H) = Axioms.emptyEnv := Subsingleton.elim _ _
  exact he ▸ native_generic_union R M Q G I C Act actions F hF meet

#print axioms union_entry_moves
#print axioms native_force_union
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
