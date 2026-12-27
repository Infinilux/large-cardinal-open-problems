import KYPriorInternalInjectionArithmetic

/-! Product of two instances of a literal injection remains a literal
prior-owned injection. This is an actual Separation graph. -/
namespace KYGroundModel.PriorOrdinalSquare
open GroundDischarge GroundHS GroundOrbit PriorInternalInjection
open KaragilaYuan.InternalLos
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P}
local notation "T" => GroundType C

def square (M : GroundModelZF C) (A : T) : T :=
  ⟨ZFSet.prod A.val A.val,prod_ground C M A.property A.property⟩

def productInjectPairF : Formula 2 :=
  .ex <| .ex <| .ex <| .ex <| .ex <| .ex <|
    (pairAt 6 5 4).and ((pairAt 5 3 2).and ((pairAt 4 1 0).and
      ((pairMemAt 7 3 1).and (pairMemAt 7 2 0))))

def ProductGraph (x y H : T) : Prop :=
  ∃ a b c d : T, x.val = ZFSet.pair a.val b.val ∧ y.val = ZFSet.pair c.val d.val ∧
    ZFSet.pair a.val c.val ∈ H.val ∧ ZFSet.pair b.val d.val ∈ H.val

theorem realize_productInjectPairF (M : GroundModelZF C) (z x y H : T)
    (hz : z.val = ZFSet.pair x.val y.val) :
    realize GroundMem productInjectPairF (vec2 z H) ↔ ProductGraph x y H := by
  simp only [productInjectPairF,ProductGraph,realize,ground_realize_pairAt C M,realize_pairMemAt C M]
  change (∃ p q a b c d : T, z.val = ZFSet.pair p.val q.val ∧
    p.val = ZFSet.pair a.val b.val ∧ q.val = ZFSet.pair c.val d.val ∧
    ZFSet.pair a.val c.val ∈ H.val ∧ ZFSet.pair b.val d.val ∈ H.val) ↔ _
  constructor
  · rintro ⟨p,q,a,b,c,d,h₁,h₂,h₃,m₁,m₂⟩
    obtain ⟨ep,eq⟩ := ZFSet.pair_inj.1 (hz.symm.trans h₁)
    exact ⟨a,b,c,d,ep.trans h₂,eq.trans h₃,m₁,m₂⟩
  · rintro ⟨a,b,c,d,h₁,h₂,m₁,m₂⟩
    exact ⟨x,y,a,b,c,d,hz,h₁,h₂,m₁,m₂⟩

theorem product_injection (M : GroundModelZF C) {A B H : T} (h : Injection C H A B) :
    ∃ F : T, Injection C F (square M A) (square M B) := by
  have tot (x : T) (hx : x.val ∈ (square M A).val) :
      ∃ y : T, y.val ∈ (square M B).val ∧ ProductGraph x y H := by
    obtain ⟨a,ha,b,hb,he⟩ := ZFSet.mem_prod.1 hx
    obtain ⟨c,hc,ac⟩ := h.1.total a ha
    obtain ⟨d,hd,bd⟩ := h.1.total b hb
    let a' : T := ⟨a,C.transitive ha A.property⟩
    let b' : T := ⟨b,C.transitive hb A.property⟩
    let c' : T := ⟨c,C.transitive hc B.property⟩
    let d' : T := ⟨d,C.transitive hd B.property⟩
    let y : T := ⟨_,rawPair_ground C M c'.property d'.property⟩
    exact ⟨y,ZFSet.pair_mem_prod.2 ⟨hc,hd⟩,a',b',c',d',he,rfl,ac,bd⟩
  have single (x : T) (_ : x.val ∈ (square M A).val) (y z : T)
      (_ : y.val ∈ (square M B).val) (_ : z.val ∈ (square M B).val)
      (hy : ProductGraph x y H) (hz : ProductGraph x z H) : y=z := by
    obtain ⟨a,b,c,d,hx,hy,ac,bd⟩ := hy
    obtain ⟨a',b',c',d',hx',hz,ac',bd'⟩ := hz
    obtain ⟨ea,eb⟩ := ZFSet.pair_inj.1 (hx.symm.trans hx')
    have ec := h.1.single a.val c.val c'.val ac (ea.symm ▸ ac')
    have ed := h.1.single b.val d.val d'.val bd (eb.symm ▸ bd')
    exact Subtype.ext (hy.trans ((congrArg₂ ZFSet.pair ec ed).trans hz.symm))
  have inject (x y : T) (_ : x.val ∈ (square M A).val) (_ : y.val ∈ (square M A).val)
      (z : T) (_ : z.val ∈ (square M B).val)
      (hx : ProductGraph x z H) (hy : ProductGraph y z H) : x=y := by
    obtain ⟨a,b,c,d,hx,hz,ac,bd⟩ := hx
    obtain ⟨a',b',c',d',hy,hz',ac',bd'⟩ := hy
    obtain ⟨ec,ed⟩ := ZFSet.pair_inj.1 (hz.symm.trans hz')
    have inj {i j k : T} (ik : ZFSet.pair i.val k.val ∈ H.val)
        (jk : ZFSet.pair j.val k.val ∈ H.val) : i.val = j.val := by
      obtain ⟨l,hl,m,hm,e⟩ := h.1.entries _ ik
      obtain ⟨l',hl',m',_,e'⟩ := h.1.entries _ jk
      have ei := (ZFSet.pair_inj.1 e).1
      have ek := (ZFSet.pair_inj.1 e).2
      have ej := (ZFSet.pair_inj.1 e').1
      exact congrArg Subtype.val (h.2 i (ei.symm ▸ hl) j (ej.symm ▸ hl') k
        (ek.symm ▸ hm) ⟨ik,jk⟩)
    have ea := inj ac (ec.symm ▸ ac')
    have eb := inj bd (ed.symm ▸ bd')
    exact Subtype.ext (hx.trans ((congrArg₂ ZFSet.pair ea eb).trans hy.symm))

  obtain ⟨F,hF,_⟩ := injection_of_bounded_formula C M (square M A) (square M B)
    productInjectPairF (extend H emptyEnv) (fun x y => ProductGraph x y H)
    (fun z x y hz => realize_productInjectPairF M z x y H hz) tot single inject
  exact ⟨F,hF⟩

#print axioms product_injection
end KYGroundModel.PriorOrdinalSquare

