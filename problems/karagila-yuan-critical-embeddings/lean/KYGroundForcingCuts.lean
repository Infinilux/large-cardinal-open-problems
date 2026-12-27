import KYGroundForcingDefinability

/-! Actual internal Separation follows from definability for all symmetric
formulas. The ambient cut is used only to state exact correctness on the
ground pair-code product and is not assumed as a comprehension axiom. -/
namespace KYGroundModel.GroundForcing

open KYForcingNames GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open scoped Classical

universe u v
variable {P : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]

def cutAt {n m : ℕ} (φ : FirstOrder.Formula (n+1)) (z a : Fin m)
    (env : Fin n → Fin m) (vars : Fin 11 → Fin m) : Formula m :=
  let vc := fun i ↦ (vars i).succ.succ.succ
  .ex (.ex (.ex (.and (.mem 2 (vc 0)) (.and (.mem 0 (vc 0))
    (.and (pairAt z.succ.succ.succ 2 1)
      (.and (pairMemAt a.succ.succ.succ 0 1)
        (.and (pairMemAt (vc 1) 2 0)
          (compile φ 2 (Fin.cons 1 (fun i ↦ (env i).succ.succ.succ)) vc))))))))

theorem cutAt_correct (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    {n m : ℕ} (φ : FirstOrder.Formula (n+1)) (z a : Fin m)
    (env : Fin n → Fin m) (vars : Fin 11 → Fin m)
    (ρ : Fin m → GroundType (CanonicalDecoder.codedGround enc inj V hV))
    (hD : ∀ i, ρ (vars i) = ctxParams _ M enc H D i)
    (names : Fin n → Name P)
    (hNames : ∀ i, CanonicalDecoder.decode enc inj (ρ (env i)).1 = some (names i))
    (x : Name P) (hx : CanonicalDecoder.decode enc inj (ρ a).1 = some x) :
    realize GroundMem (cutAt φ z a env vars) ρ ↔
      CutPredicate (CanonicalDecoder.codedGround enc inj V hV)
        (admittedHS (CanonicalDecoder.codedGround enc inj V hV).arena (Generated H))
        φ names x (ρ z).1 := by
  let C := CanonicalDecoder.codedGround enc inj V hV
  let W := admittedHS C.arena (Generated H)
  let vc := fun i ↦ (vars i).succ.succ.succ
  let ec := (Fin.cons 1 (fun i ↦ (env i).succ.succ.succ) : Fin (n+1) → Fin (m+1+1+1))
  have hc : ρ (vars 0) = D.poset.conditions := hD 0
  have ho : ρ (vars 1) = D.poset.order := hD 1
  have query (p b r : GroundType C) (q : P) (hq : p.1 = enc q) (y : Name P)
      (hy : CanonicalDecoder.decode enc inj b.1 = some y) :
      realize GroundMem (compile φ 2 ec vc) (extend r (extend b (extend p ρ))) ↔
        FirstOrder.Forces W φ q (Fin.cons y names) :=
    compile_correct enc inj V hV M H D φ 2 ec vc (extend r (extend b (extend p ρ))) hD q hq
      (Fin.cons y names) (fun i ↦ Fin.cases hy (fun j ↦ hNames j) i)
  simp only [cutAt,realize,realize_pairMemAt C M,ground_realize_pairAt C M]
  change (∃ p b r : GroundType C, p.1 ∈ (ρ (vars 0)).1 ∧ r.1 ∈ (ρ (vars 0)).1 ∧
    (ρ z).1 = ZFSet.pair p.1 b.1 ∧ ZFSet.pair r.1 b.1 ∈ (ρ a).1 ∧
    ZFSet.pair p.1 r.1 ∈ (ρ (vars 1)).1 ∧
    realize GroundMem (compile φ 2 ec vc) (extend r (extend b (extend p ρ)))) ↔ _
  rw [hc,ho]
  constructor
  · rintro ⟨p,b,r,hp,hr,he,hb,hord,hφ⟩
    obtain ⟨q,hq⟩ := D.poset.exactCode p.1 hp
    obtain ⟨s,hs⟩ := D.poset.exactCode r.1 hr
    have hb' : ZFSet.pair (enc s) b.1 ∈ (ρ a).1 := hs.symm ▸ hb
    obtain ⟨t,b',y,hcmp,hy⟩ :=
      ((CanonicalDecoder.decode_complete_iff enc inj (ρ a).1).mp ⟨x,hx⟩) _ hb'
    have hbb : b.1 = b' := (ZFSet.pair_inj.mp hcmp).2
    have hy' : CanonicalDecoder.decode enc inj b.1 = some y := hbb.symm ▸ hy
    have hz : (ρ z).1 = ZFSet.pair (enc q) b.1 := by rwa [hq]
    exact ⟨q,b.1,y,hz,hy',s,
      (CanonicalDecoder.decode_entries enc inj hx s y).mpr ⟨b.1,hb',hy'⟩,
      (D.poset.correct q s).mp (hq.symm ▸ hs.symm ▸ hord),(query p b r q hq.symm y hy').mp hφ⟩
  · rintro ⟨q,b,y,hez,hy,s,hs,hord,hφ⟩
    obtain ⟨c,hc,hyc⟩ := (CanonicalDecoder.decode_entries enc inj hx s y).mp hs
    have hcb : c = b := CanonicalDecoder.decode_unique enc inj c b y hyc hy
    have hb : ZFSet.pair (enc s) b ∈ (ρ a).1 := hcb ▸ hc
    have hbG : b ∈ C.ground := C.transitive (ZFSet.mem_pair.mpr (.inr rfl))
      (C.transitive (ZFSet.mem_pair.mpr (.inr rfl) : ({enc s,b} : ZFSet.{u}) ∈ ZFSet.pair (enc s) b)
        (C.transitive hb (ρ a).2))
    let p₀ : GroundType C := ⟨enc q,C.transitive (D.poset.complete q) D.poset.conditions.2⟩
    let r₀ : GroundType C := ⟨enc s,C.transitive (D.poset.complete s) D.poset.conditions.2⟩
    let b₀ : GroundType C := ⟨b,hbG⟩
    exact ⟨p₀,b₀,r₀,D.poset.complete q,D.poset.complete s,hez,hb,(D.poset.correct q s).mpr hord,
      (query p₀ b₀ r₀ q rfl y hy).mpr hφ⟩

/-- Discharges the previous explicit ground forcing cut definability
interface. Every admitted parameter name supplies its actual ground code. -/
theorem forcingCutDefinable (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    (R : RootCoding (CanonicalDecoder.codedGround enc inj V hV)) :
    ForcingCutDefinable (CanonicalDecoder.codedGround enc inj V hV) R (Generated H) := by
  intro n φ names x hNames _ a ha hx
  let C := CanonicalDecoder.codedGround enc inj V hV
  have hex (i : Fin n) : ∃ b : GroundType C, CanonicalDecoder.decode enc inj b.1 = some (names i) := by
    obtain ⟨b,hg,hd⟩ := (hNames i).1
    exact ⟨⟨b,hg⟩,hd⟩
  let e : Fin n → GroundType C := fun i ↦ (hex i).choose
  let r : GroundType C := ⟨a,ha⟩
  let es : Fin (n+11) → GroundType C := Fin.addCases e (ctxParams C M enc H D)
  let ei (i : Fin n) : Fin (n+11+1+1) := (i.castAdd 11).succ.succ
  let vi (i : Fin 11) : Fin (n+11+1+1) := (Fin.natAdd n i).succ.succ
  refine ⟨n+11+1,cutAt φ 0 1 ei vi,extend r es,?_⟩
  intro z _
  exact (cutAt_correct enc inj V hV M H D φ 0 1 ei vi (extend z (extend r es))
    (fun i ↦ by change es (Fin.natAdd n i) = _; simp [es]; rfl)
    names (fun i ↦ by change CanonicalDecoder.decode enc inj (es (i.castAdd 11)).1 = _
                      simpa [es,e] using (hex i).choose_spec)
    x hx).symm

theorem groundSeparation_from_groundZF (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (V : Set ZFSet.{u}) (hV : ∀ {a b}, a ∈ b → b ∈ V → a ∈ V)
    (M : GroundModelZF (CanonicalDecoder.codedGround enc inj V hV))
    (H : ℕ → Subgroup G) (D : Context (CanonicalDecoder.codedGround enc inj V hV) enc H)
    (R : RootCoding (CanonicalDecoder.codedGround enc inj V hV)) :
    GroundSeparation (CanonicalDecoder.codedGround enc inj V hV).arena (Generated H) :=
  groundSeparation_of_coded_cut _ M R _ (forcingCutDefinable enc inj V hV M H D R)

#print axioms cutAt_correct
#print axioms forcingCutDefinable
#print axioms groundSeparation_from_groundZF

end KYGroundModel.GroundForcing
