import KYAmenableLiftGraph
import KYCanonicalDecoder

/-! Canonical set codes for genuine small-indexed names in the full
source ZFSet ground. In particular a tail-sliced name is first a new
typed P-name, then gets its own source code; target membership alone
never implies source admission. -/
namespace KYGroundModel.CanonicalDecoder.Construction
open KYForcingNames
open scoped Classical ZFSet

universe u
variable {P : Type u}
variable (enc : P → ZFSet.{u})

noncomputable def encodeRaw : RawName P → ZFSet.{u}
  | ⟨I,l,x⟩ => ZFSet.range (fun i : I => ZFSet.pair (enc (l i)) (encodeRaw (x i)))

theorem encodeRaw_bisim : ∀ {x y : RawName P}, x.Bisim y → encodeRaw enc x = encodeRaw enc y
  | ⟨_,l,x⟩, ⟨_,m,y⟩, h => by
    obtain ⟨hl,hr⟩ := RawName.bisim_iff.mp h
    ext z
    rw [encodeRaw,encodeRaw,ZFSet.mem_range,ZFSet.mem_range]
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,he,hb⟩ := hl i
      exact ⟨j,ZFSet.pair_inj.mpr ⟨congrArg enc he.symm,(encodeRaw_bisim (x := x i) (y := y j) hb).symm⟩⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,he,hb⟩ := hr j
      exact ⟨i,ZFSet.pair_inj.mpr ⟨congrArg enc he,encodeRaw_bisim (x := x i) (y := y j) hb⟩⟩

noncomputable def encodeName (x : Name P) : ZFSet.{u} :=
  Quotient.lift (encodeRaw enc) (fun _ _ h => encodeRaw_bisim enc h) x

@[simp] theorem encodeName_mk (x : RawName P) :
    encodeName enc (Name.mk x) = encodeRaw enc x := rfl

theorem mem_encodeName {x : Name P} {z : ZFSet.{u}} :
    z ∈ encodeName enc x ↔ ∃ p y, (p,y) ∈ Name.entries x ∧
      z = ZFSet.pair (enc p) (encodeName enc y) := by
  induction x using Quotient.inductionOn with
  | _ x =>
    cases x with
    | mk I l c =>
      change z ∈ ZFSet.range (fun i : I => ZFSet.pair (enc (l i)) (encodeRaw enc (c i))) ↔
        ∃ p y, (p,y) ∈ Name.rawEntries ⟨I,l,c⟩ ∧
          z = ZFSet.pair (enc p) (encodeName enc y)
      rw [ZFSet.mem_range]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨l i,Name.mk (c i),⟨i,rfl⟩,rfl⟩
      · rintro ⟨p,y,⟨i,hi⟩,he⟩
        have hp : l i = p := congrArg Prod.fst hi
        have hy : Name.mk (c i) = y := congrArg Prod.snd hi
        exact ⟨i,by rw [← encodeName_mk, hp,hy,he]⟩

theorem decode_encodeName (inj : Function.Injective enc) (x : Name P) :
    decode enc inj (encodeName enc x) = some x := by
  induction x using Name.child_wf.induction with
  | h x ih =>
    have hValid : ValidCode enc inj (encodeName enc x) := by
      intro z hz
      obtain ⟨p,y,hy,rfl⟩ := (mem_encodeName enc).mp hz
      exact ⟨p,encodeName enc y,y,rfl,ih y ⟨p,hy⟩⟩
    obtain ⟨w,hw⟩ := (decode_complete_iff enc inj _).mpr hValid
    suffices w = x by simpa [this] using hw
    apply Name.eq_iff_entries.mpr
    ext ⟨p,y⟩
    rw [decode_entries enc inj hw]
    constructor
    · rintro ⟨b,hb,hy⟩
      obtain ⟨q,z,hz,heq⟩ := (mem_encodeName enc).mp hb
      obtain ⟨he,he'⟩ := ZFSet.pair_inj.mp heq
      have hp : p = q := inj he
      subst q
      have hdec := ih z ⟨p,hz⟩
      rw [he',hdec] at hy
      exact Option.some.inj hy ▸ hz
    · intro hy
      exact ⟨encodeName enc y,(mem_encodeName enc).mpr ⟨p,y,hy,rfl⟩,ih y ⟨p,hy⟩⟩

/-- In the actual full ZFSet ground, every syntactically constructed
source P-name is admitted under its genuine canonical code. -/
theorem admitted_in_full_ground (inj : Function.Injective enc)
    (trans : ∀ {a b : ZFSet.{u}}, a∈b → b∈(Set.univ : Set ZFSet.{u}) → a∈Set.univ)
    (x : Name P) : (codedGround enc inj Set.univ trans).arena.admits x :=
  ⟨encodeName enc x,Set.mem_univ _,decode_encodeName enc inj x⟩

/-- The image-graph code is the literal set of paired source codes, with
one element per original active-entry candidate. Formation is a genuine
small indexed range in ZFSet, not a demand that all target codes are
source declarations. -/
theorem imageGraph_code_eq (top : P) (J : Name P → Name P) (a : Name P) :
    encodeName enc (FirstOrder.imageGraphName top J a) =
      ZFSet.range (fun x : Name.entries a =>
        ZFSet.pair (enc x.val.1) (encodeName enc
          (UniformSupportChoice.ActualNameBridge.kpairName top x.val.2 (J x.val.2)))) := by
  ext z
  rw [mem_encodeName,ZFSet.mem_range]
  simp only [FirstOrder.imageGraphName,Name.entries_ofEntries,FirstOrder.imageGraphEntries]
  constructor
  · rintro ⟨q,y,⟨⟨p,x⟩,hp,he⟩,rfl⟩
    have h₁ : p = q := congrArg Prod.fst he
    have h₂ : UniformSupportChoice.ActualNameBridge.kpairName top x (J x) = y :=
      congrArg Prod.snd he
    refine ⟨⟨(p,x),hp⟩,?_⟩
    exact ZFSet.pair_inj.mpr ⟨congrArg enc h₁,congrArg (encodeName enc) h₂⟩
  · rintro ⟨⟨⟨p,x⟩,hx⟩,rfl⟩
    exact ⟨p,_,⟨(p,x),hx,rfl⟩,rfl⟩

#print axioms decode_encodeName
#print axioms admitted_in_full_ground
#print axioms imageGraph_code_eq

end KYGroundModel.CanonicalDecoder.Construction
