/-
整题形式化（§5 逆极限表示）：原文 problems/choice-free-j-contraction/PaperProof.md
《A choice-free topological Banach fixed-point theorem》§5 末段。

周期 clopen 划分（被 f 置换的有限 clopen 划分）在共同加细下成有向系；
X 同胚于其逆极限：相容原子族全体（有限离散因子的乘积拓扑子空间）。
满射由有限交性质（共同加细 + 紧致性），单射由周期 clopen 基分离。
§1 在 JContractionElementary，§2–§3 在 JcBackward，§4–§5 刻画在 JcMain。
注：原文在 ZF 中审计选择公理用量；Lean 逻辑含选择公理，
此处验证的是数学内容，不是无选择性。
-/
import JcMain

open Set Function

namespace JContraction

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- 被 f 置换的有限 clopen 划分全体，逆系统的指标类型。 -/
def JcPartition (f : X → X) := {𝒱 : Finset (Set X) // JcPermPartition f 𝒱}

/-- 划分的原子类型，赋离散拓扑（有限置换因子）。 -/
def JcAtom (f : X → X) (𝒱 : JcPartition f) := {V // V ∈ 𝒱.1}

instance (f : X → X) (𝒱 : JcPartition f) : TopologicalSpace (JcAtom f 𝒱) := ⊥

instance (f : X → X) (𝒱 : JcPartition f) : DiscreteTopology (JcAtom f 𝒱) :=
  ⟨rfl⟩

/-- 划分加细：𝒲 每成员含于 𝒱 某成员。 -/
def JcRefines {f : X → X} (𝒲 𝒱 : JcPartition f) : Prop :=
  ∀ W ∈ 𝒲.1, ∃ V ∈ 𝒱.1, W ⊆ V

/-- 逆极限：相容原子族全体，乘积拓扑的子空间拓扑。 -/
def JcLimit (f : X → X) :=
  {a : ∀ 𝒱 : JcPartition f, JcAtom f 𝒱 //
    ∀ 𝒱 𝒲 : JcPartition f, JcRefines 𝒲 𝒱 → (a 𝒲).1 ⊆ (a 𝒱).1}

instance (f : X → X) : TopologicalSpace (JcLimit f) :=
  inferInstanceAs (TopologicalSpace
    {a : ∀ 𝒱 : JcPartition f, JcAtom f 𝒱 //
      ∀ 𝒱 𝒲 : JcPartition f, JcRefines 𝒲 𝒱 → (a 𝒲).1 ⊆ (a 𝒱).1})

/-- §5 逆极限表示：满射 J-压缩的空间同胚于周期 clopen 划分
有向系的逆极限（相容原子族）。 -/
theorem jc_inverse_limit [Nonempty X] {f : X → X} (hf : IsJContraction f)
    (honto : Surjective f) : Nonempty (X ≃ₜ JcLimit f) := by
  classical
  have hbij : Bijective f := ⟨jc_injective_of_onto hf honto, honto⟩
  -- 每点在每划分中有唯一原子。
  have hex : ∀ (𝒱 : JcPartition f) (x : X), ∃ V : JcAtom f 𝒱, x ∈ V.1 := by
    intro 𝒱 x
    have hx : x ∈ ⋃₀ (𝒱.1 : Set (Set X)) := 𝒱.2.2.1 ▸ trivial
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
    exact ⟨⟨V, Finset.mem_coe.mp hV⟩, hxV⟩
  choose atomOf hatom using hex
  have hatom_unique : ∀ (𝒱 : JcPartition f) (x : X) {V : Set X},
      V ∈ 𝒱.1 → x ∈ V → V = (atomOf 𝒱 x).1 := by
    intro 𝒱 x V hV hxV
    by_contra hne
    exact disjoint_left.mp
      (𝒱.2.2.2.1 V hV (atomOf 𝒱 x).1 (atomOf 𝒱 x).2 hne)
      hxV (hatom 𝒱 x)
  -- 周期 clopen 集被某划分加细（分离两点用）。
  have hseparating : ∀ {U : Set X}, JcPeriodic f U →
      ∃ 𝒱 : JcPartition f, ∀ V ∈ 𝒱.1, V ⊆ U ∨ V ⊆ Uᶜ := by
    intro U hU
    obtain ⟨𝒱, h𝒱, h⟩ := jc_partition_of_periodic hf.1 hbij
      ({()} : Finset Unit) (fun _ => U) (fun _ _ => hU)
    exact ⟨⟨𝒱, h𝒱⟩, fun V hV => h V hV () (Finset.mem_singleton_self ())⟩
  -- 自然映射 Φ : X → 逆极限，相容性由原子唯一性。
  have hΦcompat : ∀ x, ∀ 𝒱 𝒲 : JcPartition f, JcRefines 𝒲 𝒱 →
      (atomOf 𝒲 x).1 ⊆ (atomOf 𝒱 x).1 := by
    intro x 𝒱 𝒲 href
    obtain ⟨V, hV, hsub⟩ := href (atomOf 𝒲 x).1 (atomOf 𝒲 x).2
    have hVeq : V = (atomOf 𝒱 x).1 :=
      hatom_unique 𝒱 x hV (hsub (hatom 𝒲 x))
    exact hVeq ▸ hsub
  set Φ : X → JcLimit f := fun x => ⟨fun 𝒱 => atomOf 𝒱 x, hΦcompat x⟩ with hΦ
  have hΦinj : Injective Φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, hUper, hxU, hUO⟩ := jc_periodic_basis_of_onto hf honto x
      isClosed_singleton.isOpen_compl hne
    obtain ⟨𝒱, h𝒱ref⟩ := hseparating hUper
    have hsub : (atomOf 𝒱 x).1 ⊆ U := by
      rcases h𝒱ref _ (atomOf 𝒱 x).2 with h | h
      · exact h
      · exact absurd (h (hatom 𝒱 x)) (fun hn => hn hxU)
    have heq : atomOf 𝒱 x = atomOf 𝒱 y :=
      congrArg (fun a : JcLimit f => a.1 𝒱) hxy
    have hyatom : y ∈ (atomOf 𝒱 x).1 := heq.symm ▸ hatom 𝒱 y
    exact hUO (hsub hyatom) rfl
  -- 有限个划分有共同加细：成员并集的原子划分。
  have hcommon : ∀ 𝒯 : Finset (JcPartition f), ∃ 𝒲 : JcPartition f,
      ∀ 𝒱 ∈ 𝒯, JcRefines 𝒲 𝒱 := by
    intro 𝒯
    set 𝒢 : Finset (Set X) := 𝒯.biUnion fun 𝒱 => 𝒱.1 with h𝒢
    have h𝒢mem : ∀ {G : Set X}, G ∈ 𝒢 ↔ ∃ 𝒱 ∈ 𝒯, G ∈ 𝒱.1 := by
      intro G
      simp [h𝒢]
    obtain ⟨𝒲fin, h𝒲, h𝒲ref⟩ := jc_atoms hbij
      (fun G hG => by
        obtain ⟨𝒱, -, hG𝒱⟩ := h𝒢mem.mp hG
        exact (𝒱.2.1 G hG𝒱).1)
      (fun G hG => by
        obtain ⟨𝒱, h𝒱𝒯, hG𝒱⟩ := h𝒢mem.mp hG
        -- f⁻¹' G ∈ 𝒱.1：V ↦ f '' V 是 𝒱.1 的置换。
        have hinjφ : Injective
            (fun V : 𝒱.1 => (⟨f '' V.1, 𝒱.2.2.2.2 V.1 V.2⟩ : 𝒱.1)) := by
          intro V W hVW
          apply Subtype.ext
          by_contra hne
          obtain ⟨x, hxV⟩ := (𝒱.2.1 V.1 V.2).2
          have himg : f '' V.1 = f '' W.1 := congrArg Subtype.val hVW
          have hfx : f x ∈ f '' W.1 := himg ▸ ⟨x, hxV, rfl⟩
          obtain ⟨y, hyW, hfy⟩ := hfx
          have hyx : y = x := hbij.injective hfy
          exact disjoint_left.mp (𝒱.2.2.2.1 V.1 V.2 W.1 W.2 hne)
            hxV (hyx ▸ hyW)
        obtain ⟨V, hV⟩ := Finite.injective_iff_surjective.mp hinjφ ⟨G, hG𝒱⟩
        have himg : f '' V.1 = G := congrArg Subtype.val hV
        have hpre : f ⁻¹' G = V.1 := by
          rw [← himg]
          exact preimage_image_eq V.1 hbij.injective
        exact h𝒢mem.mpr ⟨𝒱, h𝒱𝒯, hpre.symm ▸ V.2⟩)
      (fun G hG => by
        obtain ⟨𝒱, h𝒱𝒯, hG𝒱⟩ := h𝒢mem.mp hG
        exact h𝒢mem.mpr ⟨𝒱, h𝒱𝒯, 𝒱.2.2.2.2 G hG𝒱⟩)
    refine ⟨⟨𝒲fin, h𝒲⟩, fun 𝒱 h𝒱𝒯 W hW => ?_⟩
    obtain ⟨x, hxW⟩ := (h𝒲.1 W hW).2
    have hx𝒱 : x ∈ ⋃₀ (𝒱.1 : Set (Set X)) := 𝒱.2.2.1 ▸ trivial
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx𝒱
    have hV𝒱 : V ∈ 𝒱.1 := Finset.mem_coe.mp hV
    rcases h𝒲ref W hW V (h𝒢mem.mpr ⟨𝒱, h𝒱𝒯, hV𝒱⟩) with h | h
    · exact ⟨V, hV𝒱, h⟩
    · exact absurd (h hxW) (fun hn => hn hxV)
  -- Φ 满射：相容族的原子交非空（有向有限交性质）。
  have hΦsurj : Surjective Φ := by
    intro a
    obtain ⟨x, hx⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun 𝒯 : Finset (JcPartition f) => ⋂ 𝒱 ∈ 𝒯, (a.1 𝒱).1)
        (fun 𝒯₁ 𝒯₂ => ⟨𝒯₁ ∪ 𝒯₂,
          biInter_subset_biInter_left Finset.subset_union_left,
          biInter_subset_biInter_left Finset.subset_union_right⟩)
        (fun 𝒯 => by
          obtain ⟨𝒲, h𝒲⟩ := hcommon 𝒯
          obtain ⟨x, hx⟩ := (𝒲.2.1 _ (a.1 𝒲).2).2
          exact ⟨x, mem_iInter₂.mpr fun 𝒱 h𝒱𝒯 =>
            a.2 𝒱 𝒲 (h𝒲 𝒱 h𝒱𝒯) hx⟩)
        (fun 𝒯 => (isClosed_biInter fun 𝒱 _ =>
          (𝒱.2.1 _ (a.1 𝒱).2).1.1).isCompact)
        (fun 𝒯 => isClosed_biInter fun 𝒱 _ => (𝒱.2.1 _ (a.1 𝒱).2).1.1)
    refine ⟨x, ?_⟩
    apply Subtype.ext
    funext 𝒱
    apply Subtype.ext
    have hx𝒱 : x ∈ (a.1 𝒱).1 :=
      mem_iInter₂.mp (mem_iInter.mp hx {𝒱}) 𝒱 (Finset.mem_singleton_self 𝒱)
    exact (hatom_unique 𝒱 x (a.1 𝒱).2 hx𝒱).symm
  -- Φ 连续：每坐标的纤维是原子本身（clopen）。
  have hΦcont : Continuous Φ := by
    show Continuous (fun x => (⟨fun 𝒱 => atomOf 𝒱 x, hΦcompat x⟩ : JcLimit f))
    refine Continuous.subtype_mk (continuous_pi fun 𝒱 => ?_) _
    rw [continuous_discrete_rng]
    intro V
    have hpre : (fun x => atomOf 𝒱 x) ⁻¹' {V} = V.1 := by
      ext x
      constructor
      · intro hx
        rw [mem_preimage, mem_singleton_iff] at hx
        rw [← hx]
        exact hatom 𝒱 x
      · intro hx
        show atomOf 𝒱 x = V
        apply Subtype.ext
        exact (hatom_unique 𝒱 x V.2 hx).symm
    rw [hpre]
    exact (𝒱.2.1 V.1 V.2).1.2
  -- Φ 开映射：周期 clopen 基元的像由单个坐标条件给出。
  have hΦopen : ∀ O : Set X, IsOpen O → IsOpen (Φ '' O) := by
    intro O hOo
    have hbasis := (jc_onto_characterization.mp ⟨hf, honto⟩).2
    have hUnion : Φ '' O = ⋃ U ∈ {U | JcPeriodic f U ∧ U ⊆ O}, Φ '' U := by
      ext a
      constructor
      · rintro ⟨x, hxO, rfl⟩
        obtain ⟨U, hUper, hxU, hUO⟩ :=
          hbasis.mem_nhds_iff.mp (hOo.mem_nhds hxO)
        exact mem_biUnion ⟨hUper, hUO⟩ ⟨x, hxU, rfl⟩
      · intro ha
        obtain ⟨U, ⟨-, hUO⟩, haU⟩ := mem_iUnion₂.mp ha
        obtain ⟨x, hxU, rfl⟩ := haU
        exact ⟨x, hUO hxU, rfl⟩
    rw [hUnion]
    refine isOpen_biUnion fun U hU => ?_
    obtain ⟨𝒱, h𝒱ref⟩ := hseparating hU.1
    have hEq : Φ '' U = (fun a : JcLimit f => a.1 𝒱) ⁻¹' {V | V.1 ⊆ U} := by
      ext a
      constructor
      · rintro ⟨x, hxU, rfl⟩
        show (atomOf 𝒱 x).1 ⊆ U
        rcases h𝒱ref _ (atomOf 𝒱 x).2 with h | h
        · exact h
        · exact absurd (h (hatom 𝒱 x)) (fun hn => hn hxU)
      · intro ha
        obtain ⟨x, hx⟩ := hΦsurj a
        refine ⟨x, ?_, hx⟩
        have hsub : (atomOf 𝒱 x).1 ⊆ U := by
          rw [← hx] at ha
          exact ha
        exact hsub (hatom 𝒱 x)
    rw [hEq]
    exact (isOpen_discrete _).preimage
      ((continuous_apply 𝒱).comp continuous_subtype_val)
  exact ⟨⟨Equiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩, hΦcont, by
    show Continuous ((Equiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩).symm :
      JcLimit f → X)
    refine continuous_def.mpr fun s hs => ?_
    have hpre : (Equiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩).symm ⁻¹' s =
        Φ '' s := by
      ext a
      constructor
      · intro ha
        exact ⟨(Equiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩).symm a, ha,
          (Equiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩).apply_symm_apply a⟩
      · rintro ⟨x, hx, rfl⟩
        show (Equiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩).symm
          ((Equiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩) x) ∈ s
        rw [Equiv.symm_apply_apply]
        exact hx
    rw [hpre]
    exact hΦopen s hs⟩⟩

end JContraction
