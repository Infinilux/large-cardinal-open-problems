/-
强等稳定代入反例：整题组装。
原文 adjacent-math/strong-equistability/paper/SubstitutionCounterexample.md
全部结论：存在强等稳定图 G（34 点三次图 H 的线图补图，51 点）与 K₂，
把 G 的一个顶点代入 K₂ 后所得图（52 点）不等稳定。
§1 显式图与割性质在 SeGraphH，§2 势函数论证在 SePotential，
§3 代入论证在 SeSubstitution；此处把接口逐条对接，无额外假设。
-/
import SeGraphH
import SeSubstitution

/-- 主定理：强等稳定图在代入 K₂（真孪生）下不封闭。 -/
theorem se_counterexample :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W)
      (e₀ : W),
      Se.SeStronglyEquistable G ∧
      Se.SeStronglyEquistable (⊤ : SimpleGraph Bool) ∧
      ¬ Se.SeEquistable (Se.SeSubst G e₀) :=
  Se.se_main SeH.cubic SeH.triangle_free SeH.connected SeH.cut_property
    SeH.zero_potential (e := SeH.edgeE) (f := SeH.edgeF)
    (by decide) (by decide) SeH.distinguishing.1 SeH.distinguishing.2

#print axioms se_counterexample
