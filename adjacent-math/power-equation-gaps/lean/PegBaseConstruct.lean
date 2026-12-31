import MathlibEnv.PegBaseSigma

/-!
# power-equation-gaps §2：metabelian base B

主定理 `Peg.peg_base_exists`：素数 p、k≥2 时存在有限群 B 与
PegBase p k B（z 中心阶 p、L 满射、b^(p^(k-1))=z^(∏L_i(b))、
σ 旋转剩余坐标、固定 z、σ^[p]=id、dl≤2）。

实现拆两模块：PegBaseCore（单项式模 V、算子 x_j、顶系数 C≠0、
次数论证、半直积 V⋊H₀ 与常数项条件子类型 B、幂公式的算子计算）、
PegBaseSigma（σ 循环置换与 PegBase 组装）。编码披露见 PegBaseCore 文件头。
-/
