# 双序弱分支群的最小生成元数为 2

在任意球面齐次有根树上，只要各层的分支数均有限且至少为 2，就存在恰需两个生成元的双序弱分支群。这是对 Theo7c 团队三生成元构造的加强。这里用的是通常的代数生成，未取拓扑闭包。

## 证明思路

在 Theo7c 的构造中，里程表自同构 $t$ 保证每一层上的作用都是传递的。两个局部变换 $b,c$ 则通过交换子给出支撑在任意深子树中的非平凡元素。我们保留这两种作用。

1. **预留两层。** 将第 $i$ 个构造块的起始深度下界提高至 $i+2$。旧证明只要求这个深度足够大。这样 $b,c$ 都只在以 00 开头的子树 $E$ 上作用。原构造仍给出双序群 $U=\langle t,b,c\rangle$ 和任意深的非平凡交换子 $[b,T_i cT_i^{-1}]$。其中 $T_i$ 是保持第二层每个顶点不动的 $t$ 的幂。
2. **合成一个生成元。** 令 $u=b(tct^{-1})$，取 $G=\langle t,u\rangle$。由于 $G\le U$，双序可以直接限制到 $G$。里程表 $t$ 仍在群中。
3. **恢复交换子。** 第二层至少有四个顶点，所以 $t^{-1}E,E,tE$ 两两不交。令 $D_i=t^{-1}T_i$。变换 $u$ 与 $D_i uD_i^{-1}$ 仅在 $E$ 上可能同时有作用。于是

$$
[u,D_i uD_i^{-1}] = [b,T_i cT_i^{-1}].
$$

左边只用到了 $t,u$。右边正是任意深处的非平凡刚性稳定子元素。这就证明了 $G$ 弱分支，无需在 $G$ 中单独恢复 $b,c$。

4. **证明下界。** 假设阿贝尔群逐层传递，且 $a$ 支撑于第一层某一棵子树。对任意顶点 $x$，在同层取一个子树外的顶点 $y$，再取群元素 $h$ 使 $hy=x$。于是 $ax=ahy=hay=hy=x$。所以 $a$ 只能是恒等元，违背弱分支性。单生成群是阿贝尔群，故不可能。

这个结论给出每棵允许的树上所有这类例子的最小生成元数。它没有断言原三生成元群本身可以由两个元素生成。

## 文件与归属

- [TwoGenerators.md](TwoGenerators.md) 是英文证明，列出了对原构造所需的具体条件。
- [lean/TwoGen.lean](lean/TwoGen.lean) 给出新增定理。入口是 `TwoGen.sharp`，上界与下界分别是 `exists_two_generators` 和 `no_single_generator`。
- [lean/FGBIWB/Main.lean](lean/FGBIWB/Main.lean) 是原始的三生成元定理入口。上游两个源码目录、两个入口文件、工具链和依赖配置取自 [Theo7c 的固定提交](https://github.com/Theo7c/open-maths-results/tree/144873d127bf14f2b961222cef1de2922a413762/problems/finitely-generated-biorderable-weakly-branch-group/lean)。原构造的研究由 Theo7c 协调。新文件改编了其序列、极限和传递到树上的代码，增加预留前缀、合并生成元、恢复交换子、限制正锥及最小性证明。代码按 Apache-2.0 分发。
- 原论文第 7 问只要求存在性。本文研究额外的生成元数约束。证明及检查使用了 AI，未主张首创性，也未经过人类同行评审。

## 常规复现

在配置好 elan、Git 和网络的干净目录中执行以下命令。Mathlib 缓存和工具链不包含在压缩包中。

```bash
cd lean
sha256sum -c ../verification/upstream.sha256
lake exe cache get
lake build
lake env lean --trust=0 -o TwoGen.olean TwoGen.lean
LEAN_PATH="$(pwd):$(lake env printenv LEAN_PATH)" leanchecker -v TwoGen
```

上游的默认 Lake 目标只包含两个原库，因此需要最后两行单独检查新增定理。若要逐个重放原库，执行 `lake env leanchecker -v BIWB7 FGBIWB`。若要复现合并检查，在获取依赖后从包的根目录运行 `bash verification/replay.sh`。本次实测范围见 [verification/RESULTS.md](verification/RESULTS.md)。

## 本次核验

| 项目 | 实测结果 |
|---|---|
| 上游 24 个证明模块与 2 个导入入口 | 26 份源码的 SHA-256 均和上游记录一致 |
| 上游全部证明正文合并为 Original，保留完整 Mathlib | Lean 4.34.1 的 `--trust=0` 检查与 `leanchecker` 重放均退出 0 |
| 新证明独立成 Sharp，仅把导入指向 Original | 同上，均退出 0 |
| 上游两个主定理、新定理及最小性定理 | 仅 `propext`、`Classical.choice`、`Quot.sound`，无 `sorryAx` |

逐文件重建因重复加载全量依赖，完成四个模块后停止。本次成功的是完整 Mathlib 下的合并源码核验和两个编译单元的内核重放。原始 Lake 构建和上游 CI 未完整复现。两次内核重放均使用 Lean 自带内核。
