# 原 HOD 中 ω-极限测度迹的谱、稳定性和紧致性

状态：纸面证明，不宣称已解 Lücke–Poveda Q6。本文使用[配套稿](UltraexactLimitCoding.zh.md)的固定子集捕获。若 \(z\) 固定于同一见证，则用 \(z\) 定义的最小秩遗漏会被该见证固定，故 \(\mathrm{HOD}_z\cap V_{\operatorname{Ord}\cap M}\subseteq M\)。对 \(z=\varnothing\) 即得原 HOD 的包含结论。

设 λ ultraexacting，H=HOD。每个足够正确的见证 j:X≺V_θ→V_θ，其 i=j↾V_λ∈X 由 I1 得良基的线性 ω 极限 M，嵌入 F_n=i_{n,ω}。η=Ord∩M，H∩V_η⊆M，E=P(λ)^H∈M、j(E)=E，HOD 在 E 上的规范良序也在 M。任一 M 正规 λ 测度 U 有迹 W=U∩E；W 的 λ-完备性、正规性针对 H 的参数数组，而不是外部 V 的任意可数序列。下列所有 quotients 和相容性判断以旧 HOD 的 E 为基础。

## A. 全部正规迹的统一 Mitchell 分层

为每个 β<(λ⁺)^H 取 HOD 规范最小 surjection e_β:λ→β（β=0 用常数 f=0），令 f_β(α)=ot(e_β″α)。e_β 的 HOD 遗传大小 ≤λ，故其标记式良基外延序数码数在 λ 上（HOD 固定序数配对），属于 E⊆M；坍缩顺序绝对，e_β 和 β 都在 M。无需 β 是 j 固定点。定义 g(α)=o^V(α)，α<λ，未可测时为 0，S_β={α<λ:g(α)=f_β(α)}。整个 S 数组属于 H。V 与 M 有共同真 V_λ，测度与有界 Mitchell 比较在 λ 下 rank 已绝对，故 g(α)=o^M(α)。

对任何 M 正规 U，N=Ult(M,U)（在 M 内理解）满足 N↾V_λ=M↾V_λ，且对 M 的 λ 长序列封闭。对于 N 的两个正规 λ 测度，其 Mitchell 比较由一个 f:λ→V_λ 描述：
\[
 U_0\triangleleft U_1 \iff
 \exists f\ \forall A\subseteq\lambda\;
 [A\in U_0\leftrightarrow\{\alpha:A\cap\alpha\in f(\alpha)\}\in U_1].
\]
由正常性 [id]=λ，且 A=[α↦A∩α]，此式准确。若 U_1∈N 且前驱 U_0∈M，其有界 f 也在 N，由右式在 N 复原 U_0；所以 N 含其内部测度全部真的前驱，双方的秩比较一致。因而 o^M(U)=o^N(λ)=j_U(g)(λ)。又 j_U(f_β)(λ)=ot(j_U(e_β)″λ)=ot(j_U″β)=β。从而
\[
S_\beta\in W\iff o^M(U)=\beta.
\]
M 内 λ 超紧，有最大 Mitchell 秩 ((2^λ)⁺)^M，且每个较小秩均实现（正规测度的良基关系取秩，秩值无跳跃）。每个 β<(λ⁺)^H 都小于 (λ⁺)^M（其大小由 e_β 实证），所以每个 S_β 对每个 M 都有正迹。相邻或任意 β<γ，对两个枚举取 HOD 内互拾原像的闭包 club，再把 e_γ 的 β 原像放入，就有 e_β″α=e_γ″α∩β 真初段，故 f_β(α)<f_γ(α)；S_β∩S_γ∈NS^H。

故任何一个 M 的迹交滤子之对偶理想，都有同一条 (λ⁺)^H 长 HOD 反链；固定正确 θ 取全部 M 的 OD 全量迹族所得的 I_all 也不 λ⁺ 饱和。这些为互斥的非空闭开 strata。外部势至少 λ，不是 <λ 模糊 OD 的候选全集。

全量迹空间的紧致性事实上无条件失败：对任意 V-正规无限 δ<λ，取真实不交集 S_β={α:o^V(α)=β}（β<δ，使用常数 f_β），令 D_i=∪_{i≤β<δ}S_β。任何 <δ 个 D_i 有上面的某个高 β trace 同时含之，但 HOD 中全 δ 列之交空，不能被任何 HOD-λ-完备的 trace 同时含有。δ=ω 给普通 Stone 空间不紧、甚至该取点序列无收敛子列；非主 ω-超滤子取 ultralimit 给显式非 HOD-可数完备的闭包点。额外 cover-exacting 不改变全量的结论。

## B. 只选临界列导出的迹，其残部与参数化稳定性

令 D_i 是初刻 κ 上由 κ∈i(A) 导出的正规测度。U_i=F_0(D_i) 固定于 j，E 固定，故 W_i=U_i∩E∈X 且 j(W_i)=W_i。对每个 A∈P(λ)^M，任取适当 stage 的代表 A_n⊂κ_n；i_{n,m}(D_n) 即第 m 个相邻箭头所导出的量测（Laver 移尾与 I1 延拓）。所以 A∈U_i 当且仅当最终所有 κ_n∈A。

每个 κ_n 在 V_λ 内超紧，故 o^V(κ_n)=(2^{κ_n})⁺。任何上述 f_β(κ_n)<κ_n⁺（枚举段的势≤κ_n），故所有 i-derived W_i 拒绝所有 S_β；它们在高秩残部，不能从全量分层推出 i-derived family 的变异或不紧致性。甚至对每个 M，可取任意 β<(λ⁺)^M 的 M 枚举，得 o^M(U_i)≥(λ⁺)^M。由正规因子映射固定 κ，原 D_i 的超幂仍认为 κ 超紧；传至 M 给 Ult(M,U_i) 内 λ 超紧，o^M(U_i)=((2^λ)⁺)^{Ult(M,U_i)}。该值跨见证同异未知。

稳定性：固定基线 b=λ+ω、可定义的有限正确性 m。对每个 W⊆E，若存在失败对 (ξ,p)，其中有限序数元组 p，ξ∈C^m、ξ>b、ξ>max(p)，且没有 ξ-ultra 见证同时固定 p 并给迹 W，则按规范序数编码取最小失败对。P(E) 是集合，所有失败对中的 ξ 有一个共同上界。取更高且对固定复杂度定义足够正确的 θ。任一 θ-ultra witness 的 i-derived W 在 X 被 j 固定；若有失败对，则 j 也固定从 W 规范定义的 ξ,p，且固定 p 的各项。限制同一 j 到 V_ξ 得 ultra 见证，i 未变，因此迹相同，矛盾。在所有足够高正确 θ，i-derived 族恰为同一 OD(λ) 的集合 D*：其中每一 W 在每个 admissible 正确 rank、任意有限序数固定参数下可重现。加 α<λ 作 p 成员还能迫 crit>α。此对 Stage-0 普通 F_0(U_0) 同样成立（它也是固定点），不外推到任意后阶段测度。

令 F^u 为「存在有限序数 p 与阈值 γ，使所有 rank≥γ、正确且固定 p 的 ultra 见证其 crit 落在 A」的原临界滤子 ultra 版本。则 F^u=⋂D*。若 A∉F^u，把 θ 与定义 A 的序数参数一并固定，在更高 rank 取 crit 不在 A 的见证再限制到 θ，尾迹排除 A。反之 A∈F^u 而 W∈D*：用重现性让见证固定 A（连同其 OD 定义参数）及 A 的证书，超过 γ，得 crit∈A 且整条临界列在 A，于是 A∈W。较早的 ordinary exacting 临界滤子只知包含于 F^u，未证等号。任一 W 中的 HOD 正集 A 还在任何有限参数下容有任意高的临界点（把 A 的 OD 参数也固定）。

## C. 两类迹理想与外部消失层

I_der=dual(F^u)，I_all 为固定高正确 rank 的全部迹的对偶交理想。若 T 是 HOD 正常 λ 树，按秩有界地逐层编号；对每个 α<λ，T↾(α+1) 和任一可能无上界的 α 枝子集有秩<λ，故 M 与 V 算同一消失谱。令 N=Ult(M,U)。j_U(T)↾λ=T。N 的每条完整共尾 λ 枝 b 属于 M；在 M 取 f(α)=b 在第 α 层的节点，则 [f]_U 在 j_U(T) 的 λ 层，且逐层上界 b：对 β<λ，所有 α>β 时 f(α) 上界 b(β)。所以 N 认为 λ 不消失，Łoś 给消失谱 U-null。与 HOD club 相交的原定义故给
\[
I_{\rm van}\subseteq I_{\rm all}\subsetneq I_{\rm der}.
\]
严格性还由同一 λ⁺^HOD 反链全部 S_β 支撑：每个对全量正，对所有 i-derived null。在 ordinary exacting 的旧临界滤子上不同，不混称。

## D. 只看 D* 时的紧致性边界与 Q6 分支

把 D* 放入 2^E 的通常 Stone 拓扑。闭包正是 Stone(P(λ)^H/I_der)：任意有限决定的合取是 I_der 正集便有迹实现。商若在 H 无限，H 内有可数不交非零元，取实际不交代表 A_n。尾并条件的有限子族有迹而全集因 HOD 可数完备不可满足，所以 D* 不紧；反之商有限，则每个原子由唯一迹表示，D* 有限紧且是 HOD 的正规量测族。任一原子给可定义 HOD 测度，反之 D* 中的拓扑孤立点对应商原子。这不是声称 HOD 原本出现的测度一定孤立/属于 D*。

若 I_der 对某无限 δ<λ 饱和，则按 HOD 内二叉分裂至 δ，2^δ<λ 和 λ-完备保证每个正节点在后续每个限层仍有正分支；某 δ 层节点产生 δ 个正兄弟，和饱和冲突，除非没有无原子正锥。故商原子化且原子 <δ；每个 HOD-λ-完备迹必须选中某原子，皆 HOD。

若 I_der 仅 λ 饱和且有无原子正锥，同样分裂到 λ。严格说按实际集合交取限层，仅保留正部分；每层最多 (2^α)^H<λ，每个前阶段节点在下一限层以下被 <λ 多条 HOD 分枝分割，非正块的并模 I 为空，故正常。反链给不交正集，λ 饱和排除长反链；长枝从每级分裂选另侧会给 λ 长反链，故也无长枝，得到真实 HOD λ-Souslin 树。如果有原子，已得可测而排除任何无原子正锥。因此 λ 饱和下纯原子给正例，纯无原子给 Q6 负例（两种情形中哪一种能实现仍未知；另见[全局 HH 的反例转移](LocalHodTransfer.md)）。这是经典 Tarski/Kunen 二叉分裂机制应用于新迹理想，不是新的普遍饱和定理。

## 先案

- [Apter–Cummings, Normal Measures on Large Cardinals, Fact 1.4](https://par.nsf.gov/servlets/purl/10431202)，普通 Mitchell 序最大秩。
- [Fuchs, Blurry Definability, Theorem 3 / Proposition 7](https://www.mdpi.com/2227-7390/10/3/452)，小 OD 候选族近似回收和 fresh 分枝边界。
- [Lücke–Poveda, On cover exacting cardinals](https://arxiv.org/html/2611.20299v1)，Definition 2.2 / Lemma 2.4 / Prop.2.5：cover 参数 Y 是作为集合固定，\(\gamma\ge\lambda\)，各成员不保证固定，不能从中推 D* 小或原子。全量不紧致无条件适用。
- [Lücke–Poveda, The effects of forcing on exacting and ultraexacting cardinals](https://arxiv.org/html/2609.32338v1)，Q6 未完成原宇宙方向。
