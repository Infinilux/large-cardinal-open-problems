# 固定的 ω 次直极限可整体编码：Exacting–HOD Q6 的正面相容结果

状态：纸面证明，未经同行评议。本文的强迫相容性结论不证明原宇宙的 HOD 弱紧性。

## 定理

设 λ 在 ZFC 的宇宙 V 中 ultraexacting。存在任意高闭性程度的集合强迫，使 λ 仍 ultraexacting，并且有原宇宙中的传递集模型 M，记 η=Ord∩M，满足
\[
\mathrm{HOD}^{V[G]}\cap V_\eta^{V[G]}=M,\qquad
M\models\mathrm{ZFC}+\text{“λ 是超紧且可扩基数”}.
\]
这里 λ<η<(λ⁺)^V。特别地，λ 在最终 HOD 中可测，并且对每个 τ∈[λ,η) 在最终 HOD 中 τ-超紧。不能写成 λ 在整个 HOD 中可扩或全超紧。故 ZFC+I0 与 ZFC+全局 HOD Hypothesis+存在这样的 ultraexacting λ 等一致；反向依赖 ultraexactness，不是普通 exacting。

## 1. 直极限及移尾

先取充分正确的 rank V_ζ，再取 j:X≺V_ζ→V_ζ，j(λ)=λ，V_λ⊆X，i=j↾V_λ∈X。正确性仅需有限级；列出固定公式：ω 次迭代和坍缩、相对 HOD 及规范序、固定参数的最小秩遗漏与最小坏谓词；可统一提高 ζ。根据 Aguilera–Bagaria–Lücke Lemma 3.7，i⁺:V_{λ+1}→V_{λ+1} 为 I1，在 X 内，且与 j 在 X∩V_{λ+1} 上相同。根据 Andretta–Dimonte Proposition 3.1，i 的线性 ω-迭代良基。记 i_n 为第 n 条相邻箭头，i_{m,n} 为有限复合，F_n=i_{n,ω}:V_λ→M 为极限的传递坍缩图，i_0=i。

完整迭代和坍缩从 (λ,i) 唯一定义，故在 X。j(i)=i⁺(i)=i_1；Laver 恒等式保证以 i_1 启动正好是原系统的尾部。共尾尾段有同一直极限，坍缩为同一传递集 M，故 j(M)=M，j(F_n)=F_{n+1}，而不是仅仅等同构。F_0=F_1∘i。对所有 a∈V_λ，
\[
j(F_0(a))=F_1(j(a))=F_1(i(a))=F_0(a).
\]
尤其 κ=crit i，F_0(κ)=λ；若 κ_n=i^n(κ)，则 F_n(κ_n)=λ。M 外部大小 λ，故 λ<η<(λ⁺)^V。有限复合 i_{0,n} 对 λ 共尾，所以 F_0″λ 对 η 共尾：任意 F_n(α) 低于某 F_0(β)，取 i_{0,n}(β)>α。

V_{κ_n}≺V_λ：参数在 V_{κ_n} 中的存在陈述若在 V_λ 真，其见证最小秩对 i_n 不动，必小于 κ_n。i_n 的临界序列由 κ_n 开始且共尾于 λ，因此它不固定 [κ_n,λ) 的任何序数。V_λ 是此初等链的并，V_{κ_n} 都满足 ZFC，故 V_λ 及其初等直极限 M 也满足 ZFC。

## 2. 固定子集被直极限捕获

任取 a_0∈V_λ，记 a_n=i_{0,n}(a_0)，Y=F_0(a_0)=F_n(a_n)，且 j(a_n)=a_{n+1}：第一步显然，逐次应用 j 和 j(i_n)=i_{n+1}。若 B∈X，j(B)=B 且 B⊆Y，置
\[
b_n=\{t\in a_n:F_n(t)\in B\}.
\]
由唯一可定义性 b_n∈X 且 b_n∈V_λ，由尾移 j(b_n)=b_{n+1}。故 b_1=i_0(b_0)，再反复应用 j 得 b_{n+1}=i_n(b_n)。于是 F_n(b_n)=F_0(b_0)。每个 y∈Y 有某 stage 表示 F_n(t)，且 t∈a_n（F_n 初等），所以 y∈B ⇔ t∈b_n ⇔ y∈F_n(b_n)。即 B=F_0(b_0)∈M。这一步不限于 V_{λ+1}，也不把较高 rank 谓词送入 i⁺。

## 3. 一个固定的全局良序编码整个 M

选一份 V_κ 上按秩优先的良序 r_0。令 r_n=i_{0,n}(r_0)，其良序 V_{κ_n}；下一步保持旧 V_{κ_n} 为初段且关系不变，因为 i_n 逐点固定 V_{κ_n}，又按秩优先。故 r=∪_n r_n 是 V_λ 的良序。r 的定义序列在 X，j 移去首项，j(r)=r。因为 V_λ⊆X，i_0 保持 r 谓词；由 j 的初等性，所有 i_n 也保持。

定义
\[
r^*=\bigcup_{n<\omega}(F_n\times F_n)″r.
\]
各阶段相容，因为每对极限元素有共同阶段代表，且 i_n 保持 r。对 β<λ，令 β_n=i_{0,n}(β)。有 i_{0,n}(r↾V_β)=r↾V_{β_n}：第一步由 j(r)=r，且有界限制属于 V_λ；随后反复应用 j。故
\[
r^*\upharpoonright V_{F_0(\beta)}^M=F_0(r\upharpoonright V_\beta)
\]
（把一对节点置于共同 stage，再用 F_n 初等性与上式）。右边在 M 内有真序数序型，外部良基；F_0″λ 在 η 共尾，且 r* 按秩优先，故 r* 全局良序 M。j 移去 n=0 项但其像包含于 n=1 项，故 j(r*)=r*。

令 x=r*，其域是传递集 M；每个 M 元素可从 x 与序数索引定义，故 M⊆HOD_x^V。若 HOD_x^V∩V_η 有遗漏 M 的集合，先取最小 V-rank，再按相对 x 的规范 OD 顺序选最小 B。使用固定公式和固定参数 (λ,x,M,η)，高 V_ζ 正确看到 B，故 B∈X、j(B)=B。其元素都在 HOD_x 且更低秩，故在 M。取 β<λ 使 F_0(β)>rank(B)，则 B⊆F_0(V_β)，由 §2 矛盾。所以 HOD_x^V∩V_η=M。相同的最小遗漏证明也显示：任意 z∈X 且 j(z)=z，都有 HOD_z^V∩V_η⊆M。特别得到初始 HOD 在 η 以下的覆盖；没有反向涵盖，x 未必 OD。

## 4. 齐次高闭编码与保留 ultraexacting

以 x 给 M 枚举，把 (M,∈) 编成序数上良基外延关系；关系及序型再编成一个序数集合 z。反向 Mostowski 坍缩后取索引顺序，复原 x。x 与 z 相互定义。采用 ABGL Proposition 3.9 的远处齐次 continuum coding，定向闭度选为超过 |V_η|、|V_{λ+2}|、η 后的任意高正则界，令 P 弱齐次、OD(x)，将 z 及 x 变为 OD，并保留这些 rank 层。于是 M⊆最终 HOD；逆向由齐次性，扩张中 OD 的旧集合本已 OD(x)，对传递闭包逐一应用，因 V_η 不变，最终 HOD∩V_η=M。

保留 ultraexacting：若 V 中有 OD(x) 的 A⊆V_{λ+1} 没有非平凡的扩充结构嵌入，取规范最小反例 A。其定义复杂度固定且 ζ 足够正确，故 A∈X、j(A)=A。i⁺∈X 对 X 中每组参数保持 (V_{λ+1},∈,A) 的满足关系，这是 j 与 i⁺ 逐点一致以及 A 不动；由 X≺V_ζ，i⁺ 对所有参数保持，矛盾。扩张中任意 OD 谓词 A⊆V_{λ+1} 在地面且 OD(x)（高闭保证 V_{λ+2} 不变），已得的嵌入继续成立；由 ABGL Theorem 3.1，λ 仍 ultraexacting。

## 5. 大基数转移及等一致性

在 V_λ 中给定 τ≥κ，取 i 的普通复合幂 i^m 使 i^m(κ)>τ。i^m″τ 的 rank 低于 λ 且有 V_λ 内大小 τ，故属于 i^m(P_κ(τ))；用此种子得到细正规 κ-完备测度，全部量都在 V_λ。给定 α≥κ 在 λ 下方，取 i^m(κ)>α，限制 i^m 到 V_α，也给 V_λ 内可扩见证。由 F_0 初等及 F_0(κ)=λ，M 内 λ 超紧且可扩。最终 HOD 与 M 的 η 前 rank 相同，因此对 τ<η，超紧测度的定义域、幂集、滤子条件和需要的序列都相同，所以最终 HOD 的该 τ-超紧性成立；λ 可测。λ-完备/正规还可取 M 与 HOD 共用 p:λ×λ→λ，将 λ 长的子集序列编码成 λ 子集，双向解码。≥η 的全局性质未转移。

由 [ABGL Theorem 4.5 / Lemma 4.3](https://arxiv.org/html/2509.10254v1)，I0 导出一个 ZFC+ultraexact 模型 L(V_{λ+1})[G]（所用 G 来自 Add(λ⁺,1)）。此模型有 AC，两个集合生成元可合成一个序数集合 A 的传递码，故为 L[A]。再做上述集合强迫仍为 L[B]。Vopěnka 定理表明 L[B] 若满足 ZFC 就是其 HOD 的集合强迫扩张：HOD_B=L[B]。若 δ 足够高，δ 是二者共同的后继正规基数，E_ω 的 HOD 旧胞在环境中均平稳（δ-cc），再将新 E_ω 元素并进第一胞，得到 HOD 内的 δ 个环境平稳胞；E_ω 本身 OD。故最终模型有全局 HOD Hypothesis。等一致性反向从 ultraexactness 与 ABGL Theorem 4.5 得，不需要宣称任意强迫保留全局 HH。WDR Corollary 8 的原文仅陈述 extendible δ 与 V_δ 内强迫的奇异一致性，不能直接引用为任意宇宙的 HH 绝对性。

## 对照先案

- [Aguilera–Bagaria–Lücke, arXiv:2411.11568](https://arxiv.org/html/2411.11568), Lemma 3.7 的 I1。
- [Andretta–Dimonte, arXiv:1712.03877](https://arxiv.org/html/1712.03877), Proposition 3.1 与 §3 的线性迭代。
- [ABGL, arXiv:2509.10254](https://arxiv.org/html/2509.10254v1), Proposition 5.1 的低 rank 固定点捕获、Theorem 3.1 / Prop.3.9 的良序和齐次编码。
- [Lücke–Poveda, arXiv:2609.32338](https://arxiv.org/html/2609.32338v1), Q6 问原宇宙蕴含；不是这里的强迫相容性命题。
- [Woodin–Davis–Rodríguez](https://www.math.cmu.edu/~eschimme/Appalachian/WoodinDavisRodriguez.pdf), Theorem 6 / Corollary 7 是 Vopěnka 与 HOD 地面归约，Lemma 10 是二叉分割，Corollary 8 有上文的限定。尚未找到原文直接陈述本文整个 ω-极限 rank 精确捕获；不宣称优先权。
