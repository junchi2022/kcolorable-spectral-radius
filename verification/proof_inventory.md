# 可染色超图谱半径论文的Lean验证记录

主定理已通过完整命题类型检查和公理审计。

本次在Lean中编译并逐条检查公理依赖的工程声明数为190。完整名单及每条声明的公理依赖见verification/fragment_audit.json。

完整命题的定义见KColorable/MainStatement.lean。逐项核对命题类型与公理依赖的记录见verification/main_exact_type_and_axioms.log。完整层比较使用逐对调整和生成多项式的系数比较，引理4.6的幂和比较使用有限插值。

## 论文与本次主要声明的对应

# 优化稿、arXiv:2605.14755v1 与 Lean 声明对照

直接证明来源为作者 2026 年 10 月 8 日的优化稿，第 2 页定理 1.2。公开版编号取自 Xizhi Liu、Junchi Luo 的[公开版 PDF](https://arxiv.org/pdf/2605.14755v1)，可在[全文 HTML](https://arxiv.org/html/2605.14755v1)中按编号定位。Lean 实现的是作者针对极值比较与取等刻画优化后的证明。前两栏分别标明优化稿和 arXiv v1 的位置。同一编号下可以列出优化证明中的多个步骤，一个 Lean 声明也可以涵盖公开版分开陈述的情形。具体对应范围以末栏为准。表中 Lean 名称均属于 KColorable 命名空间。登记目标仅为 main_theorem；其余条目用于查阅证明。全部公开声明及其公理检查结果见 verification/fragment_audit.json。

| 优化稿位置 | 公开版位置 | Lean 声明 | 可对照的数学内容 |
| --- |---|---|---|
| 定理 1.2 | 定理 1.3 | `main_theorem` | 上界及取等当且仅当同构。优化稿写 r ≥ 3；arXiv v1 定理写 r ≥ 4；Lean 的 r ≥ 3 统一包含 Kang、Nikiforov、Yuan 已知的三阶情形，且包含 p = 1。 |
| 引理 2.1(i)–(iii) | 引理 2.1(i)–(iii) | `variational_specification`、`polyform_le_spectralRadius_mul_norm_pow`、`spectralRadius_mono_of_subset` | 依次为非负最大化向量、齐次谱上界、包含关系下的单调性；各声明的具体假设见源码。 |
| 引理 2.4 | 引理 2.4 | `complete_positivity` | 非负最大化向量在有边的完全可染色超图上为正，并在每个色类内常值。 |
| 引理 2.5 | 引理 2.5 | `strict_subgraph` | 同一顶点集上，真子图的谱半径严格较小。 |
| 引理 2.6 | 引理 2.7 | `min_class` | 极值划分的每个色类至少有 r−1 个顶点。公开版引理 2.6 的内容是由 Hölder 不等式得到的谱半径上界。 |
| 命题 3.1，结论 (S2) | 命题 3.1，结论 (S2) | `extremal_class_mass_bounds` | 最大色类控制各色类的 p-质量上下界。该声明只对应 (S2)。 |
| 引理 3.2 | 引理 3.2 | `opposite_order` | 色类大小与类内顶点权重反向排序；arXiv v1 取 p > 1，优化稿与 Lean 的条件允许 p = 1。 |
| 引理 3.3 | 引理 3.3 | `coefficient_ordering` | 对正整数 z ≥ ℓ 的组合系数单调性；Lean 另给出带例外条件的严格性。 |
| 引理 3.4 | 引理 3.4 | `mass_switch_nondec`、`strict_mass_switch` | 前者对应交换后多项式不减；后者在附加条件下给出严格增益和质量守恒，也出现在优化稿的严格分支中。 |
| 引理 3.5 | 引理 3.5 | `mass_order` | 色类 p-质量排序；arXiv v1 取 p > 1，优化稿与 Lean 允许 p = 1。 |
| 引理 3.6 | 引理 3.6 | `one_vertex_move_choose_bound`、`one_vertex_move` | 分别对应单点移动得到的组合数不等式及类内权重比估计。 |
| 推论 4.3 | 推论 4.3 | `full_layer_balance` | 完整层不减。论文从优超和 Schur 凹性推出；Lean 使用生成多项式系数比较，也涵盖 p = 1。 |
| 引理 4.5 | 引理 4.5 的非严格部分 | `one_sided_layer`、`one_sided_layer_of_full_layer` | 单侧层不减；后一声明以完整层不减为前提。arXiv v1 另述指定秩范围内的严格增加，优化稿与 Lean 均陈述不减。 |
| 引理 4.6 | 引理 4.6 | `stop_loss_power` | 0 < α < 1 时，由截断和比较推出幂和比较。Lean 还给出某一正阈值严格时的严格结论。优化稿还处理 α = 1；Lean 由 `stopLoss_at_one` 和 `stopLoss_at_one_strict_iff` 单独处理。 |
| 推论 4.7 | 推论 4.7 的同类符号论证 | `descartes_ray` | arXiv v1 假设靠近 0 时为正且 f(c)>0，推出 (0,c] 上为正。优化稿与 Lean 假设首项系数为正且 f(X₀)>0，推出 [X₀,∞) 上为正。两者沿相反方向延拓。 |
| 引理 4.8 证明中的式 (4.2) | 引理 4.8 证明中的式 (4.2) | `boundary_identity` | 归一化边界恒等式。公开版的 q^(u−j) 乘整个差 Aᵤβ^(s−u)−Bᵤ，与 correctedYFormula 一致。 |
| 引理 4.8 的证明步骤 | 引理 4.8 的证明步骤 | `boundary_point_positive`、`boundary_estimate`、`pureCrossLayer_le_of_small_block`、`pureCrossLayer_two_comparison` | 分别用于边界节点、阈值插值、小块和二阶情形；这些步骤沿用所属引理的位置，不另配论文编号。 |
| 引理 4.8 | 引理 4.8 | `pure_cross_layer` | 给出纯交叉层不减。Lean 的严格分支另要求 s−1 ≤ m，且排除 s = 2、p = 1；优化稿的严格条件与 Lean 一致；arXiv v1 在第 4 节的 p > 1 条件下，以旧纯交叉层非零表述严格性。 |
| 命题 4.9 | 命题 4.9；命题 5.1 | `extremal_balanced` | 同一 Lean 声明给出 r ≥ 3、p ≥ 1 下的极值划分均衡性。公开版分列 r ≥ 4、p > 1（命题 4.9）和 r ≥ 3、p = 1（命题 5.1）。 |

**未单独配号的证明工具。** `residue_color_balanced`、`isomorphic_spectralRadius_eq`、`balanced_isomorphism`处理均衡模型及同构。`main_of_extremal_balanced`从均衡性假设推出主结论。`extremal_balanced_of_two_le`、`main_of_two_le`处理 p ≥ 2 的分支。`extremal_local_hypothesis_of_gap`提供大小相差至少 2 时的局部条件。工程中其他辅助声明的名称仅作 Lean 定位。

**登记边界。** 以下编号均属 arXiv v1。猜想 1.1 对应定理 1.3 所解决的极值问题；猜想 1.2、定理 1.4 和推论 1.5 涉及显式数值上界或其推论，均在此次登记范围之外。引理 4.2 是 Schur 凹性结论，式 (4.2) 是引理 4.8 证明里的公式，两者按类别分别引用。独立复核时请使用本表所属的投稿包，旧开发目录和早期 ZIP 保留当时的稿本编号。


## 复核方法

在解压后的工程根目录使用lean-toolchain指定的Lean版本。运行以下命令以取得依赖缓存并复核源码。

```powershell
lake exe cache get
python -X utf8 .\scripts\audit.py
```

主定理的独立验收命令为`python -X utf8 .\scripts\check_main.py`。它核对定理的完整类型与传递公理依赖。
