# 可染色均匀超图的 $p$-谱半径

这个 Lean 4 项目形式化了 Xizhi Liu 和 Junchi Luo 优化稿中的极值定理。在所有具有给定顶点数的 $k$-可染色 $r$-均匀超图中，均衡完全 $k$-可染色超图达到最大的 $p$-谱半径，并且在同构意义下是唯一的极值超图。

优化稿定理 1.2 的 Lean 形式化已在 Palomar 登记为 [PALOMAR-2026-12-14-000051 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000051&version=1)，对应[登记时的源码 `1671c2f`](https://github.com/junchi2022/kcolorable-spectral-radius/tree/1671c2f7369e7c62f8445afd313ba38a6d8f87ba)。

## 主定理

设 $r\ge 3$、$k\ge 2$、$p\ge 1$ 且 $n>(r-1)k$。把 $n$ 个顶点划分成 $k$ 个大小相差至多 $1$ 的色类，取所有与至少两个色类相交的 $r$ 元子集为边，记所得超图为 $Q_k^r(n)$。对任意有 $n$ 个顶点的 $k$-可染色 $r$-均匀超图 $G$，都有

$$
\lambda^{(p)}(G)\leq\lambda^{(p)}(Q_k^r(n)),
\qquad
\lambda^{(p)}(G)=\lambda^{(p)}(Q_k^r(n))\iff G\cong Q_k^r(n).
$$

这里的 $p$-谱半径是多项式 $r!\sum_{e\in E(G)}\prod_{v\in e}x_v$ 在约束 $\sum_v |x_v|^p=1$ 下的上确界。Lean 将上述不等式与取等刻画合为一个声明 `KColorable.main_theorem`。[命题与定义](Challenge.lean) · [主定理证明](KColorable/MainTheorem.lean)

Lean 形式化依据[优化稿（2026 年 10 月 8 日，PDF）](docs/kcolorable_optimized_manuscript.pdf)中的定理 1.2，统一处理 $r\ge 3$ 和 $p\ge 1$。[arXiv v1 定理 1.3](https://arxiv.org/abs/2605.14755v1) 陈述的是 $r\ge 4$ 的情形，$r=3$ 的结论此前由 Kang、Nikiforov 和 Yuan 证明。本文档中的极值上界指与 $Q_k^r(n)$ 的比较；公开版另给出的显式数值上界及其色数推论不在此次形式化范围内。

## 证明中形式化的主要结论

下表的编号均指优化稿，声明均属于 `KColorable` 命名空间。逐项查阅 arXiv v1 的编号和假设差异，见[论文编号与 Lean 声明对照](docs/paper_numbering_zh.md)。

| 优化稿 | 数学结论 | Lean 声明 |
| --- | --- | --- |
| 引理 2.4、2.5 | 有边的完全可染色超图上，非负最大化向量处处为正，且在每个色类内为常值。同一顶点集上的真子图具有严格较小的谱半径。 | `complete_positivity`、`strict_subgraph` |
| 命题 3.1 的 (S2)、引理 3.5 | 利用最大色类给出各色类 $p$-质量的上下界，并比较各色类的 $p$-质量。 | `extremal_class_mass_bounds`、`mass_order` |
| 推论 4.3、引理 4.5、4.8 | 在均衡化步骤中分别证明完整层、单侧层和纯交叉层的贡献不减。 | `full_layer_balance`、`one_sided_layer`、`pure_cross_layer` |
| 命题 4.9 | 极值划分的任意两个色类大小相差至多 $1$。结合均衡模型的同构刻画，即得主定理的取等条件。 | `extremal_balanced`、`balanced_isomorphism`（同构步骤） |

## 复核证明

在仓库根目录运行以下命令，使用项目固定的 Lean 和 Mathlib 版本构建并检查证明。

```sh
lake exe cache get
lake build
python3 scripts/audit.py
python3 scripts/check_main.py
```

Linux 上安装 Bubblewrap 并启用非特权用户命名空间后，可运行 `lake comparator --config comparator.json`，核对 [Solution.lean](Solution.lean) 导出的证明与 [Challenge.lean](Challenge.lean) 中的独立命题。[GitHub Actions 验证记录](https://github.com/junchi2022/kcolorable-spectral-radius/actions)
