# 可染色均匀超图 p-谱半径 · Palomar 迁移记录

迁移前的 Lean 工程即以 2026 年 10 月 8 日优化稿定理 1.2 为直接证明来源。两个版本的编号见[优化稿、arXiv v1 与 Lean 声明对照](docs/paper_numbering_zh.md)。

## 基线与登记范围

基线取自 lean_review_main_verified_20261126T093941230126Z.zip，SHA-256 为 F349813858794BA1A5B3C275C7C132660DF6411C62850E678D0D73082AA380C1。最近使用的工程目录和 ZIP 解压副本均逐项通过包内 76 项源码摘要。二者均未提供提交历史或项目许可证。原工程实际复核依次执行 lake env lean --version、lake exe cache get、python -X utf8 scripts/audit.py 和 python -X utf8 scripts/check_main.py，四项退出码均为 0。首次运行 Git 对九个依赖的所有权检查失败，复核时仅在当前进程显式信任对应依赖目录。原工程 verification 保存此次运行的结果。

旧工具链为 Lean 4.19.0（6caaee842e94）及 Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b。迁移版使用 Lean 和 Mathlib v4.35.0-rc2，Mathlib 提交 065356127b1dc0016f66b7283ce0ce2c4055aa55。已读取依赖仓库的 lean-toolchain 并核对相同版本。新旧九项依赖的固定提交分别见本工程和原工程 lake-manifest.json。

Challenge.lean 自含主命题使用的定义，仅导入 Mathlib。简单超图是有限顶点子集的有限集，每边恰有 r 个顶点。染色取值于 Fin k，允许空色类，完全可染色超图由所有非单色 r 元子集组成。按顶点编号模 k 染色给出均衡模型。多项式含 r! 因子，在所有实向量的绝对值 p 次幂和等于 1 的约束下取上确界。同构由顶点置换对每个子集双向保持边关系定义。

登记定理为 KColorable.main_theorem。其条件是 r ≥ 3、k ≥ 2、p ≥ 1、n > (r − 1)k，结论同时给出上界和取等当且仅当同构。原论文区分 Kang、Nikiforov、Yuan 已解决的 r = 3 和 Liu、Luo 解决的 r ≥ 4。本次范围限于相对均衡模型的极值定理。独立的显式数值上界及色数推论未登记。Solution 重导出 MainTheorem 的证明，保留 pure_cross_layer、extremal_balanced、balanced_isomorphism 的证明链。

## 验收方式

Windows 在项目根目录运行以下命令。Python 可用已安装解释器的完整路径替换。每条命令均应检查退出码。

~~~powershell
lake env lean --version
lake exe cache get
lake build
python -X utf8 scripts/audit.py
python -X utf8 scripts/check_main.py
python -X utf8 scripts/review_batch.py
~~~

干净复核使用全新解压目录或本地 Git 副本，排除 .lake 和 Python 字节码。Linux 上用 python3 执行相同脚本。在支持用户命名空间和 bwrap 的 Linux 上执行 lake comparator --config comparator.json 复核同名声明。完整注册流程还包含 Challenge 来源检查与独立内核重放。使用下述固定验证器的 .github/workflows/submission.yml，其中 prepare 生成工作目录，execute 读取该目录。配置解析成功与独立核验结论分别记录。

验证器 PalomarRegistry/PalomarSubmission 固定到 e54accd4d2753bddebc7a485cad6f6ca73ec6df5，模板固定到 2891de4c48955af824969a263d31b25e7a9a1406。验证器 toolchains.json 的最低版本为 v4.35.0-rc2。标准 Linux 环境为 ubuntu-24.04 x86_64，bubblewrap v0.12.0。Comparator 使用项目工具链内置的 lake comparator 和 Lean 内核。独立重放使用 checker-revisions.json 中 v4.37.0-rc2（97c12b4b3a30da846df0acb6ea9bedffa21428ea）的 con-ron，遇资源上限等无法判定时使用同版本 con-leche，NanoDa 为附加检查。模板脚本与该流程存在差异。普通项目 CI 执行完整 Lean 审计及 Comparator；注册级独立重放以官方 execute 报告为准。

## 审计与授权

定义合同保留原三文件摘要及新摘要。三份文件的定义体与命题体逐字保留，更改涉及 module、public import、导出的定义体可见性。190 个公开定理名以 docs/exported_theorems.json 固定。静态报告另列 77 个私有辅助定理，私有名称限于各模块，使用到它们的公开定理由 Lean 传递检查。Solution 仅重导出原声明。允许公理限于 propext、Classical.choice、Quot.sound。Challenge 的单个 sorry 只出现在声明侧。最终验证状态见 STATUS.json 及 verification 下的对应日志。

formalization.yaml 将直接证明来源（优化稿）记为 formalizes，将公开的 arXiv v1 记为 adapts。登记结论对应公开版定理 1.3，并覆盖已知的三阶情形。Lean 实现的是作者专为极值比较及取等刻画优化的证明。arXiv v1 的显式数值上界（定理 1.4）和色数推论（推论 1.5）在本次形式化范围之外。论文作者已按来源填写。形式化作者为 Xizhi Liu 和 Junchi Luo，维护者为 Junchi Luo。工程采用 Apache-2.0，正文见根目录 LICENSE。人工审阅情况待确认。GitHub 公开、推送和外部提交需另行授权。

- [论文](https://arxiv.org/abs/2605.14755)
- [Palomar 规范](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
- [固定的验证流程](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/.github/workflows/submission.yml)

## 2026-12-10 新版实测

Windows 工具链构建完成，精确类型检查和全部 190 项公开定理公理审计通过。补充运行 lake env leanexport Solution -- KColorable.main_theorem 并用目标工具链自带的 con-ron --verified --jobs=2 重放导出文件，接受 19,645 个声明。该次运行只读取 Solution 证明闭包。官方 Comparator 还需在 Linux 内隔离两个环境比较 Challenge 与 Solution，Windows 实测因 bwrap 缺少 Linux 命名空间而退出 2。官方配置加载器通过，formalization.yaml 已通过官方验证器的元数据检查。完整公开预检工作流已固定验证器提交，可在授权公开后手动运行并填写真实授权关系。

对独立内核日志的复核可在 PowerShell 7.4 及以上版本执行如下命令，第一条命令需要保留原始 NDJSON 字节。此处使用本机 v4.35.0-rc2 随附的 Windows 二进制。官方 Linux 验证使用上文所列版本。
~~~powershell
lake env leanexport Solution -- KColorable.main_theorem > .lake/main-proof.ndjson
lake env con-ron --verified --jobs=2 .lake/main-proof.ndjson
~~~

本地完整验证器命令与工作流一致。工作流先为经过授权的固定源码提交生成事件 JSON 并安装 licensee 和固定版 bwrap。下列命令在已配置的 Linux 工作目录执行，环境变量分别指向工作流准备的对应路径。
~~~bash
python3 pipeline/scripts/verify_submission.py prepare --event "$EVENT_JSON" --work-dir "$WORK_DIR" --output "$REPORT_JSON" --licensee "$LICENSEE"
python3 pipeline/scripts/verify_submission.py execute --work-dir "$WORK_DIR" --output "$REPORT_JSON" --bwrap "$PALOMAR_BWRAP" --bwrap-source-tag v0.12.0 --execution-budget-seconds 19800 --workflow-url "$WORKFLOW_URL"
~~~

干净工作副本已在相同固定依赖下从头编译全部工程模块，并再次通过 190 项公理审计及主定理精确类型检查。两份工程的 Lean 源码逐字节相同，两次审计得到的逐定理公理集合一致。复现记录见 verification/clean-reproduction.log。
