# Repository Maintenance Guide (`vdw-w314-exact-negrup-v4-lean4`)

本仓库归档混合范德瓦尔登数 $W(3, 14) = 186$ 的第四代纯 `Init` 四掩码 16-bit 宏回放机（`NegRupEngineV4`）形式化证明与 `FormalConjectures/GreensOpenProblems/14.lean` 精确桥接，遵循 **[OurGoldbachProofs 数学成果仓库规范](https://github.com/OurGoldbachProofs/math-repository-standard)**。

## 1. 形式化与内核硬约束
- **声明不可篡改**：[`Challenge.lean`](Challenge.lean) 与 [`Solution.lean`](Solution.lean) 中的 `Set.IsAPOfLengthWith`、`Set.IsAPOfLength`、`Green14.mixedMonoAPGuaranteeSet`、`Green14.W` 与 `Green14.W_3_14 : Green14.W 3 14 = 186` 必须与 `google-deepmind/formal-conjectures`（`14.lean:220`）逐字节一致。
- **零依赖 64 片并行结构**：全部 72 个 `.lean` 文件均以 `module` 位于第 1 行、纯 LF UTF-8、每片 `≤ 6,596` 行且 `< 3.75 MB`；64 片 [`W314Shard00.lean`](W314Shard00.lean)–[`W314Shard63.lean`](W314Shard63.lean) 仅依赖 `NegRupEngineV4` 与 `W314States`，禁止引入 Mathlib 或片间线性依赖。
- **零禁令构造**：除 `Challenge.lean` 刻意保留的 1 条目标 `sorry` 外，全部 71 个证明与审计模块满足 24+3 静态守卫 `0` 命中（零 `set_option`、零 `meta`、零 `native_decide`、默认心跳）；`NegRupV4.X14` 严格仅依赖 `[propext]`，`Green14.W_3_14` 严格落于 `[propext, Classical.choice, Quot.sound]`。
- **工具链锁定**：保持 [`lean-toolchain`](lean-toolchain)（`v4.36.0`）与 [`lake-manifest.json`](lake-manifest.json)（`mathlib4 @ fc4f59e5`）同步；严禁提交 `.lake/`、`_build/` 或任何 `.olean`/`.ilean`/`.ir`/`.trace` 产物。

## 2. 文档与发布红线
- **首页不放编译日志**：[`README.md`](README.md) 仅呈现数学陈述、引擎与分片结构；完整编译耗时、72 文件 SHA-256、静态守卫与 `#print axioms` 审计结果归档于 [`VERIFICATION.md`](VERIFICATION.md)；先例对照维护于 [`PRIORITY.md`](PRIORITY.md)。
- **人类署名硬约束**：[`formalization.yaml`](formalization.yaml) 与 [`.zenodo.json`](.zenodo.json) 的人类作者/维护者字段仅限 `Helton091`，AI 协作如实披露于 `automation.methods`。
