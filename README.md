# 纯内核 `NegRupV4` 引擎：混合范德瓦尔登数 $W(3,14)=186$ 的 Lean 4.36.0 形式化证明 / Pure-Kernel `NegRupV4` Proof of $W(3,14)=186$ in Lean 4.36.0

本仓库基于第四代**零 Mathlib 纯 `Init` 构造性四掩码 16-bit 宏回放机** [`NegRupEngineV4.lean`](NegRupEngineV4.lean)，在**零外部预言机、零 `native_decide` / `bv_decide`、默认 `maxHeartbeats`、零 `set_option`、仅标准公理**的前提下，以 `decide +kernel` 无条件形式化证明了精确混合范德瓦尔登数（OEIS [A007783](https://oeis.org/A007783)，Ben Green #14）：

$$\texttt{Green14.W\_3\_14} : \texttt{Green14.W 3 14 = 186}$$

与 `google-deepmind/formal-conjectures`（[`FormalConjectures/GreensOpenProblems/14.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/14.lean) 第 220 行）定义与陈述逐字节一致。

- **纯 `Init` 核心定理 [`NegRupV4.X14`](W314Exact.lean)（`NegRupV4.Exact 186 14`）**：零 Mathlib 依赖，**唯一公理仅为 `[propext]`**；涵盖全部 `45,105,389` 条 16-bit 紧凑指令（`11,013` 块、`9,540,433` 个叶冲突）与 `185` 点显式下界见证（`29` 个红点位掩码 `R14`）。
- **64 路零依赖并行分片架构**：[`W314Shard00.lean`](W314Shard00.lean)–[`W314Shard63.lean`](W314Shard63.lean)（每片 `172–173` 块、`≤ 6,596` 行、`3.46–3.70 MB`），各片仅导入 `NegRupEngineV4` 与 65 个边界状态 [`W314States.lean`](W314States.lean)，实现**无串行依赖链的 100% 并行内核编译**；每片公开 `.olean` 接口仅 `4,024` 字节，[`W314Upper.lean`](W314Upper.lean) 汇编耗时不足 `2` 秒。
- **最小 Mathlib 桥接 [`Solution.lean`](Solution.lean)**：仅导入 5 个基础 Mathlib 模块，由 `NegRupV4.X14` 直接导出 `Green14.W_3_14`（依赖 `[propext, Classical.choice, Quot.sound]`），无需 Hales–Jewett 定理（上界反驳直接给出非空性见证）。

This repository gives an unconditional, pure-kernel **Lean 4.36.0** proof of the exact off-diagonal van der Waerden number **`Green14.W 3 14 = 186`** matching `FormalConjectures/GreensOpenProblems/14.lean` verbatim (`decide +kernel`, default heartbeats, zero `sorry`, zero `native_decide`, zero `set_option`, standard axioms only). Its zero-Mathlib constructive replay engine (`NegRupEngineV4`) certifies all `45,105,389` packed 16-bit instructions (`11,013` blocks across `64` dependency-free parallel shards, `≤ 3.70 MB` each) together with the 29-red-vertex lower witness on `{0, ..., 184}`, yielding `NegRupV4.X14 : NegRupV4.Exact 186 14` with **`[propext]` as its sole axiom**, then bridging cleanly to `Green14.W_3_14` in `Solution.lean`.

[Palomar 挑战接口](Challenge.lean) · [Palomar 证明导出](Solution.lean) · [纯 `Init` V4 引擎](NegRupEngineV4.lean) · [65 边界状态](W314States.lean) · [上界汇编](W314Upper.lean) · [下界见证](W314Lower.lean) · [纯 `Init` 精确值](W314Exact.lean) · [全量公理审计](VerifyAxioms.lean) · [先例对照](PRIORITY.md) · [复现与核验](VERIFICATION.md)

---

## 核心指标 / Certificate & architecture summary

| 项目 / Metric | 数值 / Value |
| --- | --- |
| **目标陈述 / Target** | `Green14.W_3_14 : Green14.W 3 14 = 186` (`FormalConjectures/GreensOpenProblems/14.lean:220`) |
| **纯 `Init` 核心定理** | `NegRupV4.X14 : NegRupV4.Exact 186 14`（唯一公理 `[propext]`） |
| **V4 紧凑指令总数** | **`45,105,389`** 条 16-bit 指令（每 4 条组成 64-bit 宏、每 32 条打包为 1 个 `Nat`，分 `11,013` 块） |
| **指令构成 / Census** | 强迫红点与即时 3-AP 闭包 `26,028,733` · 蓝 14-AP 冲突 `9,540,330` · 红蓝碰撞 `103` · 普通二分 `9,532,014` · 构造性回文镜像三分 `4,209` |
| **搜索树校验恒等式** | 叶子数 $L = 1 + B + 2M = 1 + 9{,}532{,}014 + 2 \times 4{,}209 = 9{,}540{,}433$；最大栈深 `34` |
| **并行分片结构** | `64` 片零依赖纯 `Init` 模块（`W314Shard00..63`，每片 `172–173` 块、`6,528–6,596` 行、`3.46–3.70 MB`） |
| **下界见证 (`M = 185`)** | `R14 = 0x50006080805008080310004c00a0804140088006100420`（`29` 个红点，`0` 处红 3-AP / 蓝 14-AP） |

---

## `NegRupV4` 引擎与并行分片设计 / Engine & parallel shard design

1. **四掩码偶位语义与 16-bit 四步宏**：[`NegRupEngineV4.lean`](NegRupEngineV4.lean) 用双倍间距的蓝点位图（点 $i$ 占据第 $2i$ 位）与四掩码 $(R, B, V, T)$ 一步完成全部三类红色 3-AP 补点闭包 $B' = B \lor (R \ll x) \lor ((V \ll 4x) \gg 2(n-1)) \lor (T \gg 2x)$，彻底消除 V3 的奇偶表 `e, o` 与分支开销；并将强迫红点编码为 AP 内 4-bit 槽位号 $x = a + (t-1)d$，把单条指令压缩至 `16` 位（起点 8 位 + 公差 4 位 + 槽位/操作 4 位），每 4 条合并为 64-bit `burst` 宏、每 32 条打包入单个 `Nat`（低 5 位为 `burst` 数减一）。
2. **纯 `[propext]` 构造性健全性**：自证位运算规格、几何级数掩码定理、双倍位距 3-AP 即时闭包定理、对称不变式 $\operatorname{Sat}(s) = \exists f,\ \operatorname{World}(s,f) \land (s.\mathrm{sym} \to \operatorname{World}(s,\operatorname{flip}(f)))$ 以及 `tickSound` / `burstSound` 宏声音性，使 `NegRupV4` 全引擎与 64 片证书均不依赖 `Quot.sound` 或 `Classical.choice`。
3. **无线性依赖链的 64 路并行分片**：[`W314States.lean`](W314States.lean) 仅导出 65 个分片间边界栈状态 `b00..b64`；第 `i` 片 [`W314ShardXX.lean`](W314Shard00.lean) 将片内 `172–173` 个中间状态与块检验保留为 `private`，仅公开组合定理 `shard_XX : Reach 186 14 bXX → Reach 186 14 bYY`。64 片可完全并行构建，且汇编模块 [`W314Upper.lean`](W314Upper.lean) 只需线性复合 64 条定理即可快速导出 `Reach 186 14 []`。

完整复现命令、C++17 证明流摘要、72 文件 SHA-256、8 进程并行构建耗时、24+3 静态守卫、`#print axioms` 清单与本地 `Lean.Kernel.isDefEq` Comparator 结果见 [VERIFICATION.md](VERIFICATION.md)；经典数学与 Lean 4 先例对照见 [PRIORITY.md](PRIORITY.md)。

---

## 贡献与许可证 / Attribution and license

- **维护者 / Maintainer**: `Helton091` (`OurGoldbachProofs`)
- **许可证**：**Apache License 2.0**（[`LICENSE`](LICENSE)）。`Set.IsAPOfLengthWith`、`Set.IsAPOfLength`、`Green14.mixedMonoAPGuaranteeSet`、`Green14.W` 与 `Green14.W_3_14` 声明适配自 `google-deepmind/formal-conjectures`（Apache-2.0）。
