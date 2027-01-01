# 公开先例与证明范围 / Prior work and scope

> **核查截止日期 / Audit cutoff**：`2027-01-01`（UTC）  
> **适用范围**：本文件如实区分精确混合范德瓦尔登数 $W(3, 14) = 186$ 的**经典组合数学优先权**、**既有独立公开 Lean 4 形式化先例（含 `lefttosolve.com` 与 Palomar Registry）**，以及本仓库作为**默认心跳、零 `set_option`、纯 `Init` `[propext]` 单公理 64 路并行分片 `NegRupV4` 纯内核证明**面向 Palomar Registry 与 `FormalConjectures` 的独立工程与形式化贡献。

---

## 1. 先例对照表 / Prior work comparison

| 公开时间 | 来源与版本 | 已证明 / 公开范围 | 与本仓库的关系 |
| --- | --- | --- | --- |
| `2006` / `2014` | M. Kouřil (Ph.D. Dissertation, Univ. of Cincinnati, 2006); T. Ahmed, O. Kullmann, H. Snevily (*Discrete Applied Math.* 174, 2014, 27–51) | 确定精确数值 $W(3, 14) = w(2; 3, 14) = 186$（OEIS `A007783`） | **经典数学数值优先权归属上述文献**；本仓库不对“数值 186”本身主张数学优先权，仅提供端到端 Lean 4.36.0 纯内核形式化证明与 `NegRupV4` 引擎 |
| `2026-11-27`–`2026-11-29` | `lefttosolve.com`（[`GuillaumeBAUD-coder/open-math-agents`](https://github.com/GuillaumeBAUD-coder/open-math-agents) / `lefttosolve2/open-math-agents`） | 独立更早公开的 $W(3, 10) = 97$、$W(3, 11) = 114$、$W(3, 12) = 135$、$W(3, 13) = 160$ 与 $W(3, 14) = 186$ 的 Lean 4 形式化（截至 `2027-01-01` 未在 Palomar Registry 注册，亦未链接至 `google-deepmind/formal-conjectures`） | **独立更早的公开 Lean 4 先例**：这些更早文件依赖大幅上调的 `set_option maxHeartbeats`（例如 `W(3, 13)` 最高达默认值的 `379×`）。本仓库**不主张** $W(3, 14) = 186$ 的 Lean 4 形式化优先权，而是提供完全独立的**默认心跳、零 `set_option`、`decide +kernel`、纯 `Init` `[propext]` 单公理** `NegRupV4` 64 路并行分片纯内核证明 |
| `2026-12-03`–`2026-12-25` | Kevin Buehler (`Kbuehler17`), `PALOMAR-2026-12-06-000047` ($W(3,6)=32$), `PALOMAR-2026-12-03-000044` ($W(3,7)=46$), `PALOMAR-2026-12-25-000062` ($W(3,8)=58$, PR `#11839`), `PALOMAR-2026-12-08-000037` ($W(3,9)=77$) | 既有 Palomar 收录的 Lean 4 精确混合范德瓦尔登数形式化（至 $k=9$） | 既有较小参数 Palomar 基线；均未覆盖 $k=14$ |
| `2026-12-27` | 姊妹仓库 [`Helton091/vdw-w3k-exact-negrup-lean4`](https://github.com/Helton091/vdw-w3k-exact-negrup-lean4) 与 [`Helton091/vdw-w313-exact-negrup-v3-lean4`](https://github.com/Helton091/vdw-w313-exact-negrup-v3-lean4) | $W(3, 8)=58$ 至 $W(3, 12)=135$（`NegRupEngine`/`NegRupV2`）及 $W(3, 13)=160$（`NegRupV3`，16 片并行） | 本仓库的前置姊妹工程；本仓库引入第四代四掩码 16-bit 宏纯 `Init` `[propext]` 引擎 `NegRupEngineV4` 与 64 路无依赖并行分片，推进至 $W(3, 14) = 186$ |
| `2026-12-27` | **本仓库 (`Helton091/vdw-w314-exact-negrup-v4-lean4`)** | 独立完整 Lean 4.36.0 **默认心跳、零 `set_option`、`decide +kernel`、纯 `Init` `[propext]` 单公理** `NegRupV4` 64 路并行分片证明（`45,105,389` 条 16-bit 宏指令、`11,013` 块），导出 `NegRupV4.X14 : Exact 186 14` 及逐字节匹配的 `Green14.W_3_14 : Green14.W 3 14 = 186` | 见第 2 节检索记录与独立贡献范围 |

---

## 2. 截至 `2027-01-01` 的公开 Lean 4 形式化检索记录与独立贡献 / Global audit (`2027-01-01`)

1. **`lefttosolve.com` / GitHub（`GuillaumeBAUD-coder/open-math-agents` / `lefttosolve2/open-math-agents`）**：`2026-11-27`–`2026-11-29` 已有独立更早公开的 $W(3, 10) = 97$、$W(3, 11) = 114$、$W(3, 12) = 135$、$W(3, 13) = 160$ 与 $W(3, 14) = 186$ 的 Lean 4 形式化文件，使用大幅提升的 `set_option maxHeartbeats`（如 `W(3, 13)` 达 `379×`）；截至 `2027-01-01`，上述工作尚未注册到 Palomar Registry，亦未链接至 `google-deepmind/formal-conjectures`。
2. **`google-deepmind/formal-conjectures`**：截至 `2027-01-01`，[`FormalConjectures/GreensOpenProblems/14.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/14.lean) 第 220 行 `theorem W_3_14 : W 3 14 = 186 := by sorry` 尚未链接任何公开 `formal_proof`。
3. **Palomar Registry (`data.palomar-registry.org`)**：截至 `2027-01-01`，Palomar 公共注册库中既有精确混合范德瓦尔登数条目最高至 $W(3, 9) = 77$，尚无更早注册的 `Green14.W_3_14` 条目。
4. **本仓库的独立贡献**：本仓库不对 $W(3, 14) = 186$ 主张 Lean 4 形式化优先权，而是独立构建并交付一套面向 Palomar Registry 与 `FormalConjectures` 封装的**默认心跳、零 `set_option`、`decide +kernel`、纯 `Init` `[propext]` 单公理** `NegRupV4` 64 路无依赖并行分片纯内核证明（`45,105,389` 条 16-bit 宏指令、`11,013` 块），并在 `Solution.lean` 中无损桥接至逐字节匹配的 `Green14.W_3_14 : Green14.W 3 14 = 186`。
