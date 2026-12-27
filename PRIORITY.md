# 公开先例与证明范围 / Prior work and scope

> **核查截止日期 / Audit cutoff**：`2026-12-27`（UTC）  
> **适用范围**：本文件如实区分精确混合范德瓦尔登数 $W(3, 14) = 186$ 的**经典组合数学优先权**、**相邻较小参数的既有 Lean 4 形式化先例**，以及截至 `2026-12-27` 对 `Green14.W_3_14 : Green14.W 3 14 = 186` 公开 Lean 4 形式化现状的检索结果。

---

## 1. 先例对照表 / Prior work comparison

| 公开时间 | 来源与版本 | 已证明 / 公开范围 | 与本仓库的关系 |
| --- | --- | --- | --- |
| `2006` / `2014` | M. Kouřil (Ph.D. Dissertation, Univ. of Cincinnati, 2006); T. Ahmed, O. Kullmann, H. Snevily (*Discrete Applied Math.* 174, 2014, 27–51) | 确定精确数值 $W(3, 14) = w(2; 3, 14) = 186$（OEIS `A007783`） | **经典数学数值优先权归属上述文献**；本仓库不对“数值 186”本身主张数学优先权，仅提供端到端 Lean 4.36.0 内核形式化证明与 `NegRupV4` 引擎 |
| `2026-12-03`–`2026-12-25` | Kevin Buehler (`Kbuehler17`), `PALOMAR-2026-12-06-000047` ($W(3,6)=32$), `PALOMAR-2026-12-03-000044` ($W(3,7)=46$), `PALOMAR-2026-12-25-000062` ($W(3,8)=58$, PR `#11839`), `PALOMAR-2026-12-08-000037` ($W(3,9)=77$) | 既有 Palomar 收录的 Lean 4 精确混合范德瓦尔登数形式化（至 $k=9$） | 既有较小参数基线；均未覆盖 $k=14$ |
| `2026-12-27` | 姊妹仓库 [`Helton091/vdw-w3k-exact-negrup-lean4`](https://github.com/Helton091/vdw-w3k-exact-negrup-lean4) 与 [`Helton091/vdw-w313-exact-negrup-v3-lean4`](https://github.com/Helton091/vdw-w313-exact-negrup-v3-lean4) | $W(3, 8)=58$ 至 $W(3, 12)=135$（`NegRupEngine`/`NegRupV2`）及 $W(3, 13)=160$（`NegRupV3`，16 片并行） | 本仓库的前置姊妹工程；本仓库引入第四代四掩码 16-bit 宏纯 `Init` `[propext]` 引擎 `NegRupEngineV4` 与 64 路无依赖并行分片，推进至 $W(3, 14) = 186$ |
| `2026-12-27` | **本仓库 (`Helton091/vdw-w314-exact-negrup-v4-lean4`)** | 完整 Lean 4.36.0 纯内核证明 `NegRupV4.X14 : Exact 186 14`（唯一公理 `[propext]`）及逐字节匹配的 `Green14.W_3_14 : Green14.W 3 14 = 186` | 见第 2 节全网核查记录 |

---

## 2. 截至 `2026-12-27` 的公开 Lean 4 形式化检索记录 / Global audit (`2026-12-27`)

1. **`google-deepmind/formal-conjectures`**：截至 `2026-12-27`（`main` 提交 `fd1551cc69`，并检索至 PR `#12511`），[`FormalConjectures/GreensOpenProblems/14.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/14.lean) 第 220 行 `theorem W_3_14 : W 3 14 = 186 := by sorry` 仍无任何 `formal_proof` 链接，亦无任何已合并或开放 PR 认领 `W_3_14`。
2. **Palomar Registry (`data.palomar-registry.org`)**：截至 `2026-12-27`（全库 `4,677` 条公开结果 / `3,496` 个项目），未见任何针对 `Green14.W_3_14` 或 `W(3, 14) = 186` 的已注册条目（既往已注册的最高精确混合值为 `W(3, 9) = 77`）。
3. **GitHub 与公开网络检索**：以 `"W_3_14"`、`"W 3 14 = 186"`、`"Green14.W 3 14"`、`"W(3,14) = 186" lean4` 等关键词检索公开仓库与文献，截至 `2026-12-27` 未发现任何更早公开的 `W(3, 14) = 186` Lean 4 形式化证明。若未来出现更早时间戳的独立公开形式化，本文件将如实补充记录。
