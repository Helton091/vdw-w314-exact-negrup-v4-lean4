# 复现与核验 / Reproduction and verification

> **核验日期**：`2026-12-27`（UTC）  
> **核验范围**：本文件记录 `Helton091/vdw-w314-exact-negrup-v4-lean4` 的锁定工具链与 9 包 Mathlib 清单、上游 C++17 证明流与核心引擎 SHA-256 复现核对、全部 72 个 Lean 4.36.0 模块的 24+3 静态守卫与逐文件 SHA-256、8 进程并行冷编译与汇编耗时、独立 `lake build` 冒烟测试、全部 87 条核心声明的 `#print axioms` 输出，以及本地内核级 `Lean.Kernel.isDefEq` + `structEq` Comparator 审计结果。

---

## 1. 锁定环境与上游可复现摘要

| 项目 | 锁定值 / 摘要 | 说明 |
| --- | --- | --- |
| **发布仓库** | `Helton091/vdw-w314-exact-negrup-v4-lean4` | 根目录扁平化 Palomar 工程（`72` 个 `.lean` 模块） |
| **Lean 工具链** | `leanprover/lean4:v4.36.0` ([`lean-toolchain`](lean-toolchain)) | 与 `google-deepmind/formal-conjectures` HEAD 一致 |
| **Mathlib 锁定提交** | `leanprover-community/mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | 完整 9 包锁定见 [`lake-manifest.json`](lake-manifest.json)，零第三方项目依赖 |
| **核心引擎原始主体 SHA-256** | `8653a2760897b30f2c83f24f29b8f630e99f5c7efcb4eaa7b7a3f7bc6fdfe790` (`25,233` B) | [`NegRupEngineV4.lean`](NegRupEngineV4.lean) 仅将第 1 行 `import Init` 替换为 Lean 4.36.0 `module` + `import all Init.Data.Nat.Bitwise.Basic` + `@[expose] public section`，核心算法与证明主体逐字节不变 |
| **C++17 生成器源码 SHA-256** | `aa2647124673b54961350180c030ca825ba788bf94b62fe7d5fc26c8ac086e3f` | 以 `g++ -O3 -std=c++17 -ffp-contract=off -march=native` 编译，确定性生成并通过内置独立回放验证（耗时 `237.87s`） |
| **单体参考输入 SHA-256** | `5e606ec09aeb7bd363388a350669d6fa00518bea7f99f5b0d865d47b746c2015` (`226,354,953` B) | 引擎原始主体 + `gen_v4 14` 规范化输出，与实验基准精确逐字节吻合（`45,105,389` 条指令、`11,013` 块、`9,540,433` 叶） |
| **Palomar 配置** | [`comparator.json`](comparator.json) + [`formalization.yaml`](formalization.yaml) | `definition_names: []`，目标 `["Green14.W_3_14"]` |

---

## 2. 可复制复现命令 / Reproducible commands

```bash
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
```

> 64 个纯 `Init` 分片 [`W314Shard00.lean`](W314Shard00.lean)–[`W314Shard63.lean`](W314Shard63.lean) 彼此完全无依赖，`lake build` 会自动并行编译全部 64 片；限核环境下可用 `lake build -j 8` 控制并发数。

---

## 3. 冷编译耗时、静态守卫与本地 Comparator 核验摘要

- **严格编译选项**：全部 71 个非 Challenge 模块均在 `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`、**默认 `maxHeartbeats`、零递归深度覆盖、零 `set_option`** 下以 `exit 0` 零警告通过（全部编译产物写入仓库外部临时目录，仓库内零 `.lake/` / `.olean` 残留）：
  - **阶段 A（纯 `Init` 基础，串行）**：`NegRupEngineV4` `0.85s`、`W314States` `1.05s`、`W314Lower` `0.51s`（合计 `2.42s`）。
  - **阶段 B（64 片纯 `Init` 分片，8 进程并行）**：全部 `64 / 64` 分片 **`901.23s`（`15m 1.2s`）** 墙钟完成（单片耗时 `109.70s–115.68s`，CPU 累计 `7204.64s`；每片公开 `.olean` 仅 **`4,024` 字节**）。
  - **阶段 C（汇编、封装与公理审计，串行）**：`W314Upper` **`0.64s`**、`W314Exact` **`0.67s`**、`Challenge` `4.49s`（仅 1 条预期目标 `sorry` 警告）、`Solution` `4.72s`、`VerifyAxioms` `4.60s`（合计 `15.11s`）。
  - **冷编译墙钟合计**：**`918.76s`（`15m 18.8s`）**。
  - **隔离 `lake build` 冒烟校验**（外部 `--packages` 覆盖，零修改 `upstream/`）：`Challenge` `6.46s`、`NegRupEngineV4` `1.97s`、`W314States` `2.16s`、`W314Lower` `1.64s` 均 `exit 0`。
- **24+3 静态安全守卫**：全部 **`72 / 72`** `.lean` 文件均为纯 LF UTF-8、尾换行、`module` 位于第 1 行（`--deps-json` 均报 `"isModule": true`），最大 `6,596` 行（`≤ 10,000`）、最大 `3,696,697` B（`3.53 MiB << 50 MB`）：
  - 全部 `71 / 71` 非 Challenge 文件在源码与原始全文均 **`0 / 24` 基础禁令 + `0 / 3` 扩展禁令（`meta` / `set_option` / `env_extension`）命中**；
  - `Challenge.lean` 仅含 1 处目标 `sorry`（`1 / 24` 基础 + `0 / 3` 扩展）。
- **本地内核级 Palomar Comparator 校验**（`10.12s`，`exit 0`）：
  - 全部 **`4 / 4` 传递本地定义**（`Set.IsAPOfLengthWith`、`Set.IsAPOfLength`、`Green14.mixedMonoAPGuaranteeSet`、`Green14.W`）：`levelEq=true`, `typeStructEq=true`, `typeDefEq=true`, `valEq=true`；
  - 目标定理 **`Green14.W_3_14`**：`levelEq=true`, `structEq=true`, `defEq=true`, `axioms=[Quot.sound, Classical.choice, propext]`, `ok=true`；
  - 纯 `Init` 核心定理 **`NegRupV4.X14`**：`axioms=[propext]`, `solePropext=true`；
  - 总判定：**`COMPARATOR_OVERALL_PASS=true`**。

---

## 4. `#print axioms` 审计输出（`87 / 87` 声明）

```text
'NegRupV4.reflect' depends on axioms: [propext]
'NegRupV4.red' depends on axioms: [propext]
'NegRupV4.mirror' depends on axioms: [propext]
'NegRupV4.stepSound' depends on axioms: [propext]
'NegRupV4.tickSound' depends on axioms: [propext]
'NegRupV4.burstSound' depends on axioms: [propext]
'NegRupV4.chunkSound' depends on axioms: [propext]
'NegRupV4.segSound' depends on axioms: [propext]
'NegRupV4.root' depends on axioms: [propext]
'NegRupV4.join' depends on axioms: [propext]
'NegRupV4.finish' does not depend on any axioms
'NegRupV4.sound' depends on axioms: [propext]
'NegRupV4.lower' depends on axioms: [propext]
'W314Shard00.shard_00' depends on axioms: [propext]
'W314Shard01.shard_01' depends on axioms: [propext]
'W314Shard02.shard_02' depends on axioms: [propext]
'W314Shard03.shard_03' depends on axioms: [propext]
'W314Shard04.shard_04' depends on axioms: [propext]
'W314Shard05.shard_05' depends on axioms: [propext]
'W314Shard06.shard_06' depends on axioms: [propext]
'W314Shard07.shard_07' depends on axioms: [propext]
'W314Shard08.shard_08' depends on axioms: [propext]
'W314Shard09.shard_09' depends on axioms: [propext]
'W314Shard10.shard_10' depends on axioms: [propext]
'W314Shard11.shard_11' depends on axioms: [propext]
'W314Shard12.shard_12' depends on axioms: [propext]
'W314Shard13.shard_13' depends on axioms: [propext]
'W314Shard14.shard_14' depends on axioms: [propext]
'W314Shard15.shard_15' depends on axioms: [propext]
'W314Shard16.shard_16' depends on axioms: [propext]
'W314Shard17.shard_17' depends on axioms: [propext]
'W314Shard18.shard_18' depends on axioms: [propext]
'W314Shard19.shard_19' depends on axioms: [propext]
'W314Shard20.shard_20' depends on axioms: [propext]
'W314Shard21.shard_21' depends on axioms: [propext]
'W314Shard22.shard_22' depends on axioms: [propext]
'W314Shard23.shard_23' depends on axioms: [propext]
'W314Shard24.shard_24' depends on axioms: [propext]
'W314Shard25.shard_25' depends on axioms: [propext]
'W314Shard26.shard_26' depends on axioms: [propext]
'W314Shard27.shard_27' depends on axioms: [propext]
'W314Shard28.shard_28' depends on axioms: [propext]
'W314Shard29.shard_29' depends on axioms: [propext]
'W314Shard30.shard_30' depends on axioms: [propext]
'W314Shard31.shard_31' depends on axioms: [propext]
'W314Shard32.shard_32' depends on axioms: [propext]
'W314Shard33.shard_33' depends on axioms: [propext]
'W314Shard34.shard_34' depends on axioms: [propext]
'W314Shard35.shard_35' depends on axioms: [propext]
'W314Shard36.shard_36' depends on axioms: [propext]
'W314Shard37.shard_37' depends on axioms: [propext]
'W314Shard38.shard_38' depends on axioms: [propext]
'W314Shard39.shard_39' depends on axioms: [propext]
'W314Shard40.shard_40' depends on axioms: [propext]
'W314Shard41.shard_41' depends on axioms: [propext]
'W314Shard42.shard_42' depends on axioms: [propext]
'W314Shard43.shard_43' depends on axioms: [propext]
'W314Shard44.shard_44' depends on axioms: [propext]
'W314Shard45.shard_45' depends on axioms: [propext]
'W314Shard46.shard_46' depends on axioms: [propext]
'W314Shard47.shard_47' depends on axioms: [propext]
'W314Shard48.shard_48' depends on axioms: [propext]
'W314Shard49.shard_49' depends on axioms: [propext]
'W314Shard50.shard_50' depends on axioms: [propext]
'W314Shard51.shard_51' depends on axioms: [propext]
'W314Shard52.shard_52' depends on axioms: [propext]
'W314Shard53.shard_53' depends on axioms: [propext]
'W314Shard54.shard_54' depends on axioms: [propext]
'W314Shard55.shard_55' depends on axioms: [propext]
'W314Shard56.shard_56' depends on axioms: [propext]
'W314Shard57.shard_57' depends on axioms: [propext]
'W314Shard58.shard_58' depends on axioms: [propext]
'W314Shard59.shard_59' depends on axioms: [propext]
'W314Shard60.shard_60' depends on axioms: [propext]
'W314Shard61.shard_61' depends on axioms: [propext]
'W314Shard62.shard_62' depends on axioms: [propext]
'W314Shard63.shard_63' depends on axioms: [propext]
'NegRupV4.reach_186_14' depends on axioms: [propext]
'NegRupV4.U14' depends on axioms: [propext]
'NegRupV4.L14' depends on axioms: [propext]
'NegRupV4.X14' depends on axioms: [propext]
'Green14.mem_guaranteeSet_of_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.not_mem_guaranteeSet_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.W_eq_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.W_3_14_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.W_3_14_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Green14.W_3_14' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. 全部 72 个 Lean 源文件完整 SHA-256 清单（合计 `421,303` 行 / `227,403,344` 字节 / `227.40 MB`）

| 模块 | 块范围 | 行数 | 字节数 | 编译耗时 | SHA-256 (纯 LF UTF-8) |
| --- | --- | ---: | ---: | ---: | --- |
| [`Challenge.lean`](Challenge.lean) | — | `53` | `2,023` | `4.49s` | `fbf7f84bb12de29712742e684bb66e36b7e9bd8dfa1981c5d17c8bf88cf7734d` |
| [`NegRupEngineV4.lean`](NegRupEngineV4.lean) | — | `656` | `25,295` | `0.85s` | `8a0fa758363a984a06b96aedf90d223ab2c7096ba7196e5da803ca82edc8cbb5` |
| [`W314States.lean`](W314States.lean) | `b00..b64` | `84` | `205,598` | `1.05s` | `ca2b9fedd776f4899ca629971e66345e5fcc9cda5bf9a112157fdd7ef8d78a00` |
| [`W314Shard00.lean`](W314Shard00.lean) | `0..172` | `6,596` | `3,572,649` | `109.97s` | `616c1dd358e998b999b10cd669133876251663fbcf8e253544e504ac276051d6` |
| [`W314Shard01.lean`](W314Shard01.lean) | `173..345` | `6,596` | `3,557,193` | `109.86s` | `b87ef9b07efa6025f5bc90b166466a2819c1f11b1b5e4da6b3fdf64177ae496f` |
| [`W314Shard02.lean`](W314Shard02.lean) | `346..518` | `6,596` | `3,610,386` | `110.17s` | `21d644df7f70d4cedfeb382836716b7a1d851a5ae477993a6bc505bfcb169d48` |
| [`W314Shard03.lean`](W314Shard03.lean) | `519..691` | `6,596` | `3,607,367` | `110.37s` | `5be87237ab6a4b853ba0d0ffce18ea9f34802a8a21977a44bffc7140d7d9abbd` |
| [`W314Shard04.lean`](W314Shard04.lean) | `692..864` | `6,596` | `3,671,757` | `110.38s` | `eb9e559f3c8bf1602c6eb623fe438ff6da9cc56f80b9a5eeef693d51b0847750` |
| [`W314Shard05.lean`](W314Shard05.lean) | `865..1036` | `6,558` | `3,625,055` | `109.70s` | `baa6277be765f1559510a10cdda7f7c1e59d83e90e5867808241d78e0784638f` |
| [`W314Shard06.lean`](W314Shard06.lean) | `1037..1208` | `6,558` | `3,696,697` | `110.55s` | `62c269a1fc414507d027b9f0b76c1b5f08020012fa70db69f0ab4291d2c18197` |
| [`W314Shard07.lean`](W314Shard07.lean) | `1209..1380` | `6,558` | `3,651,449` | `109.74s` | `aeeb77be05db27d57c802d92b831dfd65c8d3fd0de436a61b4f6f3aa638f145e` |
| [`W314Shard08.lean`](W314Shard08.lean) | `1381..1552` | `6,558` | `3,660,386` | `111.50s` | `dcd119620a84333fb125969b5bf7839bb4ed9a5b9f4ad52d9e7c64e0c552efca` |
| [`W314Shard09.lean`](W314Shard09.lean) | `1553..1724` | `6,558` | `3,659,585` | `111.46s` | `6b38876fa20e1e6bbe2dd1a5bf552e6a133a1b94eb0941f767691a6676e4093f` |
| [`W314Shard10.lean`](W314Shard10.lean) | `1725..1896` | `6,558` | `3,612,643` | `111.31s` | `24488d61670229bd75bba8374ce3777580e38c751556059abcc38c8ed85e4130` |
| [`W314Shard11.lean`](W314Shard11.lean) | `1897..2068` | `6,558` | `3,646,663` | `111.76s` | `ece401c13b9ce533c5fa1086a950e6725315b760c7b15b14426c25a1fbb61a72` |
| [`W314Shard12.lean`](W314Shard12.lean) | `2069..2240` | `6,558` | `3,632,515` | `111.53s` | `5112db3489f5e06886efbce32b15b1e200ff355d8df26c98ce615f7f28221bef` |
| [`W314Shard13.lean`](W314Shard13.lean) | `2241..2412` | `6,558` | `3,612,260` | `111.48s` | `d9ea8425b9fa4238a6b4a0e419b9339d7d265fd96673f420fa9d3e7475b621b8` |
| [`W314Shard14.lean`](W314Shard14.lean) | `2413..2584` | `6,558` | `3,582,039` | `111.32s` | `f19ce8093bbfb5ca541ef234829f50a3f435fd777767769489c451f983671479` |
| [`W314Shard15.lean`](W314Shard15.lean) | `2585..2756` | `6,558` | `3,588,369` | `111.11s` | `19296bfd490078dec950ad36873832096f84488c7eadfc6f893a5efc0416bc0b` |
| [`W314Shard16.lean`](W314Shard16.lean) | `2757..2928` | `6,558` | `3,586,995` | `112.54s` | `993ecba8c7effa4a4a0d232d75b6cdd464ef0f47a5db70307d4ef29a1c139f96` |
| [`W314Shard17.lean`](W314Shard17.lean) | `2929..3100` | `6,558` | `3,591,025` | `112.51s` | `73eeb2d5d483253938db012c96ae2c66cb211c21773175d501e9b639682441a0` |
| [`W314Shard18.lean`](W314Shard18.lean) | `3101..3272` | `6,558` | `3,586,862` | `112.55s` | `7f6b5bc7601dddbf28a1da438e13e0cbccd976dd4282d2a2dce03a66fb2e3310` |
| [`W314Shard19.lean`](W314Shard19.lean) | `3273..3444` | `6,558` | `3,566,328` | `112.72s` | `c9b0f86598cfe6fcfc1440ba2551b6f4ad0ea8234543d77ac57bf86dbe8f86d5` |
| [`W314Shard20.lean`](W314Shard20.lean) | `3445..3616` | `6,558` | `3,562,475` | `112.83s` | `50fb4d1f6f56822a719209b77e81a3e872c5addbef5142d40171abba6a3dfda0` |
| [`W314Shard21.lean`](W314Shard21.lean) | `3617..3788` | `6,558` | `3,549,303` | `112.61s` | `33eeb18a886d6bb7af77926f8187c855367b73343af5670c7e916a0bbf201224` |
| [`W314Shard22.lean`](W314Shard22.lean) | `3789..3960` | `6,558` | `3,582,215` | `112.61s` | `036675a3f77faed880567868fb22befe107d389d9119d985f7574b9596d660c0` |
| [`W314Shard23.lean`](W314Shard23.lean) | `3961..4132` | `6,558` | `3,550,587` | `112.51s` | `5a3752a6771777b48c1d6caa19f1e1e509bd09f466dae488e199930c3cef098a` |
| [`W314Shard24.lean`](W314Shard24.lean) | `4133..4304` | `6,558` | `3,543,718` | `112.48s` | `c5884fb57a52b0ebdb51d0c527cbe0f543d58ee71154b648a29ac82d00c59b52` |
| [`W314Shard25.lean`](W314Shard25.lean) | `4305..4476` | `6,558` | `3,580,073` | `112.62s` | `68b4157d28273f0f3cf4803695fb3bc16fb92192aae52cc2c00c1f42ef0d4e70` |
| [`W314Shard26.lean`](W314Shard26.lean) | `4477..4648` | `6,558` | `3,550,207` | `112.46s` | `e7bf8324911f31c7eb5d48f9f2ba04a7d37be8394a2582397097ccedf4a26739` |
| [`W314Shard27.lean`](W314Shard27.lean) | `4649..4820` | `6,558` | `3,550,952` | `112.39s` | `fb2ceeb8a86dcf5bece138c5dcadc5dc79c11159a6cf2b6ebb450e2035d81774` |
| [`W314Shard28.lean`](W314Shard28.lean) | `4821..4992` | `6,558` | `3,544,028` | `112.61s` | `dac3c43a649fe22899067721592671d49fa941272af097109ce9a36ea5a0a472` |
| [`W314Shard29.lean`](W314Shard29.lean) | `4993..5164` | `6,558` | `3,564,676` | `113.14s` | `35c9c41abd46f9eee89e33a3c638f3a198d5715e8e603336b5945d5e85e2b1f4` |
| [`W314Shard30.lean`](W314Shard30.lean) | `5165..5336` | `6,558` | `3,545,477` | `112.33s` | `a110639906141cb5bca9c49a56a3833d99c1499d70c2d7a76e0147c0d768f053` |
| [`W314Shard31.lean`](W314Shard31.lean) | `5337..5508` | `6,558` | `3,536,914` | `112.34s` | `ed9f068b8b9f5531b85c3404fb8c31fbd871a59028c2b81d09a34d20272e43d5` |
| [`W314Shard32.lean`](W314Shard32.lean) | `5509..5680` | `6,558` | `3,544,599` | `111.61s` | `5436f028579bc8b51002a435a81b3e9d1180e7d30b5eb064f5b5b176e61163a2` |
| [`W314Shard33.lean`](W314Shard33.lean) | `5681..5852` | `6,558` | `3,546,980` | `111.59s` | `c721e7d7ae5819cfd02e7eae86d1239ff160e26e4066be454f1b26718f56cb55` |
| [`W314Shard34.lean`](W314Shard34.lean) | `5853..6024` | `6,558` | `3,540,260` | `111.50s` | `a32ca0e75d9c6fc8c077feed422cf7ebe9de5ff61e745b10609e7c32ceaf14c1` |
| [`W314Shard35.lean`](W314Shard35.lean) | `6025..6196` | `6,558` | `3,529,053` | `111.73s` | `9237c7136a5be3a2e3476cff1131f434a9927c0d5d3d2b17ec037148951e0265` |
| [`W314Shard36.lean`](W314Shard36.lean) | `6197..6368` | `6,558` | `3,533,604` | `111.78s` | `a4120a51e38ff48bbf9eee978ba834e074186d3e1023a4ef4462f1b5a2e276ee` |
| [`W314Shard37.lean`](W314Shard37.lean) | `6369..6540` | `6,558` | `3,530,426` | `111.50s` | `1be50515d356698c1772e6fd827f0c6462e8ea0875be20956df8c3faf458401b` |
| [`W314Shard38.lean`](W314Shard38.lean) | `6541..6712` | `6,558` | `3,501,661` | `111.42s` | `4a4b312058286a98cbe2ee80d2605b900c5d8baabbd10d05f8942aa458dda4b6` |
| [`W314Shard39.lean`](W314Shard39.lean) | `6713..6884` | `6,558` | `3,487,300` | `111.68s` | `b81afcb451b71e2a8170f7b9f46e752f3ae7ffa253ef5d3a11e5b64194341c0c` |
| [`W314Shard40.lean`](W314Shard40.lean) | `6885..7056` | `6,558` | `3,496,036` | `115.02s` | `988475f1a21a4e9f8fbd1fefb6603cd76c171a6bdcb1042a7d3adf0f6e5ce189` |
| [`W314Shard41.lean`](W314Shard41.lean) | `7057..7228` | `6,558` | `3,509,676` | `115.12s` | `8f62703a6a30f2cbe336c835dfc0f24ce37f7a5b8a347dbedbf08b764212b94e` |
| [`W314Shard42.lean`](W314Shard42.lean) | `7229..7400` | `6,558` | `3,481,990` | `115.68s` | `cca67f1b8c776612e31b56c8b89cd2c959b421fd9e354563bff6dd725cf9cd6d` |
| [`W314Shard43.lean`](W314Shard43.lean) | `7401..7572` | `6,558` | `3,478,223` | `115.27s` | `38daf35eff03e733ace680b46b93e8242fc35f687d490d121423547f1507f260` |
| [`W314Shard44.lean`](W314Shard44.lean) | `7573..7744` | `6,558` | `3,520,926` | `115.12s` | `dcdaf4133011a89ceb0a615cca4f0bdc96d89a563f8a72ec26bcdfd21649cc7e` |
| [`W314Shard45.lean`](W314Shard45.lean) | `7745..7916` | `6,558` | `3,500,992` | `115.03s` | `7a12217829cc424eb188ef06dc853ddc214b2976fe132c1934e15f149aabe298` |
| [`W314Shard46.lean`](W314Shard46.lean) | `7917..8088` | `6,558` | `3,500,950` | `115.05s` | `c81651bf295a236786abb6698bf68ca8ebc52765e9f5eded76a5775b2e5fac7a` |
| [`W314Shard47.lean`](W314Shard47.lean) | `8089..8260` | `6,558` | `3,534,763` | `114.93s` | `fafaf16dcdc72ed810843f75e7458be11fba1f1728a404228a0648805ef69652` |
| [`W314Shard48.lean`](W314Shard48.lean) | `8261..8432` | `6,558` | `3,515,216` | `112.03s` | `e4942dd57bb392014d42985e9ab9935425f90c6a697b294a994b88234f33fb95` |
| [`W314Shard49.lean`](W314Shard49.lean) | `8433..8604` | `6,558` | `3,501,519` | `111.95s` | `d14ddfbfe23618760071e707d692566f37f0822f3e7131e3aa498a65dc522108` |
| [`W314Shard50.lean`](W314Shard50.lean) | `8605..8776` | `6,558` | `3,505,455` | `112.72s` | `c740e9ae61de841c4dfef93827d901ffc9cedb43e3d801392541613065b3353f` |
| [`W314Shard51.lean`](W314Shard51.lean) | `8777..8948` | `6,558` | `3,472,351` | `112.03s` | `acb31351ae15d66544dd03dd508b88479de58005edcfe68d93b03a832739b8d4` |
| [`W314Shard52.lean`](W314Shard52.lean) | `8949..9120` | `6,558` | `3,523,655` | `112.66s` | `d270da0e4ca73c4655659890d7595c4ef809af21d6f3cd1d1257eb59b17a07b0` |
| [`W314Shard53.lean`](W314Shard53.lean) | `9121..9292` | `6,558` | `3,511,333` | `112.00s` | `f1505484f393c9f6b6ee16ea43fa723c92df735aa9093583c35e9c7201970b99` |
| [`W314Shard54.lean`](W314Shard54.lean) | `9293..9464` | `6,558` | `3,514,418` | `111.91s` | `4c7af2624941ba3c6d5a4201c4e69fa3318cba041fd93d472d8300fbd426f740` |
| [`W314Shard55.lean`](W314Shard55.lean) | `9465..9636` | `6,558` | `3,504,983` | `112.08s` | `071d61bb1713715b26acd86af5801eff6bc0e05d1bdc87af0d88a34926da813d` |
| [`W314Shard56.lean`](W314Shard56.lean) | `9637..9808` | `6,558` | `3,475,276` | `115.13s` | `b6a6c04ebfda22fce6ad3ef9203f87d06efa55c40e07f9b058cfdf9c40abb083` |
| [`W314Shard57.lean`](W314Shard57.lean) | `9809..9980` | `6,558` | `3,497,640` | `115.09s` | `acc7342fb3b657bdc05d80a3a0cfef6220f7a8b14b03956bd5ee3751007bf095` |
| [`W314Shard58.lean`](W314Shard58.lean) | `9981..10152` | `6,558` | `3,506,616` | `115.08s` | `dffce22cdd89d20e4ee45c73bfe4cdfb70443fee98e2c393c196edc290def7bc` |
| [`W314Shard59.lean`](W314Shard59.lean) | `10153..10324` | `6,558` | `3,491,474` | `115.06s` | `46a30461104e0bd8e2461629a1c7defeb663064cca5572eee70130a95293490a` |
| [`W314Shard60.lean`](W314Shard60.lean) | `10325..10496` | `6,558` | `3,463,629` | `115.07s` | `f8d201fe56578585731e5a92c5baeda7def6b4f3d87ac5e45e9dc9d38fbd8f2f` |
| [`W314Shard61.lean`](W314Shard61.lean) | `10497..10668` | `6,558` | `3,484,100` | `115.04s` | `bf53701f6d80b25103a0b901d8688b6a8fb343df1c61be8bdf721c225226ef1f` |
| [`W314Shard62.lean`](W314Shard62.lean) | `10669..10840` | `6,558` | `3,499,521` | `114.97s` | `f57e8e8c1a9b01169567815286c1616f52302687093dd7696da637fc1dc23932` |
| [`W314Shard63.lean`](W314Shard63.lean) | `10841..11012` | `6,528` | `3,464,485` | `114.30s` | `fa31f9c5d3cab75767fba82a36552c5d1dad2619ff66deab4d89eebedf693f31` |
| [`W314Upper.lean`](W314Upper.lean) | `0..11012` | `156` | `4,886` | `0.64s` | `61d0b9a0607228ecdf494526650d4ed98e14de6de378ac4aaaf8261acf17247a` |
| [`W314Lower.lean`](W314Lower.lean) | `M=185` | `23` | `631` | `0.51s` | `9658e7d0ce9767df02137f37739622f272d63bb508755586dd7c2ce47b6e14ac` |
| [`W314Exact.lean`](W314Exact.lean) | `Exact 186 14` | `23` | `593` | `0.67s` | `a1d85c90d2cfd2dbf249d2bb497e488d113d66e5ae4485053b6f2f3fec6f1c69` |
| [`Solution.lean`](Solution.lean) | `W_3_14` | `267` | `11,191` | `4.72s` | `6c24bf4aea1de75503eb0920dd56c7303136aeeba083b6df5f838712fc0c61bb` |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | `87` decls | `169` | `5,169` | `4.60s` | `213be3e94e71e119f75107e779100a8d7ff11ac12ad3853eede9da6393e0248d` |
