# 论文形式化验证（初等层）

对象论文：《若干小众数论猜想的条件性整理与错误修正》

本仓库是论文的可机器检查附件：用 **Lean 4.36.0 核心库**（不含 mathlib）对论文中
可严格成立、且不依赖高等工具的初等引理做了形式化，并实际编译通过。

## 编译方式

```bash
lean Paper.lean
```

本机实测：0 error，17.8 s，无 `sorry`。文件末尾用 `#print axioms` 输出每条定理的公理依赖，
结果只含 `propext`、`Quot.sound`（以及一条用了 `Classical.choice`），没有 `sorryAx`。
完整输出见 `build.log`。

## 定理与论文的对应

| Lean 定理 | 论文位置 | 论文中的陈述 |
| --- | --- | --- |
| `Paper.agoh_giuga_congruence` | 定理 `thm:agoh-giuga` (ii) 前半 | Giuga 同余 `m(p-1) ≡ -1 (mod p)` 推出 `m ≡ 1 (mod p)`，即 `p ∣ n/p - 1` |
| `Paper.coprime_pred_self` | 同 (ii) 后半的准备 | `gcd(p-1, p) = 1`（`p ≥ 3`） |
| `Paper.agoh_korselt_divisibility` | 定理 `thm:agoh-giuga` (ii) 后半 | `p-1 ∣ n-1` 且 `n = p m` 推出 `p-1 ∣ m-1`，即 `p-1 ∣ n/p - 1` |
| `Paper.agoh_two_step` | 定理 `thm:agoh-giuga` (ii) | 两步合起来：Giuga 条件与 Korselt 条件缺一不可 |
| `Paper.glaisher_implication` | 节 `sec:jones-pow2` | 高阶同余 `2^(3s) ∣ N` 蕴含低阶同余 `2^(s+2) ∣ N` |
| `Paper.glaisher_inference_invalid` | 节 `sec:jones-pow2` | 反向不成立：Glaisher 同余只到 `2^(s+2)`，推不出 `2^(3s)`（显式反例） |
| `Paper.pow_six_mod_nine` | 节 `sec:lps-k6` | 六次幂模 9 只能取 0 或 1（模 9 筛选的依据） |
| `Paper.jones_even_finite_check` | 定理 `thm:jones-even` | `1 ≤ n ≤ 100` 中所有偶数且非 2 的幂的 `n`，`C(2n-1, n-1)` 均为偶数 |

## 明确未形式化的部分

以下结果在本仓库中**没有**机器检查，论文中已相应标注：

- Kummer 定理与定理 `thm:jones-even` 的全称形式（需要 `Nat.choose`、二进制位计数，属 mathlib 范围）；
- Legendre 公式与引理 `lem:q-valuation`（需要 `Nat.digits` 进制位和）；
- Erdős–Moser 的 `k` 为偶数、`m ≡ 3 (mod 8)`（原始证明用伯努利数）；
- 定理 `thm:agoh-giuga` 的 (i)（需要 Carmichael 数定义与 Korselt 判据本身）；
- 各"搜索边界""量级分解""启发式观察"，它们本身不是定理。

因此本仓库验证的是论文中**初等层条件性结论的推理链**，不是论文五个猜想本身。
