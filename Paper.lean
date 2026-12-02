/-
  论文《若干小众数论猜想的条件性整理与错误修正》
  形式化验证（初等层）：仅使用 Lean 4 核心库，不依赖 mathlib。
  环境：Lean 4.36.0
-/
set_option maxRecDepth 400000

namespace Paper

/-! ## 0. 通用整除工具 -/

/-- 若 `k ∣ a + b` 且 `k ∣ a`，则 `k ∣ b`。 -/
theorem dvd_of_dvd_add_left {k a b : Nat} (h : k ∣ a + b) (ha : k ∣ a) : k ∣ b := by
  have h1 : k ∣ (a + b) - a := Nat.dvd_sub h ha
  have h2 : (a + b) - a = b := by
    rw [Nat.add_comm a b, Nat.add_sub_cancel]
  rwa [h2] at h1

/-! ## 1. Agoh--Giuga 定理（论文定理 thm:agoh-giuga 的 (ii) 部分）

第 (ii) 条需要两个输入：Giuga 同余给出 `p ∣ n/p - 1`，
Carmichael（Korselt）条件给出 `p-1 ∣ n/p - 1`。下面分别形式化这两步。
-/

/-- Giuga 同余的模 `p` 归约：令 `n = p*m`。若 `p ∣ m*(p-1) + 1`
（即 `m(p-1) ≡ -1 (mod p)`），则 `p ∣ m - 1`（即 `m ≡ 1 (mod p)`）。 -/
theorem agoh_giuga_congruence {p m : Nat} (hp : 1 ≤ p) (_hm : 1 ≤ m)
    (h : p ∣ m * (p - 1) + 1) : p ∣ m - 1 := by
  have hmp : p ∣ m * p := ⟨m, by rw [Nat.mul_comm]⟩
  have hsub : p ∣ m * p - (m * (p - 1) + 1) := Nat.dvd_sub hmp h
  have hkey : m * p - (m * (p - 1) + 1) = m - 1 := by
    rw [← Nat.sub_sub]
    have hp1 : p - (p - 1) = 1 := by omega
    have e : (p - (p - 1)) * m = p * m - (p - 1) * m := Nat.sub_mul p (p - 1) m
    rw [hp1, Nat.one_mul] at e
    rw [Nat.mul_comm (p - 1) m] at e
    rw [Nat.mul_comm m p, ← e]
  rwa [hkey] at hsub

/-- `p - 1` 与 `p` 互素（`p ≥ 3`）。 -/
theorem coprime_pred_self {p : Nat} (hp : 3 ≤ p) : Nat.Coprime (p - 1) p := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec]
  have h1 : p % (p - 1) = 1 := by
    rw [Nat.mod_eq_sub_mod (by omega)]
    rw [show p - (p - 1) = 1 by omega]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  exact Nat.gcd_eq_left (show 1 ∣ p - 1 from ⟨p - 1, by rw [Nat.one_mul]⟩)

/-- Korselt 步骤：令 `n = p*m`。若 `p-1 ∣ n - 1`（写为 `p-1 ∣ p*(m-1) + (p-1)`），
则 `p-1 ∣ m - 1`。 -/
theorem agoh_korselt_divisibility {p m : Nat} (hp : 3 ≤ p)
    (h : p - 1 ∣ p * (m - 1) + (p - 1)) : p - 1 ∣ m - 1 := by
  have h1 : p - 1 ∣ p * (m - 1) := by
    have hs : p - 1 ∣ (p * (m - 1) + (p - 1)) - (p - 1) :=
      Nat.dvd_sub h (Nat.dvd_refl (p - 1))
    rwa [Nat.add_sub_cancel] at hs
  exact Nat.Coprime.dvd_of_dvd_mul_left (coprime_pred_self hp) h1

/-- 定理 thm:agoh-giuga 的 (ii) 条：两个来源缺一不可，
`p ∣ m-1` 来自 Giuga 同余，`p-1 ∣ m-1` 来自 Korselt 条件。 -/
theorem agoh_two_step {p m : Nat} (hp : 3 ≤ p) (hm : 1 ≤ m)
    (hGiuga : p ∣ m * (p - 1) + 1)
    (hKorselt : p - 1 ∣ p * (m - 1) + (p - 1)) :
    p ∣ m - 1 ∧ p - 1 ∣ m - 1 :=
  ⟨agoh_giuga_congruence (by omega) hm hGiuga,
   agoh_korselt_divisibility hp hKorselt⟩

/-! ## 2. Jones 猜想：Glaisher 型同余的阶差（论文 §sec:jones-pow2）

论文指出 Glaisher 同余只保证模 `2^(s+2)`，不能推出模 `2^(3s)`。
形式化两个方向：高阶蕴含低阶（真命题），低阶不蕴含高阶（给显式反例）。
-/

theorem pow_two_dvd {s : Nat} (h : 2 ≤ s) : 2 ^ (s + 2) ∣ 2 ^ (3 * s) :=
  Nat.pow_dvd_pow 2 (by omega)

theorem pow_two_lt {s : Nat} (h : 2 ≤ s) : 2 ^ (s + 2) < 2 ^ (3 * s) :=
  Nat.pow_lt_pow_right (by decide) (by omega)

/-- 高阶同余 `2^(3s) ∣ N` 蕴含低阶同余 `2^(s+2) ∣ N`。 -/
theorem glaisher_implication {s N : Nat} (h : 2 ≤ s) (hd : 2 ^ (3 * s) ∣ N) :
    2 ^ (s + 2) ∣ N :=
  Nat.dvd_trans (pow_two_dvd h) hd

/-- 反向不成立：取 `N = 2^(s+2)`，则 `2^(s+2) ∣ N` 但 `2^(3s) ∤ N`（`s ≥ 3`）。
故 Glaisher 型低阶同余不能推出 Jones 同余所需的 `2^(3s)` 整除条件。 -/
theorem glaisher_inference_invalid {s : Nat} (h : 3 ≤ s) :
    ∃ N, 2 ^ (s + 2) ∣ N ∧ ¬ 2 ^ (3 * s) ∣ N := by
  refine ⟨2 ^ (s + 2), Nat.dvd_refl _, ?_⟩
  intro hc
  have hle : 2 ^ (3 * s) ≤ 2 ^ (s + 2) :=
    Nat.le_of_dvd (Nat.two_pow_pos (s + 2)) hc
  have hlt : 2 ^ (s + 2) < 2 ^ (3 * s) := pow_two_lt (by omega)
  omega

/-! ## 3. LPS 猜想 `k = 6` 的模 `9` 筛选（论文 §sec:lps-k6）

六次幂模 `9` 只能取 `0` 或 `1`。
-/

theorem pow_six_mod_nine_lt (r : Nat) (h : r < 9) :
    r ^ 6 % 9 = 0 ∨ r ^ 6 % 9 = 1 := by
  have h9 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by
    omega
  rcases h9 with h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem pow_six_mod_nine (n : Nat) : n ^ 6 % 9 = 0 ∨ n ^ 6 % 9 = 1 := by
  rw [Nat.pow_mod]
  exact pow_six_mod_nine_lt (n % 9) (Nat.mod_lt n (by decide))

/-! ## 4. Jones 偶数情形的有限机器验证（论文定理 thm:jones-even）

核心库不含 `Nat.choose`，故自行定义二项式系数；对 `1 ≤ n ≤ 100` 的所有
“偶数且非 2 的幂”的 `n`，机器检查 `C(2n-1, n-1)` 为偶数。
对全部 `n` 的 Kummer 论证未在此形式化。
-/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- 判定 `n` 是否为 `2` 的幂（有界搜索，`0` 不算）。 -/
def isPow2 (n : Nat) : Bool :=
  (List.range (n + 1)).any (fun s => 2 ^ s == n)

theorem binom_11_5 : binom 11 5 = 462 := by decide

theorem jones_even_finite_check :
    ((List.range 100).map (fun i => i + 1)).all
      (fun n => !(n % 2 == 0) || isPow2 n || binom (2 * n - 1) (n - 1) % 2 == 0)
      = true := by
  decide

/-! ## 5. 未形式化部分的显式标注

以下结果依赖 mathlib（`Nat.choose`、`Nat.digits`、`Nat.Prime`、`ZMod`），
在当前“仅核心库”的设定下没有机器检查：
  * Kummer 定理与定理 thm:jones-even 的全称形式；
  * Legendre 公式与引理 lem:q-valuation；
  * Erdős--Moser 的 `k` 偶性与 `m ≡ 3 (mod 8)`；
  * 定理 thm:agoh-giuga 的 (i)（需要 Carmichael 数的定义与 Korselt 判据）。
-/

#print axioms dvd_of_dvd_add_left
#print axioms agoh_giuga_congruence
#print axioms coprime_pred_self
#print axioms agoh_korselt_divisibility
#print axioms agoh_two_step
#print axioms glaisher_implication
#print axioms glaisher_inference_invalid
#print axioms pow_six_mod_nine
#print axioms jones_even_finite_check

end Paper
