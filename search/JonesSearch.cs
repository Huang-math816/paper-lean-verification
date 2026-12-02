using System;
using System.Numerics;
using System.Text;

// Jones 猜想 n = 2^s 情形：C(2^(s+1)-1, 2^s-1) mod 2^(3s) 的直接计算
//
// 恒等式（由连乘式整理得到，逐项 2 进位相消）：
//   C(2^(s+1)-1, 2^s-1) = A(s+1) / (A(2) A(3) ... A(s)),
//   其中 A(k) = prod_{odd u < 2^k} u = (2^k - 1)!!.
// 所有 A(k) 均为奇数，故在 2^(3s) 下可逆，可整段做模运算。
// 统一在 2^87 下计算（s <= 29 时 3s <= 87），再按需截断到 2^(3s)。
public static class JonesSearch
{
    static readonly UInt128 Mask87 = ((UInt128)1 << 87) - 1;

    // 一次遍历得到所有 A(k)（k = 1..smax+1），返回 A 数组
    static UInt128[] OddDoubleFactorials(int smax)
    {
        UInt128[] A = new UInt128[smax + 2];
        A[1] = 1;                       // prod odd < 2  = 1
        UInt128 p = 1;
        int k = 2;
        long limit = ((long)1 << (smax + 1)) - 1;   // 2^(smax+1) - 1
        for (long i = 3; i <= limit; i += 2)
        {
            p = (p * (UInt128)i) & Mask87;
            if (i == ((long)1 << k) - 1) { A[k] = p; k++; }
        }
        return A;
    }

    // 奇数在模 2^87 下的乘法逆（牛顿迭代，精度逐次加倍）
    static UInt128 Inv87(UInt128 a)
    {
        UInt128 x = 1;                  // 正确到 1 位
        for (int b = 2; b <= 128; b *= 2)
        {
            UInt128 m = (b >= 87) ? Mask87 : (((UInt128)1 << b) - 1);
            x = (x * (2 - a * x)) & m;
            if (b >= 87) break;
        }
        return x & Mask87;
    }

    public static string Run(int smax)
    {
        var sw = System.Diagnostics.Stopwatch.StartNew();
        UInt128[] A = OddDoubleFactorials(smax);
        var sb = new StringBuilder();

        sb.AppendLine("s\tn\tC mod 2^(3s)\tv2(C-1)\tC=1?");
        for (int s = 1; s <= smax; s++)
        {
            UInt128 den = 1;
            for (int k = 2; k <= s; k++) den = (den * A[k]) & Mask87;
            UInt128 Cc = (A[s + 1] * Inv87(den)) & Mask87;

            UInt128 mod = ((UInt128)1 << (3 * s)) - 1;
            UInt128 r = Cc & mod;

            UInt128 d = (Cc - 1) & Mask87;
            int v2 = 0;
            if (d == 0) v2 = 999;
            else { while ((d & 1) == 0 && v2 < 87) { d >>= 1; v2++; } }

            sb.AppendLine($"{s}\t{1L << s}\t{r}\t{(v2 == 999 ? ">87" : v2.ToString())}\t{(r == 1 ? "YES" : "no")}");
        }

        // 用小 s 的精确 BigInteger 值交叉验证
        sb.AppendLine();
        sb.AppendLine("[交叉验证：BigInteger 精确值与模值一致性]");
        for (int s = 1; s <= Math.Min(smax, 12); s++)
        {
            BigInteger exact = Choose((1L << (s + 1)) - 1, (1L << s) - 1);
            UInt128 den = 1;
            for (int k = 2; k <= s; k++) den = (den * A[k]) & Mask87;
            UInt128 Cc = (A[s + 1] * Inv87(den)) & Mask87;
            UInt128 mod = ((UInt128)1 << (3 * s)) - 1;
            BigInteger exactMod = exact % (BigInteger.One << (3 * s));
            bool ok = (BigInteger)(Cc & mod) == exactMod;
            sb.AppendLine($"s={s}\texact mod 2^(3s)={exactMod}\tcomputed={Cc & mod}\t{(ok ? "一致" : "不一致")}");
        }
        sb.AppendLine();
        sb.AppendLine($"耗时 {sw.Elapsed.TotalSeconds:F1} s");
        return sb.ToString();
    }

    static BigInteger Choose(long n, long k)
    {
        if (k < 0 || k > n) return BigInteger.Zero;
        if (k > n - k) k = n - k;
        BigInteger r = BigInteger.One;
        for (long i = 1; i <= k; i++)
            r = r * (n - k + i) / i;
        return r;
    }
}
