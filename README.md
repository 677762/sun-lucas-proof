# Divisibility of sums of two Lucas terms

[Download the full verification package](Sun-Lucas-public.zip) · [English proof](Sun-Lucas-Proof.pdf) · [中文讲解](Sun-Lucas-CN.pdf) · [Lean source](LucasSums.lean)

Extract the ZIP before running the Python checks below. This is a public research draft for review, not an OEIS submission.

**中文入口**　先读中文版 Sun-Lucas-CN.pdf 的前两页，或离线打开 Sun-Lucas-Lab.html。网页对 1 至 13020 的下标搜索最小解。更大的下标只显示公式构造出的解，支持最多 100 位正整数。完整英文证明在 Sun-Lucas-Proof.pdf。两份排版源文件也在本目录中。

孙智伟在 OEIS 两个条目的评论中提出了一般猜想。原文允许 A = 0，此时有已知反例。这里证明了参数范围内所有非零情形，给出了精确上界和短区间定理。Lean 覆盖无穷性、零参数反例和 49n 上界。精确最大值的证明结合了数学推理和可单独验证的有限计算。短区间定理与极限有独立的数学证明，尚未形式化。全文未对外投稿，不主张首证。

## Statements and scope

Let U start with 0, 1 and V with 2, A. Both follow W(j+2) = A W(j+1) + W(j). Define b_W(n) as the smallest m > n with m+n dividing W(m)+W(n).

- For every integer A other than zero with A not congruent to 3 modulo 6, and every positive n, there are arbitrarily large m for each W. The witnesses for U and V are separate. The formal proof even allows n = 0 for this infinitude assertion.
- A = 1 gives Fibonacci F and Lucas L. Each minimum is at most 49n. These facts and the A = 0 counterexamples are checked in Lean.
- The exact maximum of b_F(n)/n is 11, attained only at n = 2. That of b_L(n)/n is 608/17, attained only at n = 34. The proof for n >= 13021 is in §5. Smaller cases are certified by a table with one valid witness per sequence per index. Only two indices require testing minimality.
- For each fixed allowed nonzero A, each choice of W, each epsilon > 0 and integer h >= 1, the count of solutions between n and (1+epsilon)n is at least C times (log n)^h for sufficiently large n. The constant C is positive and may depend on those fixed parameters. In particular b_W(n)/n tends to 1. See §6.
- The existence of a positive Fibonacci witness in A248032 follows. The least-index condition there differs from the first two entries. No sharp bound or asymptotic statement for the minimum in A248032 is asserted here.

## Reproducible checks

Run commands from this directory. No network access is needed once the indicated runtimes are installed. Python code uses only the standard library (3.8 or later).

### Lean 4.28.0

```sh
lean -j1 -DElab.async=false LucasSums.lean
```

The source imports only Init. The file lean-toolchain pins the version for elan. The recorded run used the stock lean4-wasm 0.0.0 distribution, reporting Lean 4.28.0. The version string, source SHA-256, exit status and output excerpt are in lean-result.txt. No Mathlib, external solver, user axiom, sorry, admit or native_decide is used. The runner and its bundled libraries are not included in the archive.

All declarations are in the namespace LucasSums. The function pair computes the two coefficients of M^n in the basis M, I. The definitions of U and V are connected to the specified initial conditions and recurrences by u0, u1, v0, v1, u_rec and v_rec.

| Declaration | Checked conclusion |
| --- | --- |
| first_kind, second_kind | For any bound L there is a valid m greater than both n and L. |
| fibonacci, lucas | Specializations at A = 1. |
| zero_first, zero_second | At A = 0 no positive m works for n = 3 in U or n = 4 in V. |
| families, classical_bound | Classical geometric constructions and the bound 49n for n > 0. The Boolean false selects U, true selects V. |

The sharper bounds and the short-interval theorem are outside this Lean file.

### Independent certificate check

```sh
python3 check_sharp.py
python3 construct.py --test
python3 construct.py --A 1 --kind V --n 34 --count 4
python3 construct.py --A -2 --kind U --n 3 --count 2
```

The first command treats the entire table as untrusted input. It checks the row numbers, strict inequalities away from the two proposed maximizers, and all 26,040 modular identities by matrix powering. It uses direct integer recurrence to exclude all smaller answers at the two equality cases. These tests do not rely on published OEIS values.

The second command also checks 60,000 generated witnesses, the exceptional matrix powers and the OEIS prefixes. The 60, 60 and 79 terms in the three public entry headers are compared by SHA-256 on comma-separated decimal integers without spaces or a trailing newline. The expected output is in test-result.txt. These extra tests are diagnostics.

The last two commands produce individual examples. The construction can skip smaller solutions. The displayed residue of each sum must equal zero.

Optional table regeneration uses C++17 with fast doubling, independently of the Python matrix verifier.

```sh
c++ -O3 -std=c++17 make_table.cpp -o make_table
./make_table > rebuilt.tsv
cmp rebuilt.tsv witnesses.tsv
```

The generator is unnecessary for verifying the certificate. The table records one valid witness for each index and sequence. A checksum manifest is included for transport integrity.

## Sources and status

- Zhi-Wei Sun, [A247937](https://oeis.org/A247937) and [A247940](https://oeis.org/A247940), 27 September 2014. See the comments for the two parameterized statements.
- Derek Orr, [A248032](https://oeis.org/A248032), 29 September 2014. Its definition permits any positive k.
- The A = 0 counterexamples were previously identified by @asieke, as recorded on Left to Solve for [A247937](https://lefttosolve.com/p/oeis-a247937) and [A247940](https://lefttosolve.com/p/oeis-a247940). These pages pertain to the degenerate case.
- This is an AI-assisted research draft for independent review. No claim of priority, acceptance or outside verification is made.
