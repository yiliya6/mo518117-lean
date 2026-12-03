# Odd and even moduli in the [9,4] code of MathOverflow 518117

A Lean 4 formalization of the distance dichotomy for the recurrence in [MathOverflow question 518117, posed by Shahd Yousif](https://mathoverflow.net/questions/518117). The first 20 parities fill a 4-by-5 block row by row.

- **Even modulus:** every seed pair gives a nonzero word of weight 2, so the minimum distance is at most 2.
- **Sufficiently large odd modulus:** there is a seed pair with minimum distance exactly 4. The first seed can always be zero. Odd composite moduli are included.
- **Small exception:** modulo 17, no seed pair attains 4.

The general odd result is `MO518117.eventually_odd_optimal` in [MO518117.lean](MO518117.lean). The proof rewrites parity as a half-circle test, uses a finite-shift Cauchy–Schwarz argument to prove cancellation of complete polynomial exponential sums, and applies Fourier density to show that the resulting orbits hit every nonempty open box in a 19-dimensional torus. It needs no computational search for large moduli and does not give a practical threshold.

The [written proof](PROOF.md), in Chinese, additionally gives an asymptotic count by averaging over both seeds. That count is not part of the Lean theorem. [verify.cpp](verify.cpp) independently checks the original numerical sample.

## Build

Install Lean through elan, then run this from the repository root:

```sh
lake update
lake exe cache get
lake build
```

The toolchain and mathlib revision are pinned. The top-level Lean module reports the axioms for the main results. Checked with Lean 4.23.0; the proofs need only `propext`, `Classical.choice`, and `Quot.sound`.

The proof and this Lean formalization were developed by a ChatGPT agent and are shared by the repository owner. The original question and its author's attribution remain with MathOverflow.
