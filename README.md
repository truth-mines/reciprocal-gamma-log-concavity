# Sharp Positive-Parameter Classification for Reciprocal Gamma Turánians and Log-Concavity Half-Line (Lean 4)

A standalone Lean 4.35.0 formalization over Mathlib establishing the sharp positive-parameter
($a > 0$) classification of reciprocal-gamma Turánians, the exact coefficient-positivity support
criterion, the subcritical ($d < 1$) single sign-change and unique simple positive zero theorem for
unit weights, and the sharp parameter log-concavity half-line $u_0 \ge 1$.

For an *admissible* weight sequence $h = (h_k)_{k \ge 0}$ (`IsAdmissibleSeq h`: nonnegative, not
identically zero, log-concave $h_k h_{k+2} \le h_{k+1}^2$, and interval positive support), define
the reciprocal-gamma power series
$$
F_u(x) = \sum_{k=0}^{\infty} \frac{h_k x^k}{\Gamma(k + u)}
$$
(`reciprocalGammaSeries h u x`), and for positive parameters $a, \alpha, \beta > 0$ with
$b = a + \alpha$, $c = a + \beta$, $d = a + \alpha + \beta$, define the Turánian
$$
D_h(x) = F_b(x) F_c(x) - F_a(x) F_d(x)
$$
(`turanian a α β h x`) with degree-$m$ Cauchy-product coefficients $[x^m] D_h$
(`turanCoeff a α β h m`).

## Mathematical background and attribution

- **Kalmykov and Karp** (*Integral Transforms and Special Functions* 24(11) (2013), 859–872;
  `arXiv:1206.4814`) proved the integer-shift inequality (Theorem 2) and conjectured arbitrary
  positive shifts and parameter log-concavity on $(0, \infty)$ in Conjecture 1.
- **Zongmin Liu** (`doi:10.5281/zenodo.22729164`, 2025) refuted the unrestricted conjecture in the
  positive-parameter regime, constructing a nine-term counterexample at $u = 1/10$ and proving via
  explicit leading asymptotics that for unit weights $h_k = 1$, both $[x^m] D$ and $D(x)$ are
  eventually negative throughout $d < 1$.
- **Contribution of this formalization:** establishes the matching sufficiency theorem across the
  entire closed region $d \ge 1$ (including the mixed sign-changing region $0 < a < 1 \le d$),
  combines it with a self-contained real-analytic proof of the $d < 1$ failure into a sharp
  three-way classification equivalence at $d = 1$, determines the exact coefficient-positivity
  support criterion for $d \ge 1$, proves the exact single positive-to-negative coefficient sign
  change and unique simple positive real zero of $D(x)$ for unit weights when $d < 1$, and
  identifies the sharp log-concavity half-line $u_0 \ge 1$.

### Scope boundaries and limitations

1. **Positive-parameter regime ($a > 0$):** Kalmykov and Karp's originally printed coefficient
   clause also permitted negative base parameters $\mu \in [-1, 0]$ (addressed separately by an
   independent negative-base counterexample formalization in
   [`the-omega-institute/trureturing`](https://github.com/the-omega-institute/trureturing)). This
   formalization classifies strictly positive parameters $a, \alpha, \beta > 0$.
2. **Subcritical asymptotics vs. sign consequences:** For $d < 1$, Liu's exact leading-constant
   asymptotic formulas $[x^m] D \sim (\Gamma(d - 1)\Gamma(m + a + 1))^{-1}$ and
   $D(x) \sim e^x x^{-a} / \Gamma(d - 1)$ and nine-term $u = 1/10$ example are not separately
   formalized; their sign consequences (eventual negativity of $[x^m] D$ and $D(x)$ and failure of
   log-concavity below $u_0 = 1$) are proved directly from the exact triangle-integral
   representation.
3. **Unit weights in the $d < 1$ sign-change / zero theorems:** Single coefficient sign change and
   uniqueness of the positive zero are stated for `unitSeq` ($h_k = 1$), since truncating unit
   weights after a negative coefficient can produce two coefficient sign changes.

## Headline theorems (`Challenge.lean`)

All nine headline theorems are listed in `comparator.json` and checked against `Solution.lean` by
Palomar Comparator:

| Theorem | Statement |
| :--- | :--- |
| `ReciprocalGammaLogConcavity.summable_norm_reciprocalGammaTerm` | Absolute convergence of `F_u(x)` for every admissible `h`, `u > 0`, and `x ∈ ℝ`. |
| `ReciprocalGammaLogConcavity.hasSum_turanCoeff` | Exact Taylor / Cauchy-product identity `HasSum (fun m ↦ turanCoeff a α β h m * x ^ m) (turanian a α β h x)`. |
| `ReciprocalGammaLogConcavity.turanian_three_way_equiv` | **Three-way classification:** for `a, α, β > 0`, `1 ≤ d ↔ (∀ h, ∀ m, 0 ≤ [x^m] D_h) ↔ (∀ h, ∀ x ≥ 0, 0 ≤ D_h(x))`. |
| `ReciprocalGammaLogConcavity.turanCoeff_pos_iff_of_one_le_d` | **Exact support criterion (`d ≥ 1`):** `0 < [x^m] D_h ↔ ∃ k ≤ m, 0 < h k * h (m - k)` (and `[x^m] D_h = 0` otherwise). |
| `ReciprocalGammaLogConcavity.turanian_pos_of_one_le_d` | **Strict positivity (`d ≥ 1`):** `0 < D_h(x)` for all admissible `h` and `x > 0`. |
| `ReciprocalGammaLogConcavity.turanCoeff_unit_singleSignChange_of_d_lt_one` | **Subcritical sign change (`d < 1`, unit weights):** `HasSinglePosToNegSignChange (turanCoeff a α β unitSeq)`. |
| `ReciprocalGammaLogConcavity.turanian_unit_unique_simple_pos_zero` | **Subcritical unique simple zero (`d < 1`, unit weights):** unique `x₀ > 0` with `D(x₀) = 0`, and `deriv D x₀ < 0`. |
| `ReciprocalGammaLogConcavity.logConcavity_halfline_iff` | **Sharp log-concavity half-line:** for `u₀ > 0`, `1 ≤ u₀` iff `u ↦ log F_u(x)` is concave (equiv. strictly concave) on `[u₀, ∞)` for all admissible `h` and `x > 0`. |
| `ReciprocalGammaLogConcavity.reciprocalGammaSeries_mulLogConcave_of_one_le` | **Multiplicative log-concavity (`u₀ ≥ 1`, all `x ≥ 0`):** `F_{u₁}(x)^(1 - t) * F_{u₂}(x)^t ≤ F_{(1 - t) u₁ + t u₂}(x)` (including `x = 0` even when `h 0 = 0`). |

## Lean proof architecture

The Lean proof in `ReciprocalGammaLogConcavity/` proceeds purely by real analysis (without complex
analytic continuation):

- `Challenge.lean` — self-contained challenge statements (`sorry`-stubbed for Palomar Comparator).
- `ReciprocalGammaLogConcavity/ChallengeDefs.lean` — shared core definitions (`IsAdmissibleSeq`,
  `unitSeq`, `reciprocalGammaSeries`, `turanian`, `turanCoeff`, `HasSinglePosToNegSignChange`),
  byte-identical with `Challenge.lean`.
- `ReciprocalGammaLogConcavity/Defs.lean` — proof-internal triangle kernels (`triangleKernel`,
  `diffKernel`) and Gamma utilities, including strict log-convexity of `Real.Gamma` on `(0, ∞)`
  (`strictConvexOn_log_Gamma`), `Gamma_mul_lt_Gamma_mul`, `div_Gamma_add_one_eq_inv_Gamma`, and
  `Gamma_add_nat_ge_factorial`.
- `ReciprocalGammaLogConcavity/Series.lean` — exponential growth bound for admissible sequences,
  absolute summability (`summable_norm_reciprocalGammaTerm`), exact Cauchy-product expansion
  (`hasSum_turanCoeff`), positivity on `x > 0`, and parameter continuity on `(0, ∞)` via the
  Weierstrass M-test (`continuousOn_reciprocalGammaSeries_param`).
- `ReciprocalGammaLogConcavity/TriangleIntegral.lean` — purely real proof of the triangle-integral
  representation (**Equation (1)**) `m! * [x^m] D = ∫ z in Ioo 1 2, (2 - z)^m * L(z)` and
  `D(x) = ∫ z in Ioo 1 2, exp ((2 - z) * x) * L(z)` for all `a, α, β > 0`, using Mathlib's
  `Complex.betaIntegral_eq_Gamma_mul_div` (specialized to reals), 2D Fubini on `(0, 1)²`, bounded
  open-interval FTC with one-sided limits, two 1D real integration-by-parts identities, and
  induction on the degree `m`.
- `ReciprocalGammaLogConcavity/BetaComparison.lean` — folds `triangleKernel` onto `(1 - 1/z, 1/2)`,
  proves strict monotonicity of the outer-to-inner hyperbolic density ratio algebraically without
  calculus (`strictMonoOn_coshSum_ratio`), proves continuity and strict antitonicity of
  `R(z) = |K_{a,d}(z)| / |K_{b,c}(z)|` on `(1, 2)`, proves strict positivity of all unit-weight
  moments for `d ≥ 1` across all regimes including the sign-changing mixed case `a < 1 < d`, and
  extends to general admissible `h` via Abel layer-cake decomposition (`turanCoeff_eq_layerCake`),
  yielding `turanCoeff_pos_iff_of_one_le_d` and `turanian_pos_of_one_le_d`.
- `ReciprocalGammaLogConcavity/SubcriticalAndLogConcavity.lean` — proves small-`s` domination
  `L(1 + s) ≤ -c₀ s^(a - 1)` near `0⁺` (`diffKernel_neg_near_one`), eventual negativity of `[x^m] D`
  and `D(x)` for `d < 1`, the three-way equivalence (`turanian_three_way_equiv`), the unique
  interior crossing of `L`, `turanCoeff_unit_singleSignChange_of_d_lt_one`, parametric
  differentiation under the integral sign for `turanian_unit_unique_simple_pos_zero`, dyadic
  midpoint-to-concavity upgrading for `reciprocalGammaSeries_strictLogConcave_of_one_le` and
  `reciprocalGammaSeries_mulLogConcave_of_one_le`, failure below `u₀ = 1`, and
  `logConcavity_halfline_iff`.
- `ReciprocalGammaLogConcavity.lean` / `Solution.lean` — umbrella library and Palomar solution
  module.

## Prior-art search and priority status

Prior-art searches on 2026-12-04 across 10 public venues (upstream PRs/issues, GitHub issues,
GitHub repositories, GitHub code, Palomar Registry, `lefttosolve`, arXiv, OpenAlex, Hexagon Math,
and Zenodo) and a live Palomar Registry check on 2026-12-07 retrieved Kalmykov and Karp (2013;
`arXiv:1206.4814`), Zongmin Liu (2025; `doi:10.5281/zenodo.22729164`), Zakaria Derbazi (2026;
`arXiv:2607.02511`), and the independent negative-base counterexample formalization in
`the-omega-institute/trureturing`, with no prior proof or formalization located for the matching
`d ≥ 1` sufficiency theorem (including `0 < a < 1 ≤ d`), the exact coefficient support criterion,
the `d < 1` single sign-change and unique simple positive zero theorem, or the sharp `u₀ ≥ 1`
log-concavity half-line. Because MathSciNet, zbMATH, Google Scholar, and paywalled or unindexed
journals were not exhaustively searched, mathematical priority outside the searched venues is
unknown. Prior-art searches and citation checks are separate external checks and are not verified
by Lean's kernel.

## Building and verification

Requires Lean `v4.35.0` (see `lean-toolchain`):

```bash
lake build Challenge Solution
```

Lean's kernel (`v4.35.0`) and Palomar Comparator verify the formal Lean proofs in `Solution.lean`
and `ReciprocalGammaLogConcavity/` against the nine theorem types in `Challenge.lean`. All formal
proofs use only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry` outside `Challenge.lean` and zero `native_decide`.

## References

- S. I. Kalmykov and D. B. Karp, *Log-concavity for series in reciprocal gamma functions and
  applications*, Integral Transforms and Special Functions 24(11) (2013), 859–872,
  [DOI:10.1080/10652469.2013.764874](https://doi.org/10.1080/10652469.2013.764874)
  ([arXiv:1206.4814](https://arxiv.org/abs/1206.4814)).
- Z. Liu, *FAILURE OF PARAMETER LOG-CONCAVITY FOR RECIPROCAL GAMMA SERIES*, Zenodo (2025),
  [DOI:10.5281/zenodo.22729164](https://doi.org/10.5281/zenodo.22729164).
- Z. Derbazi, *A Probabilistic Sign Rule for Quotients of Positive Series and Integral Transforms*,
  [arXiv:2607.02511](https://arxiv.org/abs/2607.02511) (2026).

## License

MIT License (see `LICENSE`).
