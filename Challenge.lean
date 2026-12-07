module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp Positive-Parameter Classification for Reciprocal Gamma Turánians and Log-Concavity Half-Line

For a nonzero, nonnegative, log-concave sequence `h : ℕ → ℝ` whose positive support is an interval
of nonnegative integers (`IsAdmissibleSeq h`), define the reciprocal-gamma power series
`F_u(x) = ∑' k : ℕ, h k * x ^ k / Real.Gamma (k + u)` (`reciprocalGammaSeries h u x`) and, for
positive parameters `a, α, β > 0` (putting `b = a + α`, `c = a + β`, `d = a + α + β`), the
reciprocal-gamma Turánian `D_h(x) = F_b(x) F_c(x) - F_a(x) F_d(x)` (`turanian a α β h x`) with
exact degree-`m` Cauchy-product coefficients `[x^m] D_h` (`turanCoeff a α β h m`).

Kalmykov and Karp (*Integral Transforms and Special Functions* 24(11) (2013), 859–872;
`arXiv:1206.4814`) proved the integer-shift inequality (Theorem 2) and conjectured arbitrary
positive shifts and parameter log-concavity on `(0, ∞)` in Conjecture 1. Zongmin Liu
(`doi:10.5281/zenodo.22729164`, 2025) refuted the unrestricted conjecture in the positive-parameter
region, proving failure for unit weights throughout `d < 1` via explicit asymptotics (and via a
nine-term counterexample at `u = 1/10`).

This challenge states the complete sharp classification in the positive-parameter regime `a > 0`:

1. `summable_norm_reciprocalGammaTerm` and `hasSum_turanCoeff`: absolute convergence of `F_u(x)`
   for every admissible `h`, `u > 0`, and `x : ℝ`, and the exact Taylor-series identity
   `HasSum (fun m ↦ turanCoeff a α β h m * x ^ m) (turanian a α β h x)`.
2. `turanian_three_way_equiv`: for all `a, α, β > 0`, the boundary `1 ≤ a + α + β` is equivalent
   both to nonnegativity of all Taylor coefficients `[x^m] D_h` and to nonnegativity of `D_h(x)`
   on `x ≥ 0` across all admissible sequences `h`.
3. `turanCoeff_pos_iff_of_one_le_d` and `turanian_pos_of_one_le_d`: when `1 ≤ a + α + β`, every
   admissible `h` satisfies `[x^m] D_h > 0 ↔ ∃ k ≤ m, 0 < h k * h (m - k)` (and hence `[x^m] D_h = 0`
   off this support by nonnegativity), and `D_h(x) > 0` for every `x > 0`.
4. `turanCoeff_unit_singleSignChange_of_d_lt_one` and `turanian_unit_unique_simple_pos_zero`: when
   `a + α + β < 1` and `h = unitSeq` (`h k = 1`), `[x^m] D` undergoes a single positive-to-negative
   sign change (at most one zero, at the pivot `m₀ > 0`), and `D(x)` has a unique positive real zero
   `x₀ > 0`, which is simple (`deriv D x₀ < 0`).
5. `logConcavity_halfline_iff` and `reciprocalGammaSeries_mulLogConcave_of_one_le`: for `u₀ > 0`,
   `1 ≤ u₀` iff `u ↦ Real.log (F_u(x))` is concave (equivalently, strictly concave) on `[u₀, ∞)`
   for every admissible `h` and `x > 0`; moreover, for `1 ≤ u₀`, multiplicative log-concavity
   `F_{u₁}(x)^(1 - t) * F_{u₂}(x)^t ≤ F_{(1 - t) u₁ + t u₂}(x)` holds for all `x ≥ 0`.
-/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace ReciprocalGammaLogConcavity

/-- An admissible weight sequence: nonnegative, not identically zero, with positive support
forming an interval of nonnegative integers, and log-concave (`h k * h (k + 2) ≤ h (k + 1) ^ 2`). -/
structure IsAdmissibleSeq (h : ℕ → ℝ) : Prop where
  nonneg : ∀ k : ℕ, 0 ≤ h k
  exists_pos : ∃ k : ℕ, 0 < h k
  support_interval : ∀ {i j k : ℕ}, i ≤ j → j ≤ k → 0 < h i → 0 < h k → 0 < h j
  log_concave : ∀ k : ℕ, h k * h (k + 2) ≤ h (k + 1) ^ 2

/-- Constant unit-weight sequence `h k = 1`. -/
def unitSeq : ℕ → ℝ := fun _ ↦ 1

/-- Exact reciprocal-gamma power series `F_u(x) = ∑' k : ℕ, h k * x ^ k / Real.Gamma (k + u)`. -/
noncomputable def reciprocalGammaSeries (h : ℕ → ℝ) (u x : ℝ) : ℝ :=
  ∑' k : ℕ, h k * x ^ k / Real.Gamma ((k : ℝ) + u)

/-- Exact reciprocal-gamma Turánian `D_h(x) = F_{a+α}(x) F_{a+β}(x) - F_a(x) F_{a+α+β}(x)`. -/
noncomputable def turanian (a α β : ℝ) (h : ℕ → ℝ) (x : ℝ) : ℝ :=
  reciprocalGammaSeries h (a + α) x * reciprocalGammaSeries h (a + β) x -
    reciprocalGammaSeries h a x * reciprocalGammaSeries h (a + α + β) x

/-- Exact degree-`m` coefficient `[x^m] D_h` of the Cauchy product defining `turanian a α β h`. -/
noncomputable def turanCoeff (a α β : ℝ) (h : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    h k * h (m - k) *
      ((Real.Gamma ((k : ℝ) + (a + α)) * Real.Gamma (((m - k : ℕ) : ℝ) + (a + β)))⁻¹ -
       (Real.Gamma ((k : ℝ) + a) * Real.Gamma (((m - k : ℕ) : ℝ) + (a + α + β)))⁻¹)

/-- Exact single positive-to-negative sign change of a real sequence: there is a pivot `m₀ > 0`
with `c m > 0` for all `m < m₀`, `c m₀ ≤ 0`, and `c m < 0` for all `m > m₀` (strengthening "one
sign change with zeros omitted" by permitting at most one zero, only at `m₀`). -/
def HasSinglePosToNegSignChange (c : ℕ → ℝ) : Prop :=
  ∃ m₀ : ℕ, 0 < m₀ ∧ (∀ m < m₀, 0 < c m) ∧ c m₀ ≤ 0 ∧ (∀ m > m₀, c m < 0)

section HeadlineTheorems

/-- Absolute summability of the defining series of `reciprocalGammaSeries h u x` for every
admissible sequence `h`, every `u > 0`, and every real `x`. -/
theorem summable_norm_reciprocalGammaTerm {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) {u : ℝ} (hu : 0 < u)
    (x : ℝ) :
    Summable (fun k : ℕ ↦ ‖h k * x ^ k / Real.Gamma ((k : ℝ) + u)‖) := by
  sorry

/-- Exact Cauchy-product Taylor expansion of `turanian a α β h x`:
`HasSum (fun m ↦ turanCoeff a α β h m * x ^ m) (turanian a α β h x)`. -/
theorem hasSum_turanCoeff {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) (x : ℝ) :
    HasSum (fun m : ℕ ↦ turanCoeff a α β h m * x ^ m) (turanian a α β h x) := by
  sorry

/-- **Three-way classification equivalence**: for all `a, α, β > 0` with `d = a + α + β`,
`1 ≤ d` is equivalent to universal coefficient nonnegativity across admissible sequences `h`,
and also to universal function nonnegativity on `x ≥ 0` across admissible sequences `h`. -/
theorem turanian_three_way_equiv {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    (1 ≤ a + α + β ↔ ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ m : ℕ, 0 ≤ turanCoeff a α β h m) ∧
    ((∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ m : ℕ, 0 ≤ turanCoeff a α β h m) ↔
      (∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 ≤ x → 0 ≤ turanian a α β h x)) := by
  sorry

/-- **Exact strict-positivity support criterion for `d ≥ 1`**: for `a, α, β > 0` with
`1 ≤ a + α + β` and any admissible sequence `h`, `[x^m] D_h > 0` if and only if
`h k * h (m - k) > 0` for some `k ≤ m` (and `[x^m] D_h = 0` otherwise). -/
theorem turanCoeff_pos_iff_of_one_le_d {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hd : 1 ≤ a + α + β) {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) (m : ℕ) :
    0 < turanCoeff a α β h m ↔ ∃ k ≤ m, 0 < h k * h (m - k) := by
  sorry

/-- **Strict function positivity for `d ≥ 1`**: for `a, α, β > 0` with `1 ≤ a + α + β`, every
admissible sequence `h`, and every `x > 0`, `D_h(x) > 0`. -/
theorem turanian_pos_of_one_le_d {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hd : 1 ≤ a + α + β) {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) {x : ℝ} (hx : 0 < x) :
    0 < turanian a α β h x := by
  sorry

/-- **Subcritical (`d < 1`) unit-weight single sign change**: for `a, α, β > 0` with
`a + α + β < 1` and unit weights `h = unitSeq`, the Taylor coefficients `[x^m] D` satisfy
`HasSinglePosToNegSignChange`. -/
theorem turanCoeff_unit_singleSignChange_of_d_lt_one {a α β : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hβ : 0 < β) (hd : a + α + β < 1) :
    HasSinglePosToNegSignChange (turanCoeff a α β unitSeq) := by
  sorry

/-- **Subcritical (`d < 1`) unit-weight unique simple positive zero**: for `a, α, β > 0` with
`a + α + β < 1` and unit weights `h = unitSeq`, `D(x)` has a unique positive real zero `x₀ > 0`,
which is simple (`deriv D x₀ < 0`). -/
theorem turanian_unit_unique_simple_pos_zero {a α β : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hβ : 0 < β) (hd : a + α + β < 1) :
    (∃! x₀ : ℝ, 0 < x₀ ∧ turanian a α β unitSeq x₀ = 0) ∧
      ∀ x₀ : ℝ, 0 < x₀ → turanian a α β unitSeq x₀ = 0 →
        deriv (turanian a α β unitSeq) x₀ < 0 := by
  sorry

/-- **Sharp log-concavity half-line `u₀ ≥ 1`**: for `u₀ > 0`, `1 ≤ u₀` if and only if
`u ↦ Real.log (F_u(x))` is concave on `[u₀, ∞)` for every admissible `h` and every `x > 0`
(equivalently, strictly concave on `[u₀, ∞)`). -/
theorem logConcavity_halfline_iff {u₀ : ℝ} (hu₀ : 0 < u₀) :
    (1 ≤ u₀ ↔
      ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 < x →
        ConcaveOn ℝ (Set.Ici u₀) (fun u ↦ Real.log (reciprocalGammaSeries h u x))) ∧
    (1 ≤ u₀ ↔
      ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 < x →
        StrictConcaveOn ℝ (Set.Ici u₀) (fun u ↦ Real.log (reciprocalGammaSeries h u x))) := by
  sorry

/-- **Multiplicative log-concavity on `[u₀, ∞)` for `u₀ ≥ 1` and all `x ≥ 0`**:
`F_{u₁}(x)^(1 - t) * F_{u₂}(x)^t ≤ F_{(1 - t) u₁ + t u₂}(x)` for every admissible `h`, every
`x ≥ 0` (including `x = 0` even when `h 0 = 0`), every `u₁, u₂ ≥ u₀`, and every `t ∈ [0, 1]`. -/
theorem reciprocalGammaSeries_mulLogConcave_of_one_le {u₀ : ℝ} (hu₀ : 1 ≤ u₀)
    {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) {x : ℝ} (hx : 0 ≤ x)
    {u₁ u₂ t : ℝ} (hu₁ : u₀ ≤ u₁) (hu₂ : u₀ ≤ u₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    reciprocalGammaSeries h u₁ x ^ (1 - t) * reciprocalGammaSeries h u₂ x ^ t ≤
      reciprocalGammaSeries h ((1 - t) * u₁ + t * u₂) x := by
  sorry

end HeadlineTheorems

end ReciprocalGammaLogConcavity
