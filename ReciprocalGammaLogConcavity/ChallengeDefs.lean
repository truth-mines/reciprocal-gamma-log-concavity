module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shared Core Definitions for Reciprocal Gamma Turánians and Log-Concavity

Minimal Mathlib-only definitions referenced by the headline theorems in `Challenge.lean`.
Keep imports and declarations byte-identical with `Challenge.lean`.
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

end ReciprocalGammaLogConcavity
