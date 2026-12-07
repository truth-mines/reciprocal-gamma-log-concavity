module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ReciprocalGammaLogConcavity.ChallengeDefs

/-!
# Proof-Internal Kernels and Gamma Function Utilities

This module defines the triangle integral kernels used in the real-analytic proof and proves basic
Gamma utilities over `ReciprocalGammaLogConcavity.ChallengeDefs`:

* `isAdmissibleSeq_unitSeq`: admissibility of `unitSeq`;
* `triangleKernel u v z` and `diffKernel a α β z`: the triangle integral kernels
  `K_{u,v}(z) = (Γ(u-1) Γ(v-1))⁻¹ ∫_{z-1}^1 t^(u-2) (z-t)^(v-2) dt` and
  `L(z) = K_{b,c}(z) - K_{a,d}(z)`;
* `strictConvexOn_log_Gamma`: strict log-convexity of `Real.Gamma` on `(0, ∞)`;
* `Gamma_mul_lt_Gamma_mul`, `turanCoeff_unit_zero_pos`, `Gamma_neg_of_Ioo_neg_one_zero`,
  `div_Gamma_add_one_eq_inv_Gamma`, and `Gamma_add_nat_ge_factorial`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set

@[expose] public section

namespace ReciprocalGammaLogConcavity

lemma isAdmissibleSeq_unitSeq : IsAdmissibleSeq unitSeq where
  nonneg _ := zero_le_one
  exists_pos := ⟨0, zero_lt_one⟩
  support_interval _ _ _ _ := zero_lt_one
  log_concave _ := by simp [unitSeq]

/-- Triangle kernel `K_{u,v}(z) = (Γ(u-1) Γ(v-1))⁻¹ ∫_{z-1}^1 t^(u-2) (z-t)^(v-2) dt` on `z ∈ (1, 2)`.
Note that in Lean `Real.Gamma 0 = 0` and `0⁻¹ = 0`, matching the convention `1/Γ(0) = 0`. -/
noncomputable def triangleKernel (u v z : ℝ) : ℝ :=
  (Real.Gamma (u - 1) * Real.Gamma (v - 1))⁻¹ *
    ∫ t in Set.Ioo (z - 1) 1, t ^ (u - 2) * (z - t) ^ (v - 2)

/-- Difference kernel `L(z) = K_{a+α, a+β}(z) - K_{a, a+α+β}(z)` on `z ∈ (1, 2)`. -/
noncomputable def diffKernel (a α β z : ℝ) : ℝ :=
  triangleKernel (a + α) (a + β) z - triangleKernel a (a + α + β) z

/-! ### Gamma function utilities -/

/-- Strict log-convexity of `Real.Gamma` on `(0, ∞)`, proved from `Real.convexOn_log_Gamma`,
`Real.Gamma_add_one`, and `strictConcaveOn_log_Ioi`. -/
theorem strictConvexOn_log_Gamma : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (Real.log ∘ Real.Gamma) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy p q hp hq hpq
  have hx1 : x + 1 ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at *; linarith
  have hy1 : y + 1 ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at *; linarith
  have hz_pos : 0 < p * x + q * y := by
    simp only [Set.mem_Ioi] at hx hy
    nlinarith
  have hconv := Real.convexOn_log_Gamma.2 hx1 hy1 (le_of_lt hp) (le_of_lt hq) hpq
  simp only [Function.comp_apply, smul_eq_mul] at hconv ⊢
  have hsum : p * (x + 1) + q * (y + 1) = (p * x + q * y) + 1 := by
    calc p * (x + 1) + q * (y + 1) = p * x + q * y + (p + q) := by ring
      _ = (p * x + q * y) + 1 := by rw [hpq]
  rw [hsum] at hconv
  have hlog_add : ∀ w : ℝ, 0 < w → Real.log (Real.Gamma (w + 1)) = Real.log w + Real.log (Real.Gamma w) := by
    intro w hw
    rw [Real.Gamma_add_one (ne_of_gt hw), Real.log_mul (ne_of_gt hw) (ne_of_gt (Real.Gamma_pos_of_pos hw))]
  rw [hlog_add (p * x + q * y) hz_pos, hlog_add x hx, hlog_add y hy] at hconv
  have hlog_strict := strictConcaveOn_log_Ioi.2 hx hy hxy hp hq hpq
  simp only [smul_eq_mul] at hlog_strict
  linarith

/-- Strict Turán inequality for `Real.Gamma`: for `a, α, β > 0`,
`Γ(a + α) Γ(a + β) < Γ(a) Γ(a + α + β)`. -/
theorem Gamma_mul_lt_Gamma_mul {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    Real.Gamma (a + α) * Real.Gamma (a + β) < Real.Gamma a * Real.Gamma (a + α + β) := by
  have hd_pos : 0 < a + α + β := by linarith
  have hb_pos : 0 < a + α := by linarith
  have hc_pos : 0 < a + β := by linarith
  have hab_pos : 0 < α + β := by linarith
  let t : ℝ := α / (α + β)
  have ht_pos : 0 < t := div_pos hα hab_pos
  have h1mt_pos : 0 < 1 - t := by
    have : 1 - t = β / (α + β) := by
      dsimp only [t]
      field_simp
      ring
    rw [this]
    exact div_pos hβ hab_pos
  have had_ne : a ≠ a + α + β := by linarith
  have hb_eq : (1 - t) * a + t * (a + α + β) = a + α := by
    dsimp only [t]
    field_simp
    ring
  have hc_eq : t * a + (1 - t) * (a + α + β) = a + β := by
    dsimp only [t]
    field_simp
    ring
  have h1 := strictConvexOn_log_Gamma.2 ha hd_pos had_ne h1mt_pos ht_pos (by ring)
  have h2 := strictConvexOn_log_Gamma.2 ha hd_pos had_ne ht_pos h1mt_pos (by ring)
  simp only [Function.comp_apply, smul_eq_mul, hb_eq, hc_eq] at h1 h2
  have hsum : Real.log (Real.Gamma (a + α)) + Real.log (Real.Gamma (a + β)) <
      Real.log (Real.Gamma a) + Real.log (Real.Gamma (a + α + β)) := by linarith
  rw [← Real.log_mul (ne_of_gt (Real.Gamma_pos_of_pos hb_pos)) (ne_of_gt (Real.Gamma_pos_of_pos hc_pos)),
    ← Real.log_mul (ne_of_gt (Real.Gamma_pos_of_pos ha)) (ne_of_gt (Real.Gamma_pos_of_pos hd_pos))] at hsum
  exact (Real.log_lt_log_iff
    (mul_pos (Real.Gamma_pos_of_pos hb_pos) (Real.Gamma_pos_of_pos hc_pos))
    (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hd_pos))).mp hsum

/-- Unit-weight degree-0 Turánian coefficient is strictly positive for all `a, α, β > 0`. -/
lemma turanCoeff_unit_zero_pos {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    0 < turanCoeff a α β unitSeq 0 := by
  simp only [turanCoeff, Finset.range_one, Finset.sum_singleton, unitSeq, Nat.sub_zero,
    Nat.cast_zero, zero_add, mul_one, one_mul]
  have hlt := Gamma_mul_lt_Gamma_mul ha hα hβ
  have hbc : 0 < Real.Gamma (a + α) * Real.Gamma (a + β) :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hinv := inv_strictAnti₀ hbc hlt
  linarith

/-- On `(-1, 0)`, `Real.Gamma x < 0`. -/
lemma Gamma_neg_of_Ioo_neg_one_zero {x : ℝ} (hx1 : -1 < x) (hx2 : x < 0) :
    Real.Gamma x < 0 := by
  have hpos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [Real.Gamma_add_one (ne_of_lt hx2)] at hpos
  nlinarith

/-- Universal reciprocal-gamma shift identity `x / Γ(x + 1) = (Γ(x))⁻¹` valid for ALL `x > -1`,
including the pole `x = 0` where both sides equal `0`. -/
lemma div_Gamma_add_one_eq_inv_Gamma {x : ℝ} (hx : -1 < x) :
    x / Real.Gamma (x + 1) = (Real.Gamma x)⁻¹ := by
  by_cases h0 : x = 0
  · subst h0; simp [Real.Gamma_zero]
  · have hpos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
    rw [Real.Gamma_add_one h0] at hpos ⊢
    have hGx : Real.Gamma x ≠ 0 := by
      intro h
      rw [h, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    field_simp [h0, hGx]

/-- Factorial lower bound: for `u > 0` and all `k : ℕ`, `k! * Γ(1 + u) ≤ Γ(k + 1 + u)`. -/
lemma Gamma_add_nat_ge_factorial {u : ℝ} (hu : 0 < u) :
    ∀ k : ℕ, (k.factorial : ℝ) * Real.Gamma (1 + u) ≤ Real.Gamma ((k : ℝ) + 1 + u) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) + 1 + u = ((k : ℝ) + 1 + u) + 1 := by push_cast; ring
    rw [hstep, Real.Gamma_add_one (by positivity)]
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 + u := by push_cast; linarith
    have hG_pos : 0 < Real.Gamma ((k : ℝ) + 1 + u) := Real.Gamma_pos_of_pos (by positivity)
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, mul_assoc]
    calc ((k + 1 : ℕ) : ℝ) * ((k.factorial : ℝ) * Real.Gamma (1 + u))
        ≤ ((k + 1 : ℕ) : ℝ) * Real.Gamma ((k : ℝ) + 1 + u) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ ((k : ℝ) + 1 + u) * Real.Gamma ((k : ℝ) + 1 + u) :=
          mul_le_mul_of_nonneg_right hk1_le (le_of_lt hG_pos)

end ReciprocalGammaLogConcavity
