module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import ReciprocalGammaLogConcavity.BetaComparison

/-!
# Subcritical `d < 1` Refutation, Single Sign Change, Unique Simple Zero, and Sharp Half-Line

This module completes the sharp positive-parameter classification:

* **Subcritical `d < 1` domination** (`diffKernel_neg_near_one`): for unit weights and
  `0 < a < b, c < d < 1`, `L(1 + s) ≤ -c₀ s^(a - 1) < 0` for all sufficiently small `s > 0`;
* **Eventual negativity** (`eventually_turanCoeff_unit_neg_of_d_lt_one`,
  `eventually_turanian_unit_neg_of_d_lt_one`): `[x^m] D < 0` for all sufficiently large `m`, and
  `D(x) < 0` for all sufficiently large `x > 0` (confirming Liu's `d < 1` refutation);
* **3-way equivalence** (`turanian_three_way_equiv`):
  `d ≥ 1 ↔ (∀ admissible h, ∀ m, [x^m] D_h ≥ 0) ↔ (∀ admissible h, ∀ x ≥ 0, D_h(x) ≥ 0)`;
* **Unique crossing, single sign change, and unique simple positive zero for `d < 1`**
  (`exists_diffKernel_crossing`, `turanCoeff_unit_singleSignChange_of_d_lt_one`,
  `turanian_unit_unique_simple_pos_zero`): `[x^m] D` has a single sign change from positive to
  negative (at most one zero, at the pivot `m₀ > 0`), and `D(x)` has a unique positive real zero
  `x₀ > 0`, which is simple (`deriv D x₀ < 0`);
* **Sharp log-concavity half-line `u₀ ≥ 1`** (`reciprocalGammaSeries_strictLogConcave_of_one_le`,
  `reciprocalGammaSeries_mulLogConcave_of_one_le`, `not_logConcave_of_lt_one`,
  `logConcavity_halfline_iff`): for `u₀ > 0`, `u₀ ≥ 1` iff `u ↦ Real.log (F_u(x))` is concave
  (equivalently, strictly concave) on `[u₀, ∞)` for every admissible `h` and `x > 0`; moreover, for
  `u₀ ≥ 1`, multiplicative log-concavity holds on `[u₀, ∞)` for every admissible `h` and `x ≥ 0`
  (including `x = 0` even when `h 0 = 0`).
-/

open scoped BigOperators
open MeasureTheory Filter Set Topology

set_option autoImplicit false

@[expose] public section

namespace ReciprocalGammaLogConcavity

/-! ### Small-`s` domination and eventual negativity for `d < 1` (unit weights) -/

/-- Lower bound on `K_{a, d}(1 + s)` for `0 < a, d < 1` and `s ∈ (0, 1)`. -/
private lemma triangleKernel_lower_bound {u v s : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (-(Real.Gamma u * Real.Gamma (v - 1)))⁻¹ * (s ^ (u - 1) - 1) ≤ triangleKernel u v (1 + s) := by
  have hGu_neg : Real.Gamma (u - 1) < 0 := Gamma_neg_of_Ioo_neg_one_zero (by linarith) (by linarith)
  have hGv_neg : Real.Gamma (v - 1) < 0 := Gamma_neg_of_Ioo_neg_one_zero (by linarith) (by linarith)
  have hGprod_pos : 0 < Real.Gamma (u - 1) * Real.Gamma (v - 1) := mul_pos_of_neg_of_neg hGu_neg hGv_neg
  have hGu : Real.Gamma u = (u - 1) * Real.Gamma (u - 1) := by
    have := Real.Gamma_add_one (by linarith : u - 1 ≠ 0)
    simpa [sub_add_cancel] using this
  unfold triangleKernel
  rw [add_sub_cancel_left]
  -- On `t ∈ (s, 1)`, `0 < 1 + s - t < 1` and `v - 2 < 0`, so `1 ≤ (1 + s - t)^(v - 2)`.
  have hcont1 : ContinuousOn (fun t : ℝ ↦ t ^ (u - 2)) (Set.Icc s 1) := by
    intro t ht
    exact (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (ne_of_gt (lt_of_lt_of_le hs.1 ht.1)))).continuousWithinAt
  have hcont2 : ContinuousOn (fun t : ℝ ↦ t ^ (u - 2) * (1 + s - t) ^ (v - 2)) (Set.Icc s 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hs.1 ht.1
    have h1mst_pos : 0 < 1 + s - t := by linarith [hs.1, ht.2]
    exact ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt ht_pos))).mul
      (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
        (Or.inl (ne_of_gt h1mst_pos)))).continuousWithinAt
  have hint_le : (∫ t in Set.Ioo s 1, t ^ (u - 2)) ≤
      ∫ t in Set.Ioo s 1, t ^ (u - 2) * (1 + s - t) ^ (v - 2) := by
    refine setIntegral_mono_on (hcont1.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hcont2.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun t ht ↦ ?_
    have h1mst_pos : 0 < 1 + s - t := by linarith [hs.1, ht.2]
    have h1mst_le1 : 1 + s - t ≤ 1 := by linarith [ht.1]
    have hge1 : (1 : ℝ) ≤ (1 + s - t) ^ (v - 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1mst_pos h1mst_le1 (by linarith)
    calc t ^ (u - 2) = t ^ (u - 2) * 1 := (mul_one _).symm
      _ ≤ t ^ (u - 2) * (1 + s - t) ^ (v - 2) :=
          mul_le_mul_of_nonneg_left hge1 (Real.rpow_nonneg (le_of_lt (lt_trans hs.1 ht.1)) _)
  have hint_eval : (∫ t in Set.Ioo s 1, t ^ (u - 2)) = (s ^ (u - 1) - 1) / (1 - u) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hs.2)]
    have hnot : (0 : ℝ) ∉ Set.uIcc s 1 := by
      rw [Set.uIcc_of_le (le_of_lt hs.2)]
      rintro ⟨h1, _⟩; linarith [hs.1]
    rw [integral_rpow (Or.inr ⟨by linarith, hnot⟩)]
    have harg : u - 2 + 1 = u - 1 := by ring
    rw [harg, Real.one_rpow]
    have : 1 - u = -(u - 1) := by ring
    rw [this, div_neg]; ring
  have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt hGprod_pos))
  rw [hint_eval] at hmul
  have hpref : (Real.Gamma (u - 1) * Real.Gamma (v - 1))⁻¹ * ((s ^ (u - 1) - 1) / (1 - u)) =
      (-(Real.Gamma u * Real.Gamma (v - 1)))⁻¹ * (s ^ (u - 1) - 1) := by
    have hne1 : 1 - u ≠ 0 := by linarith
    have hneG : Real.Gamma (u - 1) * Real.Gamma (v - 1) ≠ 0 := ne_of_gt hGprod_pos
    have hEq : -(Real.Gamma u * Real.Gamma (v - 1)) = (1 - u) * (Real.Gamma (u - 1) * Real.Gamma (v - 1)) := by
      rw [hGu]; ring
    rw [hEq, mul_inv]
    field_simp [hne1, hneG]
  rwa [hpref] at hmul

/-- Upper bound on `K_{u, v}(1 + s)` for `0 < u, v < 1` and `s ∈ (0, 1)`. -/
private lemma triangleKernel_upper_bound {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      triangleKernel u v (1 + s) ≤ C₁ * s ^ (u - 1) + C₂ * s ^ (v - 1) := by
  have hGu_neg : Real.Gamma (u - 1) < 0 := Gamma_neg_of_Ioo_neg_one_zero (by linarith) (by linarith)
  have hGv_neg : Real.Gamma (v - 1) < 0 := Gamma_neg_of_Ioo_neg_one_zero (by linarith) (by linarith)
  have hGprod_pos : 0 < Real.Gamma (u - 1) * Real.Gamma (v - 1) := mul_pos_of_neg_of_neg hGu_neg hGv_neg
  let Ginv : ℝ := (Real.Gamma (u - 1) * Real.Gamma (v - 1))⁻¹
  have hGinv_pos : 0 < Ginv := inv_pos.mpr hGprod_pos
  let C₁ : ℝ := Ginv * ((2 : ℝ) ^ (2 - v) / (1 - u))
  let C₂ : ℝ := Ginv * ((2 : ℝ) ^ (2 - u) / (1 - v))
  refine ⟨C₁, by dsimp only [C₁]; positivity, C₂, by dsimp only [C₂]; positivity, fun s hs ↦ ?_⟩
  unfold triangleKernel
  rw [add_sub_cancel_left]
  let m : ℝ := (1 + s) / 2
  have hsm : s < m := by dsimp only [m]; linarith [hs.2]
  have hm1 : m < 1 := by dsimp only [m]; linarith [hs.2]
  have hm_ge : (1 / 2 : ℝ) ≤ m := by dsimp only [m]; linarith [hs.1]
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (u - 2) * (1 + s - t) ^ (v - 2)) (Set.Icc s 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hs.1 ht.1
    have h1mst_pos : 0 < 1 + s - t := by linarith [hs.1, ht.2]
    exact ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt ht_pos))).mul
      (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
        (Or.inl (ne_of_gt h1mst_pos)))).continuousWithinAt
  have hsplit : (∫ t in Set.Ioo s 1, t ^ (u - 2) * (1 + s - t) ^ (v - 2)) =
      (∫ t in Set.Ioo s m, t ^ (u - 2) * (1 + s - t) ^ (v - 2)) +
      (∫ t in Set.Ioo m 1, t ^ (u - 2) * (1 + s - t) ^ (v - 2)) := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (u - 2) * (1 + s - t) ^ (v - 2)) volume s m :=
      (hcont.mono (Set.Icc_subset_Icc_right (le_of_lt hm1))).intervalIntegrable_of_Icc (le_of_lt hsm)
    have h2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (u - 2) * (1 + s - t) ^ (v - 2)) volume m 1 :=
      (hcont.mono (Set.Icc_subset_Icc_left (le_of_lt hsm))).intervalIntegrable_of_Icc (le_of_lt hm1)
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hs.2),
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_of_le (le_of_lt hsm),
      intervalIntegral.integral_of_le (le_of_lt hm1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hpow_int : ∀ {w : ℝ}, 0 < w → w < 1 →
      (∫ t in Set.Ioo s m, t ^ (w - 2)) ≤ s ^ (w - 1) / (1 - w) := by
    intro w hw0 hw1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hsm)]
    have hnot : (0 : ℝ) ∉ Set.uIcc s m := by
      rw [Set.uIcc_of_le (le_of_lt hsm)]
      rintro ⟨h1, _⟩; linarith [hs.1]
    rw [integral_rpow (Or.inr ⟨by linarith, hnot⟩)]
    have harg : w - 2 + 1 = w - 1 := by ring
    rw [harg]
    have hm_pos : 0 < m ^ (w - 1) := Real.rpow_pos_of_pos (by linarith) _
    have hdiv : (m ^ (w - 1) - s ^ (w - 1)) / (w - 1) = (s ^ (w - 1) - m ^ (w - 1)) / (1 - w) := by
      have : w - 1 = -(1 - w) := by ring
      rw [this, div_neg]; ring
    rw [hdiv]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hleft : (∫ t in Set.Ioo s m, t ^ (u - 2) * (1 + s - t) ^ (v - 2)) ≤
      (2 : ℝ) ^ (2 - v) * (s ^ (u - 1) / (1 - u)) := by
    have hcontL : ContinuousOn (fun t : ℝ ↦ (2 : ℝ) ^ (2 - v) * t ^ (u - 2)) (Set.Icc s m) :=
      continuousOn_const.mul fun t ht ↦
        (ContinuousAt.rpow continuousAt_id continuousAt_const
          (Or.inl (ne_of_gt (lt_of_lt_of_le hs.1 ht.1)))).continuousWithinAt
    have hle : (∫ t in Set.Ioo s m, t ^ (u - 2) * (1 + s - t) ^ (v - 2)) ≤
        ∫ t in Set.Ioo s m, (2 : ℝ) ^ (2 - v) * t ^ (u - 2) := by
      refine setIntegral_mono_on
        ((hcont.mono (Set.Icc_subset_Icc_right (le_of_lt hm1))).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hcontL.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun t ht ↦ ?_
      have h1mst_ge : (1 / 2 : ℝ) ≤ 1 + s - t := by dsimp only [m] at *; linarith [hs.1, ht.2]
      have hbd : (1 + s - t) ^ (v - 2) ≤ (2 : ℝ) ^ (2 - v) := by
        have hinv : (2 : ℝ) ^ (2 - v) = (1 / 2 : ℝ) ^ (v - 2) := by
          rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rw [hinv]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) h1mst_ge (by linarith)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (le_of_lt (lt_trans hs.1 ht.1)) _)
    rw [integral_const_mul] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left (hpow_int hu0 hu1) (Real.rpow_nonneg (by norm_num) _))
  have hright : (∫ t in Set.Ioo m 1, t ^ (u - 2) * (1 + s - t) ^ (v - 2)) ≤
      (2 : ℝ) ^ (2 - u) * (s ^ (v - 1) / (1 - v)) := by
    have hcontR : ContinuousOn (fun t : ℝ ↦ (2 : ℝ) ^ (2 - u) * (1 + s - t) ^ (v - 2)) (Set.Icc m 1) :=
      continuousOn_const.mul fun t ht ↦
        (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
          (Or.inl (show (1 + s : ℝ) - t ≠ 0 by linarith [hs.1, ht.2]))).continuousWithinAt
    have hle : (∫ t in Set.Ioo m 1, t ^ (u - 2) * (1 + s - t) ^ (v - 2)) ≤
        ∫ t in Set.Ioo m 1, (2 : ℝ) ^ (2 - u) * (1 + s - t) ^ (v - 2) := by
      refine setIntegral_mono_on
        ((hcont.mono (Set.Icc_subset_Icc_left (le_of_lt hsm))).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hcontR.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun t ht ↦ ?_
      have ht_ge : (1 / 2 : ℝ) ≤ t := le_trans hm_ge (le_of_lt ht.1)
      have hbd : t ^ (u - 2) ≤ (2 : ℝ) ^ (2 - u) := by
        have hinv : (2 : ℝ) ^ (2 - u) = (1 / 2 : ℝ) ^ (u - 2) := by
          rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rw [hinv]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) ht_ge (by linarith)
      exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (by linarith [hs.1, ht.2]) _)
    rw [integral_const_mul] at hle
    have hsub : (∫ t in Set.Ioo m 1, (1 + s - t) ^ (v - 2)) = ∫ r in Set.Ioo s m, r ^ (v - 2) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hm1),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hsm)]
      have hc := intervalIntegral.integral_comp_sub_left (f := fun r : ℝ ↦ r ^ (v - 2)) (a := m) (b := 1) (1 + s)
      have h1 : 1 + s - 1 = s := by ring
      have h2 : 1 + s - m = m := by dsimp only [m]; ring
      rw [h1, h2] at hc
      exact hc
    rw [hsub] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_left (hpow_int hv0 hv1) (Real.rpow_nonneg (by norm_num) _))
  rw [hsplit]
  calc Ginv * ((∫ t in Set.Ioo s m, t ^ (u - 2) * (1 + s - t) ^ (v - 2)) +
          (∫ t in Set.Ioo m 1, t ^ (u - 2) * (1 + s - t) ^ (v - 2)))
      ≤ Ginv * ((2 : ℝ) ^ (2 - v) * (s ^ (u - 1) / (1 - u)) +
          (2 : ℝ) ^ (2 - u) * (s ^ (v - 1) / (1 - v))) :=
        mul_le_mul_of_nonneg_left (add_le_add hleft hright) (le_of_lt hGinv_pos)
    _ = C₁ * s ^ (u - 1) + C₂ * s ^ (v - 1) := by dsimp only [C₁, C₂]; ring

/-- For `d = a + α + β < 1`, the difference kernel `L(1 + s)` is strictly dominated by
`-c₀ s^(a - 1)` for all sufficiently small `s > 0`. -/
lemma diffKernel_neg_near_one {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hd : a + α + β < 1) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ c₀ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      diffKernel a α β (1 + s) ≤ -c₀ * s ^ (a - 1) := by
  have hb0 : 0 < a + α := by linarith
  have hb1 : a + α < 1 := by linarith
  have hc0 : 0 < a + β := by linarith
  have hc1 : a + β < 1 := by linarith
  have ha1 : a < 1 := by linarith
  obtain ⟨C₁, hC₁, C₂, hC₂, hub⟩ := triangleKernel_upper_bound hb0 hb1 hc0 hc1
  have hGd_neg : Real.Gamma (a + α + β - 1) < 0 :=
    Gamma_neg_of_Ioo_neg_one_zero (by linarith) (by linarith)
  have hGa_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  let C₀ : ℝ := (-(Real.Gamma a * Real.Gamma (a + α + β - 1)))⁻¹
  have hC₀_pos : 0 < C₀ := inv_pos.mpr (by nlinarith)
  -- `g(s) = C₁ s^α + C₂ s^β + C₀ s^(1 - a) → 0` as `s → 0⁺`.
  have hlim : Tendsto (fun s : ℝ ↦ C₁ * s ^ α + C₂ * s ^ β + C₀ * s ^ (1 - a))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht : ∀ r : ℝ, 0 < r → Tendsto (fun s : ℝ ↦ s ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro r hr
      have htend : Tendsto (fun x : ℝ ↦ x ^ r) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (ne_of_gt hr)] using
          ((Real.continuous_rpow_const (le_of_lt hr)).continuousAt (x := 0)).tendsto
      exact htend.mono_left nhdsWithin_le_nhds
    have h := (((ht α hα).const_mul C₁).add ((ht β hβ).const_mul C₂)).add
      ((ht (1 - a) (by linarith)).const_mul C₀)
    simpa using h
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), C₁ * s ^ α + C₂ * s ^ β + C₀ * s ^ (1 - a) < C₀ / 2 :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  let δ : ℝ := min ε 1
  have hδ_Ioo : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    have hδ_pos : 0 < δ := lt_min hε_pos zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right ε 1
    exact ⟨by linarith, by linarith⟩
  refine ⟨δ / 2, hδ_Ioo, C₀ / 2, by linarith, fun s hs ↦ ?_⟩
  have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, lt_trans hs.2 hδ_Ioo.2⟩
  have hs_dist : dist s 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    have hδ_le : δ ≤ ε := min_le_left ε 1
    linarith [hs.2]
  have hsmall := hε hs_dist hs.1
  have hup := hub s hs_Ioo
  have hlo := triangleKernel_lower_bound ha ha1 (by linarith : 0 < a + α + β) hd hs_Ioo
  have hrpow1 : s ^ (a + α - 1) = s ^ (a - 1) * s ^ α := by
    rw [← Real.rpow_add hs.1]; congr 1; ring
  have hrpow2 : s ^ (a + β - 1) = s ^ (a - 1) * s ^ β := by
    rw [← Real.rpow_add hs.1]; congr 1; ring
  have hrpow3 : (1 : ℝ) = s ^ (a - 1) * s ^ (1 - a) := by
    rw [← Real.rpow_add hs.1, show (a - 1) + (1 - a) = 0 by ring, Real.rpow_zero]
  have hsa_pos : 0 < s ^ (a - 1) := Real.rpow_pos_of_pos hs.1 _
  unfold diffKernel
  calc triangleKernel (a + α) (a + β) (1 + s) - triangleKernel a (a + α + β) (1 + s)
      ≤ (C₁ * s ^ (a + α - 1) + C₂ * s ^ (a + β - 1)) - C₀ * (s ^ (a - 1) - 1) := by linarith
    _ = s ^ (a - 1) * (C₁ * s ^ α + C₂ * s ^ β + C₀ * s ^ (1 - a) - C₀) := by
        rw [hrpow1, hrpow2]
        have : C₀ * 1 = C₀ * (s ^ (a - 1) * s ^ (1 - a)) := by rw [← hrpow3]
        linarith
    _ ≤ s ^ (a - 1) * (-(C₀ / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hsa_pos)
    _ = -(C₀ / 2) * s ^ (a - 1) := by ring

/-- For `d < 1` and unit weights, `[x^m] D < 0` for all sufficiently large `m`. -/
theorem eventually_turanCoeff_unit_neg_of_d_lt_one {a α β : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hβ : 0 < β) (hd : a + α + β < 1) :
    ∃ M : ℕ, ∀ m ≥ M, turanCoeff a α β unitSeq m < 0 := by
  obtain ⟨δ, hδ_Ioo, c₀, hc₀, hdom⟩ := diffKernel_neg_near_one ha hα hβ hd
  have hL_int := integrableOn_diffKernel ha hα hβ
  -- Translate `z = 1 + s`: `m! [x^m] D = ∫ s in Ioo 0 1, (1 - s)^m * L(1 + s)`.
  have hL_shift_int : IntegrableOn (fun s : ℝ ↦ diffKernel a α β (1 + s)) (Set.Ioo (0 : ℝ) 1) := by
    have hII : IntervalIntegrable (diffKernel a α β) volume 1 2 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hL_int
    have hII' : IntervalIntegrable (fun s : ℝ ↦ diffKernel a α β (1 + s)) volume 0 1 := by
      have hcomp := hII.comp_add_left 1
      norm_num at hcomp
      exact hcomp
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hII'
  let c₁ : ℝ := c₀ * ((δ / 2) ^ a / a)
  have hc₁_pos : 0 < c₁ := mul_pos hc₀ (div_pos (Real.rpow_pos_of_pos (by linarith [hδ_Ioo.1]) a) ha)
  let C₃ : ℝ := ∫ s in Set.Ioo δ 1, |diffKernel a α β (1 + s)|
  have hC₃_nn : 0 ≤ C₃ := integral_nonneg fun _ ↦ abs_nonneg _
  have hratio_lt : (1 - δ) / (1 - δ / 2) < 1 := by
    rw [div_lt_one (by linarith [hδ_Ioo.2])]; linarith [hδ_Ioo.1]
  have hratio_nn : 0 ≤ (1 - δ) / (1 - δ / 2) :=
    div_nonneg (by linarith [hδ_Ioo.2]) (by linarith [hδ_Ioo.2])
  have htend : Tendsto (fun m : ℕ ↦ C₃ * ((1 - δ) / (1 - δ / 2)) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).const_mul C₃
  obtain ⟨M, hM⟩ := (htend.eventually (Iio_mem_nhds hc₁_pos)).exists_forall_of_atTop
  refine ⟨M, fun m hm ↦ ?_⟩
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  suffices h : (∫ z in Set.Ioo (1 : ℝ) 2, (2 - z) ^ m * diffKernel a α β z) < 0 by
    rw [← turanCoeff_unit_eq_integral ha hα hβ m] at h
    nlinarith
  -- Change variable `z = 1 + s`.
  have htr : (∫ z in Set.Ioo (1 : ℝ) 2, (2 - z) ^ m * diffKernel a α β z) =
      ∫ s in Set.Ioo (0 : ℝ) 1, (1 - s) ^ m * diffKernel a α β (1 + s) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun z : ℝ ↦ (2 - z) ^ m * diffKernel a α β z) (a := (0 : ℝ)) (b := 1) 1
    norm_num at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have : 2 - (1 + s) = 1 - s := by ring
    rw [this]
  rw [htr]
  -- Split `(0, 1)` at `δ`.
  have hint_full : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ m * diffKernel a α β (1 + s)) (Set.Ioo (0 : ℝ) 1) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ |diffKernel a α β (1 + s)|) (Set.Ioo (0 : ℝ) 1) :=
      hL_shift_int.abs
    refine Integrable.mono' hdom
      (((continuous_const.sub continuous_id).pow m).aestronglyMeasurable.mul hL_shift_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith [hs.2]) m)]
    have hle1 : (1 - s) ^ m ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
    calc (1 - s) ^ m * |diffKernel a α β (1 + s)| ≤ 1 * |diffKernel a α β (1 + s)| :=
          mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
      _ = |diffKernel a α β (1 + s)| := one_mul _
  have hsplit : (∫ s in Set.Ioo (0 : ℝ) 1, (1 - s) ^ m * diffKernel a α β (1 + s)) =
      (∫ s in Set.Ioo (0 : ℝ) δ, (1 - s) ^ m * diffKernel a α β (1 + s)) +
      (∫ s in Set.Ioo δ 1, (1 - s) ^ m * diffKernel a α β (1 + s)) := by
    have hI1 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ m * diffKernel a α β (1 + s)) volume 0 δ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hδ_Ioo.1)).mpr
        (hint_full.mono_set (Set.Ioo_subset_Ioo_right (le_of_lt hδ_Ioo.2)))
    have hI2 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ m * diffKernel a α β (1 + s)) volume δ 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hδ_Ioo.2)).mpr
        (hint_full.mono_set (Set.Ioo_subset_Ioo_left (le_of_lt hδ_Ioo.1)))
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
      intervalIntegral.integral_of_le (le_of_lt hδ_Ioo.1),
      intervalIntegral.integral_of_le (le_of_lt hδ_Ioo.2),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  -- Bound the `(0, δ)` piece by `-c₁ * (1 - δ/2)^m`.
  have hleft : (∫ s in Set.Ioo (0 : ℝ) δ, (1 - s) ^ m * diffKernel a α β (1 + s)) ≤
      -c₁ * (1 - δ / 2) ^ m := by
    have hsplit2 : (∫ s in Set.Ioo (0 : ℝ) δ, (1 - s) ^ m * diffKernel a α β (1 + s)) =
        (∫ s in Set.Ioo (0 : ℝ) (δ / 2), (1 - s) ^ m * diffKernel a α β (1 + s)) +
        (∫ s in Set.Ioo (δ / 2) δ, (1 - s) ^ m * diffKernel a α β (1 + s)) := by
      have hint_d := hint_full.mono_set (Set.Ioo_subset_Ioo_right (le_of_lt hδ_Ioo.2))
      have hI1 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ m * diffKernel a α β (1 + s)) volume 0 (δ / 2) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hδ_Ioo.1])).mpr
          (hint_d.mono_set (Set.Ioo_subset_Ioo_right (by linarith [hδ_Ioo.1])))
      have hI2 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ m * diffKernel a α β (1 + s)) volume (δ / 2) δ :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hδ_Ioo.1])).mpr
          (hint_d.mono_set (Set.Ioo_subset_Ioo_left (by linarith [hδ_Ioo.1])))
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hδ_Ioo.1),
        ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
        intervalIntegral.integral_of_le (by linarith [hδ_Ioo.1]),
        intervalIntegral.integral_of_le (by linarith [hδ_Ioo.1]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hmid_le0 : (∫ s in Set.Ioo (δ / 2) δ, (1 - s) ^ m * diffKernel a α β (1 + s)) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) δ := ⟨by linarith [hδ_Ioo.1, hs.1], hs.2⟩
      have hL_neg : diffKernel a α β (1 + s) ≤ 0 :=
        le_trans (hdom s hs_Ioo) (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt hs_Ioo.1) _))
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith [hs.2, hδ_Ioo.2]) m) hL_neg
    have hfirst : (∫ s in Set.Ioo (0 : ℝ) (δ / 2), (1 - s) ^ m * diffKernel a α β (1 + s)) ≤
        -c₁ * (1 - δ / 2) ^ m := by
      have hint_s : IntegrableOn (fun s : ℝ ↦ (-c₀ * (1 - δ / 2) ^ m) * s ^ (a - 1))
          (Set.Ioo (0 : ℝ) (δ / 2)) :=
        ((integrableOn_rpow_Ioo_zero_one (by linarith : -1 < a - 1)).mono_set
          (Set.Ioo_subset_Ioo_right (by linarith [hδ_Ioo.2]))).const_mul _
      have hle : (∫ s in Set.Ioo (0 : ℝ) (δ / 2), (1 - s) ^ m * diffKernel a α β (1 + s)) ≤
          ∫ s in Set.Ioo (0 : ℝ) (δ / 2), (-c₀ * (1 - δ / 2) ^ m) * s ^ (a - 1) := by
        refine setIntegral_mono_on
          (hint_full.mono_set (Set.Ioo_subset_Ioo_right (by linarith [hδ_Ioo.2])))
          hint_s measurableSet_Ioo fun s hs ↦ ?_
        have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) δ := ⟨hs.1, by linarith [hs.2, hδ_Ioo.1]⟩
        have h1 : diffKernel a α β (1 + s) ≤ -c₀ * s ^ (a - 1) := hdom s hs_Ioo
        have h2 : (1 - δ / 2) ^ m ≤ (1 - s) ^ m :=
          pow_le_pow_left₀ (by linarith [hδ_Ioo.2]) (by linarith [hs.2]) m
        have hneg : -c₀ * s ^ (a - 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt hs.1) _)
        calc (1 - s) ^ m * diffKernel a α β (1 + s)
            ≤ (1 - s) ^ m * (-c₀ * s ^ (a - 1)) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith [hs.2, hδ_Ioo.2]) m)
          _ ≤ (1 - δ / 2) ^ m * (-c₀ * s ^ (a - 1)) := by nlinarith
          _ = (-c₀ * (1 - δ / 2) ^ m) * s ^ (a - 1) := by ring
      have heval : (∫ s in Set.Ioo (0 : ℝ) (δ / 2), s ^ (a - 1)) = (δ / 2) ^ a / a := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [hδ_Ioo.1]),
          integral_rpow (Or.inl (by linarith : -1 < a - 1))]
        have harg : a - 1 + 1 = a := by ring
        rw [harg, Real.zero_rpow (ne_of_gt ha), sub_zero]
      rw [integral_const_mul, heval] at hle
      have : (-c₀ * (1 - δ / 2) ^ m) * ((δ / 2) ^ a / a) = -c₁ * (1 - δ / 2) ^ m := by
        dsimp only [c₁]; ring
      rwa [this] at hle
    linarith
  -- Bound the `(δ, 1)` piece by `C₃ * (1 - δ)^m`.
  have hright : (∫ s in Set.Ioo δ 1, (1 - s) ^ m * diffKernel a α β (1 + s)) ≤
      C₃ * (1 - δ) ^ m := by
    have hint_abs : IntegrableOn (fun s : ℝ ↦ (1 - δ) ^ m * |diffKernel a α β (1 + s)|) (Set.Ioo δ 1) :=
      (hL_shift_int.mono_set (Set.Ioo_subset_Ioo_left (le_of_lt hδ_Ioo.1))).abs.const_mul _
    have hle : (∫ s in Set.Ioo δ 1, (1 - s) ^ m * diffKernel a α β (1 + s)) ≤
        ∫ s in Set.Ioo δ 1, (1 - δ) ^ m * |diffKernel a α β (1 + s)| := by
      refine setIntegral_mono_on
        (hint_full.mono_set (Set.Ioo_subset_Ioo_left (le_of_lt hδ_Ioo.1)))
        hint_abs measurableSet_Ioo fun s hs ↦ ?_
      have h1 : (1 - s) ^ m ≤ (1 - δ) ^ m :=
        pow_le_pow_left₀ (by linarith [hs.2]) (by linarith [hs.1]) m
      calc (1 - s) ^ m * diffKernel a α β (1 + s)
          ≤ (1 - s) ^ m * |diffKernel a α β (1 + s)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (by linarith [hs.2]) m)
        _ ≤ (1 - δ) ^ m * |diffKernel a α β (1 + s)| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    rw [integral_const_mul] at hle
    dsimp only [C₃]; linarith
  have h1md_pos : 0 < (1 - δ / 2) ^ m := pow_pos (by linarith [hδ_Ioo.2]) m
  have hsmall_m : C₃ * (1 - δ) ^ m < c₁ * (1 - δ / 2) ^ m := by
    have hlt := hM m hm
    rw [div_pow, mul_div_assoc', div_lt_iff₀ h1md_pos] at hlt
    exact hlt
  linarith

/-- For `d < 1` and unit weights, `D(x) < 0` for all sufficiently large `x > 0`. -/
theorem eventually_turanian_unit_neg_of_d_lt_one {a α β : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hβ : 0 < β) (hd : a + α + β < 1) :
    ∃ X > 0, ∀ x ≥ X, turanian a α β unitSeq x < 0 := by
  obtain ⟨δ, hδ_Ioo, c₀, hc₀, hdom⟩ := diffKernel_neg_near_one ha hα hβ hd
  have hL_int := integrableOn_diffKernel ha hα hβ
  have hL_shift_int : IntegrableOn (fun s : ℝ ↦ diffKernel a α β (1 + s)) (Set.Ioo (0 : ℝ) 1) := by
    have hII : IntervalIntegrable (diffKernel a α β) volume 1 2 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hL_int
    have hII' : IntervalIntegrable (fun s : ℝ ↦ diffKernel a α β (1 + s)) volume 0 1 := by
      have hcomp := hII.comp_add_left 1
      norm_num at hcomp
      exact hcomp
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hII'
  let c₁ : ℝ := c₀ * ((δ / 2) ^ a / a)
  have hc₁_pos : 0 < c₁ := mul_pos hc₀ (div_pos (Real.rpow_pos_of_pos (by linarith [hδ_Ioo.1]) a) ha)
  let C₃ : ℝ := ∫ s in Set.Ioo δ 1, |diffKernel a α β (1 + s)|
  have hC₃_nn : 0 ≤ C₃ := integral_nonneg fun _ ↦ abs_nonneg _
  -- Choose `X > 0` so `C₃ * exp(-(δ / 2) * X) < c₁`.
  let X : ℝ := max 1 (2 / δ * Real.log (C₃ / c₁ + 1))
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨X, hX_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hX_pos hx
  rw [turanian_unit_eq_integral ha hα hβ x]
  -- Translate `z = 1 + s` and factor out `exp x > 0`.
  have htr : (∫ z in Set.Ioo (1 : ℝ) 2, Real.exp ((2 - z) * x) * diffKernel a α β z) =
      Real.exp x * ∫ s in Set.Ioo (0 : ℝ) 1, Real.exp (-s * x) * diffKernel a α β (1 + s) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun z : ℝ ↦ Real.exp ((2 - z) * x) * diffKernel a α β z) (a := (0 : ℝ)) (b := 1) 1
    norm_num at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have harg : (2 - (1 + s)) * x = x + (-s * x) := by ring
    rw [harg, Real.exp_add, mul_assoc]
  rw [htr]
  refine mul_neg_of_pos_of_neg (Real.exp_pos x) ?_
  have hint_full : IntegrableOn (fun s : ℝ ↦ Real.exp (-s * x) * diffKernel a α β (1 + s))
      (Set.Ioo (0 : ℝ) 1) := by
    refine Integrable.mono' hL_shift_int.abs
      ((continuous_id.neg.mul continuous_const).rexp.aestronglyMeasurable.mul hL_shift_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle1 : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    calc Real.exp (-s * x) * |diffKernel a α β (1 + s)| ≤ 1 * |diffKernel a α β (1 + s)| :=
          mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
      _ = |diffKernel a α β (1 + s)| := one_mul _
  have hsplit : (∫ s in Set.Ioo (0 : ℝ) 1, Real.exp (-s * x) * diffKernel a α β (1 + s)) =
      (∫ s in Set.Ioo (0 : ℝ) δ, Real.exp (-s * x) * diffKernel a α β (1 + s)) +
      (∫ s in Set.Ioo δ 1, Real.exp (-s * x) * diffKernel a α β (1 + s)) := by
    have hI1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s * x) * diffKernel a α β (1 + s)) volume 0 δ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hδ_Ioo.1)).mpr
        (hint_full.mono_set (Set.Ioo_subset_Ioo_right (le_of_lt hδ_Ioo.2)))
    have hI2 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s * x) * diffKernel a α β (1 + s)) volume δ 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hδ_Ioo.2)).mpr
        (hint_full.mono_set (Set.Ioo_subset_Ioo_left (le_of_lt hδ_Ioo.1)))
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
      intervalIntegral.integral_of_le (le_of_lt hδ_Ioo.1),
      intervalIntegral.integral_of_le (le_of_lt hδ_Ioo.2),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hleft : (∫ s in Set.Ioo (0 : ℝ) δ, Real.exp (-s * x) * diffKernel a α β (1 + s)) ≤
      -c₁ * Real.exp (-(δ / 2) * x) := by
    have hsplit2 : (∫ s in Set.Ioo (0 : ℝ) δ, Real.exp (-s * x) * diffKernel a α β (1 + s)) =
        (∫ s in Set.Ioo (0 : ℝ) (δ / 2), Real.exp (-s * x) * diffKernel a α β (1 + s)) +
        (∫ s in Set.Ioo (δ / 2) δ, Real.exp (-s * x) * diffKernel a α β (1 + s)) := by
      have hint_d := hint_full.mono_set (Set.Ioo_subset_Ioo_right (le_of_lt hδ_Ioo.2))
      have hI1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s * x) * diffKernel a α β (1 + s)) volume 0 (δ / 2) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hδ_Ioo.1])).mpr
          (hint_d.mono_set (Set.Ioo_subset_Ioo_right (by linarith [hδ_Ioo.1])))
      have hI2 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s * x) * diffKernel a α β (1 + s)) volume (δ / 2) δ :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hδ_Ioo.1])).mpr
          (hint_d.mono_set (Set.Ioo_subset_Ioo_left (by linarith [hδ_Ioo.1])))
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hδ_Ioo.1),
        ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
        intervalIntegral.integral_of_le (by linarith [hδ_Ioo.1]),
        intervalIntegral.integral_of_le (by linarith [hδ_Ioo.1]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hmid_le0 : (∫ s in Set.Ioo (δ / 2) δ, Real.exp (-s * x) * diffKernel a α β (1 + s)) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) δ := ⟨by linarith [hδ_Ioo.1, hs.1], hs.2⟩
      have hL_neg : diffKernel a α β (1 + s) ≤ 0 :=
        le_trans (hdom s hs_Ioo) (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt hs_Ioo.1) _))
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hL_neg
    have hfirst : (∫ s in Set.Ioo (0 : ℝ) (δ / 2), Real.exp (-s * x) * diffKernel a α β (1 + s)) ≤
        -c₁ * Real.exp (-(δ / 2) * x) := by
      have hint_s : IntegrableOn (fun s : ℝ ↦ (-c₀ * Real.exp (-(δ / 2) * x)) * s ^ (a - 1))
          (Set.Ioo (0 : ℝ) (δ / 2)) :=
        ((integrableOn_rpow_Ioo_zero_one (by linarith : -1 < a - 1)).mono_set
          (Set.Ioo_subset_Ioo_right (by linarith [hδ_Ioo.2]))).const_mul _
      have hle : (∫ s in Set.Ioo (0 : ℝ) (δ / 2), Real.exp (-s * x) * diffKernel a α β (1 + s)) ≤
          ∫ s in Set.Ioo (0 : ℝ) (δ / 2), (-c₀ * Real.exp (-(δ / 2) * x)) * s ^ (a - 1) := by
        refine setIntegral_mono_on
          (hint_full.mono_set (Set.Ioo_subset_Ioo_right (by linarith [hδ_Ioo.2])))
          hint_s measurableSet_Ioo fun s hs ↦ ?_
        have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) δ := ⟨hs.1, by linarith [hs.2, hδ_Ioo.1]⟩
        have h1 : diffKernel a α β (1 + s) ≤ -c₀ * s ^ (a - 1) := hdom s hs_Ioo
        have h2 : Real.exp (-(δ / 2) * x) ≤ Real.exp (-s * x) :=
          Real.exp_le_exp.mpr (by nlinarith [hs.2])
        have hneg : -c₀ * s ^ (a - 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt hs.1) _)
        calc Real.exp (-s * x) * diffKernel a α β (1 + s)
            ≤ Real.exp (-s * x) * (-c₀ * s ^ (a - 1)) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
          _ ≤ Real.exp (-(δ / 2) * x) * (-c₀ * s ^ (a - 1)) := by nlinarith
          _ = (-c₀ * Real.exp (-(δ / 2) * x)) * s ^ (a - 1) := by ring
      have heval : (∫ s in Set.Ioo (0 : ℝ) (δ / 2), s ^ (a - 1)) = (δ / 2) ^ a / a := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [hδ_Ioo.1]),
          integral_rpow (Or.inl (by linarith : -1 < a - 1))]
        have harg : a - 1 + 1 = a := by ring
        rw [harg, Real.zero_rpow (ne_of_gt ha), sub_zero]
      rw [integral_const_mul, heval] at hle
      have : (-c₀ * Real.exp (-(δ / 2) * x)) * ((δ / 2) ^ a / a) = -c₁ * Real.exp (-(δ / 2) * x) := by
        dsimp only [c₁]; ring
      rwa [this] at hle
    linarith
  have hright : (∫ s in Set.Ioo δ 1, Real.exp (-s * x) * diffKernel a α β (1 + s)) ≤
      C₃ * Real.exp (-δ * x) := by
    have hint_abs : IntegrableOn (fun s : ℝ ↦ Real.exp (-δ * x) * |diffKernel a α β (1 + s)|) (Set.Ioo δ 1) :=
      (hL_shift_int.mono_set (Set.Ioo_subset_Ioo_left (le_of_lt hδ_Ioo.1))).abs.const_mul _
    have hle : (∫ s in Set.Ioo δ 1, Real.exp (-s * x) * diffKernel a α β (1 + s)) ≤
        ∫ s in Set.Ioo δ 1, Real.exp (-δ * x) * |diffKernel a α β (1 + s)| := by
      refine setIntegral_mono_on
        (hint_full.mono_set (Set.Ioo_subset_Ioo_left (le_of_lt hδ_Ioo.1)))
        hint_abs measurableSet_Ioo fun s hs ↦ ?_
      have h1 : Real.exp (-s * x) ≤ Real.exp (-δ * x) := Real.exp_le_exp.mpr (by nlinarith [hs.1])
      calc Real.exp (-s * x) * diffKernel a α β (1 + s)
          ≤ Real.exp (-s * x) * |diffKernel a α β (1 + s)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt (Real.exp_pos _))
        _ ≤ Real.exp (-δ * x) * |diffKernel a α β (1 + s)| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    rw [integral_const_mul] at hle
    dsimp only [C₃]; linarith
  -- Compare `C₃ * exp(-δ x) < c₁ * exp(-(δ/2) x)` using `x ≥ X ≥ (2/δ) * log(C₃/c₁ + 1)`.
  have hsmall_x : C₃ * Real.exp (-δ * x) < c₁ * Real.exp (-(δ / 2) * x) := by
    have hx_ge : 2 / δ * Real.log (C₃ / c₁ + 1) ≤ x := le_trans (le_max_right _ _) hx
    have hlog_le : Real.log (C₃ / c₁ + 1) ≤ (δ / 2) * x := by
      have hmul := mul_le_mul_of_nonneg_left hx_ge (by linarith [hδ_Ioo.1] : 0 ≤ δ / 2)
      have hcancel : δ / 2 * (2 / δ * Real.log (C₃ / c₁ + 1)) = Real.log (C₃ / c₁ + 1) := by
        field_simp [ne_of_gt hδ_Ioo.1]
      linarith
    have hexp_ge : C₃ / c₁ + 1 ≤ Real.exp ((δ / 2) * x) := by
      have h1 := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (by positivity : 0 < C₃ / c₁ + 1)] at h1
    have hlt_exp : C₃ < c₁ * Real.exp ((δ / 2) * x) := by
      have h1 : C₃ / c₁ < Real.exp ((δ / 2) * x) := by linarith
      rw [mul_comm]
      exact (div_lt_iff₀ hc₁_pos).mp h1
    have hmul := mul_lt_mul_of_pos_right hlt_exp (Real.exp_pos (-δ * x))
    have hexp_comb : Real.exp ((δ / 2) * x) * Real.exp (-δ * x) = Real.exp (-(δ / 2) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, hexp_comb] at hmul
    exact hmul
  linarith

/-! ### 3-way equivalence theorem -/

/-- **Main 3-way equivalence**: for all `a, α, β > 0` with `d = a + α + β`,
`(1) d ≥ 1 ↔ (2) ∀ admissible h, ∀ m, [x^m] D_h ≥ 0 ↔ (3) ∀ admissible h, ∀ x ≥ 0, D_h(x) ≥ 0`. -/
theorem turanian_three_way_equiv {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    (1 ≤ a + α + β ↔ ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ m : ℕ, 0 ≤ turanCoeff a α β h m) ∧
    ((∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ m : ℕ, 0 ≤ turanCoeff a α β h m) ↔
      (∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 ≤ x → 0 ≤ turanian a α β h x)) := by
  have h12 : 1 ≤ a + α + β → ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ m : ℕ, 0 ≤ turanCoeff a α β h m :=
    fun hd _ hh m ↦ turanCoeff_nonneg_of_one_le_d ha hα hβ hd hh m
  have h23 : (∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ m : ℕ, 0 ≤ turanCoeff a α β h m) →
      (∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 ≤ x → 0 ≤ turanian a α β h x) := by
    intro hcoeff h hh x hx
    rw [turanian_eq_tsum_turanCoeff ha hα hβ hh x]
    exact tsum_nonneg fun m ↦ mul_nonneg (hcoeff h hh m) (pow_nonneg hx m)
  have h31 : (∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 ≤ x → 0 ≤ turanian a α β h x) →
      1 ≤ a + α + β := by
    intro hfun
    by_contra hd
    push Not at hd
    obtain ⟨X, hX_pos, hneg⟩ := eventually_turanian_unit_neg_of_d_lt_one ha hα hβ hd
    have h1 := hfun unitSeq isAdmissibleSeq_unitSeq X (le_of_lt hX_pos)
    have h2 := hneg X le_rfl
    linarith
  exact ⟨⟨h12, fun h2 ↦ h31 (h23 h2)⟩, ⟨h23, fun h3 ↦ h12 (h31 h3)⟩⟩

/-! ### Unique interior crossing, single sign change, and unique simple positive zero for `d < 1` -/

/-- When `d < 1`, `L(z) = diffKernel a α β z` has a unique sign change on `(1, 2)` at some
`z₀ ∈ (1, 2)`: strictly negative on `(1, z₀)` and strictly positive on `(z₀, 2)`. -/
lemma exists_diffKernel_crossing {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hd : a + α + β < 1) :
    ∃ z₀ ∈ Set.Ioo (1 : ℝ) 2,
      (∀ z ∈ Set.Ioo (1 : ℝ) z₀, diffKernel a α β z < 0) ∧
      (∀ z ∈ Set.Ioo z₀ 2, 0 < diffKernel a α β z) := by
  have ha1 : a ≠ 1 := by linarith
  have hb1 : a + α ≠ 1 := by linarith
  have hc1 : a + β ≠ 1 := by linarith
  have hd1 : a + α + β ≠ 1 := ne_of_lt hd
  have hR_cont := continuousOn_kernelRatio ha hα hβ ha1 hb1 hc1 hd1
  have hR_anti := strictAntiOn_kernelRatio ha hα hβ ha1 hb1 hc1 hd1
  -- Both `K_{b,c}` and `K_{a,d}` are strictly positive on `(1, 2)`.
  have hK_pos : ∀ u v z : ℝ, 0 < u → u < 1 → 0 < v → v < 1 → z ∈ Set.Ioo (1 : ℝ) 2 →
      0 < triangleKernel u v z := by
    intro u v z hu0 hu1 hv0 hv1 hz
    rw [triangleKernel_eq_folded u v hz]
    have hG : 0 < Real.Gamma (u - 1) * Real.Gamma (v - 1) :=
      mul_pos_of_neg_of_neg (Gamma_neg_of_Ioo_neg_one_zero (by linarith) (by linarith))
        (Gamma_neg_of_Ioo_neg_one_zero (by linarith) (by linarith))
    have hz_pos : 0 < z := by linarith [hz.1]
    have h1m_pos : 0 < 1 - 1 / z := by have := (div_lt_one hz_pos).mpr hz.1; linarith
    have h1m_lt : 1 - 1 / z < 1 / 2 := by
      have : (1 / 2 : ℝ) < 1 / z := by rw [div_lt_div_iff₀ (by norm_num) hz_pos]; linarith [hz.2]
      linarith
    exact mul_pos (mul_pos (inv_pos.mpr hG) (Real.rpow_pos_of_pos hz_pos _))
      (integral_foldedIntegrand_pos _ _ h1m_pos h1m_lt)
  have hL_eq : ∀ z ∈ Set.Ioo (1 : ℝ) 2,
      diffKernel a α β z = triangleKernel (a + α) (a + β) z * (1 - kernelRatio a α β z) := by
    intro z hz
    have hbc := hK_pos (a + α) (a + β) z (by linarith) (by linarith) (by linarith) (by linarith) hz
    have had := hK_pos a (a + α + β) z ha (by linarith) (by linarith) hd hz
    unfold diffKernel kernelRatio
    rw [abs_of_pos had, abs_of_pos hbc]
    field_simp [ne_of_gt hbc]
  -- Point `z₁` with `R(z₁) > 1` (from `diffKernel_neg_near_one`).
  obtain ⟨δ, hδ_Ioo, c₀, hc₀, hdom⟩ := diffKernel_neg_near_one ha hα hβ hd
  let z₁ : ℝ := 1 + δ / 2
  have hz₁_Ioo : z₁ ∈ Set.Ioo (1 : ℝ) 2 := ⟨by dsimp only [z₁]; linarith [hδ_Ioo.1], by dsimp only [z₁]; linarith [hδ_Ioo.2]⟩
  have hRz₁ : 1 < kernelRatio a α β z₁ := by
    have hL1 : diffKernel a α β z₁ < 0 := by
      have hle := hdom (δ / 2) ⟨by linarith [hδ_Ioo.1], by linarith [hδ_Ioo.1]⟩
      have hneg : -c₀ * (δ / 2) ^ (a - 1) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos (by linarith [hδ_Ioo.1]) _)
      dsimp only [z₁]; linarith
    rw [hL_eq z₁ hz₁_Ioo] at hL1
    have hbc := hK_pos (a + α) (a + β) z₁ (by linarith) (by linarith) (by linarith) (by linarith) hz₁_Ioo
    nlinarith
  -- Point `z₂` with `R(z₂) < 1` (since `∫_1^2 L = D(0) > 0`).
  have hex_z₂ : ∃ z₂ ∈ Set.Ioo (1 : ℝ) 2, kernelRatio a α β z₂ < 1 := by
    by_contra hnone
    push Not at hnone
    have hI0_pos : 0 < ∫ z in Set.Ioo (1 : ℝ) 2, diffKernel a α β z := by
      have h0 := turanCoeff_unit_eq_integral ha hα hβ 0
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero] at h0
      rw [← h0]; exact turanCoeff_unit_zero_pos ha hα hβ
    have hI0_le0 : (∫ z in Set.Ioo (1 : ℝ) 2, diffKernel a α β z) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      rw [hL_eq z hz]
      have hbc := hK_pos (a + α) (a + β) z (by linarith) (by linarith) (by linarith) (by linarith) hz
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hbc) (by linarith [hnone z hz])
    linarith
  obtain ⟨z₂, hz₂_Ioo, hRz₂⟩ := hex_z₂
  have hz₁₂ : z₁ < z₂ := by
    rcases lt_trichotomy z₁ z₂ with h | rfl | h
    · exact h
    · linarith
    · have := hR_anti hz₂_Ioo hz₁_Ioo h; linarith
  have hsub : Set.Icc z₁ z₂ ⊆ Set.Ioo (1 : ℝ) 2 :=
    fun z hz ↦ ⟨lt_of_lt_of_le hz₁_Ioo.1 hz.1, lt_of_le_of_lt hz.2 hz₂_Ioo.2⟩
  obtain ⟨z₀, hz₀_mem, hRz₀⟩ := intermediate_value_Icc' (le_of_lt hz₁₂) (hR_cont.mono hsub)
    ⟨le_of_lt hRz₂, le_of_lt hRz₁⟩
  have hz₀_Ioo : z₀ ∈ Set.Ioo (1 : ℝ) 2 := hsub hz₀_mem
  refine ⟨z₀, hz₀_Ioo, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz_Ioo : z ∈ Set.Ioo (1 : ℝ) 2 := ⟨hz.1, lt_trans hz.2 hz₀_Ioo.2⟩
    rw [hL_eq z hz_Ioo]
    have hbc := hK_pos (a + α) (a + β) z (by linarith) (by linarith) (by linarith) (by linarith) hz_Ioo
    have hRgt : 1 < kernelRatio a α β z := by rw [← hRz₀]; exact hR_anti hz_Ioo hz₀_Ioo hz.2
    exact mul_neg_of_pos_of_neg hbc (by linarith)
  · have hz_Ioo : z ∈ Set.Ioo (1 : ℝ) 2 := ⟨lt_trans hz₀_Ioo.1 hz.1, hz.2⟩
    rw [hL_eq z hz_Ioo]
    have hbc := hK_pos (a + α) (a + β) z (by linarith) (by linarith) (by linarith) (by linarith) hz_Ioo
    have hRlt : kernelRatio a α β z < 1 := by rw [← hRz₀]; exact hR_anti hz₀_Ioo hz_Ioo hz.1
    exact mul_pos hbc (by linarith)

private lemma integral_Ioo_one_two_neg_of_crossing {f : ℝ → ℝ} (z₀ : ℝ)
    (hint : IntegrableOn f (Set.Ioo (1 : ℝ) 2))
    (hneg1 : ∀ z ∈ Set.Ioo (1 : ℝ) z₀, f z < 0)
    (hneg2 : ∀ z ∈ Set.Ioo z₀ 2, f z < 0) :
    (∫ z in Set.Ioo (1 : ℝ) 2, f z) < 0 := by
  have hneg_ae : ∀ᵐ z ∂(volume.restrict (Set.Ioo (1 : ℝ) 2)), f z < 0 := by
    have hne : ∀ᵐ z ∂(volume.restrict (Set.Ioo (1 : ℝ) 2)), z ≠ z₀ := by
      rw [ae_iff]
      have : {z | ¬ z ≠ z₀} = {z₀} := by ext z; simp
      rw [this, Measure.restrict_apply (measurableSet_singleton z₀)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with z hz hzne
    rcases lt_or_gt_of_ne hzne with hlt | hgt
    · exact hneg1 z ⟨hz.1, hlt⟩
    · exact hneg2 z ⟨hgt, hz.2⟩
  have hpos_neg : 0 < ∫ z in Set.Ioo (1 : ℝ) 2, (-f z) := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (1 : ℝ) 2)] fun z ↦ -f z :=
      hneg_ae.mono fun z hz ↦ by dsimp only [Pi.zero_apply]; linarith
    have hne0 : ¬ ((fun z ↦ -f z) =ᵐ[volume.restrict (Set.Ioo (1 : ℝ) 2)] 0) := by
      intro hzero
      have heq : ∀ᵐ z ∂(volume.restrict (Set.Ioo (1 : ℝ) 2)), False := by
        filter_upwards [hneg_ae, hzero] with z hz hz0
        have : -f z = 0 := hz0
        linarith
      have hvol : volume.restrict (Set.Ioo (1 : ℝ) 2) Set.univ = 0 := by
        rw [ae_iff] at heq; simp at heq
      rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hvol
      norm_num at hvol
    have hge : 0 ≤ ∫ z in Set.Ioo (1 : ℝ) 2, (-f z) := integral_nonneg_of_ae hnn
    refine lt_of_le_of_ne hge fun h0 ↦ hne0 ?_
    exact (integral_eq_zero_iff_of_nonneg_ae hnn hint.neg).mp h0.symm
  rw [integral_neg] at hpos_neg
  linarith

/-- **Single sign change for `d < 1` (unit weights)**: the coefficients `[x^m] D` have exactly one
sign change (zeros omitted), from strictly positive to strictly negative. -/
theorem turanCoeff_unit_singleSignChange_of_d_lt_one {a α β : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hβ : 0 < β) (hd : a + α + β < 1) :
    HasSinglePosToNegSignChange (turanCoeff a α β unitSeq) := by
  classical
  obtain ⟨z₀, hz₀, hL_neg, hL_pos⟩ := exists_diffKernel_crossing ha hα hβ hd
  let t₀ : ℝ := 2 - z₀
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; linarith [hz₀.2]
  -- The rescaled sequence `c m = m! * [x^m] D / t₀^m` is strictly decreasing in `m`.
  let c : ℕ → ℝ := fun m ↦ (m.factorial : ℝ) * turanCoeff a α β unitSeq m / t₀ ^ m
  have hc_anti : StrictAnti c := by
    refine strictAnti_nat_of_succ_lt fun m ↦ ?_
    have hcm : c m = ∫ z in Set.Ioo (1 : ℝ) 2, ((2 - z) / t₀) ^ m * diffKernel a α β z := by
      dsimp only [c]
      rw [turanCoeff_unit_eq_integral ha hα hβ m, div_eq_inv_mul, ← integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
      rw [div_pow, div_eq_mul_inv]; ring
    have hcm1 : c (m + 1) = ∫ z in Set.Ioo (1 : ℝ) 2, ((2 - z) / t₀) ^ (m + 1) * diffKernel a α β z := by
      dsimp only [c]
      rw [turanCoeff_unit_eq_integral ha hα hβ (m + 1), div_eq_inv_mul, ← integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
      rw [div_pow, div_eq_mul_inv]; ring
    have hint_m : IntegrableOn (fun z : ℝ ↦ ((2 - z) / t₀) ^ m * diffKernel a α β z) (Set.Ioo (1 : ℝ) 2) := by
      have h1 := ((integrableOn_pow_mul_triangleKernel (by linarith : 0 < a + α) (by linarith : 0 < a + β) m).sub
        (integrableOn_pow_mul_triangleKernel ha (by linarith : 0 < a + α + β) m)).const_mul (t₀ ^ m)⁻¹
      refine IntegrableOn.congr_fun h1 (fun z _ ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.sub_apply]; unfold diffKernel; rw [div_pow, div_eq_mul_inv]; ring
    have hint_m1 : IntegrableOn (fun z : ℝ ↦ ((2 - z) / t₀) ^ (m + 1) * diffKernel a α β z) (Set.Ioo (1 : ℝ) 2) := by
      have h1 := ((integrableOn_pow_mul_triangleKernel (by linarith : 0 < a + α) (by linarith : 0 < a + β) (m + 1)).sub
        (integrableOn_pow_mul_triangleKernel ha (by linarith : 0 < a + α + β) (m + 1))).const_mul (t₀ ^ (m + 1))⁻¹
      refine IntegrableOn.congr_fun h1 (fun z _ ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.sub_apply]; unfold diffKernel; rw [div_pow, div_eq_mul_inv]; ring
    have hdiff : c (m + 1) - c m =
        ∫ z in Set.Ioo (1 : ℝ) 2,
          (((2 - z) / t₀) ^ (m + 1) * diffKernel a α β z - ((2 - z) / t₀) ^ m * diffKernel a α β z) := by
      rw [hcm1, hcm, ← integral_sub hint_m1 hint_m]
    have hneg : c (m + 1) - c m < 0 := by
      rw [hdiff]
      refine integral_Ioo_one_two_neg_of_crossing z₀ (hint_m1.sub hint_m) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      · have hfac : ((2 - z) / t₀) ^ (m + 1) * diffKernel a α β z - ((2 - z) / t₀) ^ m * diffKernel a α β z =
            ((2 - z) / t₀) ^ m * ((2 - z) / t₀ - 1) * diffKernel a α β z := by rw [pow_succ]; ring
        rw [hfac]
        have hpos1 : 0 < ((2 - z) / t₀) ^ m := pow_pos (div_pos (by linarith [hz.2, hz₀.2]) ht₀_pos) m
        have hpos2 : 0 < (2 - z) / t₀ - 1 := by
          have : 1 < (2 - z) / t₀ := (one_lt_div ht₀_pos).mpr (by dsimp only [t₀]; linarith [hz.2])
          linarith
        exact mul_neg_of_pos_of_neg (mul_pos hpos1 hpos2) (hL_neg z hz)
      · have hfac : ((2 - z) / t₀) ^ (m + 1) * diffKernel a α β z - ((2 - z) / t₀) ^ m * diffKernel a α β z =
            ((2 - z) / t₀) ^ m * ((2 - z) / t₀ - 1) * diffKernel a α β z := by rw [pow_succ]; ring
        rw [hfac]
        have hpos1 : 0 < ((2 - z) / t₀) ^ m := pow_pos (div_pos (by linarith [hz.2]) ht₀_pos) m
        have hneg2 : (2 - z) / t₀ - 1 < 0 := by
          have : (2 - z) / t₀ < 1 := (div_lt_one ht₀_pos).mpr (by dsimp only [t₀]; linarith [hz.1])
          linarith
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos1 hneg2) (hL_pos z hz)
    linarith
  have hc_sign : ∀ m : ℕ, (0 < c m ↔ 0 < turanCoeff a α β unitSeq m) ∧
      (c m ≤ 0 ↔ turanCoeff a α β unitSeq m ≤ 0) ∧
      (c m < 0 ↔ turanCoeff a α β unitSeq m < 0) := by
    intro m
    dsimp only [c]
    have hfac : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hpow : 0 < t₀ ^ m := pow_pos ht₀_pos m
    refine ⟨?_, ?_, ?_⟩
    · rw [div_pos_iff_of_pos_right hpow, mul_pos_iff_of_pos_left hfac]
    · rw [div_le_iff₀ hpow, zero_mul]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    · rw [div_lt_iff₀ hpow, zero_mul]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
  have hex_nonpos : ∃ m : ℕ, c m ≤ 0 := by
    obtain ⟨M, hM⟩ := eventually_turanCoeff_unit_neg_of_d_lt_one ha hα hβ hd
    exact ⟨M, le_of_lt ((hc_sign M).2.2.mpr (hM M le_rfl))⟩
  let m₀ : ℕ := Nat.find hex_nonpos
  have hm₀_le : c m₀ ≤ 0 := Nat.find_spec hex_nonpos
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    rw [hm0] at hm₀_le
    have hpos0 := (hc_sign 0).1.mpr (turanCoeff_unit_zero_pos ha hα hβ)
    linarith
  refine ⟨m₀, hm₀_pos, fun m hm ↦ ?_, (hc_sign m₀).2.1.mp hm₀_le, fun m hm ↦ ?_⟩
  · have hnot : ¬ c m ≤ 0 := Nat.find_min hex_nonpos hm
    exact (hc_sign m).1.mp (lt_of_not_ge hnot)
  · exact (hc_sign m).2.2.mp (lt_of_lt_of_le (hc_anti hm) hm₀_le)

/-- **Unique simple positive real zero of `D(x)` for `d < 1` (unit weights)**:
there exists a unique `x₀ > 0` with `D(x₀) = 0`, and `deriv D x₀ < 0` (so `x₀` is simple). -/
theorem turanian_unit_unique_simple_pos_zero {a α β : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hβ : 0 < β) (hd : a + α + β < 1) :
    (∃! x₀ : ℝ, 0 < x₀ ∧ turanian a α β unitSeq x₀ = 0) ∧
      ∀ x₀ : ℝ, 0 < x₀ → turanian a α β unitSeq x₀ = 0 →
        deriv (turanian a α β unitSeq) x₀ < 0 := by
  obtain ⟨z₀, hz₀, hL_neg, hL_pos⟩ := exists_diffKernel_crossing ha hα hβ hd
  let t₀ : ℝ := 2 - z₀
  have hL_int := integrableOn_diffKernel ha hα hβ
  -- Consider `g(x) = exp (-t₀ x) * D(x) = ∫_1^2 exp ((z₀ - z) x) * L(z) dz`.
  let g : ℝ → ℝ := fun x ↦ Real.exp (-t₀ * x) * turanian a α β unitSeq x
  have hg_eq : ∀ x : ℝ, g x = ∫ z in Set.Ioo (1 : ℝ) 2, Real.exp ((z₀ - z) * x) * diffKernel a α β z := by
    intro x
    dsimp only [g]
    rw [turanian_unit_eq_integral ha hα hβ x, ← integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; dsimp only [t₀]; ring
  -- Differentiate `g` under the integral sign on all of `ℝ`!
  have hg_deriv : ∀ x : ℝ, HasDerivAt g
      (∫ z in Set.Ioo (1 : ℝ) 2, (z₀ - z) * Real.exp ((z₀ - z) * x) * diffKernel a α β z) x := by
    intro x₀
    let μ := volume.restrict (Set.Ioo (1 : ℝ) 2)
    let F : ℝ → ℝ → ℝ := fun x z ↦ Real.exp ((z₀ - z) * x) * diffKernel a α β z
    let F' : ℝ → ℝ → ℝ := fun x z ↦ (z₀ - z) * Real.exp ((z₀ - z) * x) * diffKernel a α β z
    let s : Set ℝ := Set.Ioo (x₀ - 1) (x₀ + 1)
    have hs : s ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
    let bound : ℝ → ℝ := fun z ↦ Real.exp (|x₀| + 1) * |diffKernel a α β z|
    have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ :=
      Eventually.of_forall fun x ↦
        ((continuous_const.sub continuous_id).mul continuous_const).rexp.aestronglyMeasurable.mul
          hL_int.aestronglyMeasurable
    have hF_int : Integrable (F x₀) μ := by
      refine Integrable.mono' (hL_int.abs.const_mul (Real.exp |x₀|))
        (((continuous_const.sub continuous_id).mul continuous_const).rexp.aestronglyMeasurable.mul
          hL_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have harg : (z₀ - z) * x₀ ≤ |x₀| := by
        have h1 : |z₀ - z| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2, hz₀.1, hz₀.2]
        calc (z₀ - z) * x₀ ≤ |(z₀ - z) * x₀| := le_abs_self _
          _ = |z₀ - z| * |x₀| := abs_mul _ _
          _ ≤ 1 * |x₀| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ = |x₀| := one_mul _
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) (abs_nonneg _)
    have hF'_meas : AEStronglyMeasurable (F' x₀) μ :=
      ((continuous_const.sub continuous_id).mul
        ((continuous_const.sub continuous_id).mul continuous_const).rexp).aestronglyMeasurable.mul
        hL_int.aestronglyMeasurable
    have h_bound : ∀ᵐ z ∂μ, ∀ x ∈ s, ‖F' x z‖ ≤ bound z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz x hx
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hz_bd : |z₀ - z| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2, hz₀.1, hz₀.2]
      have hx_bd : |x| ≤ |x₀| + 1 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, le_abs_self x₀, neg_abs_le x₀]
      have harg : (z₀ - z) * x ≤ |x₀| + 1 := by
        calc (z₀ - z) * x ≤ |(z₀ - z) * x| := le_abs_self _
          _ = |z₀ - z| * |x| := abs_mul _ _
          _ ≤ 1 * (|x₀| + 1) := mul_le_mul hz_bd hx_bd (abs_nonneg _) zero_le_one
          _ = |x₀| + 1 := one_mul _
      calc |z₀ - z| * Real.exp ((z₀ - z) * x) * |diffKernel a α β z|
          ≤ 1 * Real.exp (|x₀| + 1) * |diffKernel a α β z| := by
            have h1 := mul_le_mul hz_bd (Real.exp_le_exp.mpr harg) (le_of_lt (Real.exp_pos _)) zero_le_one
            exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = Real.exp (|x₀| + 1) * |diffKernel a α β z| := by ring
    have hbound_int : Integrable bound μ := hL_int.abs.const_mul _
    have h_diff : ∀ᵐ z ∂μ, ∀ x ∈ s, HasDerivAt (F · z) (F' x z) x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z _ x _
      dsimp only [F, F']
      have h1 : HasDerivAt (fun y : ℝ ↦ (z₀ - z) * y) (z₀ - z) x := by
        simpa using (hasDerivAt_id x).const_mul (z₀ - z)
      convert (h1.exp).mul_const (diffKernel a α β z) using 1
      ring
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
      h_bound hbound_int h_diff).2
    have hfun : g = fun x ↦ ∫ z in Set.Ioo (1 : ℝ) 2, F x z := funext hg_eq
    rw [hfun]
    exact hres
  -- `g'(x) < 0` for every `x : ℝ`!
  have hg_deriv_neg : ∀ x : ℝ, deriv g x < 0 := by
    intro x
    rw [(hg_deriv x).deriv]
    have hint_d : IntegrableOn (fun z : ℝ ↦ (z₀ - z) * Real.exp ((z₀ - z) * x) * diffKernel a α β z)
        (Set.Ioo (1 : ℝ) 2) := by
      refine Integrable.mono' (hL_int.abs.const_mul (Real.exp |x|))
        (((continuous_const.sub continuous_id).mul
          ((continuous_const.sub continuous_id).mul continuous_const).rexp).aestronglyMeasurable.mul
          hL_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hz_bd : |z₀ - z| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2, hz₀.1, hz₀.2]
      have harg : (z₀ - z) * x ≤ |x| := by
        calc (z₀ - z) * x ≤ |(z₀ - z) * x| := le_abs_self _
          _ = |z₀ - z| * |x| := abs_mul _ _
          _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hz_bd (abs_nonneg _)
          _ = |x| := one_mul _
      calc |z₀ - z| * Real.exp ((z₀ - z) * x) * |diffKernel a α β z|
          ≤ 1 * Real.exp |x| * |diffKernel a α β z| :=
            mul_le_mul_of_nonneg_right (mul_le_mul hz_bd (Real.exp_le_exp.mpr harg) (le_of_lt (Real.exp_pos _)) zero_le_one) (abs_nonneg _)
        _ = Real.exp |x| * |diffKernel a α β z| := by ring
    refine integral_Ioo_one_two_neg_of_crossing z₀ hint_d (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · exact mul_neg_of_pos_of_neg (mul_pos (by linarith [hz.2]) (Real.exp_pos _)) (hL_neg z hz)
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [hz.1]) (Real.exp_pos _)) (hL_pos z hz)
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hg_deriv x).continuousAt
  have hg_anti : StrictAnti g := strictAnti_of_deriv_neg hg_deriv_neg
  have hg0_pos : 0 < g 0 := by
    dsimp only [g]
    rw [mul_zero, Real.exp_zero, one_mul]
    exact turanian_unit_zero_pos ha hα hβ
  obtain ⟨X, hX_pos, hX_neg⟩ := eventually_turanian_unit_neg_of_d_lt_one ha hα hβ hd
  have hgX_neg : g X < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) (hX_neg X le_rfl)
  obtain ⟨x₀, hx₀_mem, hgx₀⟩ := intermediate_value_Icc' (le_of_lt hX_pos) hg_cont.continuousOn
    ⟨le_of_lt hgX_neg, le_of_lt hg0_pos⟩
  have hx₀_pos : 0 < x₀ := by
    rcases eq_or_lt_of_le hx₀_mem.1 with rfl | hgt
    · linarith
    · exact hgt
  have hDx₀ : turanian a α β unitSeq x₀ = 0 := by
    dsimp only [g] at hgx₀
    exact (mul_eq_zero.mp hgx₀).resolve_left (ne_of_gt (Real.exp_pos _))
  constructor
  · refine ⟨x₀, ⟨hx₀_pos, hDx₀⟩, ?_⟩
    rintro x' ⟨_, hDx'⟩
    have hgx' : g x' = 0 := by dsimp only [g]; rw [hDx', mul_zero]
    exact hg_anti.injective (hgx'.trans hgx₀.symm)
  · intro x' _ hDx'
    -- Since `D(x) = exp (t₀ * x) * g(x)`, `D'(x') = exp (t₀ * x') * g'(x') < 0`!
    have hD_eq : turanian a α β unitSeq = fun x ↦ Real.exp (t₀ * x) * g x := by
      funext x
      dsimp only [g]
      rw [← mul_assoc, ← Real.exp_add]
      simp
    have hexp_deriv : HasDerivAt (fun x : ℝ ↦ Real.exp (t₀ * x)) (t₀ * Real.exp (t₀ * x')) x' := by
      have h1 : HasDerivAt (fun x : ℝ ↦ t₀ * x) t₀ x' := by simpa using (hasDerivAt_id x').const_mul t₀
      convert h1.exp using 1; ring
    have hgx' : g x' = 0 := by dsimp only [g]; rw [hDx', mul_zero]
    have hD_deriv : HasDerivAt (fun x ↦ Real.exp (t₀ * x) * g x)
        (t₀ * Real.exp (t₀ * x') * g x' +
          Real.exp (t₀ * x') * ∫ z in Set.Ioo (1 : ℝ) 2, (z₀ - z) * Real.exp ((z₀ - z) * x') * diffKernel a α β z)
        x' := hexp_deriv.mul (hg_deriv x')
    rw [← hD_eq, hgx', mul_zero, zero_add] at hD_deriv
    rw [hD_deriv.deriv]
    have hg'_neg : ∫ z in Set.Ioo (1 : ℝ) 2, (z₀ - z) * Real.exp ((z₀ - z) * x') * diffKernel a α β z < 0 := by
      rw [← (hg_deriv x').deriv]; exact hg_deriv_neg x'
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hg'_neg

/-! ### Sharp log-concavity half-line `u₀ ≥ 1` -/

/-- Continuity + midpoint concavity on a convex set `s ⊆ ℝ` implies `ConcaveOn ℝ s f` (via dyadic
rationals). -/
private lemma concaveOn_of_continuousOn_midpoint {s : Set ℝ} {f : ℝ → ℝ}
    (hs : Convex ℝ s) (hcont : ContinuousOn f s)
    (hmid : ∀ x ∈ s, ∀ y ∈ s, (f x + f y) / 2 ≤ f ((x + y) / 2)) :
    ConcaveOn ℝ s f := by
  -- Dyadic induction: for all `n` and `k ≤ 2^n`, with `q = k / 2^n`, `(1-q) f x + q f y ≤ f ((1-q) x + q y)`.
  have hdyad : ∀ (n k : ℕ), k ≤ 2 ^ n → ∀ x ∈ s, ∀ y ∈ s,
      (1 - (k : ℝ) / (2 : ℝ) ^ n) * f x + ((k : ℝ) / (2 : ℝ) ^ n) * f y ≤
        f ((1 - (k : ℝ) / (2 : ℝ) ^ n) * x + ((k : ℝ) / (2 : ℝ) ^ n) * y) := by
    intro n
    induction n with
    | zero =>
      intro k hk x _ y _
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> simp
    | succ n ih =>
      intro k hk x hx y hy
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · have hj : j ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
        have hq : ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (j : ℝ) / (2 : ℝ) ^ n := by
          push_cast; rw [pow_succ']; ring
        rw [hq]
        exact ih j hj x hx y hy
      · have hj1 : j + 1 ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
        have hj : j ≤ 2 ^ n := by omega
        let q₁ : ℝ := (j : ℝ) / (2 : ℝ) ^ n
        let q₂ : ℝ := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        let q : ℝ := ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
        have hq_mid : q = (q₁ + q₂) / 2 := by
          dsimp only [q, q₁, q₂]; push_cast; rw [pow_succ']; ring
        have hq₁_mem : 0 ≤ q₁ ∧ q₁ ≤ 1 := by
          dsimp only [q₁]
          exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hj)⟩
        have hq₂_mem : 0 ≤ q₂ ∧ q₂ ≤ 1 := by
          dsimp only [q₂]
          exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hj1)⟩
        let z₁ : ℝ := (1 - q₁) * x + q₁ * y
        let z₂ : ℝ := (1 - q₂) * x + q₂ * y
        have hz₁_mem : z₁ ∈ s := hs hx hy (by linarith [hq₁_mem.2]) hq₁_mem.1 (by ring)
        have hz₂_mem : z₂ ∈ s := hs hx hy (by linarith [hq₂_mem.2]) hq₂_mem.1 (by ring)
        have hz_mid : (1 - q) * x + q * y = (z₁ + z₂) / 2 := by
          dsimp only [z₁, z₂]; rw [hq_mid]; ring
        have h1 := ih j hj x hx y hy
        have h2 := ih (j + 1) hj1 x hx y hy
        have hm := hmid z₁ hz₁_mem z₂ hz₂_mem
        rw [hz_mid]
        have hlin : (1 - q) * f x + q * f y = ((1 - q₁) * f x + q₁ * f y + ((1 - q₂) * f x + q₂ * f y)) / 2 := by
          rw [hq_mid]; ring
        linarith
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have ha_eq : a = 1 - b := by linarith
  rw [ha_eq]
  -- Approximate `b ∈ [0, 1]` by `q_n = ⌊b * 2^n⌋ / 2^n`.
  let kn : ℕ → ℕ := fun n ↦ Nat.floor (b * (2 : ℝ) ^ n)
  let qn : ℕ → ℝ := fun n ↦ (kn n : ℝ) / (2 : ℝ) ^ n
  have hkn_le : ∀ n : ℕ, kn n ≤ 2 ^ n := by
    intro n
    dsimp only [kn]
    by_contra hgt
    push Not at hgt
    have h1 : ((2 ^ n + 1 : ℕ) : ℝ) ≤ (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) := by exact_mod_cast hgt
    have h2 : (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) ≤ b * (2 : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg hb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n))
    have h3 : b * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (by linarith : b ≤ 1) (by positivity)
    push_cast at h1
    linarith
  have hqn_tendsto : Tendsto qn atTop (𝓝 b) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ b - ((1 / 2 : ℝ) ^ n)) (h := fun _ ↦ b) ?_ tendsto_const_nhds ?_ ?_
    · have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using tendsto_const_nhds.sub h0
    · intro n
      dsimp only [qn, kn]
      have hlt := Nat.lt_floor_add_one (b * (2 : ℝ) ^ n)
      have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hdiv : b - (1 / 2 : ℝ) ^ n = (b * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
        rw [one_div, inv_pow, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hpow), one_div]
      rw [hdiv]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpow)
    · intro n
      dsimp only [qn, kn]
      have hle := Nat.floor_le (mul_nonneg hb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n))
      exact (div_le_iff₀ (by positivity)).mpr hle
  have hLHS_lim : Tendsto (fun n ↦ (1 - qn n) * f x + qn n * f y) atTop (𝓝 ((1 - b) * f x + b * f y)) :=
    ((tendsto_const_nhds.sub hqn_tendsto).mul_const (f x)).add (hqn_tendsto.mul_const (f y))
  have harg_mem : ∀ n : ℕ, (1 - qn n) * x + qn n * y ∈ s := fun n ↦ by
    have hq0 : 0 ≤ qn n := by dsimp only [qn]; positivity
    have hq1 : qn n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hkn_le n)
    exact hs hx hy (by linarith) hq0 (by ring)
  have harg_lim : Tendsto (fun n ↦ (1 - qn n) * x + qn n * y) atTop (𝓝[(s)] ((1 - b) * x + b * y)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((tendsto_const_nhds.sub hqn_tendsto).mul_const x).add (hqn_tendsto.mul_const y),
      Eventually.of_forall harg_mem⟩
  have htarget_mem : (1 - b) * x + b * y ∈ s := hs hx hy (by linarith) hb (by ring)
  have hRHS_lim : Tendsto (fun n ↦ f ((1 - qn n) * x + qn n * y)) atTop (𝓝 (f ((1 - b) * x + b * y))) :=
    (hcont _ htarget_mem).tendsto.comp harg_lim
  exact le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim fun n ↦ hdyad n (kn n) (hkn_le n) x hx y hy

/-- Upgrade `ConcaveOn` + strict midpoint concavity to `StrictConcaveOn`. -/
private lemma strictConcaveOn_of_concaveOn_strict_midpoint {s : Set ℝ} {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ s f)
    (hmid : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (f x + f y) / 2 < f ((x + y) / 2)) :
    StrictConcaveOn ℝ s f := by
  refine ⟨hconc.1, fun x hx y hy hxy p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  let m : ℝ := (x + y) / 2
  have hm_mem : m ∈ s := by
    have hm_eq : m = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by simp only [smul_eq_mul, m]; ring
    rw [hm_eq]
    exact hconc.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hmid_lt : (f x + f y) / 2 < f m := hmid x hx y hy hxy
  rcases le_total p q with hpq_le | hqp_le
  · have hcomb : p * x + q * y = (2 * p) * m + (q - p) * y := by dsimp only [m]; ring
    rw [hcomb]
    have h1 := hconc.2 hm_mem hy (by linarith : 0 ≤ 2 * p) (by linarith : 0 ≤ q - p) (by linarith)
    simp only [smul_eq_mul] at h1
    nlinarith
  · have hcomb : p * x + q * y = (2 * q) * m + (p - q) * x := by dsimp only [m]; ring
    rw [hcomb]
    have h1 := hconc.2 hm_mem hx (by linarith : 0 ≤ 2 * q) (by linarith : 0 ≤ p - q) (by linarith)
    simp only [smul_eq_mul] at h1
    nlinarith

/-- **Strict log-concavity on `[u₀, ∞)` for `u₀ ≥ 1` and `x > 0`**: for every admissible `h`,
`u ↦ Real.log (F_u(x))` is strictly concave on `[u₀, ∞)`. -/
theorem reciprocalGammaSeries_strictLogConcave_of_one_le {u₀ : ℝ} (hu₀ : 1 ≤ u₀)
    {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) {x : ℝ} (hx : 0 < x) :
    StrictConcaveOn ℝ (Set.Ici u₀) (fun u ↦ Real.log (reciprocalGammaSeries h u x)) := by
  have hF_pos : ∀ u ∈ Set.Ici u₀, 0 < reciprocalGammaSeries h u x := fun u hu ↦
    reciprocalGammaSeries_pos hh (by linarith [hu.out]) hx
  have hcont : ContinuousOn (fun u ↦ Real.log (reciprocalGammaSeries h u x)) (Set.Ici u₀) := by
    have hF_cont : ContinuousOn (fun u ↦ reciprocalGammaSeries h u x) (Set.Ici u₀) :=
      (continuousOn_reciprocalGammaSeries_param hh x).mono fun u hu ↦ by
        simp only [Set.mem_Ioi, Set.mem_Ici] at hu ⊢; linarith
    exact ContinuousOn.log hF_cont fun u hu ↦ ne_of_gt (hF_pos u hu)
  have hmid_strict : ∀ u₁ ∈ Set.Ici u₀, ∀ u₂ ∈ Set.Ici u₀, u₁ ≠ u₂ →
      (Real.log (reciprocalGammaSeries h u₁ x) + Real.log (reciprocalGammaSeries h u₂ x)) / 2 <
        Real.log (reciprocalGammaSeries h ((u₁ + u₂) / 2) x) := by
    intro u₁ hu₁ u₂ hu₂ hne
    wlog hlt : u₁ < u₂ generalizing u₁ u₂
    · have hgt : u₂ < u₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      simpa [add_comm] using this u₂ hu₂ u₁ hu₁ hne.symm hgt
    let δ : ℝ := (u₂ - u₁) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hu₁_pos : 0 < u₁ := by linarith [hu₁.out]
    have hd_ge1 : 1 ≤ u₁ + δ + δ := by dsimp only [δ]; linarith [hu₁.out]
    have hD_pos := turanian_pos_of_one_le_d hu₁_pos hδ_pos hδ_pos hd_ge1 hh hx
    unfold turanian at hD_pos
    have hmid_eq : u₁ + δ = (u₁ + u₂) / 2 := by dsimp only [δ]; ring
    have hu₂_eq : u₁ + δ + δ = u₂ := by dsimp only [δ]; ring
    rw [hu₂_eq, hmid_eq] at hD_pos
    have hprod_lt : reciprocalGammaSeries h u₁ x * reciprocalGammaSeries h u₂ x <
        reciprocalGammaSeries h ((u₁ + u₂) / 2) x * reciprocalGammaSeries h ((u₁ + u₂) / 2) x := by linarith
    have hm_mem : (u₁ + u₂) / 2 ∈ Set.Ici u₀ := by
      simp only [Set.mem_Ici] at hu₁ hu₂ ⊢; linarith
    have hlog := (Real.log_lt_log_iff (mul_pos (hF_pos u₁ hu₁) (hF_pos u₂ hu₂))
      (mul_pos (hF_pos _ hm_mem) (hF_pos _ hm_mem))).mpr hprod_lt
    rw [Real.log_mul (ne_of_gt (hF_pos u₁ hu₁)) (ne_of_gt (hF_pos u₂ hu₂)),
      Real.log_mul (ne_of_gt (hF_pos _ hm_mem)) (ne_of_gt (hF_pos _ hm_mem))] at hlog
    linarith
  have hconc : ConcaveOn ℝ (Set.Ici u₀) (fun u ↦ Real.log (reciprocalGammaSeries h u x)) :=
    concaveOn_of_continuousOn_midpoint (convex_Ici u₀) hcont fun u₁ hu₁ u₂ hu₂ ↦ by
      by_cases hne : u₁ = u₂
      · subst hne; simp
      · exact le_of_lt (hmid_strict u₁ hu₁ u₂ hu₂ hne)
  exact strictConcaveOn_of_concaveOn_strict_midpoint hconc hmid_strict

/-- **Multiplicative log-concavity on `[u₀, ∞)` for `u₀ ≥ 1` and ALL `x ≥ 0`** (including `x = 0`,
even when `h 0 = 0`): `F_{u₁}(x)^(1 - t) * F_{u₂}(x)^t ≤ F_{(1 - t) u₁ + t u₂}(x)`. -/
theorem reciprocalGammaSeries_mulLogConcave_of_one_le {u₀ : ℝ} (hu₀ : 1 ≤ u₀)
    {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) {x : ℝ} (hx : 0 ≤ x)
    {u₁ u₂ t : ℝ} (hu₁ : u₀ ≤ u₁) (hu₂ : u₀ ≤ u₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    reciprocalGammaSeries h u₁ x ^ (1 - t) * reciprocalGammaSeries h u₂ x ^ t ≤
      reciprocalGammaSeries h ((1 - t) * u₁ + t * u₂) x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · -- `x = 0`: `F_u(0) = h 0 / Γ(u)`.
    rw [reciprocalGammaSeries_zero, reciprocalGammaSeries_zero, reciprocalGammaSeries_zero]
    rcases eq_or_lt_of_le (hh.nonneg 0) with h0 | h0_pos
    · rw [← h0, zero_div, zero_div, zero_div]
      rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
      · simp
      · rw [Real.zero_rpow (ne_of_gt ht0_pos), mul_zero]
    · have hu₁_pos : 0 < u₁ := by linarith
      have hu₂_pos : 0 < u₂ := by linarith
      have hmid_pos : 0 < (1 - t) * u₁ + t * u₂ := by nlinarith
      have hconv := Real.convexOn_log_Gamma.2 hu₁_pos hu₂_pos (by linarith : 0 ≤ 1 - t) ht0 (by ring)
      simp only [Function.comp_apply, smul_eq_mul] at hconv
      have hF1 : 0 < h 0 / Real.Gamma u₁ := div_pos h0_pos (Real.Gamma_pos_of_pos hu₁_pos)
      have hF2 : 0 < h 0 / Real.Gamma u₂ := div_pos h0_pos (Real.Gamma_pos_of_pos hu₂_pos)
      have hFm : 0 < h 0 / Real.Gamma ((1 - t) * u₁ + t * u₂) :=
        div_pos h0_pos (Real.Gamma_pos_of_pos hmid_pos)
      rw [← Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hF1 _) (Real.rpow_pos_of_pos hF2 _)) hFm,
        Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hF1 _)) (ne_of_gt (Real.rpow_pos_of_pos hF2 _)),
        Real.log_rpow hF1, Real.log_rpow hF2,
        Real.log_div (ne_of_gt h0_pos) (ne_of_gt (Real.Gamma_pos_of_pos hu₁_pos)),
        Real.log_div (ne_of_gt h0_pos) (ne_of_gt (Real.Gamma_pos_of_pos hu₂_pos)),
        Real.log_div (ne_of_gt h0_pos) (ne_of_gt (Real.Gamma_pos_of_pos hmid_pos))]
      linarith
  · -- `x > 0`: follows directly from `StrictConcaveOn`!
    have hconc := (reciprocalGammaSeries_strictLogConcave_of_one_le hu₀ hh hx_pos).concaveOn
    have h1 := hconc.2 hu₁ hu₂ (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    simp only [smul_eq_mul] at h1
    have hF1 := reciprocalGammaSeries_pos hh (by linarith : 0 < u₁) hx_pos
    have hF2 := reciprocalGammaSeries_pos hh (by linarith : 0 < u₂) hx_pos
    have hFm := reciprocalGammaSeries_pos hh (by nlinarith : 0 < (1 - t) * u₁ + t * u₂) hx_pos
    rw [← Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hF1 _) (Real.rpow_pos_of_pos hF2 _)) hFm,
      Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hF1 _)) (ne_of_gt (Real.rpow_pos_of_pos hF2 _)),
      Real.log_rpow hF1, Real.log_rpow hF2]
    exact h1

/-- **Failure of log-concavity on `[u₀, ∞)` for `0 < u₀ < 1`**: taking `a = u₀` and
`α = β = (1 - u₀) / 4` gives `d = (1 + u₀) / 2 < 1`, so unit weights violate midpoint
log-concavity for every sufficiently large `x > 0`. -/
theorem not_logConcave_of_lt_one {u₀ : ℝ} (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < 1) :
    ∃ X > 0, ∀ x ≥ X,
      ¬ ConcaveOn ℝ (Set.Ici u₀) (fun u ↦ Real.log (reciprocalGammaSeries unitSeq u x)) := by
  let δ : ℝ := (1 - u₀) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hd_lt : u₀ + δ + δ < 1 := by dsimp only [δ]; linarith
  obtain ⟨X, hX_pos, hneg⟩ := eventually_turanian_unit_neg_of_d_lt_one hu₀_pos hδ_pos hδ_pos hd_lt
  refine ⟨X, hX_pos, fun x hx hconc ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hX_pos hx
  have hD_neg : turanian u₀ δ δ unitSeq x < 0 := hneg x hx
  unfold turanian at hD_neg
  have hu₁ : u₀ ∈ Set.Ici u₀ := Set.self_mem_Ici
  have hu₂ : u₀ + δ + δ ∈ Set.Ici u₀ := by simp only [Set.mem_Ici]; linarith
  have hmid := hconc.2 hu₁ hu₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have harg : (1 / 2 : ℝ) * u₀ + (1 / 2 : ℝ) * (u₀ + δ + δ) = u₀ + δ := by ring
  rw [harg] at hmid
  have hF1 := reciprocalGammaSeries_pos isAdmissibleSeq_unitSeq hu₀_pos hx_pos
  have hF2 := reciprocalGammaSeries_pos isAdmissibleSeq_unitSeq (by linarith : 0 < u₀ + δ + δ) hx_pos
  have hFm := reciprocalGammaSeries_pos isAdmissibleSeq_unitSeq (by linarith : 0 < u₀ + δ) hx_pos
  have hlog_le : Real.log (reciprocalGammaSeries unitSeq u₀ x * reciprocalGammaSeries unitSeq (u₀ + δ + δ) x) ≤
      Real.log (reciprocalGammaSeries unitSeq (u₀ + δ) x * reciprocalGammaSeries unitSeq (u₀ + δ) x) := by
    rw [Real.log_mul (ne_of_gt hF1) (ne_of_gt hF2), Real.log_mul (ne_of_gt hFm) (ne_of_gt hFm)]
    linarith
  have hprod_le := (Real.log_le_log_iff (mul_pos hF1 hF2) (mul_pos hFm hFm)).mp hlog_le
  linarith

/-- **Sharp log-concavity half-line theorem**: for `u₀ > 0`, `u₀ ≥ 1` if and only if
`u ↦ Real.log (F_u(x))` is concave on `[u₀, ∞)` for every admissible `h` and every `x > 0`
(equivalently, strictly concave on `[u₀, ∞)`). -/
theorem logConcavity_halfline_iff {u₀ : ℝ} (hu₀ : 0 < u₀) :
    (1 ≤ u₀ ↔
      ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 < x →
        ConcaveOn ℝ (Set.Ici u₀) (fun u ↦ Real.log (reciprocalGammaSeries h u x))) ∧
    (1 ≤ u₀ ↔
      ∀ h : ℕ → ℝ, IsAdmissibleSeq h → ∀ x : ℝ, 0 < x →
        StrictConcaveOn ℝ (Set.Ici u₀) (fun u ↦ Real.log (reciprocalGammaSeries h u x))) := by
  constructor
  · constructor
    · intro h1 h hh x hx
      exact (reciprocalGammaSeries_strictLogConcave_of_one_le h1 hh hx).concaveOn
    · intro hall
      by_contra hlt
      push Not at hlt
      obtain ⟨X, hX_pos, hnot⟩ := not_logConcave_of_lt_one hu₀ hlt
      exact hnot X le_rfl (hall unitSeq isAdmissibleSeq_unitSeq X hX_pos)
  · constructor
    · intro h1 h hh x hx
      exact reciprocalGammaSeries_strictLogConcave_of_one_le h1 hh hx
    · intro hall
      by_contra hlt
      push Not at hlt
      obtain ⟨X, hX_pos, hnot⟩ := not_logConcave_of_lt_one hu₀ hlt
      exact hnot X le_rfl (hall unitSeq isAdmissibleSeq_unitSeq X hX_pos).concaveOn

end ReciprocalGammaLogConcavity
