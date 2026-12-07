module

public import Mathlib.Topology.Order.IntermediateValue
public import ReciprocalGammaLogConcavity.TriangleIntegral

/-!
# Folded Central Beta Comparison, `d ≥ 1` Sufficiency, and Support Criterion

This module proves:
* `foldedIntegrand` and `triangleKernel_eq_folded`: folding `K_{u,v}(z)` via `t = z y` and `y ↔ 1 - y`
  onto `(1 - 1/z, 1/2)`;
* `strictMonoOn_coshSum_ratio`: elementary algebraic proof (no calculus) that
  `w ↦ (exp (q₂ w) + exp (-q₂ w)) / (exp (q₁ w) + exp (-q₁ w))` is strictly increasing on `(0, ∞)`
  for `0 ≤ q₁ < q₂`;
* `continuousOn_kernelRatio` and `strictAntiOn_kernelRatio`: the ratio
  `R(z) = |K_{a,d}(z)| / |K_{b,c}(z)|` is continuous and strictly decreasing on `(1, 2)` whenever
  `a, b, c, d ≠ 1`;
* `kernelRatio_lt_one_of_one_lt`: `R(z) < 1` on `(1, 2)` when `a > 1` (via `R(z) → 1` as `z → 1⁺`);
* `turanCoeff_unit_pos_of_one_le_d`: strict positivity of every unit-weight degree-`m` coefficient
  whenever `d = a + α + β ≥ 1` (covering `a > 1`, `a = 1`, `d = 1`, and `a < 1 < d` with both
  constant-sign and crossing subcases);
* `turanCoeff_nonneg_of_one_le_d`, `turanCoeff_pos_iff_of_one_le_d`, and
  `turanian_nonneg_of_one_le_d`: Abel/layer-cake decomposition for every admissible sequence `h`,
  proving coefficient nonnegativity, the exact strict-positivity support criterion
  `[x^m] D_h > 0 ↔ ∃ k ≤ m, h_k h_{m-k} > 0`, and `D_h(x) ≥ 0` on `x ≥ 0` (strict on `x > 0`).
-/

open scoped BigOperators
open MeasureTheory Filter Set Topology

set_option autoImplicit false

@[expose] public section

namespace ReciprocalGammaLogConcavity

/-! ### Folded central Beta kernel and strict monotonicity of the ratio `R(z)` -/

/-- Folded Beta integrand on `y ∈ (0, 1/2)`:
`[y (1 - y)]^S * (exp (q log((1 - y)/y)) + exp (-q log((1 - y)/y)))`. -/
noncomputable def foldedIntegrand (S q y : ℝ) : ℝ :=
  (y * (1 - y)) ^ S *
    (Real.exp (q * Real.log ((1 - y) / y)) + Real.exp (-q * Real.log ((1 - y) / y)))

/-- Ratio `R(z) = |K_{a, a+α+β}(z)| / |K_{a+α, a+β}(z)|` on `z ∈ (1, 2)`. -/
noncomputable def kernelRatio (a α β z : ℝ) : ℝ :=
  |triangleKernel a (a + α + β) z| / |triangleKernel (a + α) (a + β) z|

lemma foldedIntegrand_pos {S q y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 < foldedIntegrand S q y := by
  unfold foldedIntegrand
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos hy0 (by linarith)) S)
    (add_pos (Real.exp_pos _) (Real.exp_pos _))

lemma continuousOn_foldedIntegrand (S q : ℝ) :
    ContinuousOn (foldedIntegrand S q) (Set.Ioo (0 : ℝ) 1) := by
  intro y hy
  have hy_ne : y ≠ 0 := ne_of_gt hy.1
  have h1my_pos : 0 < 1 - y := by linarith [hy.2]
  have hprod_ne : y * (1 - y) ≠ 0 := ne_of_gt (mul_pos hy.1 h1my_pos)
  have hdiv_ne : (1 - y) / y ≠ 0 := ne_of_gt (div_pos h1my_pos hy.1)
  have hlog : ContinuousAt (fun x : ℝ ↦ Real.log ((1 - x) / x)) y :=
    ContinuousAt.comp (f := fun x : ℝ ↦ (1 - x) / x) (Real.continuousAt_log hdiv_ne)
      ((continuousAt_const.sub continuousAt_id).div continuousAt_id hy_ne)
  have h1 : ContinuousAt (fun x : ℝ ↦ (x * (1 - x)) ^ S) y :=
    ContinuousAt.rpow (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
      continuousAt_const (Or.inl hprod_ne)
  have h2 : ContinuousAt (fun x : ℝ ↦ Real.exp (q * Real.log ((1 - x) / x)) +
      Real.exp (-q * Real.log ((1 - x) / x))) y :=
    ((continuousAt_const.mul hlog).rexp).add ((continuousAt_const.mul hlog).rexp)
  exact (h1.mul h2).continuousWithinAt

lemma foldedIntegrand_eq_sum {u v y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    foldedIntegrand ((u + v) / 2 - 2) (|u - v| / 2) y =
      y ^ (u - 2) * (1 - y) ^ (v - 2) + (1 - y) ^ (u - 2) * y ^ (v - 2) := by
  have h1my : 0 < 1 - y := by linarith
  have hprod : 0 < y * (1 - y) := mul_pos hy0 h1my
  have hdiv : 0 < (1 - y) / y := div_pos h1my hy0
  -- First replace `|u - v|` by `u - v` since `exp(q w) + exp(-q w)` is even in `q`.
  have heven : Real.exp (|u - v| / 2 * Real.log ((1 - y) / y)) +
        Real.exp (-(|u - v| / 2) * Real.log ((1 - y) / y)) =
      Real.exp ((u - v) / 2 * Real.log ((1 - y) / y)) +
        Real.exp (-((u - v) / 2) * Real.log ((1 - y) / y)) := by
    rcases le_or_gt 0 (u - v) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_div, neg_neg, add_comm]
  unfold foldedIntegrand
  rw [heven]
  have hexp1 : Real.exp ((u - v) / 2 * Real.log ((1 - y) / y)) = ((1 - y) / y) ^ ((u - v) / 2) := by
    rw [Real.rpow_def_of_pos hdiv, mul_comm]
  have hexp2 : Real.exp (-((u - v) / 2) * Real.log ((1 - y) / y)) = ((1 - y) / y) ^ (-((u - v) / 2)) := by
    rw [Real.rpow_def_of_pos hdiv, mul_comm]
  rw [hexp1, hexp2, mul_add]
  have hterm1 : (y * (1 - y)) ^ ((u + v) / 2 - 2) * ((1 - y) / y) ^ ((u - v) / 2) =
      (1 - y) ^ (u - 2) * y ^ (v - 2) := by
    rw [Real.mul_rpow (le_of_lt hy0) (le_of_lt h1my),
      Real.div_rpow (le_of_lt h1my) (le_of_lt hy0),
      div_eq_mul_inv ((1 - y) ^ _) (y ^ _), ← Real.rpow_neg (le_of_lt hy0)]
    calc y ^ ((u + v) / 2 - 2) * (1 - y) ^ ((u + v) / 2 - 2) *
          ((1 - y) ^ ((u - v) / 2) * y ^ (-((u - v) / 2)))
        = ((1 - y) ^ ((u + v) / 2 - 2) * (1 - y) ^ ((u - v) / 2)) *
          (y ^ ((u + v) / 2 - 2) * y ^ (-((u - v) / 2))) := by ring
      _ = (1 - y) ^ (((u + v) / 2 - 2) + (u - v) / 2) *
          y ^ (((u + v) / 2 - 2) + -((u - v) / 2)) := by
            rw [← Real.rpow_add h1my, ← Real.rpow_add hy0]
      _ = (1 - y) ^ (u - 2) * y ^ (v - 2) := by congr 2 <;> ring
  have hterm2 : (y * (1 - y)) ^ ((u + v) / 2 - 2) * ((1 - y) / y) ^ (-((u - v) / 2)) =
      y ^ (u - 2) * (1 - y) ^ (v - 2) := by
    rw [Real.mul_rpow (le_of_lt hy0) (le_of_lt h1my),
      Real.div_rpow (le_of_lt h1my) (le_of_lt hy0),
      div_eq_mul_inv ((1 - y) ^ _) (y ^ _), ← Real.rpow_neg (le_of_lt hy0), neg_neg]
    calc y ^ ((u + v) / 2 - 2) * (1 - y) ^ ((u + v) / 2 - 2) *
          ((1 - y) ^ (-((u - v) / 2)) * y ^ ((u - v) / 2))
        = (y ^ ((u + v) / 2 - 2) * y ^ ((u - v) / 2)) *
          ((1 - y) ^ ((u + v) / 2 - 2) * (1 - y) ^ (-((u - v) / 2))) := by ring
      _ = y ^ (((u + v) / 2 - 2) + (u - v) / 2) *
          (1 - y) ^ (((u + v) / 2 - 2) + -((u - v) / 2)) := by
            rw [← Real.rpow_add hy0, ← Real.rpow_add h1my]
      _ = y ^ (u - 2) * (1 - y) ^ (v - 2) := by congr 2 <;> ring
  rw [hterm1, hterm2, add_comm]

/-- Folding identity for `triangleKernel u v z` on `z ∈ (1, 2)`. -/
theorem triangleKernel_eq_folded (u v : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo (1 : ℝ) 2) :
    triangleKernel u v z =
      (Real.Gamma (u - 1) * Real.Gamma (v - 1))⁻¹ * z ^ (u + v - 3) *
        ∫ y in Set.Ioo (1 - 1 / z) (1 / 2 : ℝ), foldedIntegrand ((u + v) / 2 - 2) (|u - v| / 2) y := by
  have hz_pos : 0 < z := by linarith [hz.1]
  have h1m_pos : 0 < 1 - 1 / z := by
    have : 1 / z < 1 := (div_lt_one hz_pos).mpr hz.1
    linarith
  have h1m_lt : 1 - 1 / z < 1 / 2 := by
    have : (1 / 2 : ℝ) < 1 / z := by
      rw [div_lt_div_iff₀ (by norm_num) hz_pos]; linarith [hz.2]
    linarith
  have hhalf_lt : (1 / 2 : ℝ) < 1 / z := by
    rw [div_lt_div_iff₀ (by norm_num) hz_pos]; linarith [hz.2]
  have hinv_lt1 : 1 / z < 1 := (div_lt_one hz_pos).mpr hz.1
  unfold triangleKernel
  -- Substitute `t = z * y` (`y ∈ (1 - 1/z, 1/z)`).
  have hsub1 : (∫ t in Set.Ioo (z - 1) 1, t ^ (u - 2) * (z - t) ^ (v - 2)) =
      z ^ (u + v - 3) * ∫ y in Set.Ioo (1 - 1 / z) (1 / z), y ^ (u - 2) * (1 - y) ^ (v - 2) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ ↦ t ^ (u - 2) * (z - t) ^ (v - 2)) (a := 1 - 1 / z) (b := 1 / z) (ne_of_gt hz_pos)
    have ha : z * (1 - 1 / z) = z - 1 := by field_simp [ne_of_gt hz_pos]
    have hb : z * (1 / z) = 1 := by field_simp [ne_of_gt hz_pos]
    rw [ha, hb, smul_eq_mul,
      intervalIntegral.integral_of_le (le_of_lt (lt_trans h1m_lt hhalf_lt)),
      intervalIntegral.integral_of_le (by linarith [hz.2] : z - 1 ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hcomp
    have hmul : (∫ t in Set.Ioo (z - 1) 1, t ^ (u - 2) * (z - t) ^ (v - 2)) =
        z * ∫ y in Set.Ioo (1 - 1 / z) (1 / z), (z * y) ^ (u - 2) * (z - z * y) ^ (v - 2) := by
      have hz_ne : z ≠ 0 := ne_of_gt hz_pos
      calc (∫ t in Set.Ioo (z - 1) 1, t ^ (u - 2) * (z - t) ^ (v - 2))
          = z * (z⁻¹ * ∫ t in Set.Ioo (z - 1) 1, t ^ (u - 2) * (z - t) ^ (v - 2)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
        _ = z * ∫ y in Set.Ioo (1 - 1 / z) (1 / z), (z * y) ^ (u - 2) * (z - z * y) ^ (v - 2) := by
              rw [hcomp]
    rw [hmul]
    have hpull : (∫ y in Set.Ioo (1 - 1 / z) (1 / z), (z * y) ^ (u - 2) * (z - z * y) ^ (v - 2)) =
        z ^ (u + v - 4) * ∫ y in Set.Ioo (1 - 1 / z) (1 / z), y ^ (u - 2) * (1 - y) ^ (v - 2) := by
      rw [← integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy0 : 0 < y := lt_trans h1m_pos hy.1
      have h1my : 0 < 1 - y := by linarith [hy.2, hinv_lt1]
      have hfac : z - z * y = z * (1 - y) := by ring
      rw [hfac, Real.mul_rpow (le_of_lt hz_pos) (le_of_lt hy0),
        Real.mul_rpow (le_of_lt hz_pos) (le_of_lt h1my)]
      calc z ^ (u - 2) * y ^ (u - 2) * (z ^ (v - 2) * (1 - y) ^ (v - 2))
          = (z ^ (u - 2) * z ^ (v - 2)) * (y ^ (u - 2) * (1 - y) ^ (v - 2)) := by ring
        _ = z ^ (u + v - 4) * (y ^ (u - 2) * (1 - y) ^ (v - 2)) := by
            rw [← Real.rpow_add hz_pos]; congr 2; ring
    rw [hpull, ← mul_assoc]
    congr 1
    calc z * z ^ (u + v - 4) = z ^ (1 : ℝ) * z ^ (u + v - 4) := by rw [Real.rpow_one]
      _ = z ^ (1 + (u + v - 4)) := (Real.rpow_add hz_pos 1 _).symm
      _ = z ^ (u + v - 3) := by congr 1; ring
  -- Fold `(1 - 1/z, 1/z)` at `1/2`.
  have hcont_y : ContinuousOn (fun y : ℝ ↦ y ^ (u - 2) * (1 - y) ^ (v - 2))
      (Set.Icc (1 - 1 / z) (1 / z)) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le h1m_pos hy.1
    have h1my : 0 < 1 - y := by linarith [hy.2, hinv_lt1]
    exact ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt hy0))).mul
      (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
        (Or.inl (ne_of_gt h1my)))).continuousWithinAt
  have hint_full : IntegrableOn (fun y : ℝ ↦ y ^ (u - 2) * (1 - y) ^ (v - 2))
      (Set.Ioo (1 - 1 / z) (1 / z)) :=
    hcont_y.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hfold : (∫ y in Set.Ioo (1 - 1 / z) (1 / z), y ^ (u - 2) * (1 - y) ^ (v - 2)) =
      ∫ y in Set.Ioo (1 - 1 / z) (1 / 2 : ℝ), foldedIntegrand ((u + v) / 2 - 2) (|u - v| / 2) y := by
    have hsplit : (∫ y in Set.Ioo (1 - 1 / z) (1 / z), y ^ (u - 2) * (1 - y) ^ (v - 2)) =
        (∫ y in Set.Ioo (1 - 1 / z) (1 / 2 : ℝ), y ^ (u - 2) * (1 - y) ^ (v - 2)) +
        (∫ y in Set.Ioo (1 / 2 : ℝ) (1 / z), y ^ (u - 2) * (1 - y) ^ (v - 2)) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt (lt_trans h1m_lt hhalf_lt)),
        ← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt h1m_lt)).mpr
            (hint_full.mono_set (Set.Ioo_subset_Ioo_right (le_of_lt hhalf_lt))))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hhalf_lt)).mpr
            (hint_full.mono_set (Set.Ioo_subset_Ioo_left (le_of_lt h1m_lt)))),
        intervalIntegral.integral_of_le (le_of_lt h1m_lt),
        intervalIntegral.integral_of_le (le_of_lt hhalf_lt),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hreflect : (∫ y in Set.Ioo (1 / 2 : ℝ) (1 / z), y ^ (u - 2) * (1 - y) ^ (v - 2)) =
        ∫ y in Set.Ioo (1 - 1 / z) (1 / 2 : ℝ), (1 - y) ^ (u - 2) * y ^ (v - 2) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hhalf_lt),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt h1m_lt)]
      have hsub := intervalIntegral.integral_comp_sub_left
        (f := fun y : ℝ ↦ y ^ (u - 2) * (1 - y) ^ (v - 2)) (a := 1 - 1 / z) (b := 1 / 2) 1
      have h1 : 1 - (1 / 2 : ℝ) = 1 / 2 := by ring
      have h2 : 1 - (1 - 1 / z) = 1 / z := by ring
      rw [h1, h2] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [sub_sub_cancel]
    have hintL : IntegrableOn (fun y : ℝ ↦ y ^ (u - 2) * (1 - y) ^ (v - 2))
        (Set.Ioo (1 - 1 / z) (1 / 2 : ℝ)) :=
      hint_full.mono_set (Set.Ioo_subset_Ioo_right (le_of_lt hhalf_lt))
    have hintR : IntegrableOn (fun y : ℝ ↦ (1 - y) ^ (u - 2) * y ^ (v - 2))
        (Set.Ioo (1 - 1 / z) (1 / 2 : ℝ)) := by
      have hcontR : ContinuousOn (fun y : ℝ ↦ (1 - y) ^ (u - 2) * y ^ (v - 2))
          (Set.Icc (1 - 1 / z) (1 / 2 : ℝ)) := by
        intro y hy
        have hy0 : 0 < y := lt_of_lt_of_le h1m_pos hy.1
        have h1my : 0 < 1 - y := by linarith [hy.2]
        exact ((ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
          (Or.inl (ne_of_gt h1my))).mul
          (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt hy0)))).continuousWithinAt
      exact hcontR.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hsplit, hreflect, ← integral_add hintL hintR]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    exact (foldedIntegrand_eq_sum (lt_trans h1m_pos hy.1) (by linarith [hy.2])).symm
  rw [hsub1, hfold, mul_assoc]

lemma integral_foldedIntegrand_pos (S q : ℝ) {x : ℝ} (hx0 : 0 < x) (hx_half : x < 1 / 2) :
    0 < ∫ y in Set.Ioo x (1 / 2 : ℝ), foldedIntegrand S q y := by
  have hcont : ContinuousOn (foldedIntegrand S q) (Set.Icc x (1 / 2 : ℝ)) :=
    (continuousOn_foldedIntegrand S q).mono fun y hy ↦ ⟨lt_of_lt_of_le hx0 hy.1, by linarith [hy.2]⟩
  have hne : (Set.Icc x (1 / 2 : ℝ)).Nonempty := ⟨x, le_rfl, le_of_lt hx_half⟩
  obtain ⟨y0, hy0_mem, hy0_min⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hc_pos : 0 < foldedIntegrand S q y0 :=
    foldedIntegrand_pos (lt_of_lt_of_le hx0 hy0_mem.1) (by linarith [hy0_mem.2])
  have hint : IntegrableOn (foldedIntegrand S q) (Set.Ioo x (1 / 2 : ℝ)) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ foldedIntegrand S q y0) (Set.Ioo x (1 / 2 : ℝ)) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hle : (∫ _ in Set.Ioo x (1 / 2 : ℝ), foldedIntegrand S q y0) ≤
      ∫ y in Set.Ioo x (1 / 2 : ℝ), foldedIntegrand S q y := by
    refine setIntegral_mono_on hconst_int hint measurableSet_Ioo fun y hy ↦ ?_
    exact hy0_min ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  have hval : (∫ _ in Set.Ioo x (1 / 2 : ℝ), foldedIntegrand S q y0) =
      (1 / 2 - x) * foldedIntegrand S q y0 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
  rw [hval] at hle
  have hpos : 0 < (1 / 2 - x) * foldedIntegrand S q y0 := mul_pos (by linarith) hc_pos
  linarith

/-- Elementary algebraic inequality: `|A| < B → exp A + exp (-A) < exp B + exp (-B)`. -/
private lemma exp_add_exp_neg_lt {A B : ℝ} (hAB : |A| < B) :
    Real.exp A + Real.exp (-A) < Real.exp B + Real.exp (-B) := by
  have h1 : A < B := (abs_lt.mp hAB).2
  have h2 : -B < A := (abs_lt.mp hAB).1
  have hdiff : (Real.exp B + Real.exp (-B)) - (Real.exp A + Real.exp (-A)) =
      (Real.exp B - Real.exp A) * (1 - Real.exp (-A) * Real.exp (-B)) := by
    have hmul : Real.exp B * (Real.exp (-A) * Real.exp (-B)) = Real.exp (-A) := by
      calc Real.exp B * (Real.exp (-A) * Real.exp (-B))
          = (Real.exp B * Real.exp (-B)) * Real.exp (-A) := by ring
        _ = Real.exp (B + -B) * Real.exp (-A) := by rw [← Real.exp_add]
        _ = Real.exp (-A) := by simp
    have hmul2 : Real.exp A * (Real.exp (-A) * Real.exp (-B)) = Real.exp (-B) := by
      calc Real.exp A * (Real.exp (-A) * Real.exp (-B))
          = (Real.exp A * Real.exp (-A)) * Real.exp (-B) := by ring
        _ = Real.exp (A + -A) * Real.exp (-B) := by rw [← Real.exp_add]
        _ = Real.exp (-B) := by simp
    linarith [show (Real.exp B - Real.exp A) * (1 - Real.exp (-A) * Real.exp (-B)) =
      Real.exp B - Real.exp B * (Real.exp (-A) * Real.exp (-B)) -
        Real.exp A + Real.exp A * (Real.exp (-A) * Real.exp (-B)) by ring]
  have hf1 : 0 < Real.exp B - Real.exp A := sub_pos.mpr (Real.exp_lt_exp.mpr h1)
  have hf2 : 0 < 1 - Real.exp (-A) * Real.exp (-B) := by
    rw [← Real.exp_add]
    have : -A + -B < 0 := by linarith
    have := Real.exp_lt_one_iff.mpr this
    linarith
  linarith [mul_pos hf1 hf2]

/-- Purely algebraic strict monotonicity of `w ↦ (exp (q₂ w) + exp (-q₂ w)) / (exp (q₁ w) + exp (-q₁ w))`
on `(0, ∞)` for `0 ≤ q₁ < q₂`. -/
lemma strictMonoOn_coshSum_ratio {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq : q₁ < q₂) :
    StrictMonoOn (fun w : ℝ ↦
      (Real.exp (q₂ * w) + Real.exp (-(q₂ * w))) / (Real.exp (q₁ * w) + Real.exp (-(q₁ * w))))
      (Set.Ioi (0 : ℝ)) := by
  intro w₁ hw₁ w₂ hw₂ hw
  have hd1 : 0 < Real.exp (q₁ * w₁) + Real.exp (-(q₁ * w₁)) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hd2 : 0 < Real.exp (q₁ * w₂) + Real.exp (-(q₁ * w₂)) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [div_lt_div_iff₀ hd1 hd2]
  have hB1 : |q₂ * w₁ + q₁ * w₂| < q₂ * w₂ + q₁ * w₁ := by
    rw [abs_of_nonneg (by nlinarith [hw₁.out, hw₂.out])]
    nlinarith
  have hB2 : |q₂ * w₁ - q₁ * w₂| < q₂ * w₂ - q₁ * w₁ := by
    rw [abs_lt]
    constructor <;> nlinarith [hw₁.out, hw₂.out]
  have hlt1 := exp_add_exp_neg_lt hB1
  have hlt2 := exp_add_exp_neg_lt hB2
  have hexp_lhs : (Real.exp (q₂ * w₁) + Real.exp (-(q₂ * w₁))) *
        (Real.exp (q₁ * w₂) + Real.exp (-(q₁ * w₂))) =
      (Real.exp (q₂ * w₁ + q₁ * w₂) + Real.exp (-(q₂ * w₁ + q₁ * w₂))) +
      (Real.exp (q₂ * w₁ - q₁ * w₂) + Real.exp (-(q₂ * w₁ - q₁ * w₂))) := by
    rw [add_mul, mul_add, mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have e1 : q₂ * w₁ + -(q₁ * w₂) = q₂ * w₁ - q₁ * w₂ := by ring
    have e2 : -(q₂ * w₁) + q₁ * w₂ = -(q₂ * w₁ - q₁ * w₂) := by ring
    have e3 : -(q₂ * w₁) + -(q₁ * w₂) = -(q₂ * w₁ + q₁ * w₂) := by ring
    rw [e1, e2, e3]; ring
  have hexp_rhs : (Real.exp (q₂ * w₂) + Real.exp (-(q₂ * w₂))) *
        (Real.exp (q₁ * w₁) + Real.exp (-(q₁ * w₁))) =
      (Real.exp (q₂ * w₂ + q₁ * w₁) + Real.exp (-(q₂ * w₂ + q₁ * w₁))) +
      (Real.exp (q₂ * w₂ - q₁ * w₁) + Real.exp (-(q₂ * w₂ - q₁ * w₁))) := by
    rw [add_mul, mul_add, mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have e1 : q₂ * w₂ + -(q₁ * w₁) = q₂ * w₂ - q₁ * w₁ := by ring
    have e2 : -(q₂ * w₂) + q₁ * w₁ = -(q₂ * w₂ - q₁ * w₁) := by ring
    have e3 : -(q₂ * w₂) + -(q₁ * w₁) = -(q₂ * w₂ + q₁ * w₁) := by ring
    rw [e1, e2, e3]; ring
  linarith

/-- Explicit positive-constant folded formula for `kernelRatio a α β z` on `(1, 2)` when
`a, b, c, d ≠ 1`. -/
lemma kernelRatio_eq_folded {a α β z : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (ha1 : a ≠ 1) (hb1 : a + α ≠ 1) (hc1 : a + β ≠ 1) (hd1 : a + α + β ≠ 1)
    (hz : z ∈ Set.Ioo (1 : ℝ) 2) :
    kernelRatio a α β z =
      (|Real.Gamma (a + α - 1) * Real.Gamma (a + β - 1)| /
        |Real.Gamma (a - 1) * Real.Gamma (a + α + β - 1)|) *
      ((∫ y in Set.Ioo (1 - 1 / z) (1 / 2 : ℝ),
          foldedIntegrand ((2 * a + α + β) / 2 - 2) ((α + β) / 2) y) /
        (∫ y in Set.Ioo (1 - 1 / z) (1 / 2 : ℝ),
          foldedIntegrand ((2 * a + α + β) / 2 - 2) (|α - β| / 2) y)) := by
  have hz_pos : 0 < z := by linarith [hz.1]
  have h1m_pos : 0 < 1 - 1 / z := by have := (div_lt_one hz_pos).mpr hz.1; linarith
  have h1m_lt : 1 - 1 / z < 1 / 2 := by
    have : (1 / 2 : ℝ) < 1 / z := by rw [div_lt_div_iff₀ (by norm_num) hz_pos]; linarith [hz.2]
    linarith
  have hG_ne : ∀ w : ℝ, 0 < w → w ≠ 1 → Real.Gamma (w - 1) ≠ 0 := by
    intro w hw hw1
    have h1 := Real.Gamma_add_one (sub_ne_zero.mpr hw1)
    rw [sub_add_cancel] at h1
    intro h0; rw [h0, mul_zero] at h1
    exact ne_of_gt (Real.Gamma_pos_of_pos hw) h1
  have hGad_ne : Real.Gamma (a - 1) * Real.Gamma (a + α + β - 1) ≠ 0 :=
    mul_ne_zero (hG_ne a ha ha1) (hG_ne (a + α + β) (by linarith) hd1)
  have hGbc_ne : Real.Gamma (a + α - 1) * Real.Gamma (a + β - 1) ≠ 0 :=
    mul_ne_zero (hG_ne (a + α) (by linarith) hb1) (hG_ne (a + β) (by linarith) hc1)
  unfold kernelRatio
  rw [triangleKernel_eq_folded a (a + α + β) hz, triangleKernel_eq_folded (a + α) (a + β) hz]
  have hS1 : (a + (a + α + β)) / 2 - 2 = (2 * a + α + β) / 2 - 2 := by ring
  have hS2 : ((a + α) + (a + β)) / 2 - 2 = (2 * a + α + β) / 2 - 2 := by ring
  have hq1 : |a - (a + α + β)| / 2 = (α + β) / 2 := by
    have : a - (a + α + β) = -(α + β) := by ring
    rw [this, abs_neg, abs_of_pos (by linarith)]
  have hq2 : |(a + α) - (a + β)| / 2 = |α - β| / 2 := by congr 2; ring
  have hexp : a + (a + α + β) - 3 = (a + α) + (a + β) - 3 := by ring
  rw [hS1, hS2, hq1, hq2, hexp]
  have hzpow_pos : 0 < z ^ ((a + α) + (a + β) - 3) := Real.rpow_pos_of_pos hz_pos _
  have hIout_pos : 0 < ∫ y in Set.Ioo (1 - 1 / z) (1 / 2 : ℝ),
      foldedIntegrand ((2 * a + α + β) / 2 - 2) ((α + β) / 2) y :=
    integral_foldedIntegrand_pos _ _ h1m_pos h1m_lt
  have hIin_pos : 0 < ∫ y in Set.Ioo (1 - 1 / z) (1 / 2 : ℝ),
      foldedIntegrand ((2 * a + α + β) / 2 - 2) (|α - β| / 2) y :=
    integral_foldedIntegrand_pos _ _ h1m_pos h1m_lt
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_inv, abs_inv,
    abs_of_pos hzpow_pos, abs_of_pos hIout_pos, abs_of_pos hIin_pos]
  have hGad_abs : 0 < |Real.Gamma (a - 1) * Real.Gamma (a + α + β - 1)| := abs_pos.mpr hGad_ne
  have hGbc_abs : 0 < |Real.Gamma (a + α - 1) * Real.Gamma (a + β - 1)| := abs_pos.mpr hGbc_ne
  field_simp [ne_of_gt hzpow_pos, ne_of_gt hGad_abs, ne_of_gt hGbc_abs, ne_of_gt hIin_pos]

/-- Continuity of `kernelRatio a α β` on `(1, 2)` when `a, b, c, d ≠ 1`. -/
theorem continuousOn_kernelRatio {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (ha1 : a ≠ 1) (hb1 : a + α ≠ 1) (hc1 : a + β ≠ 1) (hd1 : a + α + β ≠ 1) :
    ContinuousOn (kernelRatio a α β) (Set.Ioo (1 : ℝ) 2) := by
  have hint_cont : ∀ S q : ℝ, ContinuousOn
      (fun z : ℝ ↦ ∫ y in Set.Ioo (1 - 1 / z) (1 / 2 : ℝ), foldedIntegrand S q y)
      (Set.Ioo (1 : ℝ) 2) := by
    intro S q z0 hz0
    have hz0_pos : 0 < z0 := by linarith [hz0.1]
    have hx0_pos : 0 < 1 - 1 / z0 := by have := (div_lt_one hz0_pos).mpr hz0.1; linarith
    let δ : ℝ := (1 - 1 / z0) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hδ_lt : δ < 1 / 2 := by
      have h1 : 1 - 1 / z0 < 1 / 2 := by
        have : (1 / 2 : ℝ) < 1 / z0 := by rw [div_lt_div_iff₀ (by norm_num) hz0_pos]; linarith [hz0.2]
        linarith
      dsimp only [δ]; linarith
    -- On `x ∈ (δ, 1/2)`, `∫_x^(1/2) g = (∫_δ^(1/2) g) - (∫_δ^x g)`, which is continuous in `x`!
    have hcont_g : ContinuousOn (foldedIntegrand S q) (Set.Icc δ (1 / 2 : ℝ)) :=
      (continuousOn_foldedIntegrand S q).mono fun y hy ↦ ⟨lt_of_lt_of_le hδ_pos hy.1, by linarith [hy.2]⟩
    have hint_g : IntervalIntegrable (foldedIntegrand S q) volume δ (1 / 2 : ℝ) :=
      hcont_g.intervalIntegrable_of_Icc (le_of_lt hδ_lt)
    have hprim_cont : ContinuousOn (fun x : ℝ ↦ ∫ y in δ..x, foldedIntegrand S q y)
        (Set.Icc δ (1 / 2 : ℝ)) := by
      have h := intervalIntegral.continuousOn_primitive_interval'
        (f := foldedIntegrand S q) (μ := volume) (b₁ := δ) (b₂ := 1 / 2)
        hint_g (Set.left_mem_uIcc)
      rwa [Set.uIcc_of_le (le_of_lt hδ_lt)] at h
    have hsub_cont : ContinuousAt (fun x : ℝ ↦ (∫ y in δ..(1 / 2 : ℝ), foldedIntegrand S q y) -
        ∫ y in δ..x, foldedIntegrand S q y) (1 - 1 / z0) := by
      have hmem_Ioo : 1 - 1 / z0 ∈ Set.Ioo δ (1 / 2 : ℝ) := by
        refine ⟨by dsimp only [δ]; linarith, ?_⟩
        have : (1 / 2 : ℝ) < 1 / z0 := by rw [div_lt_div_iff₀ (by norm_num) hz0_pos]; linarith [hz0.2]
        linarith
      have hnhds : Set.Icc δ (1 / 2 : ℝ) ∈ 𝓝 (1 - 1 / z0) :=
        Filter.mem_of_superset (Ioo_mem_nhds hmem_Ioo.1 hmem_Ioo.2) Ioo_subset_Icc_self
      exact continuousAt_const.sub (hprim_cont.continuousAt hnhds)
    have hmap_cont : ContinuousAt (fun z : ℝ ↦ 1 - 1 / z) z0 :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id (ne_of_gt hz0_pos))
    have hcomp_cont : ContinuousAt
        (fun z : ℝ ↦ (∫ y in δ..(1 / 2 : ℝ), foldedIntegrand S q y) -
          ∫ y in δ..(1 - 1 / z), foldedIntegrand S q y) z0 :=
      ContinuousAt.comp (f := fun z : ℝ ↦ 1 - 1 / z) hsub_cont hmap_cont
    have hev : (fun z : ℝ ↦ ∫ y in Set.Ioo (1 - 1 / z) (1 / 2 : ℝ), foldedIntegrand S q y) =ᶠ[𝓝 z0]
        (fun z : ℝ ↦ (∫ y in δ..(1 / 2 : ℝ), foldedIntegrand S q y) -
          ∫ y in δ..(1 - 1 / z), foldedIntegrand S q y) := by
      have hz_nhds : Set.Ioo (1 : ℝ) 2 ∈ 𝓝 z0 := Ioo_mem_nhds hz0.1 hz0.2
      have hx_nhds : ∀ᶠ z in 𝓝 z0, δ < 1 - 1 / z :=
        hmap_cont.eventually (Ioi_mem_nhds (by dsimp only [δ]; linarith))
      filter_upwards [hz_nhds, hx_nhds] with z hz hxz
      have hz_pos : 0 < z := by linarith [hz.1]
      have hx_lt : 1 - 1 / z < 1 / 2 := by
        have : (1 / 2 : ℝ) < 1 / z := by rw [div_lt_div_iff₀ (by norm_num) hz_pos]; linarith [hz.2]
        linarith
      have h1 : IntervalIntegrable (foldedIntegrand S q) volume δ (1 - 1 / z) :=
        (hcont_g.mono (Set.Icc_subset_Icc_right (le_of_lt hx_lt))).intervalIntegrable_of_Icc (le_of_lt hxz)
      have h2 : IntervalIntegrable (foldedIntegrand S q) volume (1 - 1 / z) (1 / 2 : ℝ) :=
        (hcont_g.mono (Set.Icc_subset_Icc_left (le_of_lt hxz))).intervalIntegrable_of_Icc (le_of_lt hx_lt)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hx_lt)]
      linarith
    exact (hcomp_cont.congr hev.symm).continuousWithinAt
  refine ContinuousOn.congr ?_ (fun z hz ↦ kernelRatio_eq_folded ha hα hβ ha1 hb1 hc1 hd1 hz)
  refine continuousOn_const.mul ((hint_cont _ _).div (hint_cont _ _) fun z hz ↦ ?_)
  have hz_pos : 0 < z := by linarith [hz.1]
  have h1m_pos : 0 < 1 - 1 / z := by have := (div_lt_one hz_pos).mpr hz.1; linarith
  have h1m_lt : 1 - 1 / z < 1 / 2 := by
    have : (1 / 2 : ℝ) < 1 / z := by rw [div_lt_div_iff₀ (by norm_num) hz_pos]; linarith [hz.2]
    linarith
  exact ne_of_gt (integral_foldedIntegrand_pos _ _ h1m_pos h1m_lt)

/-- **Strict decrease of `R(z) = |K_{a,d}(z)| / |K_{b,c}(z)|` on `(1, 2)`** (proved directly
via integral splitting and the purely algebraic monotonicity of the folded density ratio). -/
theorem strictAntiOn_kernelRatio {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (ha1 : a ≠ 1) (hb1 : a + α ≠ 1) (hc1 : a + β ≠ 1) (hd1 : a + α + β ≠ 1) :
    StrictAntiOn (kernelRatio a α β) (Set.Ioo (1 : ℝ) 2) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rw [kernelRatio_eq_folded ha hα hβ ha1 hb1 hc1 hd1 hz₁,
    kernelRatio_eq_folded ha hα hβ ha1 hb1 hc1 hd1 hz₂]
  have hG_ne : ∀ w : ℝ, 0 < w → w ≠ 1 → Real.Gamma (w - 1) ≠ 0 := by
    intro w hw hw1
    have h1 := Real.Gamma_add_one (sub_ne_zero.mpr hw1)
    rw [sub_add_cancel] at h1
    intro h0; rw [h0, mul_zero] at h1
    exact ne_of_gt (Real.Gamma_pos_of_pos hw) h1
  have hC_pos : 0 < |Real.Gamma (a + α - 1) * Real.Gamma (a + β - 1)| /
      |Real.Gamma (a - 1) * Real.Gamma (a + α + β - 1)| :=
    div_pos (abs_pos.mpr (mul_ne_zero (hG_ne _ (by linarith) hb1) (hG_ne _ (by linarith) hc1)))
      (abs_pos.mpr (mul_ne_zero (hG_ne _ ha ha1) (hG_ne _ (by linarith) hd1)))
  refine mul_lt_mul_of_pos_left ?_ hC_pos
  let S : ℝ := (2 * a + α + β) / 2 - 2
  let q_out : ℝ := (α + β) / 2
  let q_in : ℝ := |α - β| / 2
  have hq_lt : q_in < q_out := by
    dsimp only [q_in, q_out]
    have : |α - β| < α + β := by rw [abs_lt]; constructor <;> linarith
    linarith
  have hq_nn : 0 ≤ q_in := by dsimp only [q_in]; positivity
  let x₁ : ℝ := 1 - 1 / z₁
  let x₂ : ℝ := 1 - 1 / z₂
  have hz₁_pos : 0 < z₁ := by linarith [hz₁.1]
  have hz₂_pos : 0 < z₂ := by linarith [hz₂.1]
  have hx₁_pos : 0 < x₁ := by dsimp only [x₁]; have := (div_lt_one hz₁_pos).mpr hz₁.1; linarith
  have hx₁₂ : x₁ < x₂ := by
    dsimp only [x₁, x₂]
    have : 1 / z₂ < 1 / z₁ := by rw [div_lt_div_iff₀ hz₂_pos hz₁_pos]; linarith
    linarith
  have hx₂_lt : x₂ < 1 / 2 := by
    dsimp only [x₂]
    have : (1 / 2 : ℝ) < 1 / z₂ := by rw [div_lt_div_iff₀ (by norm_num) hz₂_pos]; linarith [hz₂.2]
    linarith
  -- Pointwise ratio `φ(y) = foldedIntegrand S q_out y / foldedIntegrand S q_in y` is strictly decreasing on `(0, 1/2)`.
  let φ : ℝ → ℝ := fun y ↦
    (Real.exp (q_out * Real.log ((1 - y) / y)) + Real.exp (-(q_out * Real.log ((1 - y) / y)))) /
    (Real.exp (q_in * Real.log ((1 - y) / y)) + Real.exp (-(q_in * Real.log ((1 - y) / y))))
  have hφ_anti : StrictAntiOn φ (Set.Ioo (0 : ℝ) (1 / 2 : ℝ)) := by
    intro y₁ hy₁ y₂ hy₂ hy
    have hw_lt : Real.log ((1 - y₂) / y₂) < Real.log ((1 - y₁) / y₁) := by
      refine Real.log_lt_log (div_pos (by linarith [hy₂.2]) hy₂.1) ?_
      rw [div_lt_div_iff₀ hy₂.1 hy₁.1]; nlinarith
    have hw₂_pos : 0 < Real.log ((1 - y₂) / y₂) :=
      Real.log_pos ((one_lt_div hy₂.1).mpr (by linarith [hy₂.2]))
    have hw₁_pos : 0 < Real.log ((1 - y₁) / y₁) := lt_trans hw₂_pos hw_lt
    exact strictMonoOn_coshSum_ratio hq_nn hq_lt hw₂_pos hw₁_pos hw_lt
  have hfact : ∀ y ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ),
      foldedIntegrand S q_out y = φ y * foldedIntegrand S q_in y := by
    intro y hy
    unfold foldedIntegrand φ
    have hden : Real.exp (q_in * Real.log ((1 - y) / y)) + Real.exp (-(q_in * Real.log ((1 - y) / y))) ≠ 0 :=
      ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _))
    have hneg1 : -q_out * Real.log ((1 - y) / y) = -(q_out * Real.log ((1 - y) / y)) := by ring
    have hneg2 : -q_in * Real.log ((1 - y) / y) = -(q_in * Real.log ((1 - y) / y)) := by ring
    rw [hneg1, hneg2]
    field_simp [hden]
  -- Split integrals over `(x₁, 1/2) = (x₁, x₂) ∪ (x₂, 1/2)`.
  have hsplit_int : ∀ q : ℝ,
      (∫ y in Set.Ioo x₁ (1 / 2 : ℝ), foldedIntegrand S q y) =
        (∫ y in Set.Ioo x₁ x₂, foldedIntegrand S q y) +
        (∫ y in Set.Ioo x₂ (1 / 2 : ℝ), foldedIntegrand S q y) := by
    intro q
    have hcont : ContinuousOn (foldedIntegrand S q) (Set.Icc x₁ (1 / 2 : ℝ)) :=
      (continuousOn_foldedIntegrand S q).mono fun y hy ↦ ⟨lt_of_lt_of_le hx₁_pos hy.1, by linarith [hy.2]⟩
    have h1 : IntervalIntegrable (foldedIntegrand S q) volume x₁ x₂ :=
      (hcont.mono (Set.Icc_subset_Icc_right (le_of_lt hx₂_lt))).intervalIntegrable_of_Icc (le_of_lt hx₁₂)
    have h2 : IntervalIntegrable (foldedIntegrand S q) volume x₂ (1 / 2 : ℝ) :=
      (hcont.mono (Set.Icc_subset_Icc_left (le_of_lt hx₁₂))).intervalIntegrable_of_Icc (le_of_lt hx₂_lt)
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt (lt_trans hx₁₂ hx₂_lt)),
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_of_le (le_of_lt hx₁₂),
      intervalIntegral.integral_of_le (le_of_lt hx₂_lt),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let A₁ := ∫ y in Set.Ioo x₁ x₂, foldedIntegrand S q_out y
  let B₁ := ∫ y in Set.Ioo x₁ x₂, foldedIntegrand S q_in y
  let A₂ := ∫ y in Set.Ioo x₂ (1 / 2 : ℝ), foldedIntegrand S q_out y
  let B₂ := ∫ y in Set.Ioo x₂ (1 / 2 : ℝ), foldedIntegrand S q_in y
  have hB₂_pos : 0 < B₂ := integral_foldedIntegrand_pos S q_in (lt_trans hx₁_pos hx₁₂) hx₂_lt
  have hB₁_pos : 0 < B₁ := by
    have hcont : ContinuousOn (foldedIntegrand S q_in) (Set.Icc x₁ x₂) :=
      (continuousOn_foldedIntegrand S q_in).mono fun y hy ↦ ⟨lt_of_lt_of_le hx₁_pos hy.1, by linarith [hy.2, hx₂_lt]⟩
    obtain ⟨y0, hy0, hy0_min⟩ := isCompact_Icc.exists_isMinOn ⟨x₁, le_rfl, le_of_lt hx₁₂⟩ hcont
    have hc : 0 < foldedIntegrand S q_in y0 :=
      foldedIntegrand_pos (lt_of_lt_of_le hx₁_pos hy0.1) (by linarith [hy0.2, hx₂_lt])
    have hle : (∫ _ in Set.Ioo x₁ x₂, foldedIntegrand S q_in y0) ≤ B₁ :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        measurableSet_Ioo fun y hy ↦ hy0_min ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)] at hle
    nlinarith
  -- Strict inequalities `φ x₂ * B₁ < A₁` and `A₂ < φ x₂ * B₂`!
  have hcont_out1 : ContinuousOn (foldedIntegrand S q_out) (Set.Icc x₁ x₂) :=
    (continuousOn_foldedIntegrand S q_out).mono fun y hy ↦ ⟨lt_of_lt_of_le hx₁_pos hy.1, by linarith [hy.2, hx₂_lt]⟩
  have hcont_in1 : ContinuousOn (foldedIntegrand S q_in) (Set.Icc x₁ x₂) :=
    (continuousOn_foldedIntegrand S q_in).mono fun y hy ↦ ⟨lt_of_lt_of_le hx₁_pos hy.1, by linarith [hy.2, hx₂_lt]⟩
  have hcont_out2 : ContinuousOn (foldedIntegrand S q_out) (Set.Icc x₂ (1 / 2 : ℝ)) :=
    (continuousOn_foldedIntegrand S q_out).mono fun y hy ↦ ⟨lt_of_lt_of_le (lt_trans hx₁_pos hx₁₂) hy.1, by linarith [hy.2]⟩
  have hcont_in2 : ContinuousOn (foldedIntegrand S q_in) (Set.Icc x₂ (1 / 2 : ℝ)) :=
    (continuousOn_foldedIntegrand S q_in).mono fun y hy ↦ ⟨lt_of_lt_of_le (lt_trans hx₁_pos hx₁₂) hy.1, by linarith [hy.2]⟩
  have hA₁_gt : φ x₂ * B₁ < A₁ := by
    have hdiff_cont : ContinuousOn (fun y ↦ foldedIntegrand S q_out y - φ x₂ * foldedIntegrand S q_in y)
        (Set.Icc x₁ x₂) := hcont_out1.sub (continuousOn_const.mul hcont_in1)
    have hdiff_int : IntegrableOn (fun y ↦ foldedIntegrand S q_out y - φ x₂ * foldedIntegrand S q_in y)
        (Set.Ioo x₁ x₂) := hdiff_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hpos_on : ∀ y ∈ Set.Ioo x₁ x₂, 0 < foldedIntegrand S q_out y - φ x₂ * foldedIntegrand S q_in y := by
      intro y hy
      have hy_Ioo : y ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) := ⟨lt_trans hx₁_pos hy.1, lt_trans hy.2 hx₂_lt⟩
      rw [hfact y hy_Ioo]
      have hφ_gt : φ x₂ < φ y := hφ_anti hy_Ioo ⟨lt_trans hx₁_pos hx₁₂, hx₂_lt⟩ hy.2
      have hin_pos : 0 < foldedIntegrand S q_in y := foldedIntegrand_pos hy_Ioo.1 (by linarith [hy_Ioo.2])
      nlinarith
    let xm : ℝ := (x₁ + x₂) / 2
    have hsub_pos : 0 < ∫ y in Set.Ioo x₁ x₂, (foldedIntegrand S q_out y - φ x₂ * foldedIntegrand S q_in y) := by
      have hcompact : ContinuousOn (fun y ↦ foldedIntegrand S q_out y - φ x₂ * foldedIntegrand S q_in y)
          (Set.Icc ((3 * x₁ + x₂) / 4) ((x₁ + 3 * x₂) / 4)) :=
        hdiff_cont.mono fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      obtain ⟨y0, hy0, hy0_min⟩ := isCompact_Icc.exists_isMinOn
        ⟨xm, by dsimp only [xm]; linarith, by dsimp only [xm]; linarith⟩ hcompact
      have hc : 0 < foldedIntegrand S q_out y0 - φ x₂ * foldedIntegrand S q_in y0 :=
        hpos_on y0 ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
      have hsub : Set.Ioo ((3 * x₁ + x₂) / 4) ((x₁ + 3 * x₂) / 4) ⊆ Set.Ioo x₁ x₂ :=
        fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hle1 : (∫ _ in Set.Ioo ((3 * x₁ + x₂) / 4) ((x₁ + 3 * x₂) / 4),
            foldedIntegrand S q_out y0 - φ x₂ * foldedIntegrand S q_in y0) ≤
          ∫ y in Set.Ioo ((3 * x₁ + x₂) / 4) ((x₁ + 3 * x₂) / 4),
            (foldedIntegrand S q_out y - φ x₂ * foldedIntegrand S q_in y) :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          (hdiff_int.mono_set hsub) measurableSet_Ioo
          fun y hy ↦ hy0_min ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hle2 : (∫ y in Set.Ioo ((3 * x₁ + x₂) / 4) ((x₁ + 3 * x₂) / 4),
            (foldedIntegrand S q_out y - φ x₂ * foldedIntegrand S q_in y)) ≤
          ∫ y in Set.Ioo x₁ x₂, (foldedIntegrand S q_out y - φ x₂ * foldedIntegrand S q_in y) :=
        MeasureTheory.setIntegral_mono_set hdiff_int
          (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ le_of_lt (hpos_on y hy))
          (Eventually.of_forall hsub)
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)] at hle1
      have hlen : 0 < (x₁ + 3 * x₂) / 4 - (3 * x₁ + x₂) / 4 := by linarith
      nlinarith
    rw [integral_sub (hcont_out1.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((hcont_in1.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul (φ x₂)),
      integral_const_mul] at hsub_pos
    linarith
  have hA₂_le : A₂ ≤ φ x₂ * B₂ := by
    have hle : A₂ ≤ ∫ y in Set.Ioo x₂ (1 / 2 : ℝ), φ x₂ * foldedIntegrand S q_in y := by
      refine setIntegral_mono_on (hcont_out2.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((hcont_in2.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul (φ x₂))
        measurableSet_Ioo fun y hy ↦ ?_
      have hy_Ioo : y ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) := ⟨lt_trans (lt_trans hx₁_pos hx₁₂) hy.1, hy.2⟩
      rw [hfact y hy_Ioo]
      have hφ_lt : φ y < φ x₂ := hφ_anti ⟨lt_trans hx₁_pos hx₁₂, hx₂_lt⟩ hy_Ioo hy.1
      have hin_pos : 0 < foldedIntegrand S q_in y := foldedIntegrand_pos hy_Ioo.1 (by linarith [hy_Ioo.2])
      nlinarith
    rwa [integral_const_mul] at hle
  -- Combine `A₂ * B₁ < A₁ * B₂`!
  change A₂ / B₂ < (∫ y in Set.Ioo x₁ (1 / 2 : ℝ), foldedIntegrand S q_out y) /
    (∫ y in Set.Ioo x₁ (1 / 2 : ℝ), foldedIntegrand S q_in y)
  rw [hsplit_int q_out, hsplit_int q_in]
  change A₂ / B₂ < (A₁ + A₂) / (B₁ + B₂)
  rw [div_lt_div_iff₀ hB₂_pos (add_pos hB₁_pos hB₂_pos)]
  nlinarith

/-- For `a > 1`, `kernelRatio a α β z → 1` as `z → 1⁺`, hence `kernelRatio a α β z < 1` on `(1, 2)`. -/
lemma kernelRatio_lt_one_of_one_lt {a α β z : ℝ} (ha : 1 < a) (hα : 0 < α) (hβ : 0 < β)
    (hz : z ∈ Set.Ioo (1 : ℝ) 2) :
    kernelRatio a α β z < 1 := by
  have ha0 : 0 < a := by linarith
  have ha1 : a ≠ 1 := ne_of_gt ha
  have hb1 : a + α ≠ 1 := by linarith
  have hc1 : a + β ≠ 1 := by linarith
  have hd1 : a + α + β ≠ 1 := by linarith
  have hanti := strictAntiOn_kernelRatio ha0 hα hβ ha1 hb1 hc1 hd1
  -- Show `Tendsto (kernelRatio a α β) (𝓝[>] 1) (𝓝 1)`.
  have hlim_int : ∀ u v : ℝ, 1 < u → 1 < v →
      Tendsto (fun z : ℝ ↦ ∫ y in Set.Ioo (1 - 1 / z) (1 / 2 : ℝ),
        foldedIntegrand ((u + v) / 2 - 2) (|u - v| / 2) y)
        (𝓝[>] (1 : ℝ)) (𝓝 (Real.Gamma (u - 1) * Real.Gamma (v - 1) / Real.Gamma (u + v - 2))) := by
    intro u v hu hv
    have hu1 : 0 < u - 1 := by linarith
    have hv1 : 0 < v - 1 := by linarith
    -- Full integral on `(0, 1/2)` equals `B(u - 1, v - 1)` by folding `(0, 1)`.
    have hint_uv : IntegrableOn (fun y : ℝ ↦ y ^ (u - 2) * (1 - y) ^ (v - 2)) (Set.Ioo (0 : ℝ) 1) := by
      simpa [show u - 1 - 1 = u - 2 by ring, show v - 1 - 1 = v - 2 by ring] using
        integrableOn_beta_Ioo hu1 hv1
    have hint_vu : IntegrableOn (fun y : ℝ ↦ (1 - y) ^ (u - 2) * y ^ (v - 2)) (Set.Ioo (0 : ℝ) 1) := by
      refine (integrableOn_beta_Ioo hv1 hu1).congr_fun (fun y _ ↦ ?_) measurableSet_Ioo
      have h1 : v - 1 - 1 = v - 2 := by ring
      have h2 : u - 1 - 1 = u - 2 := by ring
      rw [h1, h2, mul_comm]
    have hint_fold : IntegrableOn (foldedIntegrand ((u + v) / 2 - 2) (|u - v| / 2))
        (Set.Ioo (0 : ℝ) (1 / 2 : ℝ)) := by
      have h1 := (hint_uv.add hint_vu).mono_set (Set.Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1))
      refine h1.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
      exact (foldedIntegrand_eq_sum hy.1 (by linarith [hy.2])).symm
    have hfull_eq : (∫ y in Set.Ioo (0 : ℝ) (1 / 2 : ℝ),
        foldedIntegrand ((u + v) / 2 - 2) (|u - v| / 2) y) =
        Real.Gamma (u - 1) * Real.Gamma (v - 1) / Real.Gamma (u + v - 2) := by
      have hbeta := real_betaIntegral_eq hu1 hv1
      have harg : (u - 1) + (v - 1) = u + v - 2 := by ring
      have harg1 : u - 1 - 1 = u - 2 := by ring
      have harg2 : v - 1 - 1 = v - 2 := by ring
      rw [harg, harg1, harg2] at hbeta
      rw [← hbeta]
      have hsplit : (∫ y in Set.Ioo (0 : ℝ) 1, y ^ (u - 2) * (1 - y) ^ (v - 2)) =
          (∫ y in Set.Ioo (0 : ℝ) (1 / 2 : ℝ), y ^ (u - 2) * (1 - y) ^ (v - 2)) +
          (∫ y in Set.Ioo (1 / 2 : ℝ) 1, y ^ (u - 2) * (1 - y) ^ (v - 2)) := by
        have hI1 : IntervalIntegrable (fun y : ℝ ↦ y ^ (u - 2) * (1 - y) ^ (v - 2)) volume 0 (1 / 2 : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
            (hint_uv.mono_set (Set.Ioo_subset_Ioo_right (by norm_num)))
        have hI2 : IntervalIntegrable (fun y : ℝ ↦ y ^ (u - 2) * (1 - y) ^ (v - 2)) volume (1 / 2 : ℝ) 1 :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).mpr
            (hint_uv.mono_set (Set.Ioo_subset_Ioo_left (by norm_num)))
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one,
          ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
          intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hrefl : (∫ y in Set.Ioo (1 / 2 : ℝ) 1, y ^ (u - 2) * (1 - y) ^ (v - 2)) =
          ∫ y in Set.Ioo (0 : ℝ) (1 / 2 : ℝ), (1 - y) ^ (u - 2) * y ^ (v - 2) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hsub := intervalIntegral.integral_comp_sub_left
          (f := fun y : ℝ ↦ y ^ (u - 2) * (1 - y) ^ (v - 2)) (a := (0 : ℝ)) (b := 1 / 2) 1
        have h1 : 1 - (1 / 2 : ℝ) = 1 / 2 := by ring
        rw [h1, sub_zero] at hsub
        rw [← hsub]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [sub_sub_cancel]
      rw [hsplit, hrefl, ← integral_add
        (hint_uv.mono_set (Set.Ioo_subset_Ioo_right (by norm_num)))
        (hint_vu.mono_set (Set.Ioo_subset_Ioo_right (by norm_num)))]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      exact foldedIntegrand_eq_sum hy.1 (by linarith [hy.2])
    rw [← hfull_eq]
    -- Dominated convergence on `(0, 1/2)` as `z → 1⁺`!
    have hmap : Tendsto (fun z : ℝ ↦ 1 - 1 / z) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℝ ↦ 1 - 1 / z) 1 :=
        continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hIoo_ev : ∀ᶠ z in 𝓝[>] (1 : ℝ), z ∈ Set.Ioo (1 : ℝ) 2 := by
      have hlt2 : ∀ᶠ z in 𝓝[>] (1 : ℝ), z < 2 :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
      filter_upwards [self_mem_nhdsWithin, hlt2] with z h1 h2
      exact ⟨h1, h2⟩
    let F : ℝ → ℝ → ℝ := fun z ↦
      (Set.Ioo (1 - 1 / z) (1 / 2 : ℝ)).indicator (foldedIntegrand ((u + v) / 2 - 2) (|u - v| / 2))
    have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioo (0 : ℝ) (1 / 2 : ℝ))) (l := 𝓝[>] (1 : ℝ)) (F := F)
      (f := foldedIntegrand ((u + v) / 2 - 2) (|u - v| / 2))
      (bound := fun y ↦ ‖foldedIntegrand ((u + v) / 2 - 2) (|u - v| / 2) y‖)
      (Eventually.of_forall fun z ↦ hint_fold.aestronglyMeasurable.indicator measurableSet_Ioo)
      (Eventually.of_forall fun z ↦ Eventually.of_forall fun y ↦ by
        dsimp only [F]
        exact norm_indicator_le_norm_self _ _)
      hint_fold.norm
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hlt_y : ∀ᶠ z in 𝓝[>] (1 : ℝ), 1 - 1 / z < y := hmap.eventually (Iio_mem_nhds hy.1)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlt_y] with z hzy
        dsimp only [F]
        rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hzy, hy.2⟩)])
    refine hdom.congr' ?_
    filter_upwards [hIoo_ev] with z hz
    dsimp only [F]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
    have hz_pos : 0 < z := by linarith [hz.1]
    have h1m_pos : 0 < 1 - 1 / z := by have := (div_lt_one hz_pos).mpr hz.1; linarith
    have hinter : Set.Ioo (0 : ℝ) (1 / 2 : ℝ) ∩ Set.Ioo (1 - 1 / z) (1 / 2 : ℝ) =
        Set.Ioo (1 - 1 / z) (1 / 2 : ℝ) :=
      Set.inter_eq_right.mpr fun y hy ↦ ⟨lt_trans h1m_pos hy.1, hy.2⟩
    rw [hinter]
  have hlim_out := hlim_int a (a + α + β) ha (by linarith)
  have hlim_in := hlim_int (a + α) (a + β) (by linarith) (by linarith)
  have hS1 : (a + (a + α + β)) / 2 - 2 = (2 * a + α + β) / 2 - 2 := by ring
  have hS2 : ((a + α) + (a + β)) / 2 - 2 = (2 * a + α + β) / 2 - 2 := by ring
  have hq1 : |a - (a + α + β)| / 2 = (α + β) / 2 := by
    have : a - (a + α + β) = -(α + β) := by ring
    rw [this, abs_neg, abs_of_pos (by linarith)]
  have hq2 : |(a + α) - (a + β)| / 2 = |α - β| / 2 := by congr 2; ring
  rw [hS1, hq1] at hlim_out
  rw [hS2, hq2] at hlim_in
  have hGad_pos : 0 < Real.Gamma (a - 1) * Real.Gamma (a + α + β - 1) :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hGbc_pos : 0 < Real.Gamma (a + α - 1) * Real.Gamma (a + β - 1) :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hGsum_pos : 0 < Real.Gamma ((a + α) + (a + β) - 2) := Real.Gamma_pos_of_pos (by linarith)
  have hlim_R : Tendsto (kernelRatio a α β) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hdiv := (hlim_out.div hlim_in (ne_of_gt (div_pos hGbc_pos hGsum_pos))).const_mul
      (|Real.Gamma (a + α - 1) * Real.Gamma (a + β - 1)| /
        |Real.Gamma (a - 1) * Real.Gamma (a + α + β - 1)|)
    have hval1 : (|Real.Gamma (a + α - 1) * Real.Gamma (a + β - 1)| /
          |Real.Gamma (a - 1) * Real.Gamma (a + α + β - 1)|) *
        ((Real.Gamma (a - 1) * Real.Gamma (a + α + β - 1) / Real.Gamma (a + (a + α + β) - 2)) /
          (Real.Gamma (a + α - 1) * Real.Gamma (a + β - 1) / Real.Gamma ((a + α) + (a + β) - 2))) = 1 := by
      have heq : a + (a + α + β) - 2 = (a + α) + (a + β) - 2 := by ring
      have hGa : Real.Gamma (a - 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
      have hGb : Real.Gamma (a + α - 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
      have hGc : Real.Gamma (a + β - 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
      have hGd : Real.Gamma (a + α + β - 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
      rw [heq, abs_of_pos hGbc_pos, abs_of_pos hGad_pos]
      field_simp [hGa, hGb, hGc, hGd, ne_of_gt hGsum_pos]
    rw [hval1] at hdiv
    refine hdiv.congr' ?_
    have hlt2 : ∀ᶠ w in 𝓝[>] (1 : ℝ), w < 2 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [self_mem_nhdsWithin, hlt2] with w hw1 hw2
    exact (kernelRatio_eq_folded ha0 hα hβ ha1 hb1 hc1 hd1 ⟨hw1, hw2⟩).symm
  -- Since `R` is strictly decreasing on `(1, 2)` and `R(w) → 1` as `w → 1⁺`, `R(z) < 1`!
  let zm : ℝ := (1 + z) / 2
  have hzm_Ioo : zm ∈ Set.Ioo (1 : ℝ) 2 := ⟨by dsimp only [zm]; linarith [hz.1], by dsimp only [zm]; linarith [hz.2]⟩
  have hR_lt_zm : kernelRatio a α β z < kernelRatio a α β zm :=
    hanti hzm_Ioo hz (by dsimp only [zm]; linarith [hz.1])
  have hzm_le1 : kernelRatio a α β zm ≤ 1 := by
    have hev : ∀ᶠ w in 𝓝[>] (1 : ℝ), kernelRatio a α β zm ≤ kernelRatio a α β w := by
      have hlt_zm : ∀ᶠ w in 𝓝[>] (1 : ℝ), w < zm :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hzm_Ioo.1)
      filter_upwards [self_mem_nhdsWithin, hlt_zm] with w hw1 hw2
      exact le_of_lt (hanti ⟨hw1, lt_trans hw2 hzm_Ioo.2⟩ hzm_Ioo hw2)
    exact ge_of_tendsto hlim_R hev
  linarith

/-! ### Strict positivity of unit-weight coefficients for `d ≥ 1` -/

private lemma integral_Ioo_one_two_pos_of_pos {f : ℝ → ℝ}
    (hint : IntegrableOn f (Set.Ioo (1 : ℝ) 2))
    (hpos : ∀ z ∈ Set.Ioo (1 : ℝ) 2, 0 < f z) :
    0 < ∫ z in Set.Ioo (1 : ℝ) 2, f z := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (1 : ℝ) 2)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ le_of_lt (hpos z hz)
  have hne : ¬ (f =ᵐ[volume.restrict (Set.Ioo (1 : ℝ) 2)] 0) := by
    intro hzero
    have heq : ∀ᵐ z ∂(volume.restrict (Set.Ioo (1 : ℝ) 2)), False := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hzero] with z hz hz0
      exact ne_of_gt (hpos z hz) hz0
    have hvol : volume.restrict (Set.Ioo (1 : ℝ) 2) Set.univ = 0 := by
      rw [ae_iff] at heq
      simp at heq
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hvol
    norm_num at hvol
  have hge : 0 ≤ ∫ z in Set.Ioo (1 : ℝ) 2, f z := integral_nonneg_of_ae hnn
  refine lt_of_le_of_ne hge fun h0 ↦ hne ?_
  exact (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0.symm

/-- **Unit-weight sufficiency (`d ≥ 1`)**: for every `a, α, β > 0` with `a + α + β ≥ 1` and every
degree `m : ℕ`, `[x^m] D > 0` strictly. -/
theorem turanCoeff_unit_pos_of_one_le_d {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hd : 1 ≤ a + α + β) (m : ℕ) :
    0 < turanCoeff a α β unitSeq m := by
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  suffices h : 0 < ∫ z in Set.Ioo (1 : ℝ) 2, (2 - z) ^ m * diffKernel a α β z by
    rw [← turanCoeff_unit_eq_integral ha hα hβ m] at h
    nlinarith
  have hL_int : IntegrableOn (diffKernel a α β) (Set.Ioo (1 : ℝ) 2) :=
    integrableOn_diffKernel ha hα hβ
  have hpow_int : IntegrableOn (fun z : ℝ ↦ (2 - z) ^ m * diffKernel a α β z) (Set.Ioo (1 : ℝ) 2) := by
    have h1 := integrableOn_pow_mul_triangleKernel (by linarith : 0 < a + α) (by linarith : 0 < a + β) m
    have h2 := integrableOn_pow_mul_triangleKernel ha (by linarith : 0 < a + α + β) m
    refine IntegrableOn.congr_fun (h1.sub h2) (fun z _ ↦ ?_) measurableSet_Ioo
    dsimp only [Pi.sub_apply]; unfold diffKernel; ring
  have hI0_pos : 0 < ∫ z in Set.Ioo (1 : ℝ) 2, diffKernel a α β z := by
    have h0 := turanCoeff_unit_eq_integral ha hα hβ 0
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero] at h0
    rw [← h0]
    exact turanCoeff_unit_zero_pos ha hα hβ
  -- Helper: sign of `triangleKernel u v z` on `(1, 2)` is determined by `Γ(u - 1) * Γ(v - 1)`.
  have hK_sign : ∀ u v z : ℝ, z ∈ Set.Ioo (1 : ℝ) 2 →
      (0 < Real.Gamma (u - 1) * Real.Gamma (v - 1) → 0 < triangleKernel u v z) ∧
      (Real.Gamma (u - 1) * Real.Gamma (v - 1) < 0 → triangleKernel u v z < 0) := by
    intro u v z hz
    rw [triangleKernel_eq_folded u v hz]
    have hz_pos : 0 < z := by linarith [hz.1]
    have h1m_pos : 0 < 1 - 1 / z := by have := (div_lt_one hz_pos).mpr hz.1; linarith
    have h1m_lt : 1 - 1 / z < 1 / 2 := by
      have : (1 / 2 : ℝ) < 1 / z := by rw [div_lt_div_iff₀ (by norm_num) hz_pos]; linarith [hz.2]
      linarith
    have hfac : 0 < z ^ (u + v - 3) * ∫ y in Set.Ioo (1 - 1 / z) (1 / 2 : ℝ),
        foldedIntegrand ((u + v) / 2 - 2) (|u - v| / 2) y :=
      mul_pos (Real.rpow_pos_of_pos hz_pos _) (integral_foldedIntegrand_pos _ _ h1m_pos h1m_lt)
    constructor
    · intro hG; rw [mul_assoc]; exact mul_pos (inv_pos.mpr hG) hfac
    · intro hG; rw [mul_assoc]; exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr hG) hfac
  -- Case split on `a` vs `1` and `d` vs `1`.
  rcases lt_trichotomy a 1 with ha_lt | rfl | ha_gt
  · -- `a < 1`: split `d = 1` vs `1 < d`.
    rcases eq_or_lt_of_le hd with hd_eq | hd_gt
    · -- `d = 1`: `K_{a, 1} = 0` and `b, c ∈ (0, 1) → Γ(b-1), Γ(c-1) < 0 → K_{b,c} > 0`.
      refine integral_Ioo_one_two_pos_of_pos hpow_int fun z hz ↦ ?_
      have hKad0 : triangleKernel a (a + α + β) z = 0 := by
        unfold triangleKernel; rw [← hd_eq, sub_self, Real.Gamma_zero, mul_zero, inv_zero, zero_mul]
      have hGb : Real.Gamma (a + α - 1) < 0 := Gamma_neg_of_Ioo_neg_one_zero (by linarith) (by linarith)
      have hGc : Real.Gamma (a + β - 1) < 0 := Gamma_neg_of_Ioo_neg_one_zero (by linarith) (by linarith)
      have hKbc : 0 < triangleKernel (a + α) (a + β) z :=
        (hK_sign _ _ z hz).1 (mul_pos_of_neg_of_neg hGb hGc)
      have hL : 0 < diffKernel a α β z := by unfold diffKernel; linarith
      exact mul_pos (pow_pos (by linarith [hz.2]) m) hL
    · -- `a < 1 < d`: `K_{a,d} < 0` on `(1, 2)`.
      have hGad_neg : Real.Gamma (a - 1) * Real.Gamma (a + α + β - 1) < 0 :=
        mul_neg_of_neg_of_pos (Gamma_neg_of_Ioo_neg_one_zero (by linarith) (by linarith))
          (Real.Gamma_pos_of_pos (by linarith))
      by_cases hGbc_nonneg : 0 ≤ Real.Gamma (a + α - 1) * Real.Gamma (a + β - 1)
      · -- `K_{b,c} ≥ 0` and `K_{a,d} < 0`, so `L > 0` everywhere on `(1, 2)`!
        refine integral_Ioo_one_two_pos_of_pos hpow_int fun z hz ↦ ?_
        have hKad_neg : triangleKernel a (a + α + β) z < 0 := (hK_sign _ _ z hz).2 hGad_neg
        have hKbc_nn : 0 ≤ triangleKernel (a + α) (a + β) z := by
          rcases eq_or_lt_of_le hGbc_nonneg with h0 | hpos
          · unfold triangleKernel; rw [← h0, inv_zero, zero_mul]
          · exact le_of_lt ((hK_sign _ _ z hz).1 hpos)
        have hL : 0 < diffKernel a α β z := by unfold diffKernel; linarith
        exact mul_pos (pow_pos (by linarith [hz.2]) m) hL
      · -- `K_{b,c} < 0` and `K_{a,d} < 0`: `L = |K_{b,c}| * (R - 1)` with `R` continuous & strictly decreasing!
        push Not at hGbc_nonneg
        have hb1 : a + α ≠ 1 := by
          intro h; rw [h, sub_self, Real.Gamma_zero, zero_mul] at hGbc_nonneg; exact lt_irrefl 0 hGbc_nonneg
        have hc1 : a + β ≠ 1 := by
          intro h; rw [h, sub_self, Real.Gamma_zero, mul_zero] at hGbc_nonneg; exact lt_irrefl 0 hGbc_nonneg
        have hR_cont := continuousOn_kernelRatio ha hα hβ (ne_of_lt ha_lt) hb1 hc1 (ne_of_gt hd_gt)
        have hR_anti := strictAntiOn_kernelRatio ha hα hβ (ne_of_lt ha_lt) hb1 hc1 (ne_of_gt hd_gt)
        have hL_eq : ∀ z ∈ Set.Ioo (1 : ℝ) 2,
            diffKernel a α β z = |triangleKernel (a + α) (a + β) z| * (kernelRatio a α β z - 1) := by
          intro z hz
          have h1 : triangleKernel (a + α) (a + β) z < 0 := (hK_sign _ _ z hz).2 hGbc_nonneg
          have h2 : triangleKernel a (a + α + β) z < 0 := (hK_sign _ _ z hz).2 hGad_neg
          unfold diffKernel kernelRatio
          rw [abs_of_neg h1, abs_of_neg h2]
          have hne : triangleKernel (a + α) (a + β) z ≠ 0 := ne_of_lt h1
          field_simp [hne]
          ring
        by_cases hall : ∀ z ∈ Set.Ioo (1 : ℝ) 2, 1 ≤ kernelRatio a α β z
        · -- `R ≥ 1` everywhere on `(1, 2)` and strictly decreasing ⇒ `R > 1` everywhere on `(1, 2)`!
          refine integral_Ioo_one_two_pos_of_pos hpow_int fun z hz ↦ ?_
          have hR_gt1 : 1 < kernelRatio a α β z := by
            let z2 : ℝ := (z + 2) / 2
            have hz2 : z2 ∈ Set.Ioo (1 : ℝ) 2 := ⟨by dsimp only [z2]; linarith [hz.1], by dsimp only [z2]; linarith [hz.2]⟩
            exact lt_of_le_of_lt (hall z2 hz2) (hR_anti hz hz2 (by dsimp only [z2]; linarith [hz.2]))
          have hKbc_neg : triangleKernel (a + α) (a + β) z < 0 := (hK_sign _ _ z hz).2 hGbc_nonneg
          have hL : 0 < diffKernel a α β z := by
            rw [hL_eq z hz]; exact mul_pos (abs_pos.mpr (ne_of_lt hKbc_neg)) (by linarith)
          exact mul_pos (pow_pos (by linarith [hz.2]) m) hL
        · -- Some `z₂ ∈ (1, 2)` has `R(z₂) < 1`; some `z₁ ∈ (1, 2)` must have `R(z₁) > 1` (since `∫ L > 0`)!
          push Not at hall
          obtain ⟨z₂, hz₂, hRz₂⟩ := hall
          have hex_gt1 : ∃ z₁ ∈ Set.Ioo (1 : ℝ) 2, 1 < kernelRatio a α β z₁ := by
            by_contra hnone
            push Not at hnone
            have hle0 : (∫ z in Set.Ioo (1 : ℝ) 2, diffKernel a α β z) ≤ 0 := by
              refine integral_nonpos_of_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
              rw [hL_eq z hz]
              exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (by linarith [hnone z hz])
            linarith
          obtain ⟨z₁, hz₁, hRz₁⟩ := hex_gt1
          have hz₁₂ : z₁ < z₂ := by
            rcases lt_trichotomy z₁ z₂ with h | rfl | h
            · exact h
            · linarith
            · have := hR_anti hz₂ hz₁ h; linarith
          have hsub : Set.Icc z₁ z₂ ⊆ Set.Ioo (1 : ℝ) 2 :=
            fun z hz ↦ ⟨lt_of_lt_of_le hz₁.1 hz.1, lt_of_le_of_lt hz.2 hz₂.2⟩
          obtain ⟨z₀, hz₀_mem, hRz₀⟩ := intermediate_value_Icc' (le_of_lt hz₁₂) (hR_cont.mono hsub)
            ⟨le_of_lt hRz₂, le_of_lt hRz₁⟩
          have hz₀_Ioo : z₀ ∈ Set.Ioo (1 : ℝ) 2 := hsub hz₀_mem
          -- For every `z ∈ (1, 2)`, `((2 - z)^m - (2 - z₀)^m) * L(z) ≥ 0`!
          have hdom_ge : (2 - z₀) ^ m * (∫ z in Set.Ioo (1 : ℝ) 2, diffKernel a α β z) ≤
              ∫ z in Set.Ioo (1 : ℝ) 2, (2 - z) ^ m * diffKernel a α β z := by
            rw [← integral_const_mul]
            refine setIntegral_mono_on (hL_int.const_mul _) hpow_int measurableSet_Ioo fun z hz ↦ ?_
            have hprod_nn : 0 ≤ ((2 - z) ^ m - (2 - z₀) ^ m) * diffKernel a α β z := by
              rw [hL_eq z hz]
              rcases lt_trichotomy z z₀ with hlt | rfl | hgt
              · have h1 : (2 - z₀) ^ m ≤ (2 - z) ^ m :=
                  pow_le_pow_left₀ (by linarith [hz₀_Ioo.2]) (by linarith) m
                have h2 : 1 < kernelRatio a α β z := by rw [← hRz₀]; exact hR_anti hz hz₀_Ioo hlt
                exact mul_nonneg (by linarith) (mul_nonneg (abs_nonneg _) (by linarith))
              · simp
              · have h1 : (2 - z) ^ m ≤ (2 - z₀) ^ m :=
                  pow_le_pow_left₀ (by linarith [hz.2]) (by linarith) m
                have h2 : kernelRatio a α β z < 1 := by rw [← hRz₀]; exact hR_anti hz₀_Ioo hz hgt
                exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
                  (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (by linarith))
            linarith
          have hpos_z0 : 0 < (2 - z₀) ^ m * ∫ z in Set.Ioo (1 : ℝ) 2, diffKernel a α β z :=
            mul_pos (pow_pos (by linarith [hz₀_Ioo.2]) m) hI0_pos
          linarith
  · -- `a = 1`: `K_{1, d} = 0` and `b, c > 1 → K_{b, c} > 0`.
    refine integral_Ioo_one_two_pos_of_pos hpow_int fun z hz ↦ ?_
    have hKad0 : triangleKernel 1 (1 + α + β) z = 0 := by
      unfold triangleKernel; rw [sub_self, Real.Gamma_zero, zero_mul, inv_zero, zero_mul]
    have hKbc : 0 < triangleKernel (1 + α) (1 + β) z :=
      (hK_sign _ _ z hz).1 (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    have hL : 0 < diffKernel 1 α β z := by unfold diffKernel; linarith
    exact mul_pos (pow_pos (by linarith [hz.2]) m) hL
  · -- `a > 1`: `K_{b, c} > 0` and `R < 1` on `(1, 2)` ⇒ `L = K_{b,c} * (1 - R) > 0` everywhere!
    refine integral_Ioo_one_two_pos_of_pos hpow_int fun z hz ↦ ?_
    have hKbc : 0 < triangleKernel (a + α) (a + β) z :=
      (hK_sign _ _ z hz).1 (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    have hKad : 0 < triangleKernel a (a + α + β) z :=
      (hK_sign _ _ z hz).1 (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    have hRlt := kernelRatio_lt_one_of_one_lt ha_gt hα hβ hz
    unfold kernelRatio at hRlt
    rw [abs_of_pos hKad, abs_of_pos hKbc, div_lt_one hKbc] at hRlt
    have hL : 0 < diffKernel a α β z := by unfold diffKernel; linarith
    exact mul_pos (pow_pos (by linarith [hz.2]) m) hL

/-! ### Abel / layer-cake decomposition for general admissible sequences `h` (`d ≥ 1`) -/

/-- For an admissible sequence `h` and degree `m`, the symmetric product weights `w k = h k * h (m - k)`
are nondecreasing on `0 ≤ k ≤ m / 2`. -/
private lemma admissible_symm_weights_mono {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) (m : ℕ) :
    ∀ k : ℕ, k + 1 ≤ m / 2 → h k * h (m - k) ≤ h (k + 1) * h (m - (k + 1)) := by
  intro k hk
  by_cases h0 : h k = 0 ∨ h (m - k) = 0
  · rcases h0 with h1 | h2
    · rw [h1, zero_mul]; exact mul_nonneg (hh.nonneg _) (hh.nonneg _)
    · rw [h2, mul_zero]; exact mul_nonneg (hh.nonneg _) (hh.nonneg _)
  · push Not at h0
    have hk_pos : 0 < h k := lt_of_le_of_ne (hh.nonneg k) (Ne.symm h0.1)
    have hmk_pos : 0 < h (m - k) := lt_of_le_of_ne (hh.nonneg (m - k)) (Ne.symm h0.2)
    -- Every index `j ∈ [k, m - k]` has `h j > 0` by interval support!
    have hall_pos : ∀ j : ℕ, k ≤ j → j ≤ m - k → 0 < h j := fun j hj1 hj2 ↦
      hh.support_interval hj1 hj2 hk_pos hmk_pos
    -- On positive support, `h (j + 1) / h j` is nonincreasing in `j` by log-concavity.
    have hratio_step : ∀ j : ℕ, k ≤ j → j + 2 ≤ m - k →
        h (j + 2) / h (j + 1) ≤ h (j + 1) / h j := by
      intro j hj1 hj2
      have hp0 := hall_pos j hj1 (by omega)
      have hp1 := hall_pos (j + 1) (by omega) (by omega)
      rw [div_le_div_iff₀ hp1 hp0]
      nlinarith [hh.log_concave j]
    -- By induction on `r`, `h (k + r + 1) / h (k + r) ≤ h (k + 1) / h k` for `k + r + 1 ≤ m - k`.
    have hratio_le : ∀ r : ℕ, k + r + 1 ≤ m - k →
        h (k + r + 1) / h (k + r) ≤ h (k + 1) / h k := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have hstep := hratio_step (k + r) (by omega) (by omega)
        have hprev := ih (by omega)
        have heq1 : k + (r + 1) + 1 = k + r + 2 := by omega
        have heq2 : k + (r + 1) = k + r + 1 := by omega
        rw [heq1, heq2]
        exact le_trans hstep hprev
    have hgap : k + (m - 2 * k - 1) + 1 = m - k := by omega
    have hgap2 : k + (m - 2 * k - 1) = m - (k + 1) := by omega
    have hr := hratio_le (m - 2 * k - 1) (by omega)
    rw [hgap, hgap2] at hr
    have hpmk1 : 0 < h (m - (k + 1)) := hall_pos (m - (k + 1)) (by omega) (by omega)
    rw [div_le_div_iff₀ hpmk1 hk_pos] at hr
    linarith

/-- Layer-cake identity expressing `turanCoeff a α β h m` as a nonnegative linear combination of
shifted unit-weight coefficients `turanCoeff (a + j) α β unitSeq (m - 2 * j)` (`0 ≤ j ≤ m / 2`). -/
lemma turanCoeff_eq_layerCake (a α β : ℝ) (h : ℕ → ℝ) (m : ℕ) :
    let w : ℕ → ℝ := fun j ↦ h j * h (m - j)
    let dw : ℕ → ℝ := fun j ↦ if j = 0 then w 0 else w j - w (j - 1)
    turanCoeff a α β h m =
      ∑ j ∈ Finset.range (m / 2 + 1),
        dw j * turanCoeff (a + (j : ℝ)) α β unitSeq (m - 2 * j) := by
  intro w dw
  let K : ℕ → ℝ := fun k ↦
    (Real.Gamma ((k : ℝ) + (a + α)) * Real.Gamma (((m - k : ℕ) : ℝ) + (a + β)))⁻¹ -
    (Real.Gamma ((k : ℝ) + a) * Real.Gamma (((m - k : ℕ) : ℝ) + (a + α + β)))⁻¹
  -- Step 1: telescoping identity `w k = ∑_{j ≤ m/2, j ≤ k ≤ m - j} dw j` for `k ≤ m`.
  have htele : ∀ k ≤ m, w k =
      ∑ j ∈ Finset.range (m / 2 + 1), if j ≤ k ∧ k ≤ m - j then dw j else 0 := by
    intro k hk
    let r : ℕ := min k (m - k)
    have hr_le : r ≤ m / 2 := by dsimp only [r]; omega
    have hwr : w k = w r := by
      dsimp only [w, r]
      rcases le_total k (m - k) with hle | hge
      · rw [min_eq_left hle]
      · rw [min_eq_right hge, Nat.sub_sub_self hk, mul_comm]
    have hcond : ∀ j ∈ Finset.range (m / 2 + 1), (j ≤ k ∧ k ≤ m - j) ↔ j ≤ r := by
      intro j _
      dsimp only [r]
      omega
    have hfilter : (∑ j ∈ Finset.range (m / 2 + 1), if j ≤ k ∧ k ≤ m - j then dw j else 0) =
        ∑ j ∈ Finset.range (r + 1), dw j := by
      rw [← Finset.sum_filter]
      have hset : (Finset.range (m / 2 + 1)).filter (fun j ↦ j ≤ k ∧ k ≤ m - j) = Finset.range (r + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · intro ⟨_, h1, h2⟩; dsimp only [r]; omega
        · intro hj; dsimp only [r] at hj; refine ⟨by omega, by omega, by omega⟩
      rw [hset]
    rw [hfilter, hwr]
    have hsum_dw : ∀ t : ℕ, (∑ j ∈ Finset.range (t + 1), dw j) = w t := by
      intro t
      induction t with
      | zero => simp [dw]
      | succ t ih =>
        rw [Finset.sum_range_succ, ih]
        simp [dw]
    exact (hsum_dw r).symm
  -- Step 2: rewrite `turanCoeff a α β h m` and swap sums!
  have hLHS : turanCoeff a α β h m =
      ∑ j ∈ Finset.range (m / 2 + 1),
        dw j * ∑ k ∈ Finset.range (m + 1), if j ≤ k ∧ k ≤ m - j then K k else 0 := by
    unfold turanCoeff
    have h1 : (∑ k ∈ Finset.range (m + 1), w k * K k) =
        ∑ k ∈ Finset.range (m + 1),
          ∑ j ∈ Finset.range (m / 2 + 1), if j ≤ k ∧ k ≤ m - j then dw j * K k else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [htele k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    change (∑ k ∈ Finset.range (m + 1), w k * K k) = _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  rw [hLHS]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  congr 1
  -- Reindex `k = j + l` (`0 ≤ l ≤ m - 2 * j`) to match `turanCoeff (a + j) α β unitSeq (m - 2 * j)`.
  rw [← Finset.sum_filter]
  unfold turanCoeff unitSeq
  refine Finset.sum_bij (fun k _ ↦ k - j) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    omega
  · intro l hl
    rw [Finset.mem_range] at hl
    refine ⟨j + l, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have h1 : ((k - j : ℕ) : ℝ) + (a + (j : ℝ) + α) = (k : ℝ) + (a + α) := by
      rw [Nat.cast_sub hk.2.1]; ring
    have h2 : (((m - 2 * j - (k - j) : ℕ) : ℝ)) + (a + (j : ℝ) + β) =
        (((m - k : ℕ) : ℝ)) + (a + β) := by
      have hnat : m - 2 * j - (k - j) + j = m - k := by omega
      have hcast : (((m - 2 * j - (k - j) : ℕ) : ℝ)) + (j : ℝ) = ((m - k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have h3 : ((k - j : ℕ) : ℝ) + (a + (j : ℝ)) = (k : ℝ) + a := by
      rw [Nat.cast_sub hk.2.1]; ring
    have h4 : (((m - 2 * j - (k - j) : ℕ) : ℝ)) + (a + (j : ℝ) + α + β) =
        (((m - k : ℕ) : ℝ)) + (a + α + β) := by
      have hnat : m - 2 * j - (k - j) + j = m - k := by omega
      have hcast : (((m - 2 * j - (k - j) : ℕ) : ℝ)) + (j : ℝ) = ((m - k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    dsimp only [K]
    rw [h1, h2, h3, h4, one_mul, one_mul]

/-- **Sufficiency (`d ≥ 1`) for general admissible sequences — coefficients**:
every admissible sequence `h` has `[x^m] D_h ≥ 0` for every `m ≥ 0`. -/
theorem turanCoeff_nonneg_of_one_le_d {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hd : 1 ≤ a + α + β) {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) (m : ℕ) :
    0 ≤ turanCoeff a α β h m := by
  rw [turanCoeff_eq_layerCake a α β h m]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hj_le : j ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hunit : 0 < turanCoeff (a + (j : ℝ)) α β unitSeq (m - 2 * j) :=
    turanCoeff_unit_pos_of_one_le_d (by positivity) hα hβ (by linarith [Nat.cast_nonneg (α := ℝ) j]) _
  have hdw : 0 ≤ (if j = 0 then h 0 * h (m - 0) else h j * h (m - j) - h (j - 1) * h (m - (j - 1))) := by
    split_ifs with hj0
    · exact mul_nonneg (hh.nonneg _) (hh.nonneg _)
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hmono := admissible_symm_weights_mono hh m j' (by omega)
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      linarith
  exact mul_nonneg hdw (le_of_lt hunit)

/-- **Exact strict-positivity support criterion for `d ≥ 1`**:
`[x^m] D_h > 0` if and only if `h k * h (m - k) > 0` for some `0 ≤ k ≤ m`. -/
theorem turanCoeff_pos_iff_of_one_le_d {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hd : 1 ≤ a + α + β) {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) (m : ℕ) :
    0 < turanCoeff a α β h m ↔ ∃ k ≤ m, 0 < h k * h (m - k) := by
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : turanCoeff a α β h m = 0 := by
      unfold turanCoeff
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hle := hnone k hkm
      have hnn := mul_nonneg (hh.nonneg k) (hh.nonneg (m - k))
      have h0 : h k * h (m - k) = 0 := le_antisymm hle hnn
      rw [h0, zero_mul]
    linarith
  · rintro ⟨k, hkm, hk_pos⟩
    rw [turanCoeff_eq_layerCake a α β h m]
    let w : ℕ → ℝ := fun j ↦ h j * h (m - j)
    let dw : ℕ → ℝ := fun j ↦ if j = 0 then w 0 else w j - w (j - 1)
    have hdw_nn : ∀ j ∈ Finset.range (m / 2 + 1), 0 ≤ dw j := by
      intro j hj
      have hj_le : j ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [dw, w]
      split_ifs with hj0
      · exact mul_nonneg (hh.nonneg _) (hh.nonneg _)
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hmono := admissible_symm_weights_mono hh m j' (by omega)
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        linarith
    have hunit_pos : ∀ j ∈ Finset.range (m / 2 + 1),
        0 < turanCoeff (a + (j : ℝ)) α β unitSeq (m - 2 * j) := fun j _ ↦
      turanCoeff_unit_pos_of_one_le_d (by positivity) hα hβ (by linarith [Nat.cast_nonneg (α := ℝ) j]) _
    -- Since `w (min k (m - k)) = h k * h (m - k) > 0`, some jump `dw j₀ > 0` (`j₀ ≤ m / 2`)!
    let r : ℕ := min k (m - k)
    have hr_le : r ≤ m / 2 := by dsimp only [r]; omega
    have hwr_pos : 0 < w r := by
      dsimp only [w, r]
      rcases le_total k (m - k) with hle | hge
      · rw [min_eq_left hle]; exact hk_pos
      · rw [min_eq_right hge, Nat.sub_sub_self hkm, mul_comm]; exact hk_pos
    have htele : (∑ j ∈ Finset.range (r + 1), dw j) = w r := by
      have hsum_dw : ∀ t : ℕ, (∑ j ∈ Finset.range (t + 1), dw j) = w t := by
        intro t
        induction t with
        | zero => simp [dw]
        | succ t ih =>
          rw [Finset.sum_range_succ, ih]
          simp [dw]
      exact hsum_dw r
    have hex_j : ∃ j₀ ∈ Finset.range (m / 2 + 1), 0 < dw j₀ := by
      by_contra hnone
      push Not at hnone
      have hsum0 : (∑ j ∈ Finset.range (r + 1), dw j) ≤ 0 :=
        Finset.sum_nonpos fun j hj ↦ hnone j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      linarith
    obtain ⟨j₀, hj₀, hdw₀⟩ := hex_j
    rw [← Finset.add_sum_erase _ _ hj₀]
    have hterm0 : 0 < dw j₀ * turanCoeff (a + (j₀ : ℝ)) α β unitSeq (m - 2 * j₀) :=
      mul_pos hdw₀ (hunit_pos j₀ hj₀)
    have hrest : 0 ≤ ∑ j ∈ (Finset.range (m / 2 + 1)).erase j₀,
        dw j * turanCoeff (a + (j : ℝ)) α β unitSeq (m - 2 * j) :=
      Finset.sum_nonneg fun j hj ↦
        mul_nonneg (hdw_nn j (Finset.mem_of_mem_erase hj))
          (le_of_lt (hunit_pos j (Finset.mem_of_mem_erase hj)))
    linarith

/-- **Sufficiency (`d ≥ 1`) for general admissible sequences — functions**:
every admissible `h` satisfies `D_h(x) ≥ 0` on `x ≥ 0`, and `D_h(x) > 0` strictly for `x > 0`. -/
theorem turanian_nonneg_of_one_le_d {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hd : 1 ≤ a + α + β) {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ turanian a α β h x := by
  rw [turanian_eq_tsum_turanCoeff ha hα hβ hh x]
  exact tsum_nonneg fun m ↦ mul_nonneg (turanCoeff_nonneg_of_one_le_d ha hα hβ hd hh m) (pow_nonneg hx m)

theorem turanian_pos_of_one_le_d {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    (hd : 1 ≤ a + α + β) {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) {x : ℝ} (hx : 0 < x) :
    0 < turanian a α β h x := by
  obtain ⟨k₀, hk₀⟩ := hh.exists_pos
  have hsum := (hasSum_turanCoeff ha hα hβ hh x).summable
  have hterm_nn : ∀ m : ℕ, 0 ≤ turanCoeff a α β h m * x ^ m := fun m ↦
    mul_nonneg (turanCoeff_nonneg_of_one_le_d ha hα hβ hd hh m) (pow_nonneg (le_of_lt hx) m)
  have h2k_pos : 0 < turanCoeff a α β h (2 * k₀) := by
    rw [turanCoeff_pos_iff_of_one_le_d ha hα hβ hd hh (2 * k₀)]
    refine ⟨k₀, by omega, ?_⟩
    have : 2 * k₀ - k₀ = k₀ := by omega
    rw [this]
    exact mul_pos hk₀ hk₀
  have hle : turanCoeff a α β h (2 * k₀) * x ^ (2 * k₀) ≤ turanian a α β h x := by
    rw [turanian_eq_tsum_turanCoeff ha hα hβ hh x]
    exact hsum.le_tsum (2 * k₀) (fun m _ ↦ hterm_nn m)
  have hpos : 0 < turanCoeff a α β h (2 * k₀) * x ^ (2 * k₀) := mul_pos h2k_pos (pow_pos hx _)
  linarith

end ReciprocalGammaLogConcavity
