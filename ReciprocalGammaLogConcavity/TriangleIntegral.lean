module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import ReciprocalGammaLogConcavity.Defs
public import ReciprocalGammaLogConcavity.Series

/-!
# Equation (1): Purely Real Triangle-Integral Representation for All Positive Parameters

This module establishes the triangle-integral representation (**Equation (1)**)
for all real parameters `a, α, β > 0` (including the mixed and subcritical regions `a ≤ 1` and
`d ≤ 1`) using purely real analysis (Beta integral, Fubini's theorem on the upper triangle
`{(t, s) ∈ (0, 1)^2 : t + s > 1}`, and real integration by parts + induction on the degree `m`,
avoiding complex analytic continuation altogether):

* `real_betaIntegral_eq`: `∫ s in Ioo 0 1, s^(u-1) (1-s)^(v-1) = Γ(u) Γ(v) / Γ(u+v)`;
* `integrableOn_triangleKernel`, `integrableOn_diffKernel`: `K_{u,v}` and `L` are in `L¹(1, 2)`
  for all `u, v > 0`;
* **Equation (1)** (`turanCoeff_unit_eq_integral`, `turanian_unit_eq_integral`):
  - `m! * [x^m] D = ∫ z in Ioo 1 2, (2 - z)^m L(z)` for all `m : ℕ`;
  - `D(x) = ∫ z in Ioo 1 2, exp ((2 - z) * x) * L(z)` for all `x : ℝ`.
-/

open scoped BigOperators
open MeasureTheory Filter Set Topology

set_option autoImplicit false

@[expose] public section

namespace ReciprocalGammaLogConcavity

/-! ### Bounded open-interval FTC with one-sided limits -/

/-- Fundamental theorem of calculus on a bounded open interval `(a, b)` for functions with
one-sided limits at the endpoints and integrable derivative on `(a, b)`. -/
lemma integral_Ioo_of_hasDerivAt_of_tendsto {a b l₁ l₂ : ℝ} (hab : a < b) {F F' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hint : IntegrableOn F' (Set.Ioo a b))
    (hl₁ : Tendsto F (𝓝[>] a) (𝓝 l₁))
    (hl₂ : Tendsto F (𝓝[<] b) (𝓝 l₂)) :
    (∫ x in Set.Ioo a b, F' x) = l₂ - l₁ := by
  let δ : ℕ → ℝ := fun n ↦ (b - a) / ((n : ℝ) + 3)
  let an : ℕ → ℝ := fun n ↦ a + δ n
  let bn : ℕ → ℝ := fun n ↦ b - δ n
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ div_pos (by linarith) (by positivity)
  have hδ_small : ∀ n : ℕ, 2 * δ n < b - a := by
    intro n
    dsimp only [δ]
    have hden : (2 : ℝ) < (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : 0 < (n : ℝ) + 3 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    nlinarith
  have han_gt : ∀ n : ℕ, a < an n := fun n ↦ by dsimp only [an]; linarith [hδ_pos n]
  have hbn_lt : ∀ n : ℕ, bn n < b := fun n ↦ by dsimp only [bn]; linarith [hδ_pos n]
  have hab_n : ∀ n : ℕ, an n < bn n := fun n ↦ by
    dsimp only [an, bn]; linarith [hδ_small n]
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [δ] using tendsto_const_nhds.div_atTop h1
  have han_tendsto : Tendsto an atTop (𝓝[>] a) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall han_gt⟩
    simpa [an] using tendsto_const_nhds.add hδ_zero
  have hbn_tendsto : Tendsto bn atTop (𝓝[<] b) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hbn_lt⟩
    simpa [bn] using tendsto_const_nhds.sub hδ_zero
  have hRHS : Tendsto (fun n : ℕ ↦ F (bn n) - F (an n)) atTop (𝓝 (l₂ - l₁)) :=
    (hl₂.comp hbn_tendsto).sub (hl₁.comp han_tendsto)
  have hFTC : ∀ n : ℕ, (∫ x in Set.Ioo (an n) (bn n), F' x) = F (bn n) - F (an n) := by
    intro n
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt (hab_n n))]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · intro x hx
      rw [Set.uIcc_of_le (le_of_lt (hab_n n))] at hx
      exact hderiv x ⟨lt_of_lt_of_le (han_gt n) hx.1, lt_of_le_of_lt hx.2 (hbn_lt n)⟩
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt (hab_n n))]
      exact hint.mono_set fun x hx ↦ ⟨lt_trans (han_gt n) hx.1, lt_trans hx.2 (hbn_lt n)⟩
  -- Apply dominated convergence on `volume.restrict (Ioo a b)` to indicator functions.
  let g : ℕ → ℝ → ℝ := fun n ↦ (Set.Ioo (an n) (bn n)).indicator F'
  have hg_int_eq : ∀ n : ℕ, (∫ x in Set.Ioo a b, g n x) = F (bn n) - F (an n) := by
    intro n
    dsimp only [g]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
    have hinter : Set.Ioo a b ∩ Set.Ioo (an n) (bn n) = Set.Ioo (an n) (bn n) :=
      Set.inter_eq_right.mpr fun x hx ↦ ⟨lt_trans (han_gt n) hx.1, lt_trans hx.2 (hbn_lt n)⟩
    rw [hinter, hFTC n]
  have hLHS : Tendsto (fun n : ℕ ↦ ∫ x in Set.Ioo a b, g n x) atTop (𝓝 (∫ x in Set.Ioo a b, F' x)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x ↦ ‖F' x‖)
      (fun n ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioo)
      hint.norm (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · dsimp only [g]
      by_cases hx : x ∈ Set.Ioo (an n) (bn n)
      · simp [hx]
      · simp [hx]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h1 : ∀ᶠ n : ℕ in atTop, an n < x :=
        (han_tendsto.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hx.1)
      have h2 : ∀ᶠ n : ℕ in atTop, x < bn n :=
        (hbn_tendsto.mono_right nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hx.2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1, h2] with n h1n h2n
      dsimp only [g]
      rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨h1n, h2n⟩)]
  simp_rw [hg_int_eq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-! ### Basic `rpow` integrability and real Beta integral -/

private lemma mul_rpow_eq_rpow_add_one {x r : ℝ} (hx : 0 < x) :
    x * x ^ r = x ^ (r + 1) := by
  calc x * x ^ r = x ^ (1 : ℝ) * x ^ r := by rw [Real.rpow_one]
    _ = x ^ (1 + r) := (Real.rpow_add hx 1 r).symm
    _ = x ^ (r + 1) := by ring_nf

private lemma setIntegral_Ioo_comp_sub_right (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ x in Set.Ioo a b, f (x - c)) = ∫ y in Set.Ioo (a - c) (b - c), f y := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right f c,
    intervalIntegral.integral_of_le (by linarith),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

lemma integrableOn_rpow_Ioo_zero_one {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun s : ℝ ↦ s ^ r) (Set.Ioo (0 : ℝ) 1) := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hr
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h

lemma integrableOn_one_sub_rpow_Ioo_zero_one {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun s : ℝ ↦ (1 - s) ^ r) (Set.Ioo (0 : ℝ) 1) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hr).comp_sub_left 1
  have h' : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ r) volume 0 1 := by
    simpa using h.symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h'

lemma integral_rpow_Ioo_zero_one {r : ℝ} (hr : -1 < r) :
    (∫ s in Set.Ioo (0 : ℝ) 1, s ^ r) = (r + 1)⁻¹ := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hr)]
  have hr1 : r + 1 ≠ 0 := by linarith
  rw [Real.one_rpow, Real.zero_rpow hr1, sub_zero, one_div]

lemma integrableOn_beta_Ioo {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun s : ℝ ↦ s ^ (u - 1) * (1 - s) ^ (v - 1)) (Set.Ioo (0 : ℝ) 1) := by
  let C1 : ℝ := max 1 ((2 : ℝ) ^ (1 - v))
  let C2 : ℝ := max 1 ((2 : ℝ) ^ (1 - u))
  have hdom : IntegrableOn (fun s : ℝ ↦ C1 * s ^ (u - 1) + C2 * (1 - s) ^ (v - 1))
      (Set.Ioo (0 : ℝ) 1) :=
    ((integrableOn_rpow_Ioo_zero_one (by linarith : -1 < u - 1)).const_mul C1).add
      ((integrableOn_one_sub_rpow_Ioo_zero_one (by linarith : -1 < v - 1)).const_mul C2)
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (u - 1) * (1 - s) ^ (v - 1)) (Set.Ioo (0 : ℝ) 1) := by
    intro s hs
    have h1ms : (1 : ℝ) - s ≠ 0 := by linarith [hs.2]
    refine ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt hs.1))).mul
      (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
        (Or.inl h1ms))).continuousWithinAt
  refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs0 : 0 < s := hs.1
  have h1ms : 0 < 1 - s := by linarith [hs.2]
  have hnn : 0 ≤ s ^ (u - 1) * (1 - s) ^ (v - 1) :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt hs0) _) (Real.rpow_nonneg (le_of_lt h1ms) _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hrpow_bd : ∀ {x r : ℝ}, (1 / 2 : ℝ) ≤ x → x ≤ 1 → x ^ r ≤ max 1 ((2 : ℝ) ^ (-r)) := by
    intro x r hx1 hx2
    by_cases hr0 : 0 ≤ r
    · exact le_trans (Real.rpow_le_one (by linarith) hx2 hr0) (le_max_left _ _)
    · push Not at hr0
      have hinv : (2 : ℝ) ^ (-r) = (1 / 2 : ℝ) ^ r := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num)]
      have hle : x ^ r ≤ (1 / 2 : ℝ) ^ r :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx1 (le_of_lt hr0)
      rw [← hinv] at hle
      exact le_trans hle (le_max_right _ _)
  rcases le_or_gt s (1 / 2 : ℝ) with hle | hgt
  · have hbd1 : (1 - s) ^ (v - 1) ≤ C1 := by
      have := hrpow_bd (r := v - 1) (by linarith : (1 / 2 : ℝ) ≤ 1 - s) (by linarith)
      simpa [C1, neg_sub] using this
    have hC2_nn : 0 ≤ C2 * (1 - s) ^ (v - 1) :=
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg (le_of_lt h1ms) _)
    calc s ^ (u - 1) * (1 - s) ^ (v - 1)
        ≤ s ^ (u - 1) * C1 := mul_le_mul_of_nonneg_left hbd1 (Real.rpow_nonneg (le_of_lt hs0) _)
      _ = C1 * s ^ (u - 1) := mul_comm _ _
      _ ≤ C1 * s ^ (u - 1) + C2 * (1 - s) ^ (v - 1) := le_add_of_nonneg_right hC2_nn
  · have hbd2 : s ^ (u - 1) ≤ C2 := by
      have := hrpow_bd (r := u - 1) (le_of_lt hgt) (le_of_lt hs.2)
      simpa [C2, neg_sub] using this
    have hC1_nn : 0 ≤ C1 * s ^ (u - 1) :=
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg (le_of_lt hs0) _)
    calc s ^ (u - 1) * (1 - s) ^ (v - 1)
        ≤ C2 * (1 - s) ^ (v - 1) :=
          mul_le_mul_of_nonneg_right hbd2 (Real.rpow_nonneg (le_of_lt h1ms) _)
      _ ≤ C1 * s ^ (u - 1) + C2 * (1 - s) ^ (v - 1) := le_add_of_nonneg_left hC1_nn

/-- Real Beta integral identity from Mathlib's `Complex.betaIntegral_eq_Gamma_mul_div`. -/
lemma real_betaIntegral_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ s in Set.Ioo (0 : ℝ) 1, s ^ (u - 1) * (1 - s) ^ (v - 1)) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have hC := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ)
    (by simpa using hu) (by simpa using hv)
  have hLHS : Complex.betaIntegral (u : ℂ) (v : ℂ) =
      ((∫ s in Set.Ioo (0 : ℝ) 1, s ^ (u - 1) * (1 - s) ^ (v - 1) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hclm := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      (integrableOn_beta_Ioo hu hv)
    change _ = Complex.ofRealCLM (∫ s in Set.Ioo (0 : ℝ) 1, s ^ (u - 1) * (1 - s) ^ (v - 1))
    rw [← hclm]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 ≤ s := le_of_lt hs.1
    have h1ms : 0 ≤ 1 - s := by linarith [hs.2]
    change (s : ℂ) ^ ((u : ℂ) - 1) * (1 - (s : ℂ)) ^ ((v : ℂ) - 1) =
      ((s ^ (u - 1) * (1 - s) ^ (v - 1) : ℝ) : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hs0, Complex.ofReal_cpow h1ms]
    push_cast
    rfl
  have hRHS : Complex.Gamma (u : ℂ) * Complex.Gamma (v : ℂ) / Complex.Gamma ((u : ℂ) + (v : ℂ)) =
      ((Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [hLHS, hRHS] at hC
  exact Complex.ofReal_injective hC

lemma integral_one_sub_pow_mul_rpow {v : ℝ} (hv : 0 < v) (m : ℕ) :
    (∫ s in Set.Ioo (0 : ℝ) 1, (1 - s) ^ m * s ^ (v - 1)) =
      (m.factorial : ℝ) * Real.Gamma v / Real.Gamma ((m : ℝ) + 1 + v) := by
  have hbeta := real_betaIntegral_eq hv (by positivity : (0 : ℝ) < (m : ℝ) + 1)
  have heq : (∫ s in Set.Ioo (0 : ℝ) 1, (1 - s) ^ m * s ^ (v - 1)) =
      ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (v - 1) * (1 - s) ^ (((m : ℝ) + 1) - 1) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  rw [heq, hbeta, Real.Gamma_nat_eq_factorial m]
  ring_nf

/-! ### Two 1D real integration-by-parts identities on `(0, 1)` -/

/-- First 1D real IBP identity: for all `v > 0` (`v ≠ 1`) and `m : ℕ`,
`(Γ(v - 1))⁻¹ * ∫_0^1 ((1 - s)^m - 1) s^(v - 2) ds = m! / Γ(m + v) - (Γ(v))⁻¹`. -/
lemma integral_one_sub_pow_sub_one_mul_rpow {v : ℝ} (hv : 0 < v) (hv1 : v ≠ 1) (m : ℕ) :
    (Real.Gamma (v - 1))⁻¹ * (∫ s in Set.Ioo (0 : ℝ) 1, ((1 - s) ^ m - 1) * s ^ (v - 2)) =
      (m.factorial : ℝ) / Real.Gamma ((m : ℝ) + v) - (Real.Gamma v)⁻¹ := by
  cases m with
  | zero =>
    simp [one_div]
  | succ m =>
    have hvm1 : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
    -- Factor `(1 - s)^(m+1) - 1 = -s * P(s)` where `P(s) = ∑_{j < m+1} (1 - s)^j`.
    let P : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.range (m + 1), (1 - s) ^ j
    have hfac : ∀ s : ℝ, (1 - s) ^ (m + 1) - 1 = -s * P s := by
      intro s
      have hgeom := geom_sum_mul (1 - s) (m + 1)
      have hsub : (1 - s) - 1 = -s := by ring
      rw [hsub] at hgeom
      dsimp only [P]
      linarith
    have hP_bd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |P s| ≤ (m + 1 : ℝ) := by
      intro s hs
      dsimp only [P]
      calc |∑ j ∈ Finset.range (m + 1), (1 - s) ^ j|
          ≤ ∑ j ∈ Finset.range (m + 1), |(1 - s) ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (m + 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_of_nonneg (pow_nonneg (by linarith [hs.2]) j)]
            exact pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
        _ = (m + 1 : ℝ) := by simp
    have hint1 : IntegrableOn (fun s : ℝ ↦ ((1 - s) ^ (m + 1) - 1) * s ^ (v - 2)) (Set.Ioo 0 1) := by
      have hdom : IntegrableOn (fun s : ℝ ↦ ((m + 1 : ℝ)) * s ^ (v - 1)) (Set.Ioo 0 1) :=
        (integrableOn_rpow_Ioo_zero_one (by linarith : -1 < v - 1)).const_mul _
      have hcont : ContinuousOn (fun s : ℝ ↦ ((1 - s) ^ (m + 1) - 1) * s ^ (v - 2)) (Set.Ioo 0 1) := by
        intro s hs
        exact (((continuousAt_const.sub continuousAt_id).pow (m + 1)).sub continuousAt_const).mul
          (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt hs.1))) |>.continuousWithinAt
      refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [hfac s, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hs.1,
        abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
      have hr : s * s ^ (v - 2) = s ^ (v - 1) := by
        rw [mul_rpow_eq_rpow_add_one hs.1]; congr 1; ring
      calc s * |P s| * s ^ (v - 2) = |P s| * (s * s ^ (v - 2)) := by ring
        _ = |P s| * s ^ (v - 1) := by rw [hr]
        _ ≤ (m + 1 : ℝ) * s ^ (v - 1) :=
            mul_le_mul_of_nonneg_right (hP_bd s hs) (le_of_lt (Real.rpow_pos_of_pos hs.1 _))
    have hint2 : IntegrableOn (fun s : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (1 - s) ^ m * s ^ (v - 1) / (v - 1))
        (Set.Ioo 0 1) := by
      have hbeta := integrableOn_beta_Ioo hv (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      have heq : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ m * s ^ (v - 1)) (Set.Ioo 0 1) := by
        refine IntegrableOn.congr_fun hbeta (fun s _ ↦ ?_) measurableSet_Ioo
        rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
      have hmul : IntegrableOn (fun s : ℝ ↦ ((m + 1 : ℕ) : ℝ) * ((1 - s) ^ m * s ^ (v - 1)) / (v - 1))
          (Set.Ioo 0 1) := (heq.const_mul ((m + 1 : ℕ) : ℝ)).div_const (v - 1)
      refine IntegrableOn.congr_fun hmul (fun s _ ↦ ?_) measurableSet_Ioo
      ring
    let F : ℝ → ℝ := fun s ↦ ((1 - s) ^ (m + 1) - 1) * s ^ (v - 1) / (v - 1)
    let F' : ℝ → ℝ := fun s ↦
      ((1 - s) ^ (m + 1) - 1) * s ^ (v - 2) -
        ((m + 1 : ℕ) : ℝ) * (1 - s) ^ m * s ^ (v - 1) / (v - 1)
    have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' s) s := by
      intro s hs
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (m + 1) - 1)
          (-(((m + 1 : ℕ) : ℝ) * (1 - s) ^ m)) s := by
        have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
        have hpow := hsub.pow (m + 1)
        convert hpow.sub_const (1 : ℝ) using 1
        push_cast; ring
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (v - 1)) ((v - 1) * s ^ (v - 2)) s := by
        have harg : v - 1 - 1 = v - 2 := by ring
        simpa [harg] using Real.hasDerivAt_rpow_const (p := v - 1) (Or.inl (ne_of_gt hs.1))
      have hprod := (h1.mul h2).div_const (v - 1)
      convert hprod using 1
      dsimp only [F']
      field_simp [hvm1]
      ring
    have hl₁ : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hev : F =ᶠ[𝓝[>] (0 : ℝ)] fun s ↦ -P s * s ^ v / (v - 1) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        dsimp only [F]
        rw [hfac s]
        have hr : s * s ^ (v - 1) = s ^ v := by
          rw [mul_rpow_eq_rpow_add_one hs]; congr 1; ring
        calc -s * P s * s ^ (v - 1) / (v - 1) = -P s * (s * s ^ (v - 1)) / (v - 1) := by ring
          _ = -P s * s ^ v / (v - 1) := by rw [hr]
      have hP_cont : ContinuousAt P 0 := by
        dsimp only [P]
        fun_prop
      have hrpow_zero : Tendsto (fun s : ℝ ↦ s ^ v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have htend : Tendsto (fun x : ℝ ↦ x ^ v) (𝓝 0) (𝓝 0) := by
          simpa [Real.zero_rpow (ne_of_gt hv)] using
            ((Real.continuous_rpow_const (le_of_lt hv)).continuousAt (x := 0)).tendsto
        exact htend.mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun s : ℝ ↦ -P s * s ^ v / (v - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := (((hP_cont.neg.tendsto.mono_left nhdsWithin_le_nhds).mul hrpow_zero).div_const (v - 1))
        simpa using h
      exact hlim.congr' hev.symm
    have hl₂ : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (-1 / (v - 1))) := by
      have hcont : ContinuousAt F 1 := by
        dsimp only [F]
        exact ((((continuousAt_const.sub continuousAt_id).pow (m + 1)).sub continuousAt_const).mul
          (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl one_ne_zero))).div_const _
      have hval : F 1 = -1 / (v - 1) := by simp [F]
      simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hFTC := integral_Ioo_of_hasDerivAt_of_tendsto zero_lt_one hderiv (hint1.sub hint2) hl₁ hl₂
    have hsplit : (∫ s in Set.Ioo (0 : ℝ) 1, F' s) =
        (∫ s in Set.Ioo (0 : ℝ) 1, ((1 - s) ^ (m + 1) - 1) * s ^ (v - 2)) -
        (((m + 1 : ℕ) : ℝ) / (v - 1)) * (∫ s in Set.Ioo (0 : ℝ) 1, (1 - s) ^ m * s ^ (v - 1)) := by
      dsimp only [F']
      rw [integral_sub hint1 hint2]
      congr 1
      have : (fun s : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (1 - s) ^ m * s ^ (v - 1) / (v - 1)) =
          fun s ↦ (((m + 1 : ℕ) : ℝ) / (v - 1)) * ((1 - s) ^ m * s ^ (v - 1)) := by
        funext s; ring
      rw [this, integral_const_mul]
    rw [hsplit, integral_one_sub_pow_mul_rpow hv m, sub_zero] at hFTC
    have hint_val : (∫ s in Set.Ioo (0 : ℝ) 1, ((1 - s) ^ (m + 1) - 1) * s ^ (v - 2)) =
        -1 / (v - 1) + (((m + 1 : ℕ) : ℝ) / (v - 1)) *
          ((m.factorial : ℝ) * Real.Gamma v / Real.Gamma ((m : ℝ) + 1 + v)) := by linarith
    rw [hint_val]
    have hGv : Real.Gamma v = (v - 1) * Real.Gamma (v - 1) := by
      have := Real.Gamma_add_one hvm1
      simpa [sub_add_cancel] using this
    have hGv_ne : Real.Gamma v ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hv)
    have hGvm1_ne : Real.Gamma (v - 1) ≠ 0 := by
      intro h; rw [h, mul_zero] at hGv; exact hGv_ne hGv
    have hfac_succ : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have harg : (((m + 1 : ℕ) : ℝ) + v) = (m : ℝ) + 1 + v := by push_cast; ring
    rw [hfac_succ, harg]
    calc (Real.Gamma (v - 1))⁻¹ * (-1 / (v - 1) +
            ((m + 1 : ℕ) : ℝ) / (v - 1) * ((m.factorial : ℝ) * Real.Gamma v / Real.Gamma ((m : ℝ) + 1 + v)))
        = -((v - 1) * Real.Gamma (v - 1))⁻¹ +
            ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) / Real.Gamma ((m : ℝ) + 1 + v) *
              (Real.Gamma v / ((v - 1) * Real.Gamma (v - 1))) := by
          field_simp [hvm1, hGvm1_ne]
      _ = -(Real.Gamma v)⁻¹ + ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) / Real.Gamma ((m : ℝ) + 1 + v) := by
          rw [← hGv, div_self hGv_ne, mul_one]
      _ = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) / Real.Gamma ((m : ℝ) + 1 + v) - (Real.Gamma v)⁻¹ := by
          ring

/-- Second 1D real IBP identity: for all `u > 0`, `v > 0` (`v ≠ 1`),
`(Γ(u) Γ(v - 1))⁻¹ * ∫_0^1 (1 - (1 - s)^(u - 1)) s^(v - 2) ds = (Γ(u) Γ(v))⁻¹ - (Γ(u + v - 1))⁻¹`.
Valid even at the pole `u + v = 1` where `(Γ(0))⁻¹ = 0`. -/
lemma integral_one_sub_rpow_mul_rpow {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hv1 : v ≠ 1) :
    (Real.Gamma u * Real.Gamma (v - 1))⁻¹ *
        (∫ s in Set.Ioo (0 : ℝ) 1, (1 - (1 - s) ^ (u - 1)) * s ^ (v - 2)) =
      (Real.Gamma u * Real.Gamma v)⁻¹ - (Real.Gamma (u + v - 1))⁻¹ := by
  have hvm1 : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  -- Bound `|(1 - s) - (1 - s)^u| ≤ C * s` on `[0, 1/2]` by MVT.
  let g : ℝ → ℝ := fun s ↦ (1 - s) - (1 - s) ^ u
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ),
      HasDerivAt g (-1 + u * (1 - s) ^ (u - 1)) s := by
    intro s hs
    have h1ms : 0 < 1 - s := by linarith [hs.2]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
    have hrpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ u) (u * (1 - s) ^ (u - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (p := u) (Or.inl (ne_of_gt h1ms))).comp s hsub
    convert hsub.sub hrpow using 1
    ring
  let M : ℝ := 1 + u * max 1 ((2 : ℝ) ^ (1 - u))
  have hM_nn : 0 ≤ M := by
    dsimp only [M]
    have : (0 : ℝ) ≤ max 1 ((2 : ℝ) ^ (1 - u)) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hg_lip : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ), |g s| ≤ M * s := by
    intro s hs
    have hbound : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ), ‖-1 + u * (1 - x) ^ (u - 1)‖ ≤ M := by
      intro x hx
      have h1mx_ge : (1 / 2 : ℝ) ≤ 1 - x := by linarith [hx.2]
      have h1mx_le : 1 - x ≤ 1 := by linarith [hx.1]
      have h1mx_pos : 0 < 1 - x := by linarith
      have hrpow_le : (1 - x) ^ (u - 1) ≤ max 1 ((2 : ℝ) ^ (1 - u)) := by
        by_cases hu1 : 0 ≤ u - 1
        · exact le_trans (Real.rpow_le_one (le_of_lt h1mx_pos) h1mx_le hu1) (le_max_left _ _)
        · push Not at hu1
          have hinv : (2 : ℝ) ^ (1 - u) = (1 / 2 : ℝ) ^ (u - 1) := by
            rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
          have hle := Real.rpow_le_rpow_of_nonpos (by norm_num) h1mx_ge (le_of_lt hu1)
          rw [← hinv] at hle
          exact le_trans hle (le_max_right _ _)
      rw [Real.norm_eq_abs]
      calc |-1 + u * (1 - x) ^ (u - 1)|
          ≤ |-1| + |u * (1 - x) ^ (u - 1)| := abs_add_le _ _
        _ = 1 + u * (1 - x) ^ (u - 1) := by
            rw [abs_neg, abs_one, abs_of_nonneg (mul_nonneg (le_of_lt hu)
              (Real.rpow_nonneg (le_of_lt h1mx_pos) _))]
        _ ≤ 1 + u * max 1 ((2 : ℝ) ^ (1 - u)) := by nlinarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun x ↦ -1 + u * (1 - x) ^ (u - 1))
      (s := Set.Icc (0 : ℝ) (1 / 2 : ℝ))
      (fun x hx ↦ (hg_deriv x hx).hasDerivWithinAt) hbound (convex_Icc _ _)
      ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs.1] at hmvt
    exact hmvt
  -- Split `(1 - (1-s)^(u-1)) s^(v-2) = g(s) s^(v-2) + (s^(v-1) - (1-s)^(u-1) s^(v-1))`.
  have hpoint : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (1 - (1 - s) ^ (u - 1)) * s ^ (v - 2) =
        g s * s ^ (v - 2) + (s ^ (v - 1) - (1 - s) ^ (u - 1) * s ^ (v - 1)) := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have h1ms_pos : 0 < 1 - s := by linarith [hs.2]
    have hpow_u : (1 - s) ^ u = (1 - s) ^ (u - 1) * (1 - s) := by
      rw [mul_comm, mul_rpow_eq_rpow_add_one h1ms_pos, sub_add_cancel]
    have hpow_v : s ^ (v - 1) = s ^ (v - 2) * s := by
      rw [mul_comm, mul_rpow_eq_rpow_add_one hs_pos]; congr 1; ring
    dsimp only [g]
    rw [hpow_u, hpow_v]
    ring
  -- Integrability of `g s * s ^ (v - 2)` on `Ioo 0 1`.
  have hint_g : IntegrableOn (fun s : ℝ ↦ g s * s ^ (v - 2)) (Set.Ioo (0 : ℝ) 1) := by
    let Ctop : ℝ := 2 * max 1 ((2 : ℝ) ^ (2 - v))
    have hdom : IntegrableOn (fun s : ℝ ↦ M * s ^ (v - 1) + Ctop) (Set.Ioo (0 : ℝ) 1) :=
      ((integrableOn_rpow_Ioo_zero_one (by linarith : -1 < v - 1)).const_mul M).add
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    have hcont : ContinuousOn (fun s : ℝ ↦ g s * s ^ (v - 2)) (Set.Ioo (0 : ℝ) 1) := by
      intro s hs
      have h1ms : 1 - s ≠ 0 := by linarith [hs.2]
      exact (((continuousAt_const.sub continuousAt_id).sub
        (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const (Or.inl h1ms))).mul
        (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt hs.1)))).continuousWithinAt
    refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
    have hCtop_nn : 0 ≤ Ctop := by
      dsimp only [Ctop]
      have : (0 : ℝ) ≤ max 1 ((2 : ℝ) ^ (2 - v)) := le_trans zero_le_one (le_max_left _ _)
      linarith
    by_cases hs_half : s < 1 / 2
    · have h1 := hg_lip s ⟨hs.1, hs_half⟩
      have hr : s * s ^ (v - 2) = s ^ (v - 1) := by
        rw [mul_rpow_eq_rpow_add_one hs.1]; congr 1; ring
      calc |g s| * s ^ (v - 2) ≤ (M * s) * s ^ (v - 2) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos hs.1 _))
        _ = M * s ^ (v - 1) := by rw [mul_assoc, hr]
        _ ≤ M * s ^ (v - 1) + Ctop := le_add_of_nonneg_right hCtop_nn
    · push Not at hs_half
      have hg_bd : |g s| ≤ 2 := by
        dsimp only [g]
        have h1 : 0 ≤ 1 - s := by linarith [hs.2]
        have h2 : 1 - s ≤ 1 := by linarith [hs.1]
        have h3 : 0 ≤ (1 - s) ^ u := Real.rpow_nonneg h1 u
        have h4 : (1 - s) ^ u ≤ 1 := Real.rpow_le_one h1 h2 (le_of_lt hu)
        rw [abs_le]; constructor <;> linarith
      have hs_bd : s ^ (v - 2) ≤ max 1 ((2 : ℝ) ^ (2 - v)) := by
        by_cases hv2 : 0 ≤ v - 2
        · exact le_trans (Real.rpow_le_one (le_of_lt hs.1) (le_of_lt hs.2) hv2) (le_max_left _ _)
        · push Not at hv2
          have hinv : (2 : ℝ) ^ (2 - v) = (1 / 2 : ℝ) ^ (v - 2) := by
            rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
          have hle := Real.rpow_le_rpow_of_nonpos (by norm_num) hs_half (le_of_lt hv2)
          rw [← hinv] at hle
          exact le_trans hle (le_max_right _ _)
      have hM_term_nn : 0 ≤ M * s ^ (v - 1) :=
        mul_nonneg hM_nn (le_of_lt (Real.rpow_pos_of_pos hs.1 _))
      calc |g s| * s ^ (v - 2) ≤ 2 * max 1 ((2 : ℝ) ^ (2 - v)) :=
              mul_le_mul hg_bd hs_bd (le_of_lt (Real.rpow_pos_of_pos hs.1 _)) (by norm_num)
        _ = Ctop := rfl
        _ ≤ M * s ^ (v - 1) + Ctop := le_add_of_nonneg_left hM_term_nn
  -- Integrability of the second piece `s^(v-1) - (1-s)^(u-1) s^(v-1)`.
  have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ (v - 1)) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_rpow_Ioo_zero_one (by linarith : -1 < v - 1)
  have hint_b : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (u - 1) * s ^ (v - 1)) (Set.Ioo (0 : ℝ) 1) := by
    refine IntegrableOn.congr_fun (integrableOn_beta_Ioo hv hu) (fun s _ ↦ mul_comm _ _) measurableSet_Ioo
  -- Apply FTC to `F(s) = g(s) * s^(v-1) / (v-1)` on `(0, 1)` (vanishes at BOTH endpoints!).
  let F : ℝ → ℝ := fun s ↦ g s * s ^ (v - 1) / (v - 1)
  let F' : ℝ → ℝ := fun s ↦
    g s * s ^ (v - 2) + (-1 + u * (1 - s) ^ (u - 1)) * s ^ (v - 1) / (v - 1)
  have hint_F'2 : IntegrableOn (fun s : ℝ ↦ (-1 + u * (1 - s) ^ (u - 1)) * s ^ (v - 1) / (v - 1))
      (Set.Ioo (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ (u * ((1 - s) ^ (u - 1) * s ^ (v - 1)) - s ^ (v - 1)) / (v - 1))
        (Set.Ioo (0 : ℝ) 1) := ((hint_b.const_mul u).sub hint_s).div_const (v - 1)
    refine IntegrableOn.congr_fun h1 (fun s _ ↦ ?_) measurableSet_Ioo
    ring
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' s) s := by
    intro s hs
    have h1ms : 0 < 1 - s := by linarith [hs.2]
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
    have hrpow_u : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ u) (u * (1 - s) ^ (u - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (p := u) (Or.inl (ne_of_gt h1ms))).comp s hsub
    have hg_d : HasDerivAt g (-1 + u * (1 - s) ^ (u - 1)) s := by
      convert hsub.sub hrpow_u using 1; ring
    have hrpow_v : HasDerivAt (fun x : ℝ ↦ x ^ (v - 1)) ((v - 1) * s ^ (v - 2)) s := by
      have harg : v - 1 - 1 = v - 2 := by ring
      simpa [harg] using Real.hasDerivAt_rpow_const (p := v - 1) (Or.inl (ne_of_gt hs.1))
    convert (hg_d.mul hrpow_v).div_const (v - 1) using 1
    dsimp only [F']
    field_simp [hvm1]
    ring
  have hl₁ : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbd_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖F s‖ ≤ (M / |v - 1|) * s ^ v := by
      have hIoo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < (1 / 2 : ℝ) ∧ 0 < s :=
        ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually
          (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and self_mem_nhdsWithin
      filter_upwards [hIoo] with s hs
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.2 _)]
      have h1 := hg_lip s ⟨hs.2, hs.1⟩
      have hr : s * s ^ (v - 1) = s ^ v := by
        rw [mul_rpow_eq_rpow_add_one hs.2]; congr 1; ring
      have hden_pos : 0 < |v - 1| := abs_pos.mpr hvm1
      calc |g s| * s ^ (v - 1) / |v - 1|
          ≤ (M * s) * s ^ (v - 1) / |v - 1| :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos hs.2 _)))
              (le_of_lt hden_pos)
        _ = (M / |v - 1|) * s ^ v := by rw [mul_assoc, hr]; ring
    have hrpow_zero : Tendsto (fun s : ℝ ↦ (M / |v - 1|) * s ^ v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have htend : Tendsto (fun x : ℝ ↦ x ^ v) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (ne_of_gt hv)] using
          ((Real.continuous_rpow_const (le_of_lt hv)).continuousAt (x := 0)).tendsto
      simpa using (htend.mono_left nhdsWithin_le_nhds).const_mul (M / |v - 1|)
    exact squeeze_zero_norm' hbd_ev hrpow_zero
  have hl₂ : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt F 1 := by
      dsimp only [F, g]
      have h1 : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ u) 1 :=
        (Real.continuous_rpow_const (le_of_lt hu)).continuousAt.comp
          (continuousAt_const.sub continuousAt_id)
      exact (((continuousAt_const.sub continuousAt_id).sub h1).mul
        (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl one_ne_zero))).div_const _
    have hval : F 1 = 0 := by simp [F, g, Real.zero_rpow (ne_of_gt hu)]
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hFTC := integral_Ioo_of_hasDerivAt_of_tendsto zero_lt_one hderiv (hint_g.add hint_F'2) hl₁ hl₂
  -- Evaluate the integral of `g s * s ^ (v - 2)`.
  have hint_s_val : (∫ s in Set.Ioo (0 : ℝ) 1, s ^ (v - 1)) = v⁻¹ := by
    simpa using integral_rpow_Ioo_zero_one (by linarith : -1 < v - 1)
  have hint_b_val : (∫ s in Set.Ioo (0 : ℝ) 1, (1 - s) ^ (u - 1) * s ^ (v - 1)) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
    have h := real_betaIntegral_eq hv hu
    have hcomm : (∫ s in Set.Ioo (0 : ℝ) 1, (1 - s) ^ (u - 1) * s ^ (v - 1)) =
        ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (v - 1) * (1 - s) ^ (u - 1) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _
    rw [hcomm, h, mul_comm (Real.Gamma v), add_comm v u]
  have hint_F'2_val : (∫ s in Set.Ioo (0 : ℝ) 1, (-1 + u * (1 - s) ^ (u - 1)) * s ^ (v - 1) / (v - 1)) =
      (v - 1)⁻¹ * (u * (Real.Gamma u * Real.Gamma v / Real.Gamma (u + v)) - v⁻¹) := by
    have heq : (fun s : ℝ ↦ (-1 + u * (1 - s) ^ (u - 1)) * s ^ (v - 1) / (v - 1)) =
        fun s ↦ (v - 1)⁻¹ * (u * ((1 - s) ^ (u - 1) * s ^ (v - 1)) - s ^ (v - 1)) := by
      funext s; ring
    rw [heq, integral_const_mul, integral_sub (hint_b.const_mul u) hint_s, integral_const_mul,
      hint_b_val, hint_s_val]
  have hIg : (∫ s in Set.Ioo (0 : ℝ) 1, g s * s ^ (v - 2)) =
      (v - 1)⁻¹ * (v⁻¹ - u * (Real.Gamma u * Real.Gamma v / Real.Gamma (u + v))) := by
    dsimp only [F'] at hFTC
    rw [integral_add hint_g hint_F'2, hint_F'2_val, sub_self] at hFTC
    linarith
  -- Combine both pieces!
  have htot : (∫ s in Set.Ioo (0 : ℝ) 1, (1 - (1 - s) ^ (u - 1)) * s ^ (v - 2)) =
      (v - 1)⁻¹ - ((u + v - 1) / (v - 1)) * (Real.Gamma u * Real.Gamma v / Real.Gamma (u + v)) := by
    have hint_sb : IntegrableOn (fun s : ℝ ↦ s ^ (v - 1) - (1 - s) ^ (u - 1) * s ^ (v - 1))
        (Set.Ioo (0 : ℝ) 1) := hint_s.sub hint_b
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hpoint,
      integral_add hint_g hint_sb, integral_sub hint_s hint_b,
      hIg, hint_s_val, hint_b_val]
    have hv_ne : v ≠ 0 := ne_of_gt hv
    field_simp [hvm1, hv_ne]
    ring
  rw [htot]
  have hGu_ne : Real.Gamma u ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hu)
  have hGv : Real.Gamma v = (v - 1) * Real.Gamma (v - 1) := by
    have := Real.Gamma_add_one hvm1
    simpa [sub_add_cancel] using this
  have hGv_ne : Real.Gamma v ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hv)
  have hGvm1_ne : Real.Gamma (v - 1) ≠ 0 := by
    intro h; rw [h, mul_zero] at hGv; exact hGv_ne hGv
  have hshift : (u + v - 1) / Real.Gamma (u + v) = (Real.Gamma (u + v - 1))⁻¹ := by
    have h := div_Gamma_add_one_eq_inv_Gamma (x := u + v - 1) (by linarith)
    simpa [sub_add_cancel] using h
  calc (Real.Gamma u * Real.Gamma (v - 1))⁻¹ *
        ((v - 1)⁻¹ - (u + v - 1) / (v - 1) * (Real.Gamma u * Real.Gamma v / Real.Gamma (u + v)))
      = (Real.Gamma u * ((v - 1) * Real.Gamma (v - 1)))⁻¹ -
        ((u + v - 1) / Real.Gamma (u + v)) *
          ((Real.Gamma u * Real.Gamma v) / (Real.Gamma u * ((v - 1) * Real.Gamma (v - 1)))) := by
        field_simp [hvm1, hGu_ne, hGvm1_ne]
    _ = (Real.Gamma u * Real.Gamma v)⁻¹ - (Real.Gamma (u + v - 1))⁻¹ := by
        rw [← hGv, hshift, div_self (mul_ne_zero hGu_ne hGv_ne), mul_one]

/-! ### 2D integrability and Fubini on the upper triangle `{(t, s) ∈ (0, 1)^2 : 1 < t + s}` -/

private noncomputable def triIntegrand (u v : ℝ) (m : ℕ) (t s : ℝ) : ℝ :=
  if 1 < t + s then (2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2) else 0

private lemma triIntegrand_nonneg {u v : ℝ} (m : ℕ) {t s : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ triIntegrand u v m t s := by
  unfold triIntegrand
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith [ht.2, hs.2]) m)
      (Real.rpow_nonneg (le_of_lt ht.1) _)) (Real.rpow_nonneg (le_of_lt hs.1) _)
  · exact le_rfl

private lemma integrable_triIntegrand {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (m : ℕ) :
    Integrable (Function.uncurry (triIntegrand u v m))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  -- Split into `t < 1/2` (`f1`, integrate `s` first) and `1/2 ≤ t` (`f2`, integrate `t` first).
  let f1 : ℝ × ℝ → ℝ := fun p ↦ if p.1 < 1 / 2 then triIntegrand u v m p.1 p.2 else 0
  let f2 : ℝ × ℝ → ℝ := fun p ↦ if 1 / 2 ≤ p.1 then triIntegrand u v m p.1 p.2 else 0
  have hsum : Function.uncurry (triIntegrand u v m) = fun p ↦ f1 p + f2 p := by
    funext ⟨t, s⟩
    dsimp only [Function.uncurry, f1, f2]
    by_cases h : t < 1 / 2
    · have h' : ¬ (1 / 2 ≤ t) := not_le.mpr h
      simp only [h, h', ↓reduceIte, add_zero]
    · have h' : 1 / 2 ≤ t := not_lt.mp h
      simp only [h, h', ↓reduceIte, zero_add]
  have hmeas_tri : AEStronglyMeasurable (Function.uncurry (triIntegrand u v m)) (μ.prod μ) := by
    have hopen : MeasurableSet {p : ℝ × ℝ | 1 < p.1 + p.2} :=
      isOpen_lt continuous_const (continuous_fst.add continuous_snd) |>.measurableSet
    have h1 : Measurable (fun p : ℝ × ℝ ↦ (2 - p.1 - p.2) ^ m * p.1 ^ (u - 2) * p.2 ^ (v - 2)) := by
      fun_prop
    exact (h1.ite hopen measurable_const).aestronglyMeasurable
  have hmeas_half : MeasurableSet {p : ℝ × ℝ | p.1 < 1 / 2} :=
    isOpen_lt continuous_fst continuous_const |>.measurableSet
  have hmeas_f1 : AEStronglyMeasurable f1 (μ.prod μ) := by
    have h1 : f1 = Set.indicator {p : ℝ × ℝ | p.1 < 1 / 2} (Function.uncurry (triIntegrand u v m)) := by
      funext p
      dsimp only [f1]
      by_cases h : p.1 < 1 / 2
      · rw [Set.indicator_of_mem (show p ∈ {q : ℝ × ℝ | q.1 < 1 / 2} from h)]
        simp only [h, ↓reduceIte]; rfl
      · rw [Set.indicator_of_notMem (show p ∉ {q : ℝ × ℝ | q.1 < 1 / 2} from h)]
        simp only [h, ↓reduceIte]
    rw [h1]; exact hmeas_tri.indicator hmeas_half
  have hmeas_f2 : AEStronglyMeasurable f2 (μ.prod μ) := by
    have h2 : f2 = Set.indicator {p : ℝ × ℝ | p.1 < 1 / 2}ᶜ (Function.uncurry (triIntegrand u v m)) := by
      funext p
      dsimp only [f2]
      by_cases h : p.1 < 1 / 2
      · have h' : ¬ (1 / 2 ≤ p.1) := not_le.mpr h
        rw [Set.indicator_of_notMem (show p ∉ {q : ℝ × ℝ | q.1 < 1 / 2}ᶜ by simpa using h)]
        simp only [h', ↓reduceIte]
      · have h' : 1 / 2 ≤ p.1 := not_lt.mp h
        rw [Set.indicator_of_mem (show p ∈ {q : ℝ × ℝ | q.1 < 1 / 2}ᶜ by simpa using h)]
        simp only [h', ↓reduceIte]; rfl
    rw [h2]; exact hmeas_tri.indicator hmeas_half.compl
  have hrpow_bd : ∀ {x r : ℝ}, (1 / 2 : ℝ) ≤ x → x ≤ 1 → x ^ r ≤ max 1 ((2 : ℝ) ^ (-r)) := by
    intro x r hx1 hx2
    by_cases hr0 : 0 ≤ r
    · exact le_trans (Real.rpow_le_one (by linarith) hx2 hr0) (le_max_left _ _)
    · push Not at hr0
      have hinv : (2 : ℝ) ^ (-r) = (1 / 2 : ℝ) ^ r := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num)]
      have hle := Real.rpow_le_rpow_of_nonpos (by norm_num) hx1 (le_of_lt hr0)
      rw [← hinv] at hle
      exact le_trans hle (le_max_right _ _)
  -- Prove `Integrable f1 (μ.prod μ)` via `integrable_prod_iff`.
  have hf1 : Integrable f1 (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff hmeas_f1]
    let Cv : ℝ := max 1 ((2 : ℝ) ^ (2 - v))
    have hCv_nn : 0 ≤ Cv := le_trans zero_le_one (le_max_left _ _)
    have hslice_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        Integrable (fun s ↦ f1 (t, s)) μ ∧
        (∫ s, ‖f1 (t, s)‖ ∂μ) ≤ Cv * t ^ (u - 1) := by
      intro t ht
      by_cases ht_half : t < 1 / 2
      · have hle_ind : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
            ‖f1 (t, s)‖ ≤ (Set.Ioo (1 - t) 1).indicator (fun _ ↦ Cv * t ^ (u - 2)) s := by
          intro s hs
          have hnn : 0 ≤ f1 (t, s) := by
            dsimp only [f1]; simp only [ht_half, ↓reduceIte]; exact triIntegrand_nonneg m ht hs
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          dsimp only [f1, triIntegrand]
          simp only [ht_half, ↓reduceIte]
          by_cases hts : 1 < t + s
          · simp only [hts, ↓reduceIte]
            rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨by linarith, hs.2⟩)]
            have hs_ge : (1 / 2 : ℝ) ≤ s := by linarith
            have hpow_le1 : (2 - t - s) ^ m ≤ 1 :=
              pow_le_one₀ (by linarith [ht.2, hs.2]) (by linarith)
            have hs_bd : s ^ (v - 2) ≤ Cv := by
              simpa [Cv, neg_sub] using hrpow_bd (r := v - 2) hs_ge (le_of_lt hs.2)
            calc (2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2)
                ≤ 1 * t ^ (u - 2) * Cv := by
                  have h1 : (2 - t - s) ^ m * t ^ (u - 2) ≤ 1 * t ^ (u - 2) :=
                    mul_le_mul_of_nonneg_right hpow_le1 (Real.rpow_nonneg (le_of_lt ht.1) _)
                  exact mul_le_mul h1 hs_bd (Real.rpow_nonneg (le_of_lt hs.1) _)
                    (by linarith [Real.rpow_nonneg (le_of_lt ht.1) (u - 2)])
              _ = Cv * t ^ (u - 2) := by ring
          · simp only [hts, ↓reduceIte]
            exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hCv_nn (Real.rpow_nonneg (le_of_lt ht.1) _)) s
        have hdom_s : Integrable ((Set.Ioo (1 - t) 1).indicator (fun _ ↦ Cv * t ^ (u - 2))) μ :=
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Ioo
        have hmeas_s : AEStronglyMeasurable (fun s ↦ f1 (t, s)) μ := by
          have h1 : Measurable (fun s : ℝ ↦ (2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2)) := by fun_prop
          have hopen : MeasurableSet {s : ℝ | 1 < t + s} :=
            isOpen_lt continuous_const (continuous_const.add continuous_id) |>.measurableSet
          dsimp only [f1, triIntegrand]
          simp only [ht_half, ↓reduceIte]
          exact (h1.ite hopen measurable_const).aestronglyMeasurable
        have hint_s : Integrable (fun s ↦ f1 (t, s)) μ := by
          refine Integrable.mono' hdom_s hmeas_s ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact hle_ind s hs
        refine ⟨hint_s, ?_⟩
        calc (∫ s, ‖f1 (t, s)‖ ∂μ)
            ≤ ∫ s, (Set.Ioo (1 - t) 1).indicator (fun _ ↦ Cv * t ^ (u - 2)) s ∂μ := by
              refine integral_mono_ae hint_s.norm hdom_s ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              exact hle_ind s hs
          _ = ∫ s in Set.Ioo (1 - t) 1, Cv * t ^ (u - 2) := by
              rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
              have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (1 - t) 1 = Set.Ioo (1 - t) 1 :=
                Set.inter_eq_right.mpr fun s hs ↦ ⟨by linarith [ht.2, hs.1], hs.2⟩
              rw [hinter]
          _ = Cv * t ^ (u - 1) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo]
              have hlen : (ENNReal.ofReal (1 - (1 - t))).toReal = t := by
                rw [sub_sub_cancel, ENNReal.toReal_ofReal (le_of_lt ht.1)]
              rw [hlen]
              have hr : t * t ^ (u - 2) = t ^ (u - 1) := by
                rw [mul_rpow_eq_rpow_add_one ht.1]; congr 1; ring
              calc t * (Cv * t ^ (u - 2)) = Cv * (t * t ^ (u - 2)) := by ring
                _ = Cv * t ^ (u - 1) := by rw [hr]
      · have hzero : ∀ s, f1 (t, s) = 0 := fun s ↦ by
          dsimp only [f1]; simp only [ht_half, ↓reduceIte]
        simp_rw [hzero]
        refine ⟨integrable_zero _ _ _, ?_⟩
        simp only [norm_zero, integral_zero]
        exact mul_nonneg hCv_nn (Real.rpow_nonneg (le_of_lt ht.1) _)
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hslice_le t ht).1
    · have hdom_t : Integrable (fun t : ℝ ↦ Cv * t ^ (u - 1)) μ :=
        (integrableOn_rpow_Ioo_zero_one (by linarith : -1 < u - 1)).const_mul Cv
      refine Integrable.mono' hdom_t (hmeas_f1.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (hslice_le t ht).2
  -- Prove `Integrable f2 (μ.prod μ)` via `integrable_prod_iff'` (integrating `t` first).
  have hf2 : Integrable f2 (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff' hmeas_f2]
    let Cu : ℝ := max 1 ((2 : ℝ) ^ (2 - u))
    have hCu_nn : 0 ≤ Cu := le_trans zero_le_one (le_max_left _ _)
    have hslice_le : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        Integrable (fun t ↦ f2 (t, s)) μ ∧
        (∫ t, ‖f2 (t, s)‖ ∂μ) ≤ Cu * s ^ (v - 1) := by
      intro s hs
      have hle_ind : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          ‖f2 (t, s)‖ ≤ (Set.Ioo (1 - s) 1).indicator (fun _ ↦ Cu * s ^ (v - 2)) t := by
        intro t ht
        have hnn : 0 ≤ f2 (t, s) := by
          dsimp only [f2]; split_ifs
          · exact triIntegrand_nonneg m ht hs
          · exact le_rfl
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        dsimp only [f2, triIntegrand]
        by_cases ht_half : 1 / 2 ≤ t
        · simp only [ht_half, ↓reduceIte]
          by_cases hts : 1 < t + s
          · simp only [hts, ↓reduceIte]
            rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨by linarith, ht.2⟩)]
            have hpow_le1 : (2 - t - s) ^ m ≤ 1 :=
              pow_le_one₀ (by linarith [ht.2, hs.2]) (by linarith)
            have ht_bd : t ^ (u - 2) ≤ Cu := by
              simpa [Cu, neg_sub] using hrpow_bd (r := u - 2) ht_half (le_of_lt ht.2)
            calc (2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2)
                ≤ 1 * Cu * s ^ (v - 2) := by
                  have h1 : (2 - t - s) ^ m * t ^ (u - 2) ≤ 1 * Cu :=
                    mul_le_mul hpow_le1 ht_bd (Real.rpow_nonneg (le_of_lt ht.1) _) zero_le_one
                  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hs.1) _)
              _ = Cu * s ^ (v - 2) := by ring
          · simp only [hts, ↓reduceIte]
            exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hCu_nn (Real.rpow_nonneg (le_of_lt hs.1) _)) t
        · simp only [ht_half, ↓reduceIte]
          exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hCu_nn (Real.rpow_nonneg (le_of_lt hs.1) _)) t
      have hdom_t : Integrable ((Set.Ioo (1 - s) 1).indicator (fun _ ↦ Cu * s ^ (v - 2))) μ :=
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Ioo
      have hmeas_t : AEStronglyMeasurable (fun t ↦ f2 (t, s)) μ := by
        have h1 : Measurable (fun t : ℝ ↦ (2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2)) := by fun_prop
        have hopen : MeasurableSet {t : ℝ | 1 < t + s} :=
          isOpen_lt continuous_const (continuous_id.add continuous_const) |>.measurableSet
        have hclosed : MeasurableSet {t : ℝ | 1 / 2 ≤ t} :=
          isClosed_le continuous_const continuous_id |>.measurableSet
        dsimp only [f2, triIntegrand]
        exact ((h1.ite hopen measurable_const).ite hclosed measurable_const).aestronglyMeasurable
      have hint_t : Integrable (fun t ↦ f2 (t, s)) μ := by
        refine Integrable.mono' hdom_t hmeas_t ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hle_ind t ht
      refine ⟨hint_t, ?_⟩
      calc (∫ t, ‖f2 (t, s)‖ ∂μ)
          ≤ ∫ t, (Set.Ioo (1 - s) 1).indicator (fun _ ↦ Cu * s ^ (v - 2)) t ∂μ := by
            refine integral_mono_ae hint_t.norm hdom_t ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact hle_ind t ht
        _ = ∫ t in Set.Ioo (1 - s) 1, Cu * s ^ (v - 2) := by
            rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
            have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (1 - s) 1 = Set.Ioo (1 - s) 1 :=
              Set.inter_eq_right.mpr fun t ht ↦ ⟨by linarith [hs.2, ht.1], ht.2⟩
            rw [hinter]
        _ = Cu * s ^ (v - 1) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo]
            have hlen : (ENNReal.ofReal (1 - (1 - s))).toReal = s := by
              rw [sub_sub_cancel, ENNReal.toReal_ofReal (le_of_lt hs.1)]
            rw [hlen]
            have hr : s * s ^ (v - 2) = s ^ (v - 1) := by
              rw [mul_rpow_eq_rpow_add_one hs.1]; congr 1; ring
            calc s * (Cu * s ^ (v - 2)) = Cu * (s * s ^ (v - 2)) := by ring
              _ = Cu * s ^ (v - 1) := by rw [hr]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hslice_le s hs).1
    · have hdom_s : Integrable (fun s : ℝ ↦ Cu * s ^ (v - 1)) μ :=
        (integrableOn_rpow_Ioo_zero_one (by linarith : -1 < v - 1)).const_mul Cu
      have hmeas_swap : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖f2 (p.2, p.1)‖) (μ.prod μ) :=
        hmeas_f2.norm.comp_quasiMeasurePreserving
          (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
      refine Integrable.mono' hdom_s hmeas_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (hslice_le s hs).2
  rw [hsum]
  exact hf1.add hf2

/-- `(z, t)` version of the triangle integrand on `(Ioo 1 2) × (Ioo 0 1)`. -/
private noncomputable def triIntegrandZT (u v : ℝ) (m : ℕ) (z t : ℝ) : ℝ :=
  if z - 1 < t then (2 - z) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2) else 0

private lemma integrable_triIntegrandZT {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (m : ℕ) :
    Integrable (Function.uncurry (triIntegrandZT u v m))
      ((volume.restrict (Set.Ioo (1 : ℝ) 2)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let μ12 := volume.restrict (Set.Ioo (1 : ℝ) 2)
  let μ01 := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have htri := integrable_triIntegrand hu hv m
  have hmeas_zt : AEStronglyMeasurable (Function.uncurry (triIntegrandZT u v m)) (μ12.prod μ01) := by
    have hopen : MeasurableSet {p : ℝ × ℝ | p.1 - 1 < p.2} :=
      isOpen_lt (continuous_fst.sub continuous_const) continuous_snd |>.measurableSet
    have h1 : Measurable (fun p : ℝ × ℝ ↦ (2 - p.1) ^ m * p.2 ^ (u - 2) * (p.1 - p.2) ^ (v - 2)) := by
      fun_prop
    exact (h1.ite hopen measurable_const).aestronglyMeasurable
  rw [MeasureTheory.integrable_prod_iff' hmeas_zt]
  have hprod := (MeasureTheory.integrable_prod_iff htri.aestronglyMeasurable).mp htri
  -- For each `t ∈ (0, 1)`, translating `z = t + s` identifies the `z`-slice with the `s`-slice!
  have hslice : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun s ↦ triIntegrand u v m t s) μ01 →
      Integrable (fun z ↦ triIntegrandZT u v m z t) μ12 ∧
      (∫ z, ‖triIntegrandZT u v m z t‖ ∂μ12) = ∫ s, ‖triIntegrand u v m t s‖ ∂μ01 := by
    intro t ht hs_int
    -- Rewrite both slices via `Set.Ioo (1 - t) 1` and `Set.Ioo 1 (1 + t)`.
    have hEq_s : (fun s ↦ triIntegrand u v m t s) =ᵐ[μ01]
        (Set.Ioo (1 - t) 1).indicator (fun s ↦ (2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [triIntegrand]
      by_cases hts : 1 < t + s
      · simp only [hts, ↓reduceIte]
        rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨by linarith, hs.2⟩)]
      · simp only [hts, ↓reduceIte]
        rw [Set.indicator_of_notMem (fun h ↦ hts (by linarith [h.1]))]
    have hEq_z : (fun z ↦ triIntegrandZT u v m z t) =ᵐ[μ12]
        (Set.Ioo (1 : ℝ) (1 + t)).indicator (fun z ↦ (2 - z) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      dsimp only [triIntegrandZT]
      by_cases hzt : z - 1 < t
      · simp only [hzt, ↓reduceIte]
        rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hz.1, by linarith⟩)]
      · simp only [hzt, ↓reduceIte]
        rw [Set.indicator_of_notMem (fun h ↦ hzt (by linarith [h.2]))]
    have hint_s' : IntegrableOn (fun s ↦ (2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2))
        (Set.Ioo (1 - t) 1) := by
      have h1 := hs_int.congr hEq_s
      rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioo] at h1
      have hinter : Set.Ioo (1 - t) 1 ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (1 - t) 1 :=
        Set.inter_eq_left.mpr fun s hs ↦ ⟨by linarith [ht.2, hs.1], hs.2⟩
      simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo, hinter, μ01] using h1
    -- Translate `z ↦ z - t` maps `Ioo 1 (1 + t)` to `Ioo (1 - t) 1`!
    have hint_z' : IntegrableOn (fun z ↦ (2 - z) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2))
        (Set.Ioo (1 : ℝ) (1 + t)) := by
      have hII : IntervalIntegrable (fun s ↦ (2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2))
          volume (1 - t) 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [ht.1])).mpr hint_s'
      have hII' : IntervalIntegrable (fun z ↦ (2 - t - (z - t)) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2))
          volume 1 (1 + t) := by
        simpa [sub_add_cancel] using hII.comp_sub_right t
      have hcomp : IntegrableOn (fun z ↦ (2 - t - (z - t)) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2))
          (Set.Ioo (1 : ℝ) (1 + t)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [ht.1])).mp hII'
      refine IntegrableOn.congr_fun hcomp (fun z _ ↦ ?_) measurableSet_Ioo
      have : 2 - t - (z - t) = 2 - z := by ring
      rw [this]
    have hint_z : Integrable (fun z ↦ triIntegrandZT u v m z t) μ12 := by
      refine Integrable.congr ?_ hEq_z.symm
      rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioo]
      have hinter : Set.Ioo (1 : ℝ) (1 + t) ∩ Set.Ioo (1 : ℝ) 2 = Set.Ioo (1 : ℝ) (1 + t) :=
        Set.inter_eq_left.mpr fun z hz ↦ ⟨hz.1, by linarith [ht.2, hz.2]⟩
      simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo, hinter, μ12] using hint_z'
    refine ⟨hint_z, ?_⟩
    have hnorm_z : (∫ z, ‖triIntegrandZT u v m z t‖ ∂μ12) =
        ∫ z in Set.Ioo (1 : ℝ) (1 + t), ‖(2 - z) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2)‖ := by
      rw [integral_congr_ae (hEq_z.mono fun z hz ↦ by dsimp only at hz; rw [hz])]
      have hind : (fun z ↦ ‖(Set.Ioo (1 : ℝ) (1 + t)).indicator
          (fun z ↦ (2 - z) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2)) z‖) =
          (Set.Ioo (1 : ℝ) (1 + t)).indicator (fun z ↦ ‖(2 - z) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2)‖) := by
        funext z; by_cases hz : z ∈ Set.Ioo (1 : ℝ) (1 + t) <;> simp [hz]
      rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ioo]
      have hinter : Set.Ioo (1 : ℝ) 2 ∩ Set.Ioo (1 : ℝ) (1 + t) = Set.Ioo (1 : ℝ) (1 + t) :=
        Set.inter_eq_right.mpr fun z hz ↦ ⟨hz.1, by linarith [ht.2, hz.2]⟩
      rw [hinter]
    have hnorm_s : (∫ s, ‖triIntegrand u v m t s‖ ∂μ01) =
        ∫ s in Set.Ioo (1 - t) 1, ‖(2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2)‖ := by
      rw [integral_congr_ae (hEq_s.mono fun s hs ↦ by dsimp only at hs; rw [hs])]
      have hind : (fun s ↦ ‖(Set.Ioo (1 - t) 1).indicator
          (fun s ↦ (2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2)) s‖) =
          (Set.Ioo (1 - t) 1).indicator (fun s ↦ ‖(2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2)‖) := by
        funext s; by_cases hs : s ∈ Set.Ioo (1 - t) 1 <;> simp [hs]
      rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ioo]
      have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (1 - t) 1 = Set.Ioo (1 - t) 1 :=
        Set.inter_eq_right.mpr fun s hs ↦ ⟨by linarith [ht.2, hs.1], hs.2⟩
      rw [hinter]
    rw [hnorm_z, hnorm_s]
    have htr := setIntegral_Ioo_comp_sub_right
      (fun s : ℝ ↦ ‖(2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2)‖) (by linarith [ht.1] : (1 : ℝ) ≤ 1 + t) t
    have heq_f : (fun z : ℝ ↦ ‖(2 - z) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2)‖) =
        fun z ↦ ‖(2 - t - (z - t)) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2)‖ := by
      funext z; congr 3; ring
    rw [heq_f, htr, add_sub_cancel_right]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hprod.1] with t ht hs_int
    exact (hslice t ht hs_int).1
  · refine hprod.2.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hprod.1] with t ht hs_int
    exact (hslice t ht hs_int).2.symm

/-- `z ↦ (2 - z) ^ m * triangleKernel u v z` is integrable on `(1, 2)` for all `u, v > 0` and `m : ℕ`. -/
theorem integrableOn_pow_mul_triangleKernel {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (m : ℕ) :
    IntegrableOn (fun z : ℝ ↦ (2 - z) ^ m * triangleKernel u v z) (Set.Ioo (1 : ℝ) 2) := by
  have hzt := integrable_triIntegrandZT hu hv m
  have hint_z := hzt.integral_prod_left
  have hcongr : (fun z : ℝ ↦ (2 - z) ^ m * triangleKernel u v z) =ᵐ[volume.restrict (Set.Ioo 1 2)]
      fun z ↦ (Real.Gamma (u - 1) * Real.Gamma (v - 1))⁻¹ *
        ∫ t in Set.Ioo (0 : ℝ) 1, triIntegrandZT u v m z t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    unfold triangleKernel
    have hinner : (∫ t in Set.Ioo (0 : ℝ) 1, triIntegrandZT u v m z t) =
        (2 - z) ^ m * ∫ t in Set.Ioo (z - 1) 1, t ^ (u - 2) * (z - t) ^ (v - 2) := by
      have h1 : (∫ t in Set.Ioo (0 : ℝ) 1, triIntegrandZT u v m z t) =
          ∫ t in Set.Ioo (0 : ℝ) 1,
            (Set.Ioo (z - 1) 1).indicator (fun t ↦ (2 - z) ^ m * (t ^ (u - 2) * (z - t) ^ (v - 2))) t := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [triIntegrandZT]
        by_cases hzt' : z - 1 < t
        · simp only [hzt', ↓reduceIte]
          rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hzt', ht.2⟩)]; ring
        · simp only [hzt', ↓reduceIte]
          rw [Set.indicator_of_notMem (fun h ↦ hzt' h.1)]
      rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Ioo]
      have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (z - 1) 1 = Set.Ioo (z - 1) 1 :=
        Set.inter_eq_right.mpr fun t ht ↦ ⟨by linarith [hz.1, ht.1], ht.2⟩
      rw [hinter, integral_const_mul]
    rw [hinner]; ring
  exact (hint_z.const_mul _).congr hcongr.symm

theorem integrableOn_triangleKernel {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (triangleKernel u v) (Set.Ioo (1 : ℝ) 2) := by
  simpa using integrableOn_pow_mul_triangleKernel hu hv 0

theorem integrableOn_diffKernel {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (diffKernel a α β) (Set.Ioo (1 : ℝ) 2) :=
  (integrableOn_triangleKernel (by linarith : 0 < a + α) (by linarith : 0 < a + β)).sub
    (integrableOn_triangleKernel ha (by linarith : 0 < a + α + β))

/-- Fubini transformation of the triangle moment integral into an iterated `(s, t)` integral. -/
private lemma integral_triangleKernel_eq_iterated {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (m : ℕ) :
    (∫ z in Set.Ioo (1 : ℝ) 2, (2 - z) ^ m * triangleKernel u v z) =
      (Real.Gamma (u - 1) * Real.Gamma (v - 1))⁻¹ *
        ∫ s in Set.Ioo (0 : ℝ) 1,
          s ^ (v - 2) * ∫ t in Set.Ioo (1 - s) 1, (2 - t - s) ^ m * t ^ (u - 2) := by
  have hzt := integrable_triIntegrandZT hu hv m
  have hts := integrable_triIntegrand hu hv m
  -- Step 1: rewrite LHS via `triIntegrandZT`.
  have h1 : (∫ z in Set.Ioo (1 : ℝ) 2, (2 - z) ^ m * triangleKernel u v z) =
      (Real.Gamma (u - 1) * Real.Gamma (v - 1))⁻¹ *
        ∫ z in Set.Ioo (1 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 1, triIntegrandZT u v m z t := by
    rw [← integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    unfold triangleKernel
    have hinner : (∫ t in Set.Ioo (0 : ℝ) 1, triIntegrandZT u v m z t) =
        (2 - z) ^ m * ∫ t in Set.Ioo (z - 1) 1, t ^ (u - 2) * (z - t) ^ (v - 2) := by
      have ha : (∫ t in Set.Ioo (0 : ℝ) 1, triIntegrandZT u v m z t) =
          ∫ t in Set.Ioo (0 : ℝ) 1,
            (Set.Ioo (z - 1) 1).indicator (fun t ↦ (2 - z) ^ m * (t ^ (u - 2) * (z - t) ^ (v - 2))) t := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [triIntegrandZT]
        by_cases hzt' : z - 1 < t
        · simp only [hzt', ↓reduceIte]
          rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hzt', ht.2⟩)]; ring
        · simp only [hzt', ↓reduceIte]
          rw [Set.indicator_of_notMem (fun h ↦ hzt' h.1)]
      rw [ha, MeasureTheory.setIntegral_indicator measurableSet_Ioo]
      have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (z - 1) 1 = Set.Ioo (z - 1) 1 :=
        Set.inter_eq_right.mpr fun t ht ↦ ⟨by linarith [hz.1, ht.1], ht.2⟩
      rw [hinter, integral_const_mul]
    rw [hinner]; ring
  -- Step 2: swap `(z, t)` to `(t, z)`, translate `z = t + s` to get `(t, s)`, then swap to `(s, t)`.
  have h2 : (∫ z in Set.Ioo (1 : ℝ) 2, ∫ t in Set.Ioo (0 : ℝ) 1, triIntegrandZT u v m z t) =
      ∫ t in Set.Ioo (0 : ℝ) 1, ∫ z in Set.Ioo (1 : ℝ) 2, triIntegrandZT u v m z t :=
    MeasureTheory.integral_integral_swap hzt
  have h3 : (∫ t in Set.Ioo (0 : ℝ) 1, ∫ z in Set.Ioo (1 : ℝ) 2, triIntegrandZT u v m z t) =
      ∫ t in Set.Ioo (0 : ℝ) 1, ∫ s in Set.Ioo (0 : ℝ) 1, triIntegrand u v m t s := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hz_eq : (∫ z in Set.Ioo (1 : ℝ) 2, triIntegrandZT u v m z t) =
        ∫ z in Set.Ioo (1 : ℝ) (1 + t), (2 - z) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2) := by
      have ha : (∫ z in Set.Ioo (1 : ℝ) 2, triIntegrandZT u v m z t) =
          ∫ z in Set.Ioo (1 : ℝ) 2,
            (Set.Ioo (1 : ℝ) (1 + t)).indicator (fun z ↦ (2 - z) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2)) z := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
        dsimp only [triIntegrandZT]
        by_cases hzt' : z - 1 < t
        · simp only [hzt', ↓reduceIte]
          rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hz.1, by linarith⟩)]
        · simp only [hzt', ↓reduceIte]
          rw [Set.indicator_of_notMem (fun h ↦ hzt' (by linarith [h.2]))]
      rw [ha, MeasureTheory.setIntegral_indicator measurableSet_Ioo]
      have hinter : Set.Ioo (1 : ℝ) 2 ∩ Set.Ioo (1 : ℝ) (1 + t) = Set.Ioo (1 : ℝ) (1 + t) :=
        Set.inter_eq_right.mpr fun z hz ↦ ⟨hz.1, by linarith [ht.2, hz.2]⟩
      rw [hinter]
    have hs_eq : (∫ s in Set.Ioo (0 : ℝ) 1, triIntegrand u v m t s) =
        ∫ s in Set.Ioo (1 - t) 1, (2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2) := by
      have ha : (∫ s in Set.Ioo (0 : ℝ) 1, triIntegrand u v m t s) =
          ∫ s in Set.Ioo (0 : ℝ) 1,
            (Set.Ioo (1 - t) 1).indicator (fun s ↦ (2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2)) s := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [triIntegrand]
        by_cases hts' : 1 < t + s
        · simp only [hts', ↓reduceIte]
          rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨by linarith, hs.2⟩)]
        · simp only [hts', ↓reduceIte]
          rw [Set.indicator_of_notMem (fun h ↦ hts' (by linarith [h.1]))]
      rw [ha, MeasureTheory.setIntegral_indicator measurableSet_Ioo]
      have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (1 - t) 1 = Set.Ioo (1 - t) 1 :=
        Set.inter_eq_right.mpr fun s hs ↦ ⟨by linarith [ht.2, hs.1], hs.2⟩
      rw [hinter]
    rw [hz_eq, hs_eq]
    have htr := setIntegral_Ioo_comp_sub_right
      (fun s : ℝ ↦ (2 - t - s) ^ m * t ^ (u - 2) * s ^ (v - 2)) (by linarith [ht.1] : (1 : ℝ) ≤ 1 + t) t
    have heq_f : (fun z : ℝ ↦ (2 - z) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2)) =
        fun z ↦ (2 - t - (z - t)) ^ m * t ^ (u - 2) * (z - t) ^ (v - 2) := by
      funext z; congr 2; ring
    rw [heq_f, htr, add_sub_cancel_right]
  have h4 : (∫ t in Set.Ioo (0 : ℝ) 1, ∫ s in Set.Ioo (0 : ℝ) 1, triIntegrand u v m t s) =
      ∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1, triIntegrand u v m t s :=
    MeasureTheory.integral_integral_swap hts
  have h5 : (∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1, triIntegrand u v m t s) =
      ∫ s in Set.Ioo (0 : ℝ) 1,
        s ^ (v - 2) * ∫ t in Set.Ioo (1 - s) 1, (2 - t - s) ^ m * t ^ (u - 2) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have ha : (∫ t in Set.Ioo (0 : ℝ) 1, triIntegrand u v m t s) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (Set.Ioo (1 - s) 1).indicator (fun t ↦ s ^ (v - 2) * ((2 - t - s) ^ m * t ^ (u - 2))) t := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [triIntegrand]
      by_cases hts' : 1 < t + s
      · simp only [hts', ↓reduceIte]
        rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨by linarith, ht.2⟩)]; ring
      · simp only [hts', ↓reduceIte]
        rw [Set.indicator_of_notMem (fun h ↦ hts' (by linarith [h.1]))]
    rw [ha, MeasureTheory.setIntegral_indicator measurableSet_Ioo]
    have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (1 - s) 1 = Set.Ioo (1 - s) 1 :=
      Set.inter_eq_right.mpr fun t ht ↦ ⟨by linarith [hs.2, ht.1], ht.2⟩
    rw [hinter, integral_const_mul]
  rw [h1, h2, h3, h4, h5]

/-! ### Exact evaluation of `∫_1^2 (2 - z)^m K_{u,v}(z) dz` by real IBP induction on `m` -/

/-- The exact algebraic value `S_m(u, v)` of `∫_1^2 (2 - z)^m K_{u,v}(z) dz`. Its second sum
depends only on `u + v` and cancels identically in `K_{b,c} - K_{a,d}` since `b + c = a + d`. -/
private noncomputable def triangleSum (u v : ℝ) (m : ℕ) : ℝ :=
  (m.factorial : ℝ) *
    (∑ k ∈ Finset.range (m + 1),
      (Real.Gamma ((k : ℝ) + u) * Real.Gamma (((m - k : ℕ) : ℝ) + v))⁻¹) -
    ∑ j ∈ Finset.range (m + 1),
      ((m.factorial : ℝ) / (((m - j).factorial : ℝ) * Real.Gamma (u + v - 1 + (j : ℝ))))

private lemma triangleSum_one_left (v : ℝ) (m : ℕ) : triangleSum 1 v m = 0 := by
  unfold triangleSum
  rw [Finset.mul_sum, sub_eq_zero]
  refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hsub : m - (m - k) = k := by omega
    rw [hsub, Real.Gamma_nat_eq_factorial k]
    have harg : 1 + v - 1 + (((m - k : ℕ) : ℝ)) = ((m - k : ℕ) : ℝ) + v := by ring
    rw [harg, div_eq_mul_inv]

private lemma triangleSum_one_right (u : ℝ) (m : ℕ) : triangleSum u 1 m = 0 := by
  unfold triangleSum
  rw [Finset.mul_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [Real.Gamma_nat_eq_factorial (m - k)]
  have harg : u + 1 - 1 + (k : ℝ) = (k : ℝ) + u := by ring
  rw [harg, mul_comm (Real.Gamma ((k : ℝ) + u)), div_eq_mul_inv]

private lemma triangleSum_zero (u v : ℝ) :
    triangleSum u v 0 = (Real.Gamma u * Real.Gamma v)⁻¹ - (Real.Gamma (u + v - 1))⁻¹ := by
  simp [triangleSum]

private lemma triangleSum_succ (u v : ℝ) (m : ℕ) :
    triangleSum u v (m + 1) =
      (((m + 1).factorial : ℝ) / (Real.Gamma u * Real.Gamma (((m + 1 : ℕ) : ℝ) + v)) -
        (Real.Gamma (u + v - 1))⁻¹) +
      ((m + 1 : ℕ) : ℝ) * triangleSum (u + 1) v m := by
  unfold triangleSum
  have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hsplit1 :
      (∑ k ∈ Finset.range (m + 1 + 1),
        (Real.Gamma ((k : ℝ) + u) * Real.Gamma (((m + 1 - k : ℕ) : ℝ) + v))⁻¹) =
      (∑ k ∈ Finset.range (m + 1),
        (Real.Gamma ((k : ℝ) + (u + 1)) * Real.Gamma (((m - k : ℕ) : ℝ) + v))⁻¹) +
      (Real.Gamma u * Real.Gamma (((m + 1 : ℕ) : ℝ) + v))⁻¹ := by
    rw [Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : (((k + 1 : ℕ) : ℝ)) + u = (k : ℝ) + (u + 1) := by push_cast; ring
      have h2 : m + 1 - (k + 1) = m - k := by omega
      rw [h1, h2]
    · simp only [Nat.sub_zero, Nat.cast_zero, zero_add]
  have hsplit2 :
      (∑ j ∈ Finset.range (m + 1 + 1),
        (((m + 1).factorial : ℝ) /
          (((m + 1 - j).factorial : ℝ) * Real.Gamma (u + v - 1 + (j : ℝ))))) =
      ((m + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range (m + 1),
        ((m.factorial : ℝ) / (((m - j).factorial : ℝ) * Real.Gamma ((u + 1) + v - 1 + (j : ℝ))))) +
      (Real.Gamma (u + v - 1))⁻¹ := by
    rw [Finset.sum_range_succ']
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : m + 1 - (j + 1) = m - j := by omega
      have h2 : u + v - 1 + (((j + 1 : ℕ) : ℝ)) = (u + 1) + v - 1 + (j : ℝ) := by push_cast; ring
      rw [h1, h2, hfac]
      ring
    · have hne : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [Nat.sub_zero, Nat.cast_zero, add_zero]
      rw [div_mul_eq_div_div, div_self hne, one_div]
  rw [hsplit1, hsplit2, mul_add, ← div_eq_mul_inv, hfac]
  ring

/-- Inner 1D IBP in `t ∈ (1 - s, 1)` for `s ∈ (0, 1)` and `u ≠ 1`. -/
private lemma inner_ibp_t {u : ℝ} (hu1 : u ≠ 1) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    (∫ t in Set.Ioo (1 - s) 1, (2 - t - s) ^ m * t ^ (u - 2)) =
      ((1 - s) ^ m - (1 - s) ^ (u - 1)) / (u - 1) +
        if m = 0 then 0
        else ((m : ℝ) / (u - 1)) * ∫ t in Set.Ioo (1 - s) 1, (2 - t - s) ^ (m - 1) * t ^ (u - 1) := by
  have hum1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have h1ms_pos : 0 < 1 - s := by linarith [hs.2]
  have hlt : 1 - s < 1 := by linarith [hs.1]
  cases m with
  | zero =>
    simp only [pow_zero, one_mul, ↓reduceIte, add_zero]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hlt)]
    have hnot : (0 : ℝ) ∉ Set.uIcc (1 - s) 1 := by
      rw [Set.uIcc_of_le (le_of_lt hlt)]
      rintro ⟨h1, _⟩; linarith
    have hu2_ne : u - 2 ≠ -1 := fun h ↦ hum1 (by linarith)
    rw [integral_rpow (Or.inr ⟨hu2_ne, hnot⟩)]
    have harg : u - 2 + 1 = u - 1 := by ring
    rw [harg, Real.one_rpow]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    let F : ℝ → ℝ := fun t ↦ (2 - t - s) ^ (m + 1) * t ^ (u - 1) / (u - 1)
    let F' : ℝ → ℝ := fun t ↦
      (2 - t - s) ^ (m + 1) * t ^ (u - 2) -
        (((m + 1 : ℕ) : ℝ) / (u - 1)) * ((2 - t - s) ^ m * t ^ (u - 1))
    have hderiv : ∀ t ∈ Set.uIcc (1 - s) 1, HasDerivAt F (F' t) t := by
      intro t ht
      rw [Set.uIcc_of_le (le_of_lt hlt)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le h1ms_pos ht.1
      have h1 : HasDerivAt (fun x : ℝ ↦ (2 - x - s) ^ (m + 1))
          (-(((m + 1 : ℕ) : ℝ) * (2 - t - s) ^ m)) t := by
        have hlin : HasDerivAt (fun x : ℝ ↦ 2 - x - s) (-1) t :=
          ((hasDerivAt_id t).const_sub (2 : ℝ)).sub_const s
        convert hlin.pow (m + 1) using 1
        push_cast; ring
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (u - 1)) ((u - 1) * t ^ (u - 2)) t := by
        have harg : u - 1 - 1 = u - 2 := by ring
        simpa [harg] using Real.hasDerivAt_rpow_const (p := u - 1) (Or.inl (ne_of_gt ht_pos))
      convert (h1.mul h2).div_const (u - 1) using 1
      dsimp only [F']
      field_simp [hum1]
      ring
    have hcont1 : ContinuousOn (fun t : ℝ ↦ (2 - t - s) ^ (m + 1) * t ^ (u - 2)) (Set.Icc (1 - s) 1) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le h1ms_pos ht.1
      exact ((((continuousAt_const.sub continuousAt_id).sub continuousAt_const).pow (m + 1)).mul
        (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt ht_pos)))).continuousWithinAt
    have hcont2 : ContinuousOn (fun t : ℝ ↦ (2 - t - s) ^ m * t ^ (u - 1)) (Set.Icc (1 - s) 1) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le h1ms_pos ht.1
      exact ((((continuousAt_const.sub continuousAt_id).sub continuousAt_const).pow m).mul
        (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt ht_pos)))).continuousWithinAt
    have hint1 : IntegrableOn (fun t : ℝ ↦ (2 - t - s) ^ (m + 1) * t ^ (u - 2)) (Set.Ioo (1 - s) 1) :=
      hcont1.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun t : ℝ ↦ (2 - t - s) ^ m * t ^ (u - 1)) (Set.Ioo (1 - s) 1) :=
      hcont2.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hlt)).mpr
        (hint1.sub (hint2.const_mul _)))
    rw [intervalIntegral.integral_of_le (le_of_lt hlt), MeasureTheory.integral_Ioc_eq_integral_Ioo] at hFTC
    dsimp only [F, F'] at hFTC
    rw [integral_sub hint1 (hint2.const_mul _), integral_const_mul] at hFTC
    have hF1 : (2 - 1 - s) ^ (m + 1) * (1 : ℝ) ^ (u - 1) / (u - 1) = (1 - s) ^ (m + 1) / (u - 1) := by
      rw [Real.one_rpow, mul_one]; congr 2; ring
    have hF0 : (2 - (1 - s) - s) ^ (m + 1) * (1 - s) ^ (u - 1) / (u - 1) = (1 - s) ^ (u - 1) / (u - 1) := by
      have : 2 - (1 - s) - s = 1 := by ring
      rw [this, one_pow, one_mul]
    rw [hF1, hF0] at hFTC
    rw [sub_div]
    linarith

/-- Master real evaluation of `∫_1^2 (2 - z)^m K_{u,v}(z) dz` for ALL `u, v > 0` and ALL `m : ℕ`
by induction on `m` using only real IBP (zero complex analytic continuation!). -/
private theorem integral_triangleKernel_eq_triangleSum :
    ∀ (m : ℕ) {u v : ℝ}, 0 < u → 0 < v →
      (∫ z in Set.Ioo (1 : ℝ) 2, (2 - z) ^ m * triangleKernel u v z) = triangleSum u v m := by
  intro m
  induction m with
  | zero =>
    intro u v hu hv
    by_cases hu1 : u = 1
    · subst hu1
      simp [triangleKernel, Real.Gamma_zero, triangleSum_one_left]
    by_cases hv1 : v = 1
    · subst hv1
      simp [triangleKernel, Real.Gamma_zero, triangleSum_one_right]
    rw [integral_triangleKernel_eq_iterated hu hv 0, triangleSum_zero]
    have hstep : (∫ s in Set.Ioo (0 : ℝ) 1,
        s ^ (v - 2) * ∫ t in Set.Ioo (1 - s) 1, (2 - t - s) ^ 0 * t ^ (u - 2)) =
        (u - 1)⁻¹ * ∫ s in Set.Ioo (0 : ℝ) 1, (1 - (1 - s) ^ (u - 1)) * s ^ (v - 2) := by
      rw [← integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [inner_ibp_t hu1 hs 0]
      simp only [pow_zero, ↓reduceIte, add_zero]
      ring
    rw [hstep]
    have hum1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    have hGu : Real.Gamma u = (u - 1) * Real.Gamma (u - 1) := by
      have := Real.Gamma_add_one hum1
      simpa [sub_add_cancel] using this
    have hpref : (Real.Gamma (u - 1) * Real.Gamma (v - 1))⁻¹ * (u - 1)⁻¹ =
        (Real.Gamma u * Real.Gamma (v - 1))⁻¹ := by
      rw [hGu, mul_inv, mul_inv, mul_inv]
      ring
    rw [← mul_assoc, hpref]
    exact integral_one_sub_rpow_mul_rpow hu hv hv1
  | succ m ih =>
    intro u v hu hv
    by_cases hu1 : u = 1
    · subst hu1
      simp [triangleKernel, Real.Gamma_zero, triangleSum_one_left]
    by_cases hv1 : v = 1
    · subst hv1
      simp [triangleKernel, Real.Gamma_zero, triangleSum_one_right]
    rw [integral_triangleKernel_eq_iterated hu hv (m + 1), triangleSum_succ]
    have hum1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    have hGu : Real.Gamma u = (u - 1) * Real.Gamma (u - 1) := by
      have := Real.Gamma_add_one hum1
      simpa [sub_add_cancel] using this
    -- Rewrite the inner `t`-integral via `inner_ibp_t`.
    have hsplit_fun : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        s ^ (v - 2) * (∫ t in Set.Ioo (1 - s) 1, (2 - t - s) ^ (m + 1) * t ^ (u - 2)) =
        (u - 1)⁻¹ * ((((1 - s) ^ (m + 1) - 1) * s ^ (v - 2)) + ((1 - (1 - s) ^ (u - 1)) * s ^ (v - 2))) +
        (((m + 1 : ℕ) : ℝ) / (u - 1)) *
          (s ^ (v - 2) * ∫ t in Set.Ioo (1 - s) 1, (2 - t - s) ^ m * t ^ ((u + 1) - 2)) := by
      intro s hs
      rw [inner_ibp_t hu1 hs (m + 1)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have harg : (u + 1) - 2 = u - 1 := by ring
      rw [harg]
      ring
    -- Integrability of the two `s`-terms:
    have htri_next := integrable_triIntegrand (by linarith : 0 < u + 1) hv m
    have hint_next : IntegrableOn (fun s : ℝ ↦
        s ^ (v - 2) * ∫ t in Set.Ioo (1 - s) 1, (2 - t - s) ^ m * t ^ ((u + 1) - 2))
        (Set.Ioo (0 : ℝ) 1) := by
      have h := htri_next.integral_prod_right
      refine h.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have ha : (∫ t in Set.Ioo (0 : ℝ) 1, triIntegrand (u + 1) v m t s) =
          ∫ t in Set.Ioo (0 : ℝ) 1,
            (Set.Ioo (1 - s) 1).indicator (fun t ↦ s ^ (v - 2) * ((2 - t - s) ^ m * t ^ ((u + 1) - 2))) t := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [triIntegrand]
        by_cases hts' : 1 < t + s
        · simp only [hts', ↓reduceIte]
          rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨by linarith, ht.2⟩)]; ring
        · simp only [hts', ↓reduceIte]
          rw [Set.indicator_of_notMem (fun h ↦ hts' (by linarith [h.1]))]
      dsimp only [Function.uncurry]
      rw [ha, MeasureTheory.setIntegral_indicator measurableSet_Ioo]
      have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (1 - s) 1 = Set.Ioo (1 - s) 1 :=
        Set.inter_eq_right.mpr fun t ht ↦ ⟨by linarith [hs.2, ht.1], ht.2⟩
      rw [hinter, integral_const_mul]
    have hint_lhs : IntegrableOn (fun s : ℝ ↦
        s ^ (v - 2) * ∫ t in Set.Ioo (1 - s) 1, (2 - t - s) ^ (m + 1) * t ^ (u - 2))
        (Set.Ioo (0 : ℝ) 1) := by
      have h := (integrable_triIntegrand hu hv (m + 1)).integral_prod_right
      refine h.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have ha : (∫ t in Set.Ioo (0 : ℝ) 1, triIntegrand u v (m + 1) t s) =
          ∫ t in Set.Ioo (0 : ℝ) 1,
            (Set.Ioo (1 - s) 1).indicator (fun t ↦ s ^ (v - 2) * ((2 - t - s) ^ (m + 1) * t ^ (u - 2))) t := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [triIntegrand]
        by_cases hts' : 1 < t + s
        · simp only [hts', ↓reduceIte]
          rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨by linarith, ht.2⟩)]; ring
        · simp only [hts', ↓reduceIte]
          rw [Set.indicator_of_notMem (fun h ↦ hts' (by linarith [h.1]))]
      dsimp only [Function.uncurry]
      rw [ha, MeasureTheory.setIntegral_indicator measurableSet_Ioo]
      have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (1 - s) 1 = Set.Ioo (1 - s) 1 :=
        Set.inter_eq_right.mpr fun t ht ↦ ⟨by linarith [hs.2, ht.1], ht.2⟩
      rw [hinter, integral_const_mul]
    have hint_poly : IntegrableOn (fun s : ℝ ↦ ((1 - s) ^ (m + 1) - 1) * s ^ (v - 2)) (Set.Ioo 0 1) := by
      let P : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.range (m + 1), (1 - s) ^ j
      have hfac : ∀ s : ℝ, (1 - s) ^ (m + 1) - 1 = -s * P s := by
        intro s; have := geom_sum_mul (1 - s) (m + 1); dsimp only [P]; linarith
      have hdom : IntegrableOn (fun s : ℝ ↦ ((m + 1 : ℝ)) * s ^ (v - 1)) (Set.Ioo 0 1) :=
        (integrableOn_rpow_Ioo_zero_one (by linarith : -1 < v - 1)).const_mul _
      have hcont : ContinuousOn (fun s : ℝ ↦ ((1 - s) ^ (m + 1) - 1) * s ^ (v - 2)) (Set.Ioo 0 1) := by
        intro s hs
        exact ((((continuousAt_const.sub continuousAt_id).pow (m + 1)).sub continuousAt_const).mul
          (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt hs.1)))).continuousWithinAt
      refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [hfac s, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hs.1,
        abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
      have hP_bd : |P s| ≤ (m + 1 : ℝ) := by
        dsimp only [P]
        calc |∑ j ∈ Finset.range (m + 1), (1 - s) ^ j|
            ≤ ∑ j ∈ Finset.range (m + 1), |(1 - s) ^ j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (m + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_of_nonneg (pow_nonneg (by linarith [hs.2]) j)]
              exact pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
          _ = (m + 1 : ℝ) := by simp
      have hr : s * s ^ (v - 2) = s ^ (v - 1) := by
        rw [mul_rpow_eq_rpow_add_one hs.1]; congr 1; ring
      calc s * |P s| * s ^ (v - 2) = |P s| * s ^ (v - 1) := by rw [← hr]; ring
        _ ≤ (m + 1 : ℝ) * s ^ (v - 1) :=
            mul_le_mul_of_nonneg_right hP_bd (le_of_lt (Real.rpow_pos_of_pos hs.1 _))
    have hint_diff : IntegrableOn (fun s : ℝ ↦
        (u - 1)⁻¹ * ((((1 - s) ^ (m + 1) - 1) * s ^ (v - 2)) + ((1 - (1 - s) ^ (u - 1)) * s ^ (v - 2))))
        (Set.Ioo (0 : ℝ) 1) := by
      have hsub := hint_lhs.sub (hint_next.const_mul (((m + 1 : ℕ) : ℝ) / (u - 1)))
      refine IntegrableOn.congr_fun hsub (fun s hs ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.sub_apply]
      linarith [hsplit_fun s hs]
    have hint_rpow_diff : IntegrableOn (fun s : ℝ ↦ (1 - (1 - s) ^ (u - 1)) * s ^ (v - 2))
        (Set.Ioo (0 : ℝ) 1) := by
      have h1 := (hint_diff.const_mul (u - 1)).sub hint_poly
      refine IntegrableOn.congr_fun h1 (fun s _ ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.sub_apply]
      field_simp [hum1]
      ring
    -- Split the integral and evaluate each piece!
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hsplit_fun,
      integral_add hint_diff (hint_next.const_mul _),
      integral_const_mul, integral_add hint_poly hint_rpow_diff, integral_const_mul]
    have hpref : (Real.Gamma (u - 1) * Real.Gamma (v - 1))⁻¹ * (u - 1)⁻¹ =
        (Real.Gamma u * Real.Gamma (v - 1))⁻¹ := by
      rw [hGu, mul_inv, mul_inv, mul_inv]; ring
    have hpref_next : (Real.Gamma (u - 1) * Real.Gamma (v - 1))⁻¹ * (((m + 1 : ℕ) : ℝ) / (u - 1)) =
        ((m + 1 : ℕ) : ℝ) * (Real.Gamma ((u + 1) - 1) * Real.Gamma (v - 1))⁻¹ := by
      rw [add_sub_cancel_right, hGu, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]; ring
    have hI1 := integral_one_sub_pow_sub_one_mul_rpow hv hv1 (m + 1)
    have hI2 := integral_one_sub_rpow_mul_rpow hu hv hv1
    have hI3 : (Real.Gamma ((u + 1) - 1) * Real.Gamma (v - 1))⁻¹ *
        (∫ s in Set.Ioo (0 : ℝ) 1, s ^ (v - 2) * ∫ t in Set.Ioo (1 - s) 1, (2 - t - s) ^ m * t ^ ((u + 1) - 2)) =
        triangleSum (u + 1) v m := by
      rw [← integral_triangleKernel_eq_iterated (by linarith : 0 < u + 1) hv m]
      exact ih (by linarith) hv
    calc (Real.Gamma (u - 1) * Real.Gamma (v - 1))⁻¹ *
          ((u - 1)⁻¹ * ((∫ s in Set.Ioo (0 : ℝ) 1, ((1 - s) ^ (m + 1) - 1) * s ^ (v - 2)) +
              (∫ s in Set.Ioo (0 : ℝ) 1, (1 - (1 - s) ^ (u - 1)) * s ^ (v - 2))) +
            ((m + 1 : ℕ) : ℝ) / (u - 1) *
              (∫ s in Set.Ioo (0 : ℝ) 1, s ^ (v - 2) * ∫ t in Set.Ioo (1 - s) 1, (2 - t - s) ^ m * t ^ ((u + 1) - 2)))
        = (Real.Gamma u)⁻¹ * ((Real.Gamma (v - 1))⁻¹ *
              ∫ s in Set.Ioo (0 : ℝ) 1, ((1 - s) ^ (m + 1) - 1) * s ^ (v - 2)) +
          (Real.Gamma u * Real.Gamma (v - 1))⁻¹ *
              (∫ s in Set.Ioo (0 : ℝ) 1, (1 - (1 - s) ^ (u - 1)) * s ^ (v - 2)) +
          ((m + 1 : ℕ) : ℝ) * ((Real.Gamma ((u + 1) - 1) * Real.Gamma (v - 1))⁻¹ *
              ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (v - 2) * ∫ t in Set.Ioo (1 - s) 1, (2 - t - s) ^ m * t ^ ((u + 1) - 2)) := by
            rw [mul_add, ← mul_assoc, hpref, ← mul_assoc, hpref_next, mul_assoc ((m + 1 : ℕ) : ℝ)]
            rw [mul_add, mul_inv]
            ring
      _ = (Real.Gamma u)⁻¹ * (((m + 1).factorial : ℝ) / Real.Gamma (((m + 1 : ℕ) : ℝ) + v) - (Real.Gamma v)⁻¹) +
          ((Real.Gamma u * Real.Gamma v)⁻¹ - (Real.Gamma (u + v - 1))⁻¹) +
          ((m + 1 : ℕ) : ℝ) * triangleSum (u + 1) v m := by
            rw [hI1, hI2, hI3]
      _ = (((m + 1).factorial : ℝ) / (Real.Gamma u * Real.Gamma (((m + 1 : ℕ) : ℝ) + v)) -
            (Real.Gamma (u + v - 1))⁻¹) +
          ((m + 1 : ℕ) : ℝ) * triangleSum (u + 1) v m := by
            rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
            ring

/-! ### Equation (1): unit-weight coefficient and function integral representations -/

/-- **Equation (1) (coefficients)**: for all `a, α, β > 0` and every `m : ℕ`,
`m! * [x^m] D = ∫ z in Ioo 1 2, (2 - z)^m * L(z)`. -/
theorem turanCoeff_unit_eq_integral {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) (m : ℕ) :
    (m.factorial : ℝ) * turanCoeff a α β unitSeq m =
      ∫ z in Set.Ioo (1 : ℝ) 2, (2 - z) ^ m * diffKernel a α β z := by
  have hb : 0 < a + α := by linarith
  have hc : 0 < a + β := by linarith
  have hd : 0 < a + α + β := by linarith
  have h1 := integral_triangleKernel_eq_triangleSum m hb hc
  have h2 := integral_triangleKernel_eq_triangleSum m ha hd
  have hint1 := integrableOn_pow_mul_triangleKernel hb hc m
  have hint2 := integrableOn_pow_mul_triangleKernel ha hd m
  have hsub : (∫ z in Set.Ioo (1 : ℝ) 2, (2 - z) ^ m * diffKernel a α β z) =
      (∫ z in Set.Ioo (1 : ℝ) 2, (2 - z) ^ m * triangleKernel (a + α) (a + β) z) -
      (∫ z in Set.Ioo (1 : ℝ) 2, (2 - z) ^ m * triangleKernel a (a + α + β) z) := by
    have heq : (fun z : ℝ ↦ (2 - z) ^ m * diffKernel a α β z) =
        fun z ↦ (2 - z) ^ m * triangleKernel (a + α) (a + β) z -
          (2 - z) ^ m * triangleKernel a (a + α + β) z := by
      funext z; unfold diffKernel; ring
    rw [heq, integral_sub hint1 hint2]
  rw [hsub, h1, h2]
  unfold triangleSum turanCoeff unitSeq
  have hsum_eq : (a + α) + (a + β) = a + (a + α + β) := by ring
  rw [hsum_eq, sub_sub_sub_cancel_right, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Equation (1) (function)**: for all `a, α, β > 0` and every `x : ℝ`,
`D(x) = ∫ z in Ioo 1 2, exp ((2 - z) * x) * L(z)`. -/
theorem turanian_unit_eq_integral {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    turanian a α β unitSeq x =
      ∫ z in Set.Ioo (1 : ℝ) 2, Real.exp ((2 - z) * x) * diffKernel a α β z := by
  have hL_int := integrableOn_diffKernel ha hα hβ
  let μ := volume.restrict (Set.Ioo (1 : ℝ) 2)
  let f : ℕ → ℝ → ℝ := fun m z ↦ (((2 - z) * x) ^ m / (m.factorial : ℝ)) * diffKernel a α β z
  have hf_meas : ∀ m : ℕ, AEStronglyMeasurable (f m) μ := fun m ↦ by
    have hcont : Continuous (fun z : ℝ ↦ ((2 - z) * x) ^ m / (m.factorial : ℝ)) := by fun_prop
    exact hcont.aestronglyMeasurable.mul hL_int.aestronglyMeasurable
  have hf_norm : ∀ m : ℕ, ∫⁻ z, ‖f m z‖ₑ ∂μ ≤
      ENNReal.ofReal (|x| ^ m / (m.factorial : ℝ)) * ∫⁻ z, ‖diffKernel a α β z‖ₑ ∂μ := by
    intro m
    rw [← MeasureTheory.lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    dsimp only [f]
    rw [enorm_mul, Real.enorm_eq_ofReal_abs]
    have hbd : |((2 - z) * x) ^ m / (m.factorial : ℝ)| ≤ |x| ^ m / (m.factorial : ℝ) := by
      rw [abs_div, abs_pow, abs_mul, mul_pow, abs_of_pos (by linarith [hz.2] : 0 < 2 - z),
        Nat.abs_cast]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h1 : (2 - z) ^ m ≤ 1 := pow_le_one₀ (by linarith [hz.2]) (by linarith [hz.1])
      calc (2 - z) ^ m * |x| ^ m ≤ 1 * |x| ^ m :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg x) m)
        _ = |x| ^ m := one_mul _
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hbd) zero_le
  have hsum_ne_top : (∑' m : ℕ, ∫⁻ z, ‖f m z‖ₑ ∂μ) ≠ ⊤ := by
    have hle : (∑' m : ℕ, ∫⁻ z, ‖f m z‖ₑ ∂μ) ≤
        (∑' m : ℕ, ENNReal.ofReal (|x| ^ m / (m.factorial : ℝ))) *
          ∫⁻ z, ‖diffKernel a α β z‖ₑ ∂μ := by
      rw [← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum hf_norm
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ hL_int.2.ne) hle
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) (Real.summable_pow_div_factorial |x|)]
    exact ENNReal.ofReal_ne_top
  have hswap := MeasureTheory.integral_tsum hf_meas hsum_ne_top
  have hpt : ∀ z : ℝ, (∑' m : ℕ, f m z) = Real.exp ((2 - z) * x) * diffKernel a α β z := by
    intro z
    dsimp only [f]
    rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp_rw [hpt] at hswap
  change turanian a α β unitSeq x = ∫ z, Real.exp ((2 - z) * x) * diffKernel a α β z ∂μ
  rw [hswap, turanian_eq_tsum_turanCoeff ha hα hβ isAdmissibleSeq_unitSeq x]
  refine tsum_congr fun m ↦ ?_
  dsimp only [f]
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have heq : (fun z : ℝ ↦ ((2 - z) * x) ^ m / (m.factorial : ℝ) * diffKernel a α β z) =
      fun z ↦ (x ^ m / (m.factorial : ℝ)) * ((2 - z) ^ m * diffKernel a α β z) := by
    funext z; rw [mul_pow]; ring
  rw [heq, integral_const_mul, ← turanCoeff_unit_eq_integral ha hα hβ m]
  field_simp [hfac_ne]

end ReciprocalGammaLogConcavity
