module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import ReciprocalGammaLogConcavity.Defs

/-!
# Convergence, Cauchy Product, Positivity, and Parameter Continuity of `F_u(x)`

This module establishes the analytic power-series foundation for `reciprocalGammaSeries h u x` and
`turanian a α β h x`:

* `IsAdmissibleSeq.exists_exp_bound`: every admissible sequence `h` satisfies `h k ≤ C * A ^ k`
  for suitable `C, A > 0`;
* `summable_norm_reciprocalGammaTerm`: absolute convergence of `F_u(x)` for every admissible `h`,
  every `u > 0`, and every `x : ℝ`;
* `hasSum_turanCoeff`: the Cauchy product of `F_{a+α}(x) F_{a+β}(x) - F_a(x) F_{a+α+β}(x)` is
  represented by `∑' m, turanCoeff a α β h m * x ^ m`;
* `reciprocalGammaSeries_zero` and `reciprocalGammaSeries_pos`: exact value at `x = 0` and strict
  positivity for `x > 0`;
* `continuousOn_reciprocalGammaSeries_param`: continuity of `u ↦ F_u(x)` on `(0, ∞)` via the
  Weierstrass M-test (`continuousOn_tsum`) and the uniform positive lower bound of `Real.Gamma` on
  `(0, ∞)`.
-/

open scoped BigOperators
open Filter Set Topology

set_option autoImplicit false

@[expose] public section

namespace ReciprocalGammaLogConcavity

/-! ### Exponential growth bound for admissible sequences -/

lemma IsAdmissibleSeq.exists_exp_bound {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) :
    ∃ C > 0, ∃ A > 0, ∀ k : ℕ, h k ≤ C * A ^ k := by
  classical
  let k₀ : ℕ := Nat.find hh.exists_pos
  have hk₀_pos : 0 < h k₀ := Nat.find_spec hh.exists_pos
  have hlt_zero : ∀ k < k₀, h k = 0 := by
    intro k hk
    have hnot : ¬ 0 < h k := Nat.find_min hh.exists_pos hk
    linarith [hh.nonneg k]
  by_cases hnext : h (k₀ + 1) = 0
  · -- If `h (k₀ + 1) = 0`, interval support forces `h k = 0` for all `k > k₀`.
    have hgt_zero : ∀ k > k₀, h k = 0 := by
      intro k hk
      by_contra hne
      have hk_pos : 0 < h k := lt_of_le_of_ne (hh.nonneg k) (Ne.symm hne)
      have h1_pos : 0 < h (k₀ + 1) := hh.support_interval (Nat.le_succ k₀) hk hk₀_pos hk_pos
      linarith
    refine ⟨h k₀, hk₀_pos, 1, zero_lt_one, fun k ↦ ?_⟩
    simp only [one_pow, mul_one]
    rcases lt_trichotomy k k₀ with hlt | rfl | hgt
    · rw [hlt_zero k hlt]; exact le_of_lt hk₀_pos
    · exact le_rfl
    · rw [hgt_zero k hgt]; exact le_of_lt hk₀_pos
  · -- Otherwise `0 < h (k₀ + 1)`; ratios `h (k₀ + n + 1) / h (k₀ + n)` are nonincreasing on support.
    have hk₁_pos : 0 < h (k₀ + 1) := lt_of_le_of_ne (hh.nonneg _) (Ne.symm hnext)
    let r : ℝ := h (k₀ + 1) / h k₀
    have hr_pos : 0 < r := div_pos hk₁_pos hk₀_pos
    have hratio : ∀ n : ℕ, h (k₀ + n + 1) ≤ r * h (k₀ + n) := by
      intro n
      induction n with
      | zero =>
        dsimp only [r]
        rw [add_zero, div_mul_cancel₀ _ (ne_of_gt hk₀_pos)]
      | succ n ih =>
        by_cases hn : h (k₀ + n + 1) = 0
        · -- If `h (k₀ + n + 1) = 0`, then `h (k₀ + n + 2) = 0` by interval support.
          have h2 : h (k₀ + n + 2) = 0 := by
            by_contra hne
            have hpos2 : 0 < h (k₀ + n + 2) := lt_of_le_of_ne (hh.nonneg _) (Ne.symm hne)
            have hpos1 : 0 < h (k₀ + n + 1) :=
              hh.support_interval (by omega) (by omega) hk₀_pos hpos2
            linarith
          have : k₀ + (n + 1) + 1 = k₀ + n + 2 := by omega
          rw [this, h2]
          exact mul_nonneg (le_of_lt hr_pos) (hh.nonneg _)
        · have hn_pos : 0 < h (k₀ + n + 1) := lt_of_le_of_ne (hh.nonneg _) (Ne.symm hn)
          have hprev_pos : 0 < h (k₀ + n) :=
            hh.support_interval (by omega) (by omega) hk₀_pos hn_pos
          have hlc := hh.log_concave (k₀ + n)
          have hmul : h (k₀ + n) * h (k₀ + n + 2) ≤ h (k₀ + n + 1) * (r * h (k₀ + n)) := by
            calc h (k₀ + n) * h (k₀ + n + 2)
                ≤ h (k₀ + n + 1) ^ 2 := hlc
              _ = h (k₀ + n + 1) * h (k₀ + n + 1) := sq _
              _ ≤ h (k₀ + n + 1) * (r * h (k₀ + n)) :=
                  mul_le_mul_of_nonneg_left ih (le_of_lt hn_pos)
          have hdiv : h (k₀ + n + 2) ≤ r * h (k₀ + n + 1) := by
            nlinarith
          have : k₀ + (n + 1) + 1 = k₀ + n + 2 := by omega
          rw [this]
          simpa [Nat.add_assoc] using hdiv
    have hpow_ge : ∀ n : ℕ, h (k₀ + n) ≤ h k₀ * r ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : k₀ + (n + 1) = k₀ + n + 1 := by omega
        rw [hstep, pow_succ]
        calc h (k₀ + n + 1) ≤ r * h (k₀ + n) := hratio n
          _ ≤ r * (h k₀ * r ^ n) := mul_le_mul_of_nonneg_left ih (le_of_lt hr_pos)
          _ = h k₀ * (r ^ n * r) := by ring
    let A : ℝ := max r 1
    have hA_ge1 : 1 ≤ A := le_max_right r 1
    have hA_pos : 0 < A := by linarith
    refine ⟨h k₀, hk₀_pos, A, hA_pos, fun k ↦ ?_⟩
    by_cases hk : k < k₀
    · rw [hlt_zero k hk]
      exact mul_nonneg (le_of_lt hk₀_pos) (pow_nonneg (le_of_lt hA_pos) k)
    · push Not at hk
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
      calc h (k₀ + n) ≤ h k₀ * r ^ n := hpow_ge n
        _ ≤ h k₀ * A ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hr_pos) (le_max_left r 1) n)
              (le_of_lt hk₀_pos)
        _ ≤ h k₀ * A ^ (k₀ + n) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA_ge1 (Nat.le_add_left n k₀))
              (le_of_lt hk₀_pos)

/-! ### Absolute summability and Cauchy product identity -/

/-- Absolute summability of `k ↦ h k * x ^ k / Γ(k + u)` for every admissible `h`, `u > 0`, `x ∈ ℝ`. -/
theorem summable_norm_reciprocalGammaTerm {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) {u : ℝ} (hu : 0 < u)
    (x : ℝ) :
    Summable (fun k : ℕ ↦ ‖h k * x ^ k / Real.Gamma ((k : ℝ) + u)‖) := by
  obtain ⟨C, hC, A, hA, hbd⟩ := hh.exists_exp_bound
  have hG1_pos : 0 < Real.Gamma (1 + u) := Real.Gamma_pos_of_pos (by linarith)
  -- Compare shifted series `k ↦ term (k + 1)` with `(C * A * |x| / Γ(1 + u)) * (A * |x|) ^ k / k!`.
  rw [← summable_nat_add_iff 1]
  have hdom : Summable (fun k : ℕ ↦
      (C * (A * |x|) / Real.Gamma (1 + u)) * ((A * |x|) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (A * |x|)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
  have hGk_pos : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) + u) := Real.Gamma_pos_of_pos (by positivity)
  have hGk_ge : (k.factorial : ℝ) * Real.Gamma (1 + u) ≤ Real.Gamma (((k + 1 : ℕ) : ℝ) + u) := by
    have heq : ((k + 1 : ℕ) : ℝ) + u = (k : ℝ) + 1 + u := by push_cast; ring
    rw [heq]
    exact Gamma_add_nat_ge_factorial hu k
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (hh.nonneg _), abs_pow,
    abs_of_pos hGk_pos]
  have hnum : h (k + 1) * |x| ^ (k + 1) ≤ C * (A * |x|) * (A * |x|) ^ k := by
    calc h (k + 1) * |x| ^ (k + 1)
        ≤ (C * A ^ (k + 1)) * |x| ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (hbd (k + 1)) (pow_nonneg (abs_nonneg x) _)
      _ = C * (A * |x|) ^ (k + 1) := by rw [mul_pow, mul_assoc]
      _ = C * (A * |x|) * (A * |x|) ^ k := by rw [pow_succ]; ring
  have hden_pos : 0 < (k.factorial : ℝ) * Real.Gamma (1 + u) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) hG1_pos
  calc h (k + 1) * |x| ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) + u)
      ≤ C * (A * |x|) * (A * |x|) ^ k / ((k.factorial : ℝ) * Real.Gamma (1 + u)) :=
        div_le_div₀ (by positivity) hnum hden_pos hGk_ge
    _ = C * (A * |x|) / Real.Gamma (1 + u) * ((A * |x|) ^ k / (k.factorial : ℝ)) := by ring

lemma summable_reciprocalGammaTerm {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) {u : ℝ} (hu : 0 < u)
    (x : ℝ) :
    Summable (fun k : ℕ ↦ h k * x ^ k / Real.Gamma ((k : ℝ) + u)) :=
  (summable_norm_reciprocalGammaTerm hh hu x).of_norm

/-- Exact Cauchy product representation of `turanian a α β h x`:
`HasSum (fun m ↦ turanCoeff a α β h m * x ^ m) (turanian a α β h x)`. -/
theorem hasSum_turanCoeff {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) (x : ℝ) :
    HasSum (fun m : ℕ ↦ turanCoeff a α β h m * x ^ m) (turanian a α β h x) := by
  have hsb := summable_norm_reciprocalGammaTerm hh (by linarith : 0 < a + α) x
  have hsc := summable_norm_reciprocalGammaTerm hh (by linarith : 0 < a + β) x
  have hsa := summable_norm_reciprocalGammaTerm hh ha x
  have hsd := summable_norm_reciprocalGammaTerm hh (by linarith : 0 < a + α + β) x
  have hbc := hasSum_sum_range_mul_of_summable_norm hsb hsc
  have had := hasSum_sum_range_mul_of_summable_norm hsa hsd
  have hsub := hbc.sub had
  refine (hsub.congr_fun fun m ↦ ?_)
  dsimp only [turanCoeff]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hxpow : x ^ k * x ^ (m - k) = x ^ m := by rw [← pow_add, Nat.add_sub_cancel' hkm]
  symm
  calc (h k * x ^ k / Real.Gamma ((k : ℝ) + (a + α))) *
          (h (m - k) * x ^ (m - k) / Real.Gamma (((m - k : ℕ) : ℝ) + (a + β))) -
        (h k * x ^ k / Real.Gamma ((k : ℝ) + a)) *
          (h (m - k) * x ^ (m - k) / Real.Gamma (((m - k : ℕ) : ℝ) + (a + α + β)))
      = h k * h (m - k) * (x ^ k * x ^ (m - k)) *
          ((Real.Gamma ((k : ℝ) + (a + α)) * Real.Gamma (((m - k : ℕ) : ℝ) + (a + β)))⁻¹ -
           (Real.Gamma ((k : ℝ) + a) * Real.Gamma (((m - k : ℕ) : ℝ) + (a + α + β)))⁻¹) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
        ring
    _ = h k * h (m - k) *
          ((Real.Gamma ((k : ℝ) + (a + α)) * Real.Gamma (((m - k : ℕ) : ℝ) + (a + β)))⁻¹ -
           (Real.Gamma ((k : ℝ) + a) * Real.Gamma (((m - k : ℕ) : ℝ) + (a + α + β)))⁻¹) *
          x ^ m := by
        rw [hxpow]; ring

lemma turanian_eq_tsum_turanCoeff {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β)
    {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) (x : ℝ) :
    turanian a α β h x = ∑' m : ℕ, turanCoeff a α β h m * x ^ m :=
  (hasSum_turanCoeff ha hα hβ hh x).tsum_eq.symm

/-! ### Value at `x = 0`, strict positivity for `x > 0`, and continuity in `u > 0` -/

lemma reciprocalGammaSeries_zero (h : ℕ → ℝ) (u : ℝ) :
    reciprocalGammaSeries h u 0 = h 0 / Real.Gamma u := by
  unfold reciprocalGammaSeries
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

lemma turanian_zero (a α β : ℝ) (h : ℕ → ℝ) :
    turanian a α β h 0 =
      h 0 ^ 2 * ((Real.Gamma (a + α) * Real.Gamma (a + β))⁻¹ -
        (Real.Gamma a * Real.Gamma (a + α + β))⁻¹) := by
  unfold turanian
  rw [reciprocalGammaSeries_zero, reciprocalGammaSeries_zero,
    reciprocalGammaSeries_zero, reciprocalGammaSeries_zero]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
  ring

lemma turanian_unit_zero_pos {a α β : ℝ} (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    0 < turanian a α β unitSeq 0 := by
  rw [turanian_zero]
  simpa [turanCoeff, unitSeq] using turanCoeff_unit_zero_pos ha hα hβ

lemma reciprocalGammaSeries_pos {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) {u x : ℝ}
    (hu : 0 < u) (hx : 0 < x) :
    0 < reciprocalGammaSeries h u x := by
  obtain ⟨k₀, hk₀⟩ := hh.exists_pos
  have hsum := summable_reciprocalGammaTerm hh hu x
  have hterm_nn : ∀ k : ℕ, 0 ≤ h k * x ^ k / Real.Gamma ((k : ℝ) + u) := fun k ↦
    div_nonneg (mul_nonneg (hh.nonneg k) (pow_nonneg (le_of_lt hx) k))
      (le_of_lt (Real.Gamma_pos_of_pos (by positivity)))
  have hterm_pos : 0 < h k₀ * x ^ k₀ / Real.Gamma ((k₀ : ℝ) + u) :=
    div_pos (mul_pos hk₀ (pow_pos hx k₀)) (Real.Gamma_pos_of_pos (by positivity))
  have hle : h k₀ * x ^ k₀ / Real.Gamma ((k₀ : ℝ) + u) ≤ reciprocalGammaSeries h u x := by
    unfold reciprocalGammaSeries
    exact hsum.le_tsum k₀ (fun k _ ↦ hterm_nn k)
  linarith

/-- Continuity of `u ↦ F_u(x)` on `(0, ∞)` for every admissible sequence `h` and real `x`. -/
theorem continuousOn_reciprocalGammaSeries_param {h : ℕ → ℝ} (hh : IsAdmissibleSeq h) (x : ℝ) :
    ContinuousOn (fun u ↦ reciprocalGammaSeries h u x) (Set.Ioi (0 : ℝ)) := by
  -- Use `exists_isMinOn_Gamma_Ioi` for a uniform positive lower bound `m₀ ≤ Γ(w)` on `w > 0`.
  obtain ⟨uMin, huMin_Ioo, huMin_min⟩ := Real.exists_isMinOn_Gamma_Ioi
  have hm₀_pos : 0 < Real.Gamma uMin := Real.Gamma_pos_of_pos (by linarith [huMin_Ioo.1])
  have hGamma_ge : ∀ w : ℝ, 0 < w → Real.Gamma uMin ≤ Real.Gamma w := fun w hw ↦ huMin_min hw
  obtain ⟨C, hC, A, hA, hbd⟩ := hh.exists_exp_bound
  -- Split off the `k = 0` term (`h 0 / Γ(u)`), and bound `k ≥ 1` uniformly on `(0, ∞)`.
  have hsplit : ∀ u ∈ Set.Ioi (0 : ℝ),
      reciprocalGammaSeries h u x =
        h 0 / Real.Gamma u + ∑' k : ℕ, h (k + 1) * x ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) + u) := by
    intro u hu
    unfold reciprocalGammaSeries
    rw [(summable_reciprocalGammaTerm hh hu x).tsum_eq_zero_add]
    simp
  refine ContinuousOn.congr ?_ hsplit
  have h0_cont : ContinuousOn (fun u : ℝ ↦ h 0 / Real.Gamma u) (Set.Ioi (0 : ℝ)) := by
    refine continuousOn_const.div ?_ (fun u hu ↦ ne_of_gt (Real.Gamma_pos_of_pos hu))
    intro u hu
    exact (Real.differentiableAt_Gamma (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m, hu.out])).continuousAt.continuousWithinAt
  refine h0_cont.add ?_
  let M : ℕ → ℝ := fun k ↦ (C * (A * |x|) / Real.Gamma uMin) * ((A * |x|) ^ k / (k.factorial : ℝ))
  have hM_sum : Summable M := (Real.summable_pow_div_factorial (A * |x|)).mul_left _
  refine continuousOn_tsum (fun k ↦ ?_) hM_sum (fun k u hu ↦ ?_)
  · refine continuousOn_const.div ?_ (fun u hu ↦ ne_of_gt (Real.Gamma_pos_of_pos
        (by linarith [hu.out, Nat.cast_nonneg (α := ℝ) (k + 1)])))
    intro u hu
    have hdiff : DifferentiableAt ℝ Real.Gamma (((k + 1 : ℕ) : ℝ) + u) :=
      Real.differentiableAt_Gamma (fun m ↦ by
        have hpos : 0 < ((k + 1 : ℕ) : ℝ) + u := by
          linarith [hu.out, Nat.cast_nonneg (α := ℝ) (k + 1)]
        linarith [Nat.cast_nonneg (α := ℝ) m])
    exact (hdiff.continuousAt.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
  · have hGk_pos : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) + u) :=
      Real.Gamma_pos_of_pos (by linarith [hu.out, Nat.cast_nonneg (α := ℝ) (k + 1)])
    have hGk_ge : (k.factorial : ℝ) * Real.Gamma uMin ≤ Real.Gamma (((k + 1 : ℕ) : ℝ) + u) := by
      have heq : ((k + 1 : ℕ) : ℝ) + u = (k : ℝ) + 1 + u := by push_cast; ring
      rw [heq]
      have h1 := Gamma_add_nat_ge_factorial hu k
      have h2 := hGamma_ge (1 + u) (by linarith [hu.out])
      exact le_trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) h1
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (hh.nonneg _), abs_pow,
      abs_of_pos hGk_pos]
    have hnum : h (k + 1) * |x| ^ (k + 1) ≤ C * (A * |x|) * (A * |x|) ^ k := by
      calc h (k + 1) * |x| ^ (k + 1)
          ≤ (C * A ^ (k + 1)) * |x| ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (hbd (k + 1)) (pow_nonneg (abs_nonneg x) _)
        _ = C * (A * |x|) ^ (k + 1) := by rw [mul_pow, mul_assoc]
        _ = C * (A * |x|) * (A * |x|) ^ k := by rw [pow_succ]; ring
    have hden_pos : 0 < (k.factorial : ℝ) * Real.Gamma uMin :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) hm₀_pos
    calc h (k + 1) * |x| ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) + u)
        ≤ C * (A * |x|) * (A * |x|) ^ k / ((k.factorial : ℝ) * Real.Gamma uMin) :=
          div_le_div₀ (by positivity) hnum hden_pos hGk_ge
      _ = M k := by dsimp only [M]; ring

end ReciprocalGammaLogConcavity
