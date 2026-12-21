module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Gaussian moments

Finite exponential-square and absolute-power moments for the standard real Gaussian.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfiniteVolume

/-- The exponential-square moment of a standard real Gaussian. -/
theorem lintegral_exp_mul_sq_gaussianReal {θ : ℝ} (hθ : θ < 1 / 2) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (θ * s ^ 2)) ∂gaussianReal 0 1 =
      ENNReal.ofReal ((1 - 2 * θ) ^ (-(1 / 2 : ℝ))) := by
  let a : ℝ := 1 / 2 - θ
  have ha : 0 < a := by dsimp [a]; linarith
  have hI : Integrable (fun s : ℝ ↦ Real.exp (-a * s ^ 2)) volume :=
    integrable_exp_neg_mul_sq ha
  have hpdf (s : ℝ) : gaussianPDFReal 0 1 s =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2) / 2) := by
    simp [gaussianPDFReal, div_eq_mul_inv]
  have hfun : (fun s : ℝ ↦ Real.exp (θ * s ^ 2) * gaussianPDFReal 0 1 s) =
      (fun s ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a * s ^ 2)) := by
    funext s
    rw [hpdf s]
    calc
      Real.exp (θ * s ^ 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2) / 2)) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (θ * s ^ 2) * Real.exp (-(s ^ 2) / 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (θ * s ^ 2 + (-(s ^ 2) / 2)) := by rw [← Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a * s ^ 2) := by
        congr 2
        dsimp [a]
        ring
  have hprod : Integrable (fun s : ℝ ↦ Real.exp (θ * s ^ 2) * gaussianPDFReal 0 1 s) volume := by
    rw [hfun]
    exact hI.const_mul _
  have hnn : 0 ≤ᵐ[volume] (fun s : ℝ ↦ Real.exp (θ * s ^ 2) * gaussianPDFReal 0 1 s) :=
    ae_of_all _ (fun s ↦ mul_nonneg (Real.exp_nonneg _) (gaussianPDFReal_nonneg _ _ _))
  have hlin : ∫⁻ s, ENNReal.ofReal (Real.exp (θ * s ^ 2)) ∂gaussianReal 0 1 =
      ENNReal.ofReal (∫ s, Real.exp (θ * s ^ 2) * gaussianPDFReal 0 1 s) := by
    rw [gaussianReal_of_var_ne_zero 0 (v := 1) (by norm_num)]
    rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1)
      (by fun_prop)]
    calc
      ∫⁻ s, (gaussianPDF 0 1 s) * ENNReal.ofReal (Real.exp (θ * s ^ 2)) ∂volume =
          ∫⁻ s, ENNReal.ofReal (Real.exp (θ * s ^ 2) * gaussianPDFReal 0 1 s) ∂volume := by
        apply lintegral_congr_ae
        filter_upwards with s
        rw [gaussianPDF]
        rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 s)]
        congr 1
        ring
      _ = ENNReal.ofReal (∫ s, Real.exp (θ * s ^ 2) * gaussianPDFReal 0 1 s) :=
        (ofReal_integral_eq_lintegral_ofReal hprod hnn).symm
  rw [hlin, hfun]
  rw [integral_const_mul, integral_gaussian]
  simp only [a]
  let b : ℝ := 1 - 2 * θ
  have hb : 0 < b := by dsimp [b]; linarith
  have hL2 : ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / a)) ^ 2 = b⁻¹ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi),
      Real.sq_sqrt (by positivity : 0 ≤ Real.pi / a)]
    dsimp [a, b]
    field_simp
  have hR2 : (b ^ (-(1 / 2 : ℝ))) ^ 2 = b⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    simp [Real.rpow_neg_eq_inv_rpow]
  have hL : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / a) := by positivity
  have hR : 0 ≤ b ^ (-(1 / 2 : ℝ)) := by positivity
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  nlinarith [hL2, hR2]

/-- Every nonnegative absolute power has finite expectation under a standard real Gaussian. -/
theorem lintegral_rpow_abs_gaussianReal_lt_top {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ s, ENNReal.ofReal (|s| ^ q) ∂gaussianReal 0 1 < ⊤ := by
  have hp : Integrable (fun s : ℝ ↦ |s| ^ q) (gaussianReal 0 1) := by
    exact integrable_rpow_abs_of_integrable_exp_mul (X := fun s : ℝ ↦ s) (t := 1) (by norm_num)
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
      (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)) hq
  have hnn : 0 ≤ᵐ[gaussianReal 0 1] (fun s : ℝ ↦ |s| ^ q) :=
    ae_of_all _ (fun s ↦ by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hp hnn]
  exact ENNReal.ofReal_lt_top

end InfiniteVolume

end
