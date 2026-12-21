/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

Modified for the NLSInfiniteVolume project (2026): adapted from RegularityStructures
(commit 280380b), files RegularityStructures/Probability/GaussianMoments.lean,
RegularityStructures/Probability/GaussianVector.lean; see
THIRD_PARTY/RegularityStructures/RECORD.md.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gaussian families and moments of maxima

Complex Gaussian families, the absolute-moment constant of SF-C, the even-moment and complex
moment bounds (SF2), the moments of the maximum of finitely many complex Gaussians (Lemma S3.3),
and laws of Gaussian processes determined by means and covariances. The labels are those of
`docs/notes/stochastic-heat-langevin.md`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume

section GaussianFamily

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem integral_pow_gaussianReal_eq_iteratedDeriv (v : ℝ≥0) (k : ℕ) :
    ∫ x, x ^ k ∂gaussianReal 0 v =
      iteratedDeriv k (fun t : ℝ => Real.exp ((v : ℝ) * t ^ 2 / 2)) 0 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) k
  rw [mgf_fun_id_gaussianReal] at h
  simp only [zero_mul, zero_add] at h
  rw [h]
  simp

private theorem deriv_exp_half_sq (v : ℝ) :
    deriv (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) =
      fun t => v * t * Real.exp (v * t ^ 2 / 2) := by
  funext t
  have h : HasDerivAt (fun s : ℝ => Real.exp (v * s ^ 2 / 2))
      (Real.exp (v * t ^ 2 / 2) * (v * t)) t := by
    have hp := (((hasDerivAt_pow 2 t).const_mul v).div_const 2).exp
    convert hp using 1; ring
  rw [h.deriv]
  ring

private theorem iteratedDeriv_mul_id_at_zero {f : ℝ → ℝ} (n : ℕ) (hn : 1 ≤ n)
    (hf : ContDiff ℝ n f) :
    iteratedDeriv n (fun t => t * f t) 0 = (n : ℝ) * iteratedDeriv (n - 1) f 0 := by
  change iteratedDeriv n ((fun t : ℝ => t) * f) 0 = _
  rw [iteratedDeriv_mul (by fun_prop) hf.contDiffAt]
  rw [Finset.sum_eq_single 1]
  · rw [iteratedDeriv_one]
    rw [deriv_id'']
    simp only [Nat.choose_one_right]
    ring
  · intro i hi hne
    change (↑(n.choose i) * iteratedDeriv i (fun x : ℝ => x) (0 : ℝ) *
      iteratedDeriv (n - i) f 0) = 0
    simp [iteratedDeriv_fun_id_zero, hne]
  · intro hnot
    have hmem : 1 ∈ Finset.range (n + 1) := by simp; omega
    exact (hnot hmem).elim

private theorem iteratedDeriv_exp_half_sq_even (v : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    iteratedDeriv (2 * k) (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) 0 =
      v * (2 * k - 1 : ℝ) * iteratedDeriv (2 * k - 2)
        (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) 0 := by
  let f : ℝ → ℝ := fun t => Real.exp (v * t ^ 2 / 2)
  change iteratedDeriv (2 * k) f 0 =
    v * (2 * k - 1 : ℝ) * iteratedDeriv (2 * k - 2) f 0
  have hderiv : deriv f = fun t => v * (t * f t) := by
    funext t
    rw [show f = fun t : ℝ => Real.exp (v * t ^ 2 / 2) by rfl, deriv_exp_half_sq]
    ring
  have h := iteratedDeriv_mul_id_at_zero (n := 2 * k - 1) (by omega)
    (f := f) (by fun_prop)
  have hidx : 2 * k - 1 - 1 = 2 * k - 2 := by omega
  rw [hidx] at h
  have h' : iteratedDeriv ((2 * k - 1) + 1) f 0 =
      v * iteratedDeriv (2 * k - 1) (fun t => t * f t) 0 := by
    rw [iteratedDeriv_succ', hderiv]
    simp only [iteratedDeriv_const_mul_field]
  calc
    iteratedDeriv (2 * k) f 0 = iteratedDeriv ((2 * k - 1) + 1) f 0 := by congr 1; omega
    _ = v * iteratedDeriv (2 * k - 1) (fun t => t * f t) 0 := h'
    _ = v * ((↑(2 * k - 1 : ℕ)) * iteratedDeriv (2 * k - 2) f 0) := by rw [h]
    _ = v * ((2 * k - 1 : ℝ) * iteratedDeriv (2 * k - 2) f 0) := by
      rw [show ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
        push_cast
        ring]
    _ = v * (2 * k - 1 : ℝ) * iteratedDeriv (2 * k - 2) f 0 :=
      (mul_assoc _ _ _).symm

private theorem integral_pow_even_gaussianReal_succ (v : ℝ≥0) (k : ℕ) :
    ∫ x, x ^ (2 * (k + 1)) ∂gaussianReal 0 v =
      (2 * (k : ℝ) + 1) * (v : ℝ) * ∫ x, x ^ (2 * k) ∂gaussianReal 0 v := by
  rw [integral_pow_gaussianReal_eq_iteratedDeriv]
  rw [iteratedDeriv_exp_half_sq_even (v : ℝ) (k + 1) (by omega)]
  rw [show 2 * (k + 1) - 2 = 2 * k by omega,
    ← integral_pow_gaussianReal_eq_iteratedDeriv]
  push_cast
  ring

private theorem integral_sum_zero_of_isGaussianProcess {S Ω : Type*}
    [Fintype S] [MeasurableSpace Ω] {P : Measure Ω} {Z : S → Ω → ℝ}
    (hZ : IsGaussianProcess Z P) (h0 : ∀ i, ∫ ω, Z i ω ∂P = 0) (a : S → ℝ) :
    ∫ ω, (∑ i, a i * Z i ω) ∂P = 0 := by
  classical
  rw [integral_finsetSum Finset.univ fun i _ =>
    ((hZ.hasGaussianLaw_eval i).integrable).const_mul _]
  simp [integral_const_mul, h0]

private theorem integral_sum_sq_of_isGaussianProcess {S Ω : Type*}
    [Fintype S] [MeasurableSpace Ω] {P : Measure Ω} {Z : S → Ω → ℝ}
    (hZ : IsGaussianProcess Z P) (a : S → ℝ) :
    ∫ ω, (∑ i, a i * Z i ω) ^ 2 ∂P =
      ∑ i, ∑ j, a i * a j * ∫ ω, Z i ω * Z j ω ∂P := by
  classical
  have hpt (ω : Ω) : (∑ i, a i * Z i ω) ^ 2 =
      ∑ i, ∑ j, a i * a j * (Z i ω * Z j ω) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hpt]
  have hsum : ∫ ω, ∑ i, ∑ j, a i * a j * (Z i ω * Z j ω) ∂P =
      ∑ i, ∫ ω, ∑ j, a i * a j * (Z i ω * Z j ω) ∂P := by
    simpa using integral_finsetSum (Finset.univ : Finset S)
      (f := fun i ω => ∑ j, a i * a j * (Z i ω * Z j ω)) (by
        intro i hi
        exact integrable_finsetSum (Finset.univ : Finset S) fun j hj =>
          ((hZ.hasGaussianLaw_eval i).memLp_two.integrable_mul
            (hZ.hasGaussianLaw_eval j).memLp_two).const_mul _)
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∫ ω, ∑ j, a i * a j * (Z i ω * Z j ω) ∂P =
      ∑ j, ∫ ω, a i * a j * (Z i ω * Z j ω) ∂P := by
    simpa using integral_finsetSum (Finset.univ : Finset S)
      (f := fun j ω => a i * a j * (Z i ω * Z j ω)) (by
        intro j hj
        exact ((hZ.hasGaussianLaw_eval i).memLp_two.integrable_mul
          (hZ.hasGaussianLaw_eval j).memLp_two).const_mul _)
  rw [hinner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]

private theorem variance_sum_eq_of_isGaussianProcess {S Ω : Type*}
    [Fintype S] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : S → Ω → ℝ} (hZ : IsGaussianProcess Z P)
    (h0 : ∀ i, ∫ ω, Z i ω ∂P = 0) (a : S → ℝ) :
    Var[fun ω => ∑ i, a i * Z i ω; P] =
      ∑ i, ∑ j, a i * a j * ∫ ω, Z i ω * Z j ω ∂P := by
  have hmeas : AEMeasurable (fun ω => ∑ i, a i * Z i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ => (hZ.aemeasurable i).const_mul _
  rw [variance_of_integral_eq_zero hmeas (integral_sum_zero_of_isGaussianProcess hZ h0 a),
    integral_sum_sq_of_isGaussianProcess hZ a]

private theorem linear_eval_eq_sum {S : Type*} [Fintype S] [DecidableEq S]
    (L : (S → ℝ) →L[ℝ] ℝ)
    (Z : S → ℝ) :
    L Z = ∑ i, (L.comp (.single ℝ (fun _ : S => ℝ) i)) 1 * Z i := by
  calc
    L Z = ∑ i, (L.comp (.single ℝ (fun _ : S => ℝ) i)) (Z i) := by
      rw [← L.sum_comp_single]
    _ = ∑ i, (L.comp (.single ℝ (fun _ : S => ℝ) i)) 1 * Z i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (L.comp (.single ℝ (fun _ : S => ℝ) i)) (Z i) = _
      conv_lhs => rw [show Z i = Z i • (1 : ℝ) by simp]
      rw [(L.comp (.single ℝ (fun _ : S => ℝ) i)).map_smul]
      simp [smul_eq_mul, mul_comm]

private theorem finite_map_eq_of_isGaussianProcess {S Ω Ω' : Type*}
    [Fintype S] [DecidableEq S] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Z : S → Ω → ℝ} {W : S → Ω' → ℝ}
    (hZ : IsGaussianProcess Z P) (hW : IsGaussianProcess W P')
    (hZg : HasGaussianLaw (fun ω i => Z i ω) P)
    (hWg : HasGaussianLaw (fun ω i => W i ω) P')
    (hZ0 : ∀ i, ∫ ω, Z i ω ∂P = 0) (hW0 : ∀ i, ∫ ω, W i ω ∂P' = 0)
    (hcov : ∀ i j, ∫ ω, Z i ω * Z j ω ∂P = ∫ ω, W i ω * W j ω ∂P')
    (_fintype : Fintype S := inferInstance) (_decidableEq : DecidableEq S := inferInstance) :
    P.map (fun ω i => Z i ω) = P'.map (fun ω i => W i ω) := by
  classical
  refine Measure.ext_of_charFunDual ?_
  ext L
  rw [hZg.charFunDual_map_eq_fun, hWg.charFunDual_map_eq_fun]
  let a : S → ℝ := fun i => (L.comp (.single ℝ (fun _ : S => ℝ) i)) 1
  have hLZ : (fun ω => L (fun i : S => Z i ω)) = fun ω => ∑ i, a i * Z i ω := by
    funext ω
    exact linear_eval_eq_sum L fun i => Z i ω
  have hLW : (fun ω => L (fun i : S => W i ω)) = fun ω => ∑ i, a i * W i ω := by
    funext ω
    exact linear_eval_eq_sum L fun i => W i ω
  have hmean : ∫ ω, L (fun i : S => Z i ω) ∂P =
      ∫ ω, L (fun i : S => W i ω) ∂P' := by
    rw [hLZ, hLW, integral_sum_zero_of_isGaussianProcess hZ hZ0,
      integral_sum_zero_of_isGaussianProcess hW hW0]
  have hvar : Var[fun ω => L (fun i : S => Z i ω); P] =
      Var[fun ω => L (fun i : S => W i ω); P'] := by
    rw [hLZ, hLW]
    rw [variance_sum_eq_of_isGaussianProcess hZ hZ0, variance_sum_eq_of_isGaussianProcess hW hW0]
    simp_rw [hcov]
  rw [hmean, hvar]

/-- A *complex Gaussian family* (write-up §1.1): the real and imaginary parts of the `Y i` form a
centred jointly Gaussian family, and every `Y i` is measurable. -/
def IsComplexGaussianFamily {ι : Type*} (P : Measure Ω) (Y : ι → Ω → ℂ) : Prop :=
  IsGaussianProcess (fun q : ι × Bool ↦ fun ω ↦ if q.2 then (Y q.1 ω).im else (Y q.1 ω).re) P ∧
    (∀ i, Measurable (Y i)) ∧ ∀ i, ∫ ω, Y i ω ∂P = 0

/-- SF-C: the absolute-moment constant `c^G_q = 2^{q/2} Γ((q+1)/2)/√π` of a standard real
Gaussian. -/
def gaussAbsMoment (q : ℝ) : ℝ := 2 ^ (q / 2) * Real.Gamma ((q + 1) / 2) / Real.sqrt Real.pi

private theorem integral_abs_rpow_gaussianReal (v : ℝ≥0) (q : ℝ) (hq : 2 ≤ q) :
    ∫ x, |x| ^ q ∂gaussianReal 0 v = gaussAbsMoment q * (v : ℝ) ^ (q / 2) := by
  by_cases hv : v = 0
  · subst v
    rw [gaussianReal_zero_var]
    rw [integral_dirac]
    have hq0 : q ≠ 0 := by linarith
    have hq2 : q / 2 ≠ 0 := by linarith
    simp [gaussAbsMoment, Real.zero_rpow hq0, Real.zero_rpow hq2]
  · have hvR : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
    let a : ℝ := (q + 1) / 2
    have hvpos : 0 < 2 * (v : ℝ) := by positivity
    have hpow : (1 / (2 * (v : ℝ))) ^ (-a) = (2 * (v : ℝ)) ^ a := by
      rw [one_div, Real.inv_rpow (le_of_lt hvpos), Real.rpow_neg (le_of_lt hvpos)]
      simp
    have hpowmul : (2 * (v : ℝ)) ^ a = 2 ^ a * (v : ℝ) ^ a := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) v.coe_nonneg]
    have hnorm : √(2 * Real.pi * (v : ℝ)) =
        √(2 : ℝ) * √Real.pi * √(v : ℝ) := by
      rw [show (2 * Real.pi * (v : ℝ) : ℝ) = 2 * (Real.pi * (v : ℝ)) by ring,
        Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)),
        Real.sqrt_mul (by positivity : 0 ≤ Real.pi)]
      ring
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
      norm_num
    have hsqrt2inv : ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ =
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      exact (Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)) (1 / 2 : ℝ)).symm
    have h2 : 2 ^ a * (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ =
        2 ^ (q / 2) * (1 / 2 : ℝ) := by
      calc
        2 ^ a * (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ =
            2 ^ a * (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [hsqrt2inv]
        _ = (2 : ℝ) ^ (a + (-1) + (-(1 / 2 : ℝ))) := by
          nth_rewrite 1 [hhalf]
          rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)) a (-1)]
          rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)) (a + -1) (-(1 / 2 : ℝ))]
        _ = (2 : ℝ) ^ (q / 2 + (-1)) := by
          congr 1
          dsimp [a]
          ring
        _ = (2 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)) (q / 2) (-1)]
        _ = 2 ^ (q / 2) * (1 / 2 : ℝ) := by rw [← hhalf]
    have hvpow : (v : ℝ) ^ a * (v : ℝ) ^ (-(1 / 2 : ℝ)) =
        (v : ℝ) ^ (q / 2) := by
      rw [← Real.rpow_add hvR]
      congr 1
      dsimp [a]
      ring
    have hpiPowInv : (Real.pi ^ (1 / 2 : ℝ))⁻¹ =
        Real.pi ^ (-(1 / 2 : ℝ)) :=
      (Real.rpow_neg (le_of_lt Real.pi_pos) (1 / 2 : ℝ)).symm
    have hpiInv : (√Real.pi)⁻¹ = Real.pi ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      exact hpiPowInv
    have hpiDiv (x : ℝ) : x / √Real.pi = x * Real.pi ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, hpiInv]
    have hreal : (√(2 * Real.pi * (v : ℝ)))⁻¹ *
        ((1 / (2 * (v : ℝ))) ^ (-a) * (1 / 2) *
          Real.Gamma a) = gaussAbsMoment q * (v : ℝ) ^ (q / 2) / 2 := by
      have hvInv : ((v : ℝ) ^ (1 / 2 : ℝ))⁻¹ =
          (v : ℝ) ^ (-(1 / 2 : ℝ)) :=
        (Real.rpow_neg (le_of_lt hvR) (1 / 2 : ℝ)).symm
      calc
        (√(2 * Real.pi * (v : ℝ)))⁻¹ *
            ((1 / (2 * (v : ℝ))) ^ (-a) * (1 / 2) * Real.Gamma a) =
            (2 ^ a * (1 / 2) * ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹) *
              ((v : ℝ) ^ a * ((v : ℝ) ^ (1 / 2 : ℝ))⁻¹) *
                ((Real.pi ^ (1 / 2 : ℝ))⁻¹) * Real.Gamma a := by
                  rw [hpow, hpowmul, hnorm, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
                    Real.sqrt_eq_rpow, mul_inv, mul_inv]
                  ring
        _ = gaussAbsMoment q * (v : ℝ) ^ (q / 2) / 2 := by
            rw [h2, hvInv, hpiPowInv, hvpow, gaussAbsMoment]
            rw [hpiDiv]
            dsimp [a]
            ring
    have hI : ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x * x ^ q =
        (√(2 * Real.pi * (v : ℝ)))⁻¹ *
          ((1 / (2 * (v : ℝ))) ^ (-a) * (1 / 2) * Real.Gamma a) := by
      have hGamma : ∫ x in Ioi (0 : ℝ), x ^ q *
          Real.exp (-((2 * (v : ℝ))⁻¹ * x ^ (2 : ℝ))) =
          (1 / (2 * (v : ℝ))) ^ (-a) * (1 / 2) * Real.Gamma a := by
        convert integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := q)
          (b := (2 * (v : ℝ))⁻¹) (by norm_num) (by linarith) (by positivity) using 1
        · congr 1
          funext x
          congr 1
          congr 1
          ring_nf
        · congr 2
          dsimp [a]
          ring_nf
      calc
        ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x * x ^ q =
            (√(2 * Real.pi * (v : ℝ)))⁻¹ *
              ∫ x in Ioi (0 : ℝ), x ^ q *
                Real.exp (-((2 * (v : ℝ))⁻¹ * x ^ (2 : ℝ))) := by
                rw [show (fun x : ℝ => gaussianPDFReal 0 v x * x ^ q) =
                  fun x => (√(2 * Real.pi * (v : ℝ)))⁻¹ *
                    (x ^ q * Real.exp (-((2 * (v : ℝ))⁻¹ * x ^ (2 : ℝ)))) by
                    funext x
                    simp [gaussianPDFReal, div_eq_mul_inv, mul_comm]
                    ring]
                rw [integral_const_mul]
        _ = (√(2 * Real.pi * (v : ℝ)))⁻¹ *
              ((1 / (2 * (v : ℝ))) ^ (-a) * (1 / 2) * Real.Gamma a) := by
                rw [hGamma]
    have hEven : ∫ x, gaussianPDFReal 0 v x * |x| ^ q =
        2 * ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x * x ^ q := by
      rw [show (fun x : ℝ => gaussianPDFReal 0 v x * |x| ^ q) =
        (fun x => gaussianPDFReal 0 v x * x ^ q) ∘ abs by
          funext x
          simp [gaussianPDFReal, sq_abs]]
      change (∫ x, (fun y => gaussianPDFReal 0 v y * y ^ q) |x|) = _
      simpa only [Function.comp_apply] using
        (integral_comp_abs (f := fun x => gaussianPDFReal 0 v x * x ^ q))
    calc
      ∫ x, |x| ^ q ∂gaussianReal 0 v = ∫ x, gaussianPDFReal 0 v x * |x| ^ q := by
        rw [integral_gaussianReal_eq_integral_smul hv]
        simp only [smul_eq_mul]
      _ = 2 * ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x * x ^ q := hEven
      _ = gaussAbsMoment q * (v : ℝ) ^ (q / 2) := by rw [hI, hreal]; ring

private theorem lintegral_enorm_rpow_gaussianReal (v : ℝ≥0) (q : ℝ) (hq : 2 ≤ q) :
    ∫⁻ x, ‖x‖ₑ ^ q ∂gaussianReal 0 v =
      ENNReal.ofReal (gaussAbsMoment q * (v : ℝ) ^ (q / 2)) := by
  have hq0 : 0 ≤ q := by linarith
  have hInt : Integrable (fun x : ℝ => |x| ^ q) (gaussianReal 0 v) := by
    apply integrable_rpow_abs_of_mem_interior_integrableExpSet
    · simp [integrableExpSet_fun_id_gaussianReal]
    · exact hq0
  have hnonneg : 0 ≤ᵐ[gaussianReal 0 v] fun x : ℝ => |x| ^ q :=
    Filter.Eventually.of_forall fun x => by positivity
  calc
    ∫⁻ x, ‖x‖ₑ ^ q ∂gaussianReal 0 v =
        ∫⁻ x, ENNReal.ofReal (|x| ^ q) ∂gaussianReal 0 v := by
          congr 1
          funext x
          rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) hq0]
    _ = ENNReal.ofReal (∫ x, |x| ^ q ∂gaussianReal 0 v) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hInt hnonneg]
    _ = ENNReal.ofReal (gaussAbsMoment q * (v : ℝ) ^ (q / 2)) := by
      rw [integral_abs_rpow_gaussianReal v q hq]

private theorem complex_enorm_sq_nat (z : ℂ) :
    ‖z‖ₑ ^ (2 : ℕ) = ‖z.re‖ₑ ^ (2 : ℕ) + ‖z.im‖ₑ ^ (2 : ℕ) := by
  have hnorm : ‖z‖ ^ (2 : ℕ) = ‖z.re‖ ^ (2 : ℕ) + ‖z.im‖ ^ (2 : ℕ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Real.norm_eq_abs, sq]
  rw [← ofReal_norm z, ← ofReal_norm z.re, ← ofReal_norm z.im]
  rw [← ENNReal.ofReal_pow (norm_nonneg z) 2, ← ENNReal.ofReal_pow (norm_nonneg z.re) 2,
    ← ENNReal.ofReal_pow (norm_nonneg z.im) 2]
  rw [← ENNReal.ofReal_add (sq_nonneg ‖z.re‖) (sq_nonneg ‖z.im‖), hnorm]

private theorem complex_enorm_sq (z : ℂ) :
    ‖z‖ₑ ^ (2 : ℝ) = ‖z.re‖ₑ ^ (2 : ℝ) + ‖z.im‖ₑ ^ (2 : ℝ) := by
  calc
    ‖z‖ₑ ^ (2 : ℝ) = ‖z‖ₑ ^ (2 : ℕ) := ENNReal.rpow_natCast _ _
    _ = ‖z.re‖ₑ ^ (2 : ℕ) + ‖z.im‖ₑ ^ (2 : ℕ) := complex_enorm_sq_nat z
    _ = ‖z.re‖ₑ ^ (2 : ℝ) + ‖z.im‖ₑ ^ (2 : ℝ) := by
      congr 1 <;> exact (ENNReal.rpow_natCast _ _).symm

private theorem complex_enorm_rpow_le (z : ℂ) (q : ℝ) (hq : 2 ≤ q) :
    ‖z‖ₑ ^ q ≤ (2 : ℝ≥0∞) ^ (q / 2 - 1) *
      (‖z.re‖ₑ ^ q + ‖z.im‖ₑ ^ q) := by
  have hp : 1 ≤ q / 2 := by linarith
  have hRe : (‖z.re‖ₑ ^ (2 : ℝ)) ^ (q / 2) = ‖z.re‖ₑ ^ q := by
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  have hIm : (‖z.im‖ₑ ^ (2 : ℝ)) ^ (q / 2) = ‖z.im‖ₑ ^ q := by
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  calc
    ‖z‖ₑ ^ q = (‖z‖ₑ ^ (2 : ℝ)) ^ (q / 2) := by
      calc
        ‖z‖ₑ ^ q = ‖z‖ₑ ^ (2 * (q / 2)) := by congr 1; ring
        _ = (‖z‖ₑ ^ (2 : ℝ)) ^ (q / 2) := by rw [ENNReal.rpow_mul]
    _ = (‖z.re‖ₑ ^ (2 : ℝ) + ‖z.im‖ₑ ^ (2 : ℝ)) ^ (q / 2) := by
      rw [complex_enorm_sq]
    _ ≤ (2 : ℝ≥0∞) ^ (q / 2 - 1) *
          ((‖z.re‖ₑ ^ (2 : ℝ)) ^ (q / 2) + (‖z.im‖ₑ ^ (2 : ℝ)) ^ (q / 2)) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ = (2 : ℝ≥0∞) ^ (q / 2 - 1) * (‖z.re‖ₑ ^ q + ‖z.im‖ₑ ^ q) := by rw [hRe, hIm]

/-- SF2(c): `𝔼γ^{2k} = (2k-1)!! v^k ≤ (2k-1)^k v^k` for `γ ∼ N(0, v)`. -/
theorem integral_pow_even_gaussianReal_le (v : ℝ≥0) (k : ℕ) :
    ∫ x, x ^ (2 * k) ∂gaussianReal 0 v ≤ (2 * (k : ℝ) - 1) ^ k * (v : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [integral_pow_even_gaussianReal_succ]
    push_cast
    have hbase : 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 := by ring
    rw [hbase]
    have hfactor : 0 ≤ (2 * (k : ℝ) + 1) * (v : ℝ) := by positivity
    calc
      (2 * (k : ℝ) + 1) * (v : ℝ) * ∫ x, x ^ (2 * k) ∂gaussianReal 0 v ≤
          (2 * (k : ℝ) + 1) * (v : ℝ) *
            ((2 * (k : ℝ) - 1) ^ k * (v : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih hfactor
      _ ≤ (2 * (k : ℝ) + 1) ^ (k + 1) * (v : ℝ) ^ (k + 1) := by
        by_cases hk : k = 0
        · subst k
          norm_num
        · have hkreal : (1 : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
          have hleft : 0 ≤ 2 * (k : ℝ) - 1 := by linarith
          have hbase : 2 * (k : ℝ) - 1 ≤ 2 * (k : ℝ) + 1 := by linarith
          have hpow : (2 * (k : ℝ) - 1) ^ k ≤ (2 * (k : ℝ) + 1) ^ k := by
            exact pow_le_pow_left₀ hleft hbase k
          have hv : 0 ≤ (v : ℝ) := v.coe_nonneg
          have hmul := mul_le_mul_of_nonneg_right hpow
            (mul_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) + 1)
              (mul_nonneg (pow_nonneg hv k) hv))
          calc
            (2 * (k : ℝ) + 1) * (v : ℝ) *
                ((2 * (k : ℝ) - 1) ^ k * (v : ℝ) ^ k) =
                (2 * (k : ℝ) - 1) ^ k *
                  ((2 * (k : ℝ) + 1) * (v : ℝ) ^ (k + 1)) := by
                    rw [pow_succ]
                    ring
            _ ≤ (2 * (k : ℝ) + 1) ^ k *
                  ((2 * (k : ℝ) + 1) * (v : ℝ) ^ (k + 1)) := hmul
            _ = (2 * (k : ℝ) + 1) ^ (k + 1) * (v : ℝ) ^ (k + 1) := by
                  rw [pow_succ]
                  ring

/-- SF-C: `𝔼|Z|^q ≤ 2^{q/2} c^G_q v^{q/2}` when `Re Z` and `Im Z` are `N(0, v)` and
`q ≥ 2`. -/
theorem lintegral_norm_rpow_le_of_re_im_gaussian (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℂ) (hZ : Measurable Z) (v : ℝ≥0)
    (hre : P.map (fun ω ↦ (Z ω).re) = gaussianReal 0 v)
    (him : P.map (fun ω ↦ (Z ω).im) = gaussianReal 0 v) (q : ℝ) (hq : 2 ≤ q) :
    ∫⁻ ω, ‖Z ω‖ₑ ^ q ∂P ≤
      ENNReal.ofReal (2 ^ (q / 2) * gaussAbsMoment q * (v : ℝ) ^ (q / 2)) := by
  have hq0 : 0 ≤ q := by linarith
  have hf : Measurable (fun x : ℝ => ‖x‖ₑ ^ q) := by fun_prop
  have hRe : ∫⁻ ω, ‖(Z ω).re‖ₑ ^ q ∂P =
      ENNReal.ofReal (gaussAbsMoment q * (v : ℝ) ^ (q / 2)) := by
    calc
      ∫⁻ ω, ‖(Z ω).re‖ₑ ^ q ∂P =
          ∫⁻ x, ‖x‖ₑ ^ q ∂P.map (fun ω ↦ (Z ω).re) :=
            (lintegral_map hf (Complex.continuous_re.measurable.comp hZ)).symm
      _ = ∫⁻ x, ‖x‖ₑ ^ q ∂gaussianReal 0 v := by rw [hre]
      _ = _ := lintegral_enorm_rpow_gaussianReal v q hq
  have hIm : ∫⁻ ω, ‖(Z ω).im‖ₑ ^ q ∂P =
      ENNReal.ofReal (gaussAbsMoment q * (v : ℝ) ^ (q / 2)) := by
    calc
      ∫⁻ ω, ‖(Z ω).im‖ₑ ^ q ∂P =
          ∫⁻ x, ‖x‖ₑ ^ q ∂P.map (fun ω ↦ (Z ω).im) :=
            (lintegral_map hf (Complex.continuous_im.measurable.comp hZ)).symm
      _ = ∫⁻ x, ‖x‖ₑ ^ q ∂gaussianReal 0 v := by rw [him]
      _ = _ := lintegral_enorm_rpow_gaussianReal v q hq
  have hcoef : (2 : ℝ≥0∞) ^ (q / 2 - 1) =
      ENNReal.ofReal ((2 : ℝ) ^ (q / 2 - 1)) := by
    simpa using ENNReal.ofReal_rpow_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))
      (by linarith : 0 ≤ q / 2 - 1)
  have hgauss : 0 ≤ gaussAbsMoment q := by
    unfold gaussAbsMoment
    apply div_nonneg
    · exact mul_nonneg (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) _)
        (Real.Gamma_pos_of_pos (by linarith)).le
    · exact Real.sqrt_nonneg _
  have hM : 0 ≤ gaussAbsMoment q * (v : ℝ) ^ (q / 2) :=
    mul_nonneg hgauss (Real.rpow_nonneg v.coe_nonneg _)
  have hreal : (2 : ℝ) ^ (q / 2 - 1) *
      (gaussAbsMoment q * (v : ℝ) ^ (q / 2) + gaussAbsMoment q * (v : ℝ) ^ (q / 2)) =
      2 ^ (q / 2) * gaussAbsMoment q * (v : ℝ) ^ (q / 2) := by
    have hpow : (2 : ℝ) ^ (q / 2 - 1) * 2 = 2 ^ (q / 2) := by
      calc
        (2 : ℝ) ^ (q / 2 - 1) * 2 = 2 ^ (q / 2 - 1) * 2 ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = 2 ^ ((q / 2 - 1) + 1) := by
          rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        _ = 2 ^ (q / 2) := by
          congr 1
          ring
    rw [show gaussAbsMoment q * (v : ℝ) ^ (q / 2) +
      gaussAbsMoment q * (v : ℝ) ^ (q / 2) =
      2 * (gaussAbsMoment q * (v : ℝ) ^ (q / 2)) by ring]
    rw [← mul_assoc, hpow]
    ring
  calc
    ∫⁻ ω, ‖Z ω‖ₑ ^ q ∂P ≤
        ∫⁻ ω, (2 : ℝ≥0∞) ^ (q / 2 - 1) *
          (‖(Z ω).re‖ₑ ^ q + ‖(Z ω).im‖ₑ ^ q) ∂P := by
            apply lintegral_mono
            intro ω
            exact complex_enorm_rpow_le (Z ω) q hq
    _ = (2 : ℝ≥0∞) ^ (q / 2 - 1) *
          (∫⁻ ω, ‖(Z ω).re‖ₑ ^ q ∂P + ∫⁻ ω, ‖(Z ω).im‖ₑ ^ q ∂P) := by
      rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
    _ = ENNReal.ofReal (2 ^ (q / 2) * gaussAbsMoment q * (v : ℝ) ^ (q / 2)) := by
      rw [hRe, hIm, hcoef,
        ← ENNReal.ofReal_add hM hM, ← ENNReal.ofReal_mul (by positivity :
          0 ≤ (2 : ℝ) ^ (q / 2 - 1))]
      congr 1

private theorem eLpNorm'_centered_gaussian_le (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : ∫ ω, X ω ∂P = 0)
    (s p : ℝ) (hs : 0 ≤ s) (hp : 1 ≤ p) (hsecond : ∫ ω, X ω ^ 2 ∂P ≤ s ^ 2) :
    eLpNorm' X p P ≤ ENNReal.ofReal (Real.sqrt (2 * p) * s) := by
  let k : ℕ := ⌈p / 2⌉₊
  have hk0 : 1 ≤ k := by
    dsimp [k]
    exact Nat.ceil_pos.mpr (by positivity : 0 < p / 2)
  have hp_le : p ≤ 2 * (k : ℝ) := by
    have hk := Nat.le_ceil (p / 2)
    linarith
  have hceil : (k : ℝ) < p / 2 + 1 := by
    dsimp [k]
    exact Nat.ceil_lt_add_one_of_gt_neg_one (by linarith : -1 < p / 2)
  have hfactor : 0 ≤ 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    linarith
  have hfactor_le : 2 * (k : ℝ) - 1 ≤ 2 * p := by linarith
  have hv_nonneg : 0 ≤ Var[X; P] := variance_nonneg _ _
  have hv_le : Var[X; P] ≤ s ^ 2 := by
    rw [variance_of_integral_eq_zero hX.aemeasurable h0]
    exact hsecond
  have hmap : P.map X = gaussianReal 0 (Var[X; P]).toNNReal := by
    rw [hX.map_eq_gaussianReal]
    simp [h0]
  have hpowMap (n : ℕ) :
      ∫ ω, X ω ^ n ∂P = ∫ x, x ^ n ∂gaussianReal 0 (Var[X; P]).toNNReal := by
    rw [← hmap]
    exact (integral_map hX.aemeasurable (continuous_pow n).aestronglyMeasurable).symm
  have hmoment :
      ∫ ω, |X ω| ^ (2 * k) ∂P ≤
        (2 * (k : ℝ) - 1) ^ k * (Var[X; P]) ^ k := by
    calc
      ∫ ω, |X ω| ^ (2 * k) ∂P = ∫ ω, X ω ^ (2 * k) ∂P := by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact pow_abs_two_mul (X ω)
      _ = ∫ x, x ^ (2 * k) ∂gaussianReal 0 (Var[X; P]).toNNReal := hpowMap _
      _ ≤ (2 * (k : ℝ) - 1) ^ k * (Var[X; P]) ^ k := by
        simpa using integral_pow_even_gaussianReal_le (Var[X; P]).toNNReal k
  have hmem : MemLp X ((2 * k : ℕ) : ℝ≥0∞) P := hX.memLp ENNReal.coe_ne_top
  have hInt : Integrable (fun ω => |X ω| ^ (2 * k)) P := by
    simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow'
  have hnonneg : 0 ≤ᵐ[P] fun ω => |X ω| ^ (2 * k) :=
    Filter.Eventually.of_forall fun ω => by positivity
  have hlin :
      ∫⁻ ω, ‖X ω‖ₑ ^ (2 * (k : ℝ)) ∂P ≤
        ENNReal.ofReal ((2 * (k : ℝ) - 1) ^ k * (Var[X; P]) ^ k) := by
    have hcast : 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    have hEq :
        ∫⁻ ω, ‖X ω‖ₑ ^ ((2 * k : ℕ) : ℝ) ∂P =
          ENNReal.ofReal (∫ ω, |X ω| ^ (2 * k) ∂P) := by
      rw [show (fun ω : Ω => ‖X ω‖ₑ ^ ((2 * k : ℕ) : ℝ)) =
        fun ω => ENNReal.ofReal (|X ω| ^ (2 * k)) by
          funext ω
          rw [ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs]
          exact (ENNReal.ofReal_pow (abs_nonneg (X ω)) _).symm]
      exact (ofReal_integral_eq_lintegral_ofReal hInt hnonneg).symm
    rw [hEq]
    apply ENNReal.ofReal_le_ofReal
    convert hmoment using 1
    all_goals norm_cast
  have hroot :
      (ENNReal.ofReal ((2 * (k : ℝ) - 1) ^ k * (Var[X; P]) ^ k)) ^
          (1 / (2 * (k : ℝ))) ≤ ENNReal.ofReal (Real.sqrt (2 * p) * s) := by
    have hvroot : Real.sqrt (Var[X; P]) ≤ s := by
      rw [Real.sqrt_le_iff]
      exact ⟨hs, hv_le⟩
    have hfactorroot : Real.sqrt (2 * (k : ℝ) - 1) ≤ Real.sqrt (2 * p) :=
      Real.sqrt_le_sqrt hfactor_le
    have hreal :
        ((2 * (k : ℝ) - 1) ^ k * (Var[X; P]) ^ k) ^ (1 / (2 * (k : ℝ))) =
          Real.sqrt (2 * (k : ℝ) - 1) * Real.sqrt (Var[X; P]) := by
      have hpow :
          ((2 * (k : ℝ) - 1) ^ k * (Var[X; P]) ^ k) =
            (Real.sqrt (2 * (k : ℝ) - 1) * Real.sqrt (Var[X; P])) ^ (2 * k) := by
        calc
          _ = ((2 * (k : ℝ) - 1) * Var[X; P]) ^ k := by rw [mul_pow]
          _ = ((Real.sqrt (2 * (k : ℝ) - 1) * Real.sqrt (Var[X; P])) ^ 2) ^ k := by
            congr 1
            calc
              (2 * (k : ℝ) - 1) * Var[X; P] =
                  Real.sqrt (2 * (k : ℝ) - 1) ^ 2 * Real.sqrt (Var[X; P]) ^ 2 := by
                    rw [Real.sq_sqrt hfactor, Real.sq_sqrt hv_nonneg]
              _ = (Real.sqrt (2 * (k : ℝ) - 1) * Real.sqrt (Var[X; P])) ^ 2 := by ring
          _ = _ := by rw [pow_mul]
      rw [hpow, ← Real.rpow_natCast]
      push_cast
      rw [← Real.rpow_mul (by positivity) (2 * (k : ℝ)) (1 / (2 * (k : ℝ)))]
      rw [show (2 * (k : ℝ)) * (1 / (2 * (k : ℝ))) = 1 by field_simp]
      simp [Real.rpow_one]
    calc
      (ENNReal.ofReal ((2 * (k : ℝ) - 1) ^ k * (Var[X; P]) ^ k)) ^
          (1 / (2 * (k : ℝ))) =
          ENNReal.ofReal (((2 * (k : ℝ) - 1) ^ k * (Var[X; P]) ^ k) ^
            (1 / (2 * (k : ℝ)))) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      _ = ENNReal.ofReal
          (Real.sqrt (2 * (k : ℝ) - 1) * Real.sqrt (Var[X; P])) := by rw [hreal]
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * p) * s) := by
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_left hvroot (Real.sqrt_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hfactorroot hs)
  have hEvenNorm :
      eLpNorm' X (2 * (k : ℝ)) P ≤
        ENNReal.ofReal (Real.sqrt (2 * p) * s) := by
    rw [eLpNorm'_eq_lintegral_enorm]
    exact (ENNReal.rpow_le_rpow hlin (by positivity)).trans hroot
  have hmono : eLpNorm' X p P ≤ eLpNorm' X (2 * (k : ℝ)) P :=
    eLpNorm'_le_eLpNorm'_of_exponent_le (by linarith : 0 < p) hp_le P
      (hX.aemeasurable.aestronglyMeasurable)
  exact hmono.trans hEvenNorm

private theorem complex_enorm_ofReal (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  congr 1
  simp

/-- Lemma S3.3 (Gaussian maximal inequality):
`‖max_i |Y_i|‖_q ≤ 6σ√(q + log N)`, `N = #ι`. -/
theorem lintegral_iSup_norm_rpow_le {ι : Type*} [Fintype ι] [Nonempty ι] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ι → Ω → ℂ) (hY : ∀ i, Measurable (Y i))
    (hre : ∀ i, HasGaussianLaw (fun ω ↦ (Y i ω).re) P ∧ ∫ ω, (Y i ω).re ∂P = 0)
    (him : ∀ i, HasGaussianLaw (fun ω ↦ (Y i ω).im) P ∧ ∫ ω, (Y i ω).im ∂P = 0)
    (σ : ℝ) (hσ : 0 ≤ σ) (hvar : ∀ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ ω, (⨆ i, ‖Y i ω‖ₑ) ^ q ∂P) ^ (1 / q) ≤
      ENNReal.ofReal (6 * σ * Real.sqrt (q + Real.log (Fintype.card ι))) := by
  let ρ : ℝ := max q (Real.log (Fintype.card ι))
  have hρ1 : 1 ≤ ρ := le_max_of_le_left hq
  have hρq : q ≤ ρ := le_max_left _ _
  have hρN : Real.log (Fintype.card ι) ≤ ρ := le_max_right _ _
  have hρnonneg : 0 ≤ ρ := hρ1.trans' (by norm_num)
  have hlogN : 0 ≤ Real.log (Fintype.card ι) := by
    apply Real.log_nonneg
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty ι›)
  have hNpos : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
  have hNge : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
  have hρsum : ρ ≤ q + Real.log (Fintype.card ι) := by
    dsimp [ρ]
    exact max_le (le_add_of_nonneg_right hlogN)
      (le_add_of_nonneg_left (le_trans (by norm_num : (0 : ℝ) ≤ 1) hq))
  have hCnonneg : 0 ≤ 2 * σ * Real.sqrt ρ := by positivity
  have hrootTwo : 0 ≤ Real.sqrt (2 * ρ) := Real.sqrt_nonneg _
  have hρpos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
  have hYi (i : ι) :
      eLpNorm' (Y i) ρ P ≤ ENNReal.ofReal (2 * σ * Real.sqrt ρ) := by
    let a : ℝ := ∫ ω, (Y i ω).re ^ 2 ∂P
    let b : ℝ := ∫ ω, (Y i ω).im ^ 2 ∂P
    have hReInt : Integrable (fun ω => (Y i ω).re ^ 2) P := by
      simpa [Real.norm_eq_abs, sq_abs] using (hre i).1.memLp_two.integrable_norm_pow'
    have hImInt : Integrable (fun ω => (Y i ω).im ^ 2) P := by
      simpa [Real.norm_eq_abs, sq_abs] using (him i).1.memLp_two.integrable_norm_pow'
    have hnormPoint (ω : Ω) : ‖Y i ω‖ ^ 2 = (Y i ω).re ^ 2 + (Y i ω).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hnormIntegral : ∫ ω, ‖Y i ω‖ ^ 2 ∂P = a + b := by
      calc
        ∫ ω, ‖Y i ω‖ ^ 2 ∂P = ∫ ω, ((Y i ω).re ^ 2 + (Y i ω).im ^ 2) ∂P := by
          apply integral_congr_ae
          filter_upwards [] with ω
          exact hnormPoint ω
        _ = a + b := by
          rw [integral_add hReInt hImInt]
    have ha0 : 0 ≤ a := by
      dsimp [a]
      exact integral_nonneg fun ω => sq_nonneg _
    have hb0 : 0 ≤ b := by
      dsimp [b]
      exact integral_nonneg fun ω => sq_nonneg _
    have hab : a + b ≤ σ ^ 2 := by
      rw [← hnormIntegral]
      exact hvar i
    have ha : a ≤ σ ^ 2 := (le_add_of_nonneg_right hb0).trans hab
    have hb : b ≤ σ ^ 2 := (le_add_of_nonneg_left ha0).trans hab
    have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
    have hsb : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
    have hsqrtSum : Real.sqrt a + Real.sqrt b ≤ Real.sqrt 2 * σ := by
      have hsqA : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha0
      have hsqB : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb0
      have hsqTwo : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ (Real.sqrt 2 * σ) ^ 2 := by
        nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), hsqTwo]
      have htarget : 0 ≤ Real.sqrt 2 * σ := mul_nonneg (Real.sqrt_nonneg _) hσ
      nlinarith
    let R : Ω → ℂ := fun ω => (Y i ω).re
    let I : Ω → ℂ := fun ω => (Y i ω).im * Complex.I
    have hdecomp : Y i = R + I := by
      funext ω
      apply Complex.ext <;> simp [R, I]
    have hRnorm : eLpNorm' R ρ P = eLpNorm' (fun ω => (Y i ω).re) ρ P := by
      apply eLpNorm'_congr_enorm_ae
      filter_upwards [] with ω
      calc
        ‖R ω‖ₑ = ‖((Y i ω).re : ℂ)‖ₑ := rfl
        _ = ‖(Y i ω).re‖ₑ := complex_enorm_ofReal _
    have hnormI : ‖Complex.I‖ₑ = 1 := by
      rw [← ofReal_norm, Complex.norm_I]
      norm_num
    have hInorm : eLpNorm' I ρ P = eLpNorm' (fun ω => (Y i ω).im) ρ P := by
      apply eLpNorm'_congr_enorm_ae
      filter_upwards [] with ω
      calc
        ‖I ω‖ₑ = ‖((Y i ω).im : ℂ) * Complex.I‖ₑ := rfl
        _ = ‖((Y i ω).im : ℂ)‖ₑ * ‖Complex.I‖ₑ := by rw [enorm_mul]
        _ = ‖(Y i ω).im‖ₑ := by rw [complex_enorm_ofReal, hnormI, mul_one]
    have hRmeas : AEStronglyMeasurable R P := by fun_prop
    have hImeas : AEStronglyMeasurable I P := by fun_prop
    have hRbound : eLpNorm' R ρ P ≤ ENNReal.ofReal (Real.sqrt (2 * ρ) * Real.sqrt a) := by
      rw [hRnorm]
      exact eLpNorm'_centered_gaussian_le P (hre i).1 (hre i).2 (Real.sqrt a) ρ hsa hρ1
        (by dsimp [a]; rw [Real.sq_sqrt ha0])
    have hIbound : eLpNorm' I ρ P ≤ ENNReal.ofReal (Real.sqrt (2 * ρ) * Real.sqrt b) := by
      rw [hInorm]
      exact eLpNorm'_centered_gaussian_le P (him i).1 (him i).2 (Real.sqrt b) ρ hsb hρ1
        (by dsimp [b]; rw [Real.sq_sqrt hb0])
    calc
      eLpNorm' (Y i) ρ P = eLpNorm' (R + I) ρ P := by rw [hdecomp]
      _ ≤ eLpNorm' R ρ P + eLpNorm' I ρ P := eLpNorm'_add_le hRmeas hImeas hρ1
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * ρ) * Real.sqrt a) +
          ENNReal.ofReal (Real.sqrt (2 * ρ) * Real.sqrt b) := add_le_add hRbound hIbound
      _ = ENNReal.ofReal
          (Real.sqrt (2 * ρ) * (Real.sqrt a + Real.sqrt b)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
      _ ≤ ENNReal.ofReal (2 * σ * Real.sqrt ρ) := by
            apply ENNReal.ofReal_le_ofReal
            calc
              Real.sqrt (2 * ρ) * (Real.sqrt a + Real.sqrt b) ≤
                  Real.sqrt (2 * ρ) * (Real.sqrt 2 * σ) :=
                    mul_le_mul_of_nonneg_left hsqrtSum hrootTwo
              _ = 2 * σ * Real.sqrt ρ := by
                    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
                    have htwo : Real.sqrt 2 * Real.sqrt 2 = 2 := by
                      calc
                        Real.sqrt 2 * Real.sqrt 2 = Real.sqrt (2 * 2) := by
                          rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
                        _ = Real.sqrt (2 ^ 2) := by norm_num
                        _ = 2 := Real.sqrt_sq (by norm_num)
                    calc
                      (Real.sqrt 2 * Real.sqrt ρ) * (Real.sqrt 2 * σ) =
                          (Real.sqrt 2 * Real.sqrt 2) * (σ * Real.sqrt ρ) := by ring
                      _ = 2 * σ * Real.sqrt ρ := by rw [htwo]; ring
  let U : Ω → ℝ≥0∞ := fun ω => ⨆ i, ‖Y i ω‖ₑ
  have hUmeas : Measurable U := by fun_prop
  have hUm : AEStronglyMeasurable U P := hUmeas.aestronglyMeasurable
  have hmaxMoment :
      ∫⁻ ω, U ω ^ ρ ∂P ≤
        (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (2 * σ * Real.sqrt ρ)) ^ ρ := by
    calc
      ∫⁻ ω, U ω ^ ρ ∂P ≤ ∫⁻ ω, (∑ i : ι, ‖Y i ω‖ₑ ^ ρ) ∂P := by
        apply lintegral_mono
        intro ω
        change (⨆ i, ‖Y i ω‖ₑ) ^ ρ ≤ _
        rw [ENNReal.iSup_rpow_of_pos hρpos]
        apply iSup_le
        intro i
        exact Finset.single_le_sum (s := Finset.univ)
          (f := fun j => ‖Y j ω‖ₑ ^ ρ) (fun j hj => bot_le) (Finset.mem_univ i)
      _ = ∑ i : ι, ∫⁻ ω, ‖Y i ω‖ₑ ^ ρ ∂P := by
        simpa using (lintegral_finsetSum (μ := P) Finset.univ
          (f := fun i ω => ‖Y i ω‖ₑ ^ ρ) (by intro i hi; fun_prop))
      _ ≤ ∑ i : ι, (ENNReal.ofReal (2 * σ * Real.sqrt ρ)) ^ ρ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hρpos]
        exact ENNReal.rpow_le_rpow (hYi i) (by positivity)
      _ = (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (2 * σ * Real.sqrt ρ)) ^ ρ := by
        simp
  have hNpow : (Fintype.card ι : ℝ) ≤ (3 : ℝ) ^ ρ := by
    have hlog3 : 1 ≤ Real.log 3 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num : 0 < (3 : ℝ))]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have hle : Real.log (Fintype.card ι) ≤ ρ := hρN
    have hExp : Real.exp (Real.log (Fintype.card ι)) ≤ Real.exp ρ :=
      Real.exp_le_exp.mpr hle
    have hExp' : Real.exp ρ ≤ Real.exp (ρ * Real.log 3) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hρnonneg (sub_nonneg.mpr hlog3)]
    have hpow : Real.exp (ρ * Real.log 3) = (3 : ℝ) ^ ρ := by
      rw [Real.rpow_def_of_pos (by norm_num : 0 < (3 : ℝ)), mul_comm]
    calc
      (Fintype.card ι : ℝ) = Real.exp (Real.log (Fintype.card ι)) := by
        rw [Real.exp_log hNpos]
      _ ≤ Real.exp ρ := hExp
      _ ≤ Real.exp (ρ * Real.log 3) := hExp'
      _ = (3 : ℝ) ^ ρ := hpow
  have hC : 0 ≤ 2 * σ * Real.sqrt ρ := by positivity
  have h6C : 0 ≤ 6 * σ * Real.sqrt ρ := by positivity
  have hNENN : (Fintype.card ι : ℝ≥0∞) ≤ ENNReal.ofReal (3 : ℝ) ^ ρ := by
    rw [← ENNReal.ofReal_natCast]
    calc
      ENNReal.ofReal (Fintype.card ι : ℝ) ≤ ENNReal.ofReal ((3 : ℝ) ^ ρ) :=
        ENNReal.ofReal_le_ofReal hNpow
      _ = ENNReal.ofReal 3 ^ ρ := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num : 0 ≤ (3 : ℝ)) hρnonneg]
  have hprod :
      (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (2 * σ * Real.sqrt ρ)) ^ ρ ≤
        (ENNReal.ofReal (6 * σ * Real.sqrt ρ)) ^ ρ := by
    calc
      (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (2 * σ * Real.sqrt ρ)) ^ ρ ≤
          ENNReal.ofReal (3 : ℝ) ^ ρ *
            (ENNReal.ofReal (2 * σ * Real.sqrt ρ)) ^ ρ :=
              mul_le_mul_of_nonneg_right hNENN (by positivity)
      _ = ENNReal.ofReal (6 * σ * Real.sqrt ρ) ^ ρ := by
        have hCroot :
            (ENNReal.ofReal (6 * σ * Real.sqrt ρ)) ^ ρ =
              ENNReal.ofReal 3 ^ ρ * (ENNReal.ofReal (2 * σ * Real.sqrt ρ)) ^ ρ := by
          calc
            (ENNReal.ofReal (6 * σ * Real.sqrt ρ)) ^ ρ =
                ENNReal.ofReal ((6 * σ * Real.sqrt ρ) ^ ρ) :=
                  ENNReal.ofReal_rpow_of_nonneg h6C hρnonneg
            _ = ENNReal.ofReal ((3 : ℝ) ^ ρ * (2 * σ * Real.sqrt ρ) ^ ρ) := by
              congr 1
              calc
                (6 * σ * Real.sqrt ρ) ^ ρ =
                    ((3 : ℝ) * (2 * σ * Real.sqrt ρ)) ^ ρ := by congr 1; ring
                _ = (3 : ℝ) ^ ρ * (2 * σ * Real.sqrt ρ) ^ ρ :=
                  Real.mul_rpow (by norm_num) hC
            _ = ENNReal.ofReal 3 ^ ρ * (ENNReal.ofReal (2 * σ * Real.sqrt ρ)) ^ ρ := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num : 0 ≤ (3 : ℝ)) hρnonneg,
                ENNReal.ofReal_rpow_of_nonneg hC hρnonneg,
                ← ENNReal.ofReal_mul (by positivity)]
        exact hCroot.symm
  have hmaxLp : eLpNorm' U ρ P ≤ ENNReal.ofReal (6 * σ * Real.sqrt ρ) := by
    rw [eLpNorm'_eq_lintegral_enorm]
    calc
      (∫⁻ ω, ‖U ω‖ₑ ^ ρ ∂P) ^ (1 / ρ) ≤
          ((Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (2 * σ * Real.sqrt ρ)) ^ ρ) ^
            (1 / ρ) := ENNReal.rpow_le_rpow hmaxMoment (by positivity)
      _ ≤ ((ENNReal.ofReal (6 * σ * Real.sqrt ρ)) ^ ρ) ^ (1 / ρ) :=
            ENNReal.rpow_le_rpow hprod (by positivity)
      _ = ENNReal.ofReal (6 * σ * Real.sqrt ρ) := by
        rw [← ENNReal.rpow_mul]
        rw [show ρ * (1 / ρ) = 1 by field_simp]
        simp
  have hqmono : eLpNorm' U q P ≤ eLpNorm' U ρ P :=
    eLpNorm'_le_eLpNorm'_of_exponent_le (by linarith : 0 < q) hρq P hUm
  have hfinal : 6 * σ * Real.sqrt ρ ≤
      6 * σ * Real.sqrt (q + Real.log (Fintype.card ι)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 6 * σ)
    exact Real.sqrt_le_sqrt hρsum
  calc
    (∫⁻ ω, (⨆ i, ‖Y i ω‖ₑ) ^ q ∂P) ^ (1 / q) = eLpNorm' U q P := by
      rw [eLpNorm'_eq_lintegral_enorm]
      congr 1
    _ ≤ eLpNorm' U ρ P := hqmono
    _ ≤ ENNReal.ofReal (6 * σ * Real.sqrt ρ) := hmaxLp
    _ ≤ ENNReal.ofReal (6 * σ * Real.sqrt (q + Real.log (Fintype.card ι))) :=
      ENNReal.ofReal_le_ofReal hfinal

/-- SF2(a),(d): the law of a centred Gaussian family is determined by its covariances. -/
theorem map_eq_of_isGaussianProcess {ι Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω)
    (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (X : ι → Ω → ℝ)
    (Y : ι → Ω' → ℝ) (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hY0 : ∀ i, ∫ ω, Y i ω ∂P' = 0)
    (hcov : ∀ i j, ∫ ω, X i ω * X j ω ∂P = ∫ ω, Y i ω * Y j ω ∂P') :
    P.map (fun ω i => X i ω) = P'.map (fun ω i => Y i ω) := by
  classical
  let μ : Measure (ι → ℝ) := P.map (fun ω i => X i ω)
  let ν : Measure (ι → ℝ) := P'.map (fun ω i => Y i ω)
  let Q : ∀ I : Finset ι, Measure (I → ℝ) :=
    fun I => P.map (fun ω (i : I) => X i.1 ω)
  have hfinite (I : Finset ι) :
      P.map (fun ω (i : I) => X i.1 ω) = P'.map (fun ω (i : I) => Y i.1 ω) := by
    let Z : I → Ω → ℝ := fun i ω => X i.1 ω
    let W : I → Ω' → ℝ := fun i ω => Y i.1 ω
    have hZ : IsGaussianProcess Z P := hX.comp_right Subtype.val
    have hW : IsGaussianProcess W P' := hY.comp_right Subtype.val
    have hZg : HasGaussianLaw (fun ω (i : I) => Z i ω) P := hX.hasGaussianLaw I
    have hWg : HasGaussianLaw (fun ω (i : I) => W i ω) P' := hY.hasGaussianLaw I
    exact finite_map_eq_of_isGaussianProcess hZ hW hZg hWg
      (fun i => hX0 i.1) (fun i => hY0 i.1) (fun i j => hcov i.1 j.1)
  have hμ : MeasureTheory.IsProjectiveLimit μ Q := by
    intro I
    dsimp [μ, Q]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hν : MeasureTheory.IsProjectiveLimit ν Q := by
    intro I
    dsimp [ν, Q]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rw [show I.restrict ∘ (fun ω i => Y i ω) =
      (fun ω (i : I) => Y i.1 ω) by
        funext ω
        ext i
        rfl]
    exact (hfinite I).symm
  simpa [μ, ν] using hμ.unique hν

end GaussianFamily

end InfiniteVolume
