module

public import InfiniteVolume.Stochastic.HeatSemigroup
public import InfiniteVolume.NLS.Nonlinearity
public import Mathlib.Analysis.InnerProductSpace.NormPow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Norm

/-!
# The nonlinearity of the stochastic heat equation

Lemma S4.1 and Lemma S8.1 of `docs/notes/stochastic-heat-langevin.md` for every real `p > 1`:
`F = nlsNonlin p`, `F(z) = |z|^{p-1} z`, is C¹ with `‖DF(z)‖ ≤ p|z|^{p-1}`; the difference bounds;
monotonicity; the dissipative estimate of Lemma S4.1(e); bounded uniform continuity of `F ∘ G`;
and the potential `|z|^{p+1}/(p+1)` is C² with gradient `F`. For `p ≤ 2`, `F` is only C¹ near 0,
so no proof uses a second derivative of `F`.
-/

public section

namespace InfiniteVolume

open Filter
open Asymptotics
open scoped Topology

private lemma hasFDerivAt_norm_rpow_of_ne (q : ℝ) (z : ℂ) (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ q)
      ((q * ‖z‖ ^ (q - 2) : ℝ) • innerSL ℝ z) z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h := HasStrictFDerivAt.rpow_const (hasStrictFDerivAt_norm_sq z) (p := q / 2)
    (Or.inl (show ‖z‖ ^ 2 ≠ 0 by positivity))
  have hfun : (fun w : ℂ ↦ ‖w‖ ^ q) = fun w ↦ (‖w‖ ^ 2) ^ (q / 2) := by
    funext w
    rw [← Real.rpow_natCast_mul (norm_nonneg w) 2 (q / 2)]
    congr 1
    ring_nf
  have hpow : (‖z‖ ^ 2) ^ (q / 2 - 1) = ‖z‖ ^ (q - 2) := by
    calc
      (‖z‖ ^ 2) ^ (q / 2 - 1) = ‖z‖ ^ ((2 : ℝ) * (q / 2 - 1)) :=
        (Real.rpow_natCast_mul hr.le 2 (q / 2 - 1)).symm
      _ = ‖z‖ ^ (q - 2) := by congr 1; ring_nf
  have hcoef : ((q / 2 * (‖z‖ ^ 2) ^ (q / 2 - 1) : ℝ) •
      (2 • innerSL ℝ z)) = (q * ‖z‖ ^ (q - 2) : ℝ) • innerSL ℝ z := by
    ext w
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hpow]
    ring_nf
  rw [hfun]
  convert h.hasFDerivAt using 1
  exact hcoef.symm

private noncomputable def nlsRadialDeriv (p : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (‖z‖ ^ (p - 1) : ℝ) • ContinuousLinearMap.id ℝ ℂ +
    (((p - 1) * ‖z‖ ^ (p - 3) : ℝ) • innerSL ℝ z).smulRight z

private lemma hasFDerivAt_nlsNonlin_of_ne (p : ℝ) (z : ℂ) (hz : z ≠ 0) :
    HasFDerivAt (nlsNonlin p) (nlsRadialDeriv p z) z := by
  have hpow := hasFDerivAt_norm_rpow_of_ne (p - 1) z hz
  have h := hpow.smul (hasFDerivAt_id z)
  convert h using 1
  · ext x
    simp [nlsNonlin, Complex.real_smul]
  · simp [nlsRadialDeriv, show p - 1 - 2 = p - 3 by ring_nf]

private lemma hasFDerivAt_nlsNonlin_zero (p : ℝ) (hp : 1 < p) :
    HasFDerivAt (nlsNonlin p) (0 : ℂ →L[ℝ] ℂ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hpow : (fun z : ℂ ↦ ‖z‖ ^ p) =o[𝓝 0] fun z ↦ ‖z‖ := by
    have hp' : 0 < p - 1 := by linarith
    have hpne : p ≠ 0 := by linarith
    calc
      (fun z : ℂ ↦ ‖z‖ ^ p) = fun z ↦ ‖z‖ * ‖z‖ ^ (p - 1) := by
        ext z
        rw [← Real.rpow_one_add' (norm_nonneg z) (by linarith : 1 + (p - 1) ≠ 0)]
        congr 1
        ring_nf
      _ =o[𝓝 0] fun z : ℂ ↦ ‖z‖ * 1 := by
        refine (isBigO_refl _ _).mul_isLittleO <|
          (isLittleO_const_iff (by simp : (1 : ℝ) ≠ 0)).mpr ?_
        convert! continuousAt_id.norm.rpow_const (.inr hp'.le) |>.tendsto
        simp [Real.zero_rpow hp'.ne']
      _ = fun z : ℂ ↦ ‖z‖ := by ext z; simp
  have hnorm : (fun z : ℂ ↦ ‖nlsNonlin p z‖) = fun z ↦ ‖z‖ ^ p := by
    funext z
    exact norm_nlsNonlin p hp.le z
  have hF : (fun z : ℂ ↦ ‖nlsNonlin p z‖) =o[𝓝 0] fun z ↦ ‖z‖ := by
    rw [hnorm]
    exact hpow
  convert isLittleO_norm_norm.mp hF using 1
  ext z
  simp [nlsNonlin]

private lemma fderiv_nlsNonlin (p : ℝ) (hp : 1 < p) (z : ℂ) :
    fderiv ℝ (nlsNonlin p) z = nlsRadialDeriv p z := by
  by_cases hz : z = 0
  · subst z
    have h := hasFDerivAt_nlsNonlin_zero p hp
    calc
      fderiv ℝ (nlsNonlin p) 0 = 0 := h.fderiv
      _ = nlsRadialDeriv p 0 := by
        have hinner : innerSL ℝ (0 : ℂ) = 0 := by
          ext y
          simp
        ext w
        simp [nlsRadialDeriv, Real.zero_rpow (by linarith : p - 1 ≠ 0), hinner]
  · exact (hasFDerivAt_nlsNonlin_of_ne p z hz).fderiv

private lemma norm_fderiv_nlsNonlin_le (p : ℝ) (hp : 1 < p) (z : ℂ) :
    ‖fderiv ℝ (nlsNonlin p) z‖ ≤ p * ‖z‖ ^ (p - 1) := by
  by_cases hz : z = 0
  · subst z
    have hzero : fderiv ℝ (nlsNonlin p) 0 = 0 :=
      (hasFDerivAt_nlsNonlin_zero p hp).fderiv
    rw [hzero]
    simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hpow : ‖z‖ ^ (p - 3) * ‖z‖ ^ 2 = ‖z‖ ^ (p - 1) := by
      calc
        ‖z‖ ^ (p - 3) * ‖z‖ ^ 2 = ‖z‖ ^ (p - 3) * ‖z‖ ^ (2 : ℝ) := by simp
        _ = ‖z‖ ^ ((p - 3) + 2) := (Real.rpow_add hr _ _).symm
        _ = ‖z‖ ^ (p - 1) := by congr 1; ring_nf
    rw [fderiv_nlsNonlin p hp z]
    calc
      ‖nlsRadialDeriv p z‖ ≤
          ‖(‖z‖ ^ (p - 1) : ℝ) • ContinuousLinearMap.id ℝ ℂ‖ +
            ‖(((p - 1) * ‖z‖ ^ (p - 3) : ℝ) • innerSL ℝ z).smulRight z‖ :=
        norm_add_le _ _
      _ = ‖z‖ ^ (p - 1) + (p - 1) * ‖z‖ ^ (p - 3) * ‖z‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
          ContinuousLinearMap.norm_id,
          ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg z) _)),
          innerSL_apply_norm]
        ring_nf
      _ = p * ‖z‖ ^ (p - 1) := by
        calc
          ‖z‖ ^ (p - 1) + (p - 1) * ‖z‖ ^ (p - 3) * ‖z‖ ^ 2 =
              ‖z‖ ^ (p - 1) + (p - 1) *
                (‖z‖ ^ (p - 3) * ‖z‖ ^ 2) := by ring_nf
          _ = ‖z‖ ^ (p - 1) + (p - 1) * ‖z‖ ^ (p - 1) := by rw [hpow]
          _ = p * ‖z‖ ^ (p - 1) := by ring_nf

end InfiniteVolume

namespace InfiniteVolume.Stochastic

open Filter
open Metric
open scoped Topology

/-- Lemma S4.1(a) = S8.1(a): `F ∈ C¹` for every real `p > 1`. -/
theorem contDiff_nlsNonlin_of_one_lt (p : ℝ) (hp : 1 < p) :
    ContDiff ℝ 1 (nlsNonlin p) := by
  rw [contDiff_one_iff_fderiv]
  constructor
  · intro z
    by_cases hz : z = 0
    · subst z
      exact (hasFDerivAt_nlsNonlin_zero p hp).differentiableAt
    · exact (hasFDerivAt_nlsNonlin_of_ne p z hz).differentiableAt
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst z
      have h0 : fderiv ℝ (nlsNonlin p) 0 = 0 := by
        exact (hasFDerivAt_nlsNonlin_zero p hp).fderiv
      rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
      have ht : Tendsto (fun x : ℂ ↦ p * ‖x‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt (fun x : ℂ ↦ p * ‖x‖ ^ (p - 1)) 0 := by
          fun_prop (discharger := positivity)
        simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using hc.tendsto
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ ↦ norm_nonneg _) (fun x ↦ norm_fderiv_nlsNonlin_le p hp x)
    · have hr1 : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ (p - 1)) z := by
        exact continuous_norm.continuousAt.rpow_const (.inr (by linarith))
      have hr3 : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ (p - 3)) z := by
        exact continuous_norm.continuousAt.rpow_const
          (.inl (norm_pos_iff.mpr hz).ne')
      have hradial : ContinuousAt (fun w : ℂ ↦ nlsRadialDeriv p w) z := by
        change ContinuousAt
          (fun w : ℂ ↦ (‖w‖ ^ (p - 1) : ℝ) • ContinuousLinearMap.id ℝ ℂ +
            (((p - 1) * ‖w‖ ^ (p - 3) : ℝ) • innerSL ℝ w).smulRight w) z
        have hfirst : ContinuousAt
            (fun w : ℂ ↦ (‖w‖ ^ (p - 1) : ℝ) • ContinuousLinearMap.id ℝ ℂ) z :=
          hr1.smul continuousAt_const
        have hcoef : ContinuousAt
            (fun w : ℂ ↦ ((p - 1) * ‖w‖ ^ (p - 3) : ℝ) • innerSL ℝ w) z := by
          exact (continuousAt_const.mul hr3).smul (by fun_prop)
        have hpair : ContinuousAt
            (fun w : ℂ ↦ (((p - 1) * ‖w‖ ^ (p - 3) : ℝ) • innerSL ℝ w, w)) z :=
          hcoef.prodMk continuousAt_id
        have hsmulRight : Continuous fun q : StrongDual ℝ ℂ × ℂ ↦
            (ContinuousLinearMap.smulRightL ℝ ℂ ℂ q.1) q.2 := by
          fun_prop
        have hsecond : ContinuousAt
            (fun w : ℂ ↦
              (((p - 1) * ‖w‖ ^ (p - 3) : ℝ) • innerSL ℝ w).smulRight w)
            z := by
          change ContinuousAt
            (fun w : ℂ ↦
              (ContinuousLinearMap.smulRightL ℝ ℂ ℂ
                (((p - 1) * ‖w‖ ^ (p - 3) : ℝ) • innerSL ℝ w))
                w) z
          have hg : ContinuousAt
              (fun q : StrongDual ℝ ℂ × ℂ ↦
                (ContinuousLinearMap.smulRightL ℝ ℂ ℂ q.1) q.2)
              (((p - 1) * ‖z‖ ^ (p - 3) : ℝ) • innerSL ℝ z, z) :=
            hsmulRight.continuousAt
          exact ContinuousAt.comp (f := fun w : ℂ ↦
            (((p - 1) * ‖w‖ ^ (p - 3) : ℝ) • innerSL ℝ w, w))
            (g := fun q : StrongDual ℝ ℂ × ℂ ↦
              (ContinuousLinearMap.smulRightL ℝ ℂ ℂ q.1) q.2) hg hpair
        exact hfirst.add hsecond
      have heq : (fderiv ℝ (nlsNonlin p)) = nlsRadialDeriv p := by
        funext w
        exact fderiv_nlsNonlin p hp w
      rw [heq]
      exact hradial

/-- Lemma S4.1(a): `‖DF(z)‖ ≤ p|z|^{p-1}`. -/
theorem norm_fderiv_nlsNonlin_le_of_one_lt (p : ℝ) (hp : 1 < p) (z : ℂ) :
    ‖fderiv ℝ (nlsNonlin p) z‖ ≤ p * ‖z‖ ^ (p - 1) :=
  norm_fderiv_nlsNonlin_le p hp z

private lemma nls_rpow_add_le (p a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 ≤ p) : a ^ p + b ^ p ≤ (a + b) ^ p := by
  have hp0 : 0 ≤ p - 1 := by linarith
  have hpowA : a ^ (p - 1) * a = a ^ p := by
    calc
      a ^ (p - 1) * a = a ^ (p - 1) * a ^ (1 : ℝ) := by simp
      _ = a ^ ((p - 1) + 1) :=
        (Real.rpow_add_of_nonneg ha hp0 (by norm_num : 0 ≤ (1 : ℝ))).symm
      _ = a ^ p := by congr 1; ring_nf
  have hpowB : b ^ (p - 1) * b = b ^ p := by
    calc
      b ^ (p - 1) * b = b ^ (p - 1) * b ^ (1 : ℝ) := by simp
      _ = b ^ ((p - 1) + 1) :=
        (Real.rpow_add_of_nonneg hb hp0 (by norm_num : 0 ≤ (1 : ℝ))).symm
      _ = b ^ p := by congr 1; ring_nf
  have hmonoA : a ^ (p - 1) ≤ (a + b) ^ (p - 1) :=
    Real.rpow_le_rpow ha (le_add_of_nonneg_right hb) hp0
  have hmonoB : b ^ (p - 1) ≤ (a + b) ^ (p - 1) :=
    Real.rpow_le_rpow hb (le_add_of_nonneg_left ha) hp0
  have hpowSum : (a + b) ^ (p - 1) * (a + b) = (a + b) ^ p := by
    calc
      (a + b) ^ (p - 1) * (a + b) =
          (a + b) ^ (p - 1) * (a + b) ^ (1 : ℝ) := by simp
      _ = (a + b) ^ ((p - 1) + 1) :=
        (Real.rpow_add_of_nonneg (add_nonneg ha hb) hp0
          (by norm_num : 0 ≤ (1 : ℝ))).symm
      _ = (a + b) ^ p := by congr 1; ring_nf
  calc
    a ^ p + b ^ p = a ^ (p - 1) * a + b ^ (p - 1) * b := by rw [hpowA, hpowB]
    _ ≤ (a + b) ^ (p - 1) * a + (a + b) ^ (p - 1) * b := by
      gcongr
    _ = (a + b) ^ (p - 1) * (a + b) := by ring_nf
    _ = (a + b) ^ p := hpowSum

/-- Lemma S4.1(b) = S8.1(b):
`|F(a) - F(b)| ≤ p max(|a|, |b|)^{p-1}|a-b|`. -/
theorem norm_nlsNonlin_sub_le_max (p : ℝ) (hp : 1 < p) (a b : ℂ) :
    ‖nlsNonlin p a - nlsNonlin p b‖ ≤ p * max ‖a‖ ‖b‖ ^ (p - 1) * ‖a - b‖ := by
  let B : ℝ := max ‖a‖ ‖b‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have haB : a ∈ Metric.closedBall (0 : ℂ) B := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    change ‖a‖ ≤ max ‖a‖ ‖b‖
    exact le_max_left _ _
  have hbB : b ∈ Metric.closedBall (0 : ℂ) B := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    change ‖b‖ ≤ max ‖a‖ ‖b‖
    exact le_max_right _ _
  have hdiff (z : ℂ) (_hz : z ∈ Metric.closedBall (0 : ℂ) B) :
      DifferentiableAt ℝ (nlsNonlin p) z :=
    (contDiff_nlsNonlin_of_one_lt p hp).differentiable one_ne_zero z
  have hbound (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) B) :
      ‖fderiv ℝ (nlsNonlin p) z‖ ≤ p * B ^ (p - 1) := by
    have hzB : ‖z‖ ≤ B := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    exact (norm_fderiv_nlsNonlin_le p hp z).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg z) hzB (by linarith)) (by linarith))
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (convex_closedBall (0 : ℂ) B) hbB haB
  simpa [B, dist_eq_norm] using hmv

/-- Lemma S4.1(c): `|F(a) - F(b)| ≤ |a|^p + |b|^p ≤ (|a| + |b|)^p`. -/
theorem norm_nlsNonlin_sub_le_add_rpow (p : ℝ) (hp : 1 < p) (a b : ℂ) :
    ‖nlsNonlin p a - nlsNonlin p b‖ ≤ (‖a‖ + ‖b‖) ^ p := by
  calc
    ‖nlsNonlin p a - nlsNonlin p b‖ ≤
        ‖nlsNonlin p a‖ + ‖nlsNonlin p b‖ := norm_sub_le _ _
    _ = ‖a‖ ^ p + ‖b‖ ^ p := by
      rw [norm_nlsNonlin p hp.le a, norm_nlsNonlin p hp.le b]
    _ ≤ (‖a‖ + ‖b‖) ^ p :=
      nls_rpow_add_le p ‖a‖ ‖b‖ (norm_nonneg _) (norm_nonneg _) hp.le

private lemma nls_rpow_mul_self (x p : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p) :
    x ^ p * x = x ^ (p + 1) := by
  calc
    x ^ p * x = x ^ p * x ^ (1 : ℝ) := by simp
    _ = x ^ (p + 1) := (Real.rpow_add_of_nonneg hx hp (by norm_num)).symm

private lemma nls_diag_re (p : ℝ) (hp : 1 < p) (z : ℂ) :
    (nlsNonlin p z * starRingEnd ℂ z).re = ‖z‖ ^ (p + 1) := by
  have hconj : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simpa using Complex.conj_mul' z
  have hcomplex : nlsNonlin p z * starRingEnd ℂ z =
      (((‖z‖ ^ (p - 1) * ‖z‖ ^ 2 : ℝ) : ℂ)) := by
    rw [nlsNonlin]
    calc
      ((‖z‖ ^ (p - 1) : ℝ) : ℂ) * z * starRingEnd ℂ z =
          ((‖z‖ ^ (p - 1) : ℝ) : ℂ) * (starRingEnd ℂ z * z) := by ring_nf
      _ = ((‖z‖ ^ (p - 1) : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]
      _ = ((‖z‖ ^ (p - 1) * ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring_nf
  have hpow : ‖z‖ ^ (p - 1) * ‖z‖ ^ 2 = ‖z‖ ^ (p + 1) := by
    calc
      ‖z‖ ^ (p - 1) * ‖z‖ ^ 2 =
          ‖z‖ ^ (p - 1) * ‖z‖ ^ (2 : ℝ) := by simp
      _ = ‖z‖ ^ ((p - 1) + 2) :=
        (Real.rpow_add_of_nonneg (norm_nonneg z) (by linarith) (by norm_num)).symm
      _ = ‖z‖ ^ (p + 1) := by congr 1; ring_nf
  rw [hcomplex, Complex.ofReal_re, hpow]

/-- Lemma S4.1(d) = S8.1(c) (monotonicity, Deviation 20): `Re((F(a) - F(b)) conj(a - b)) ≥
(|a|^p - |b|^p)(|a| - |b|) ≥ 0`. -/
theorem nlsNonlin_monotone (p : ℝ) (hp : 1 < p) (a b : ℂ) :
    (‖a‖ ^ p - ‖b‖ ^ p) * (‖a‖ - ‖b‖) ≤
        ((nlsNonlin p a - nlsNonlin p b) * starRingEnd ℂ (a - b)).re ∧
      0 ≤ (‖a‖ ^ p - ‖b‖ ^ p) * (‖a‖ - ‖b‖) := by
  let r := ‖a‖
  let s := ‖b‖
  have hp0 : 0 ≤ p := by linarith
  have hcrossA : (nlsNonlin p a * starRingEnd ℂ b).re ≤ r ^ p * s := by
    calc
      (nlsNonlin p a * starRingEnd ℂ b).re ≤
          ‖nlsNonlin p a * starRingEnd ℂ b‖ := Complex.re_le_norm _
      _ = ‖nlsNonlin p a‖ * ‖b‖ := by rw [norm_mul, Complex.norm_conj]
      _ = r ^ p * s := by simp [r, s, norm_nlsNonlin p hp.le a]
  have hcrossB : (nlsNonlin p b * starRingEnd ℂ a).re ≤ s ^ p * r := by
    calc
      (nlsNonlin p b * starRingEnd ℂ a).re ≤
          ‖nlsNonlin p b * starRingEnd ℂ a‖ := Complex.re_le_norm _
      _ = ‖nlsNonlin p b‖ * ‖a‖ := by rw [norm_mul, Complex.norm_conj]
      _ = s ^ p * r := by simp [r, s, norm_nlsNonlin p hp.le b]
  have hreal : ((nlsNonlin p a - nlsNonlin p b) * starRingEnd ℂ (a - b)).re =
      r ^ (p + 1) + s ^ (p + 1) -
        (nlsNonlin p a * starRingEnd ℂ b).re -
        (nlsNonlin p b * starRingEnd ℂ a).re := by
    have hexp : (nlsNonlin p a - nlsNonlin p b) * starRingEnd ℂ (a - b) =
        nlsNonlin p a * starRingEnd ℂ a + nlsNonlin p b * starRingEnd ℂ b -
          nlsNonlin p a * starRingEnd ℂ b - nlsNonlin p b * starRingEnd ℂ a := by
      rw [map_sub]
      ring_nf
    rw [hexp]
    simp only [Complex.add_re, Complex.sub_re, nls_diag_re p hp a,
      nls_diag_re p hp b, r, s]
  have hpowa : r ^ p * r = r ^ (p + 1) := nls_rpow_mul_self r p (norm_nonneg a) hp0
  have hpowb : s ^ p * s = s ^ (p + 1) := nls_rpow_mul_self s p (norm_nonneg b) hp0
  have hnonneg : 0 ≤ (r ^ p - s ^ p) * (r - s) := by
    rcases le_total r s with hrs | hsr
    · have hpow : r ^ p ≤ s ^ p := Real.rpow_le_rpow (norm_nonneg a) hrs hp0
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hpow) (sub_nonpos.mpr hrs)
    · have hpow : s ^ p ≤ r ^ p := Real.rpow_le_rpow (norm_nonneg b) hsr hp0
      exact mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hsr)
  constructor
  · rw [hreal]
    nlinarith [hcrossA, hcrossB, hpowa, hpowb]
  · simpa [r, s] using hnonneg

private lemma nls_young_bound (p w z : ℝ) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hp : 1 < p) : 2 * z * w ^ p ≤ w ^ (p + 1) + 2 ^ p * z ^ (p + 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p + 1 := by linarith
  let q : ℝ := (p + 1) / p
  have hq : q.HolderConjugate (p + 1) := by
    rw [Real.holderConjugate_iff]
    constructor
    · dsimp [q]
      apply (lt_div_iff₀ hp0).2
      linarith
    · dsimp [q]
      field_simp
  have hya := Real.young_inequality_of_nonneg (Real.rpow_nonneg hw p)
    (by positivity : 0 ≤ 2 * z) hq
  have hpowW : (w ^ p) ^ q = w ^ (p + 1) := by
    calc
      (w ^ p) ^ q = w ^ (p * q) := (Real.rpow_mul hw p q).symm
      _ = w ^ (p + 1) := by congr 1; dsimp [q]; field_simp
  have hpowZ : (2 * z) ^ (p + 1) = 2 ^ (p + 1) * z ^ (p + 1) :=
    Real.mul_rpow (by norm_num) hz
  have hfirst : w ^ (p + 1) / q = p / (p + 1) * w ^ (p + 1) := by
    dsimp [q]
    field_simp
  have hsecond : (2 * z) ^ (p + 1) / (p + 1) =
      (2 ^ (p + 1) / (p + 1)) * z ^ (p + 1) := by rw [hpowZ]; ring_nf
  have hYoung' : 2 * z * w ^ p ≤
      p / (p + 1) * w ^ (p + 1) +
        (2 ^ (p + 1) / (p + 1)) * z ^ (p + 1) := by
    calc
      2 * z * w ^ p = w ^ p * (2 * z) := by ring_nf
      _ ≤ (w ^ p) ^ q / q + (2 * z) ^ (p + 1) / (p + 1) := hya
      _ = _ := by rw [hpowW, hfirst, hsecond]
  have hcoeffW : p / (p + 1) ≤ 1 := by
    rw [div_le_iff₀ hp1]
    linarith
  have hcoeffZ : 2 ^ (p + 1) / (p + 1) ≤ 2 ^ p := by
    have hpow2 : (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ p * 2 := by
      rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ)) p (1 : ℝ)]
      rw [Real.rpow_one]
    have hratio : 2 / (p + 1) ≤ 1 := by
      rw [div_le_one hp1]
      linarith
    rw [hpow2]
    calc
      2 ^ p * 2 / (p + 1) = 2 ^ p * (2 / (p + 1)) := by ring_nf
      _ ≤ 2 ^ p * 1 := mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg (by norm_num) p)
      _ = 2 ^ p := by ring_nf
  calc
    2 * z * w ^ p ≤
        p / (p + 1) * w ^ (p + 1) +
          (2 ^ (p + 1) / (p + 1)) * z ^ (p + 1) := hYoung'
    _ ≤ w ^ (p + 1) + 2 ^ p * z ^ (p + 1) := by
      calc
        _ ≤ 1 * w ^ (p + 1) + 2 ^ p * z ^ (p + 1) := add_le_add
          (mul_le_mul_of_nonneg_right hcoeffW (Real.rpow_nonneg hw _))
          (mul_le_mul_of_nonneg_right hcoeffZ (Real.rpow_nonneg hz _))
        _ = _ := by ring_nf

private lemma nls_rpow_add_bound (q a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 1 ≤ q) : (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  rcases convexOn_rpow hq with ⟨_, hconv⟩
  have hmid := hconv ha hb (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hmid' : ((a + b) / 2) ^ q ≤ (a ^ q + b ^ q) / 2 := by
    convert hmid using 1 <;> simp [smul_eq_mul] <;> ring_nf
  have hdiv : ((a + b) / 2) ^ q = (a + b) ^ q / 2 ^ q :=
    Real.div_rpow (add_nonneg ha hb) (by norm_num) q
  have hcoeff : (2 : ℝ) ^ q / (2 : ℝ) = (2 : ℝ) ^ (q - 1) := by
    calc
      (2 : ℝ) ^ q / (2 : ℝ) = (2 : ℝ) ^ q / (2 : ℝ) ^ (1 : ℝ) := by simp
      _ = (2 : ℝ) ^ (q - 1) := (Real.rpow_sub (by norm_num) q 1).symm
  have hpos : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  calc
    (a + b) ^ q = ((a + b) ^ q / (2 : ℝ) ^ q) * (2 : ℝ) ^ q := by field_simp
    _ ≤ ((a ^ q + b ^ q) / 2) * (2 : ℝ) ^ q := by
      rw [← hdiv]
      exact mul_le_mul_of_nonneg_right hmid' (le_of_lt hpos)
    _ = 2 ^ (q - 1) * (a ^ q + b ^ q) := by rw [← hcoeff]; ring_nf

/-- Lemma S4.1(e) (dissipativity):
`-2 Re(v̄ F(v + z)) ≤ -2^{-p}|v|^{p+1} + 2^{p+1}|z|^{p+1}`. -/
theorem nlsNonlin_dissipative (p : ℝ) (hp : 1 < p) (v z : ℂ) :
    -2 * (starRingEnd ℂ v * nlsNonlin p (v + z)).re ≤
      -(2 : ℝ) ^ (-p) * ‖v‖ ^ (p + 1) + 2 ^ (p + 1) * ‖z‖ ^ (p + 1) := by
  let w := v + z
  let W := ‖w‖
  let Z := ‖z‖
  let V := ‖v‖
  have hW : 0 ≤ W := norm_nonneg _
  have hZ : 0 ≤ Z := norm_nonneg _
  have hV : 0 ≤ V := norm_nonneg _
  have hdiag : (starRingEnd ℂ w * nlsNonlin p w).re = W ^ (p + 1) := by
    rw [mul_comm]
    exact nls_diag_re p hp w
  have hcross : (starRingEnd ℂ z * nlsNonlin p w).re ≤ Z * W ^ p := by
    calc
      (starRingEnd ℂ z * nlsNonlin p w).re ≤
          ‖starRingEnd ℂ z * nlsNonlin p w‖ := Complex.re_le_norm _
      _ = Z * W ^ p := by
        rw [norm_mul, Complex.norm_conj, norm_nlsNonlin p hp.le w]
  have hsplit : (starRingEnd ℂ v * nlsNonlin p w).re =
      W ^ (p + 1) - (starRingEnd ℂ z * nlsNonlin p w).re := by
    have hv : starRingEnd ℂ v = starRingEnd ℂ w - starRingEnd ℂ z := by
      dsimp [w]
      rw [map_add]
      ring_nf
    rw [hv, sub_mul, Complex.sub_re, hdiag]
  have hbase : -2 * (starRingEnd ℂ v * nlsNonlin p w).re ≤
      -W ^ (p + 1) + 2 ^ p * Z ^ (p + 1) := by
    have hY := nls_young_bound p W Z hW hZ hp
    rw [hsplit]
    nlinarith [hcross, hY]
  have htri : V ≤ W + Z := by
    dsimp [V, W, Z, w]
    calc
      ‖v‖ = ‖(v + z) - z‖ := by congr 1; ring_nf
      _ ≤ ‖v + z‖ + ‖z‖ := norm_sub_le _ _
  have hpowV : V ^ (p + 1) ≤ 2 ^ p * (W ^ (p + 1) + Z ^ (p + 1)) := by
    calc
      V ^ (p + 1) ≤ (W + Z) ^ (p + 1) :=
        Real.rpow_le_rpow hV htri (by linarith)
      _ ≤ 2 ^ p * (W ^ (p + 1) + Z ^ (p + 1)) := by
        simpa [show (p + 1) - 1 = p by ring_nf] using
          nls_rpow_add_bound (p + 1) W Z hW hZ (by linarith)
  have hpC : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hfrac : V ^ (p + 1) / (2 ^ p) ≤ W ^ (p + 1) + Z ^ (p + 1) := by
    apply (div_le_iff₀ hpC).2
    nlinarith [hpowV]
  have hinv : (2 : ℝ) ^ (-p) = (2 ^ p)⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
  have hfrac' : (2 : ℝ) ^ (-p) * V ^ (p + 1) ≤ W ^ (p + 1) + Z ^ (p + 1) := by
    calc
      (2 : ℝ) ^ (-p) * V ^ (p + 1) = V ^ (p + 1) * (2 ^ p)⁻¹ := by
        rw [hinv]
        ring_nf
      _ = V ^ (p + 1) / (2 ^ p) := (div_eq_mul_inv _ _).symm
      _ ≤ W ^ (p + 1) + Z ^ (p + 1) := hfrac
  have hcoercive : -W ^ (p + 1) ≤ -(2 : ℝ) ^ (-p) * V ^ (p + 1) + Z ^ (p + 1) := by
    nlinarith [hfrac']
  have hcoeff : 1 + (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (p + 1) := by
    have hpow2 : (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ p * 2 := by
      rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ)) p (1 : ℝ)]
      rw [Real.rpow_one]
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ p :=
      Real.one_le_rpow (by norm_num) (by linarith)
    rw [hpow2]
    nlinarith [hge]
  have hZpow : 0 ≤ Z ^ (p + 1) := Real.rpow_nonneg hZ _
  calc
    -2 * (starRingEnd ℂ v * nlsNonlin p (v + z)).re =
        -2 * (starRingEnd ℂ v * nlsNonlin p w).re := by rfl
    _ ≤ -W ^ (p + 1) + 2 ^ p * Z ^ (p + 1) := hbase
    _ ≤ -(2 : ℝ) ^ (-p) * V ^ (p + 1) + 2 ^ (p + 1) * Z ^ (p + 1) := by
      nlinarith [hcoercive, hcoeff, hZpow]

/-- Lemma S4.1(f): `F ∘ f ∈ X` and `F ∘ G ∈ C([0, T]; X)`. -/
theorem isBUCOn_nlsNonlin_comp (p T : ℝ) (hp : 1 < p) (G : ℝ → ℝ → ℂ)
    (hG : IsBUCOn T G) : IsBUCOn T (fun t x ↦ nlsNonlin p (G t x)) := by
  rcases hG.1 with ⟨C, hC⟩
  let B : ℝ := max C 0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmap : Set.MapsTo (fun q : ℝ × ℝ ↦ G q.1 q.2)
      (Set.Icc 0 T ×ˢ Set.univ) (Metric.closedBall (0 : ℂ) B) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (hC t ht x).trans (le_max_left C 0)
  have hFcont : Continuous (nlsNonlin p) :=
    (contDiff_nlsNonlin_of_one_lt p hp).continuous
  have hFuc : UniformContinuousOn (nlsNonlin p) (Metric.closedBall (0 : ℂ) B) :=
    (isCompact_closedBall (0 : ℂ) B).uniformContinuousOn_of_continuous
      hFcont.continuousOn
  refine ⟨⟨B ^ p, ?_⟩, ?_⟩
  · intro t ht x
    rw [norm_nlsNonlin p hp.le]
    exact Real.rpow_le_rpow (norm_nonneg _) ((hC t ht x).trans (le_max_left C 0))
      (by linarith)
  · change UniformContinuousOn
      (fun q : ℝ × ℝ ↦ nlsNonlin p (G q.1 q.2)) (Set.Icc 0 T ×ˢ Set.univ)
    exact hFuc.comp hG.2 hmap

/-- Lemma S8.1(d): `V_p(z) = |z|^{p+1}/(p+1)` is `C²` with `∇V_p = F`. -/
theorem contDiff_potential (p : ℝ) (hp : 1 < p) :
    ContDiff ℝ 2 (fun z : ℂ ↦ ‖z‖ ^ (p + 1) / (p + 1)) ∧
      ∀ z h : ℂ, fderiv ℝ (fun z : ℂ ↦ ‖z‖ ^ (p + 1) / (p + 1)) z h =
        (starRingEnd ℂ (nlsNonlin p z) * h).re := by
  let V : ℂ → ℝ := fun z ↦ ‖z‖ ^ (p + 1) / (p + 1)
  have hpq : 1 < p + 1 := by linarith
  have hderiv (z : ℂ) : fderiv ℝ V z = innerSL ℝ (nlsNonlin p z) := by
    have h := hasFDerivAt_norm_rpow z hpq
    have hs := h.const_smul ((p + 1)⁻¹)
    have hfun : V = fun w ↦ (p + 1)⁻¹ • ‖w‖ ^ (p + 1) := by
      funext w
      dsimp [V]
      simp [div_eq_mul_inv, mul_comm]
    rw [hfun]
    change fderiv ℝ ((p + 1)⁻¹ • fun w : ℂ ↦ ‖w‖ ^ (p + 1)) z = _
    rw [hs.fderiv]
    have hq : p + 1 ≠ 0 := by linarith
    ext w
    simp only [smul_apply, innerSL_apply_apply, nlsNonlin]
    have hpow : p + 1 - 2 = p - 1 := by ring_nf
    rw [hpow]
    rw [← Complex.real_smul, real_inner_smul_left]
    simp only [smul_eq_mul]
    field_simp [hq]
  have hdiff : Differentiable ℝ V := by
    intro z
    have h := (hasFDerivAt_norm_rpow z hpq).const_smul ((p + 1)⁻¹)
    rw [show V = fun w ↦ (p + 1)⁻¹ • ‖w‖ ^ (p + 1) by
      funext w
      dsimp [V]
      simp [div_eq_mul_inv, mul_comm]]
    exact h.differentiableAt
  have hdfcont : ContDiff ℝ 1 (fderiv ℝ V) := by
    have heq : fderiv ℝ V = fun z ↦ innerSL ℝ (nlsNonlin p z) := by
      funext z
      exact hderiv z
    rw [heq]
    exact (innerSL ℝ).contDiff.comp (contDiff_nlsNonlin_of_one_lt p hp)
  refine ⟨?_, ?_⟩
  · have hC2 :=
      (contDiff_succ_iff_fderiv (f := V) (n := 1)).2 ⟨hdiff, by simp, hdfcont⟩
    convert hC2 using 1
    norm_num [V]
  · intro z h
    change (fderiv ℝ V z) h = _
    rw [hderiv]
    simp [innerSL_apply_apply]
    ring_nf

end InfiniteVolume.Stochastic
