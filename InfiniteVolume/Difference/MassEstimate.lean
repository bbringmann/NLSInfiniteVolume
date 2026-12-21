module

public import InfiniteVolume.LittlewoodPaley.Weighted
public import InfiniteVolume.Difference.GoodEvent
public import InfiniteVolume.Difference.MassDerivative
public import InfiniteVolume.Difference.MassHigh
public import InfiniteVolume.LittlewoodPaley.PRWeight

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weighted-mass estimates for the difference equation

The Case 2a estimate, differential inequality, and two-sided Gronwall consequence in
`difference:prop-main`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private lemma mass_jp_one_le (x : ℝ) : 1 ≤ jp x := by
  have hsquare : jp x ^ 2 = 1 + x ^ 2 := by
    unfold jp
    rw [Real.sq_sqrt]
    positivity
  have hnonneg : 0 ≤ jp x := by
    unfold jp
    positivity
  nlinarith

private lemma mass_jp_pos (x : ℝ) : 0 < jp x :=
  lt_of_lt_of_le zero_lt_one (mass_jp_one_le x)

private lemma mass_abs_conj_mul_im_le (z w : ℂ) :
    |(starRingEnd ℂ z * w).im| ≤ ‖z‖ * ‖w‖ := by
  simpa only [norm_mul, Complex.norm_conj] using
    Complex.abs_im_le_norm (starRingEnd ℂ z * w)

private lemma mass_jp_le_one_add_abs (x : ℝ) : jp x ≤ 1 + |x| := by
  unfold jp
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [sq_abs x, abs_nonneg x]

private lemma mass_log_ge_one (S x : ℝ) (hS : 10 ≤ S) :
    1 ≤ Real.log (S + jp x) := by
  have harg : Real.exp 1 ≤ S + jp x := by
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
    nlinarith [mass_jp_one_le x]
  calc
    1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
    _ ≤ Real.log (S + jp x) := Real.log_le_log (Real.exp_pos _) harg

private lemma mass_log_on_core (S R x : ℝ) (hS : 10 ≤ S) (hR : 0 ≤ R)
    (hRS : R ≤ S) (hx : x ∈ Set.Icc (-R ^ 2) (R ^ 2)) :
    Real.log (S + jp x) ≤ 3 * Real.log S := by
  have hSpos : 0 < S := by linarith
  have hlogS : 1 ≤ Real.log S := by
    have hexp : Real.exp 1 ≤ S := by
      have h := Real.exp_one_lt_three
      linarith
    calc
      1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ Real.log S := Real.log_le_log (Real.exp_pos _) hexp
  have hbound : |x| ≤ R ^ 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have harg : S + jp x ≤ 2 * S ^ 2 := by
    have hjp := mass_jp_le_one_add_abs x
    nlinarith
  have hlog₂ : Real.log 2 ≤ Real.log S :=
    Real.log_le_log (by norm_num) (by linarith)
  have hjppos : 0 < jp x := by unfold jp; positivity
  have hleftpos : 0 < S + jp x := add_pos hSpos hjppos
  calc
    Real.log (S + jp x) ≤ Real.log (2 * S ^ 2) :=
      Real.log_le_log hleftpos harg
    _ = Real.log 2 + 2 * Real.log S := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 (ne_of_gt hSpos)), Real.log_pow]
      norm_num
    _ ≤ 3 * Real.log S := by linarith

private lemma mass_log_scale (S R : ℝ) (hS : 10 ≤ S) (hR : 0 ≤ R)
    (hRS : R ≤ S) : Real.log (S + R) ≤ 2 * Real.log S := by
  have hSpos : 0 < S := by linarith
  have hlogS : 1 ≤ Real.log S := by
    have hexp : Real.exp 1 ≤ S := by
      have h := Real.exp_one_lt_three
      linarith
    calc
      1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ Real.log S := Real.log_le_log (Real.exp_pos _) hexp
  have harg : S + R ≤ 2 * S := by linarith
  have hlog₂ : Real.log 2 ≤ Real.log S :=
    Real.log_le_log (by norm_num) (by linarith)
  calc
    Real.log (S + R) ≤ Real.log (2 * S) := Real.log_le_log (by positivity) harg
    _ = Real.log 2 + Real.log S := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hSpos)]
    _ ≤ 2 * Real.log S := by linarith

private lemma mass_exp_tail (R : ℝ) (hR : 10 ≤ R) :
    Real.exp (-R / 4) ≤ (Nat.factorial 10 : ℝ) * 8 ^ 10 * R ^ (-10 : ℝ) := by
  have hRpos : 0 < R := by linarith
  let x := R / 8
  have hx : 0 < x := by dsimp [x]; positivity
  have hTaylor := Real.pow_div_factorial_le_exp x hx.le 10
  have hfact : (Nat.factorial 10 : ℝ) ≠ 0 := by positivity
  have hpoly : x ^ 10 ≤ (Nat.factorial 10 : ℝ) * Real.exp x := by
    calc
      x ^ 10 = (x ^ 10 / (Nat.factorial 10 : ℝ)) * Nat.factorial 10 := by
        field_simp
      _ ≤ Real.exp x * Nat.factorial 10 :=
        mul_le_mul_of_nonneg_right hTaylor (Nat.cast_nonneg _)
      _ = (Nat.factorial 10 : ℝ) * Real.exp x := by ring_nf
  have hproduct : x ^ 10 * Real.exp (-x) ≤ (Nat.factorial 10 : ℝ) := by
    calc
      x ^ 10 * Real.exp (-x) ≤
          ((Nat.factorial 10 : ℝ) * Real.exp x) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
      _ = Nat.factorial 10 := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hscale : Real.exp (-R / 8) ≤
      (Nat.factorial 10 : ℝ) * 8 ^ 10 * R ^ (-10 : ℝ) := by
    have hpow : 0 < R ^ 10 := pow_pos hRpos 10
    dsimp [x] at hproduct
    have hmul : Real.exp (-R / 8) * R ^ 10 ≤
        (Nat.factorial 10 : ℝ) * 8 ^ 10 := by
      calc
        Real.exp (-R / 8) * R ^ 10 =
            (8 : ℝ) ^ 10 * ((R / 8) ^ 10 * Real.exp (-R / 8)) := by ring_nf
      _ ≤ (8 : ℝ) ^ 10 * Nat.factorial 10 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [show -R / 8 = -(R / 8) by ring_nf] using hproduct
      _ = (Nat.factorial 10 : ℝ) * 8 ^ 10 := by ring_nf
    have hdiv : Real.exp (-R / 8) ≤
        ((Nat.factorial 10 : ℝ) * 8 ^ 10) / R ^ 10 :=
      (le_div_iff₀ hpow).2 hmul
    have hrpow : R ^ (-10 : ℝ) = (R ^ 10)⁻¹ := by
      rw [Real.rpow_neg (by linarith : 0 ≤ R)]
      exact congrArg Inv.inv (Real.rpow_natCast R 10)
    rw [hrpow]
    simpa only [div_eq_mul_inv] using hdiv
  have htime : -R / 4 ≤ -R / 8 := by linarith
  exact (Real.exp_le_exp.mpr htime).trans hscale

private lemma mass_rpow_product (p A L : ℝ) (hA : 0 ≤ A) (hL : 0 < L)
    (hp : 3 ≤ p) :
    (A * L ^ (2 / (p + 3))) ^ (p - 1) =
      A ^ (p - 1) * L ^ (2 * (p - 1) / (p + 3)) := by
  have hr : 0 ≤ p - 1 := by linarith
  calc
    (A * L ^ (2 / (p + 3))) ^ (p - 1) =
        A ^ (p - 1) * (L ^ (2 / (p + 3))) ^ (p - 1) := by
      rw [Real.mul_rpow hA (Real.rpow_nonneg hL.le _)]
    _ = A ^ (p - 1) * L ^ ((2 / (p + 3)) * (p - 1)) := by
      rw [← Real.rpow_mul hL.le]
    _ = A ^ (p - 1) * L ^ (2 * (p - 1) / (p + 3)) := by
      congr 1
      ring_nf

private lemma mass_raw_Q_bound (p δ A₀ T R : ℝ) (hp : 3 ≤ p) (hA₀ : 1 ≤ A₀)
    (hT : 1 ≤ T) (hR : 10 ≤ R)
    (uL uM : C(ℝ × ℝ, ℂ)) (hgood : goodEvent p δ A₀ T R uL uM)
    (t : ℝ) (ht : t ∈ Set.Icc (-T) T) (Q : ℂ → ℂ → ℂ)
    (hQ : Q = nlsQplus p ∨ Q = fun a b ↦ starRingEnd ℂ (nlsQminus p a b))
    (x : ℝ) :
    ‖Q (uL (t, x)) (uM (t, x))‖ ≤
      (max ((p + 1) / 2) ((p - 1) / 2) * (2 * A₀) ^ (p - 1)) *
        Real.log (T + R + jp x) ^ (2 * (p - 1) / (p + 3)) := by
  let L := Real.log (T + R + jp x)
  let r := p - 1
  have hS : 10 ≤ T + R := by linarith
  have hL : 1 ≤ L := by dsimp [L]; exact mass_log_ge_one (T + R) x hS
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hgamma : 0 ≤ 2 / (p + 3) := by
    have hpden : 0 < p + 3 := by linarith
    positivity
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hsum : ‖uL (t, x)‖ + ‖uM (t, x)‖ ≤ 2 * A₀ * L ^ (2 / (p + 3)) := by
    have hLbound := hgood.1.1 t ht x
    have hMbound := hgood.2.1 t ht x
    dsimp [L]
    calc
      ‖uL (t, x)‖ + ‖uM (t, x)‖ ≤
          A₀ * Real.log (T + R + jp x) ^ (2 / (p + 3)) +
            A₀ * Real.log (T + R + jp x) ^ (2 / (p + 3)) :=
        add_le_add hLbound hMbound
      _ = 2 * A₀ * Real.log (T + R + jp x) ^ (2 / (p + 3)) := by ring_nf
  have hsum0 : 0 ≤ ‖uL (t, x)‖ + ‖uM (t, x)‖ := by positivity
  have hsumPow := Real.rpow_le_rpow hsum0 hsum hr
  have hA : 0 ≤ 2 * A₀ := by linarith
  have hfactor := mass_rpow_product p (2 * A₀) L hA hLpos hp
  have hcoeff : ‖Q (uL (t, x)) (uM (t, x))‖ ≤
      max ((p + 1) / 2) ((p - 1) / 2) *
        (‖uL (t, x)‖ + ‖uM (t, x)‖) ^ r := by
    have hpowNonneg :
        0 ≤ (‖uL (t, x)‖ + ‖uM (t, x)‖) ^ r := Real.rpow_nonneg hsum0 _
    rcases hQ with hQ | hQ
    · rw [hQ]
      exact (norm_nlsQplus_le p hp _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hpowNonneg)
    · rw [hQ]
      calc
        ‖starRingEnd ℂ (nlsQminus p (uL (t, x)) (uM (t, x)))‖ =
            ‖nlsQminus p (uL (t, x)) (uM (t, x))‖ := by simp
        _ ≤ (p - 1) / 2 * (‖uL (t, x)‖ + ‖uM (t, x)‖) ^ r := by
          simpa [r] using norm_nlsQminus_le p hp _ _
        _ ≤ max ((p + 1) / 2) ((p - 1) / 2) *
            (‖uL (t, x)‖ + ‖uM (t, x)‖) ^ r :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpowNonneg
  calc
    ‖Q (uL (t, x)) (uM (t, x))‖ ≤
        max ((p + 1) / 2) ((p - 1) / 2) *
          (‖uL (t, x)‖ + ‖uM (t, x)‖) ^ r := hcoeff
    _ ≤ max ((p + 1) / 2) ((p - 1) / 2) *
          (2 * A₀ * L ^ (2 / (p + 3))) ^ r :=
      mul_le_mul_of_nonneg_left hsumPow (by positivity)
    _ = max ((p + 1) / 2) ((p - 1) / 2) * (2 * A₀) ^ (p - 1) *
          L ^ (2 * (p - 1) / (p + 3)) := by rw [hfactor]; ring_nf
    _ = _ := by rfl

private lemma mass_sigma_add (R : ℝ) (f g : ℝ → ℂ) :
    sigmaL2 R (fun x ↦ f x + g x) ≤ sigmaL2 R f + sigmaL2 R g := by
  change eLpNorm (fun x ↦ f x + g x) 2 _ ≤ _
  exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private lemma mass_sigma_conj (R : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    sigmaL2 R (fun x ↦ starRingEnd ℂ (f x)) = sigmaL2 R f := by
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (sigmaWeight R x))
  have hfm : AEStronglyMeasurable f μ := hf.aestronglyMeasurable.mono_ac
    (withDensity_absolutelyContinuous volume _)
  have hcm : AEStronglyMeasurable (fun x ↦ starRingEnd ℂ (f x)) μ := by
    have hc : Continuous (fun x ↦ starRingEnd ℂ (f x)) := by fun_prop
    exact hc.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous volume _)
  change eLpNorm (fun x ↦ starRingEnd ℂ (f x)) 2 μ = eLpNorm f 2 μ
  exact eLpNorm_congr_norm_ae hcm hfm (Filter.Eventually.of_forall fun x ↦ by simp)

private lemma mass_weightedL1_log_finite (κ S B : ℝ) (hκ : 0 ≤ κ)
    (hS : 10 ≤ S) (hB : 0 ≤ B) (f : ℝ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ κ) : weightedL1 2 f < ⊤ := by
  obtain ⟨C, hC, hbound⟩ := weightedL1_le_of_norm_le_log 2 κ (by norm_num) hκ
  exact (hbound S hS B hB f hf).trans_lt ENNReal.ofReal_lt_top

private lemma mass_weighted_norm_integrable (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hw : weightedL1 2 f < ⊤) :
    Integrable (fun y ↦ jp y ^ (-2 : ℝ) * ‖f y‖) volume := by
  have hc : Continuous (fun y : ℝ ↦ jp y ^ (-2 : ℝ)) := by
    apply Continuous.rpow_const (by fun_prop [jp])
    exact fun y ↦ Or.inl (mass_jp_pos y).ne'
  refine ⟨hc.aestronglyMeasurable.mul hf.norm, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  convert hw using 1
  rw [weightedL1]
  apply lintegral_congr
  intro y
  rw [enorm_mul, ← ofReal_norm, ← ofReal_norm]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (mass_jp_pos y).le _),
    Real.norm_of_nonneg (norm_nonneg _), ofReal_norm]

private lemma mass_kernel_mul_integrable (R : ℝ) (hR : 0 < R) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hw : weightedL1 2 f < ⊤) (x : ℝ) :
    Integrable (fun y ↦ lpKernel R (x - y) * f y) volume := by
  obtain ⟨C, hC, hK⟩ := lpKernelD_weighted_bound 0 R 2 hR
  have hk : Continuous (fun y : ℝ ↦ lpKernel R (x - y)) := by
    unfold lpKernel
    fun_prop
  apply ((mass_weighted_norm_integrable f hf hw).const_mul (C * (2 * jp x ^ 2))).mono'
    (hk.aestronglyMeasurable.mul hf)
  exact Filter.Eventually.of_forall fun y ↦ by
    have hp := jp_rpow_le_peetre 2 (by norm_num) x y
    have hj : jp (y - x) = jp (x - y) := by unfold jp; congr 2; ring
    simp only [Real.rpow_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
      hj] at hp
    have hr : (jp (x - y) ^ 2)⁻¹ ≤ (2 * jp x ^ 2) * (jp y ^ 2)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv]
      exact (div_le_div_iff₀ (sq_pos_of_pos (mass_jp_pos (x - y)))
        (sq_pos_of_pos (mass_jp_pos y))).mpr (by linarith only [hp])
    have hkx := hK (x - y)
    rw [lpKernelD_zero, Real.rpow_neg (mass_jp_pos _).le, Real.rpow_two] at hkx
    have hb : ‖lpKernel R (x - y)‖ ≤ C * (2 * jp x ^ 2) * jp y ^ (-2 : ℝ) := by
      apply hkx.trans
      rw [Real.rpow_neg (mass_jp_pos _).le, Real.rpow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left hr hC.le
    change ‖lpKernel R (x - y) * f y‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring_nf)

private lemma mass_lowPass_add (R : ℝ) (hR : 0 < R) (f g : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hwf : weightedL1 2 f < ⊤) (hwg : weightedL1 2 g < ⊤) (x : ℝ) :
    lowPass R (fun y ↦ f y + g y) x = lowPass R f x + lowPass R g x := by
  unfold lowPass
  rw [show (fun y : ℝ ↦ lpKernel R (x - y) * (f y + g y)) =
      fun y ↦ lpKernel R (x - y) * f y + lpKernel R (x - y) * g y by
    funext y
    exact mul_add _ _ _]
  exact integral_add (mass_kernel_mul_integrable R hR f hf hwf x)
    (mass_kernel_mul_integrable R hR g hg hwg x)

private lemma mass_lowPass_continuous (R : ℝ) (hR : 0 < R) (f : ℝ → ℂ)
    (hf : Continuous f) (hw : weightedL1 2 f < ⊤) : Continuous (lowPass R f) := by
  have h := continuous_lowPassD 0 R hR 2 f hf.aestronglyMeasurable hw
  have heq : lowPassD 0 R f = lowPass R f := by
    funext x
    exact lowPassD_zero R f x
  rw [heq] at h
  exact h

private lemma mass_abs_weighted_im_integral_le (R : ℝ) (f g : ℝ → ℂ)
    (hfc : Continuous f) (hgc : Continuous g) (hf : sigmaL2 R f < ⊤)
    (hg : sigmaL2 R g < ⊤) (c : ℝ → ℝ) (hcc : Continuous c)
    (B : ℝ) (hB : 0 ≤ B) (hcb : ∀ x, |c x| ≤ B) :
    |∫ x, (starRingEnd ℂ (f x) * g x).im * c x * sigmaWeight R x| ≤
      B * (sigmaL2 R f).toReal * (sigmaL2 R g).toReal := by
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (sigmaWeight R x))
  have hfm : MemLp f 2 μ := by
    rw [memLp_iff]
    change sigmaL2 R f < ⊤
    exact hf
  have hgm : MemLp g 2 μ := by
    rw [memLp_iff]
    change sigmaL2 R g < ⊤
    exact hg
  have hdenMeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (sigmaWeight R x) := by
    apply ENNReal.measurable_ofReal.comp
    unfold sigmaWeight jp
    fun_prop
  have hdenTop : ∀ᵐ x ∂volume, ENNReal.ofReal (sigmaWeight R x) < ⊤ := by
    filter_upwards with x
    simp
  have hweight (x : ℝ) : (ENNReal.ofReal (sigmaWeight R x)).toReal = sigmaWeight R x := by
    exact ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))
  have hchange :
      ∫ x, (starRingEnd ℂ (f x) * g x).im * c x ∂μ =
        ∫ x, (starRingEnd ℂ (f x) * g x).im * c x * sigmaWeight R x := by
    rw [show μ = volume.withDensity (fun x ↦ ENNReal.ofReal (sigmaWeight R x)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hdenMeas hdenTop]
    apply integral_congr_ae
    filter_upwards with x
    rw [hweight, smul_eq_mul]
    ring_nf
  have hleftc : Continuous fun x : ℝ ↦
      |(starRingEnd ℂ (f x) * g x).im * c x| := by fun_prop
  have hleftAe : AEStronglyMeasurable
      (fun x : ℝ ↦ |(starRingEnd ℂ (f x) * g x).im * c x|) μ :=
    hleftc.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous volume _)
  have hprod : Integrable (fun x : ℝ ↦ ‖f x‖ * ‖g x‖) μ :=
    hfm.norm.integrable_mul hgm.norm
  have hprodB : Integrable (fun x : ℝ ↦ B * (‖f x‖ * ‖g x‖)) μ :=
    hprod.const_mul B
  have hdom (x : ℝ) :
      |(starRingEnd ℂ (f x) * g x).im * c x| ≤ B * (‖f x‖ * ‖g x‖) := by
    rw [abs_mul]
    calc
      |(starRingEnd ℂ (f x) * g x).im| * |c x| ≤
          (‖f x‖ * ‖g x‖) * B :=
        mul_le_mul (mass_abs_conj_mul_im_le _ _) (hcb x) (abs_nonneg _) (by positivity)
      _ = B * (‖f x‖ * ‖g x‖) := by ring_nf
  have hleft : Integrable (fun x : ℝ ↦ |(starRingEnd ℂ (f x) * g x).im * c x|) μ :=
    hprodB.mono' hleftAe (Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_abs] using hdom x)
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfm' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hfm
  have hgm' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hgm
  have hHolder := integral_mul_norm_le_Lp_mul_Lq (f := f) (g := g) (p := 2) (q := 2)
    hpq hfm' hgm'
  have hformf :
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = (sigmaL2 R f).toReal := by
    calc
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = lpNorm f (2 : NNReal) μ := by
        simpa using (lpNorm_nnreal_eq_integral_norm_rpow (p := 2) (by norm_num)
          hfm.aestronglyMeasurable).symm
      _ = (sigmaL2 R f).toReal := by
        change lpNorm f 2 μ = lpNorm f 2 μ
        rfl
  have hformg :
      (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = (sigmaL2 R g).toReal := by
    calc
      (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = lpNorm g (2 : NNReal) μ := by
        simpa using (lpNorm_nnreal_eq_integral_norm_rpow (p := 2) (by norm_num)
          hgm.aestronglyMeasurable).symm
      _ = (sigmaL2 R g).toReal := by
        change lpNorm g 2 μ = lpNorm g 2 μ
        rfl
  calc
    _ = |∫ x, (starRingEnd ℂ (f x) * g x).im * c x ∂μ| := by rw [hchange]
    _ ≤ ∫ x, |(starRingEnd ℂ (f x) * g x).im * c x| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x, B * (‖f x‖ * ‖g x‖) ∂μ :=
      integral_mono_ae hleft hprodB (Filter.Eventually.of_forall hdom)
    _ = B * (∫ x, ‖f x‖ * ‖g x‖ ∂μ) := by rw [integral_const_mul]
    _ ≤ B * ((∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hHolder hB
    _ = B * ((sigmaL2 R f).toReal * (sigmaL2 R g).toReal) := by
      rw [hformf, hformg]
    _ = _ := by ring_nf

/-- The low-pass nonlinear contribution in Case 2a. -/
theorem sigmaL2_lowPass_mul_lowPass_le (p : ℝ) (hp : 3 ≤ p) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 4) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R →
      ∀ uL uM : C(ℝ × ℝ, ℂ), goodEvent p δ A₀ T R uL uM →
      ∀ Q : ℂ → ℂ → ℂ,
        (Q = nlsQplus p ∨ Q = fun a b ↦ starRingEnd ℂ (nlsQminus p a b)) →
      ∀ t ∈ Set.Icc (-T) T,
        sigmaL2 R (lowPass R fun y ↦ Q (uL (t, y)) (uM (t, y)) *
            lowPass R (fun z ↦ uL (t, z) - uM (t, z)) y) ≤
          ENNReal.ofReal (C * Real.log (T + R) ^ (2 * (p - 1) / (p + 3))) *
              weightedMass R (fun z ↦ uL (t, z) - uM (t, z)) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal (C * Real.log (T + R) ^ (2 * p / (p + 3)) * R ^ (-10 : ℝ)) := by
  let γ : ℝ := 2 / (p + 3)
  let q : ℝ := 2 * (p - 1) / (p + 3)
  let v : ℝ := 2 * p / (p + 3)
  have hpden : 0 < p + 3 := by linarith
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hq : 0 ≤ q := by
    have hp1 : 1 ≤ p := by linarith
    dsimp [q]
    positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hqγ : q + γ = v := by dsimp [q, γ, v]; ring_nf
  obtain ⟨Cw, hCw, hlow⟩ :=
    good_lowPass_diff_le p hp δ hδ0 hδ A₀ hA₀
  obtain ⟨Cσ, hCσ, hσ⟩ := sigmaL2_le_of_norm_le_log v hv
  obtain ⟨C1, hC1, hL1⟩ := weightedL1_le_of_norm_le_log 10 v (by norm_num) hv
  obtain ⟨Cp, hCp, hPR⟩ := sigmaL2_lowPass_le 10 (by norm_num)
  obtain ⟨Cw1, hCw1, hL1w⟩ := weightedL1_le_of_norm_le_log 10 γ (by norm_num) hγ
  let Bq : ℝ := max ((p + 1) / 2) ((p - 1) / 2) * (2 * A₀) ^ (p - 1)
  let B : ℝ := Bq * Cw
  let Ccore : ℝ := Bq * 3 ^ q
  let Ctail : ℝ := Cσ * B * (Nat.factorial 10 : ℝ) * 8 ^ 10 * 2 ^ v
  let Cweighted : ℝ := C1 * B * 2 ^ v
  let Cminor : ℝ := Cp * (Ctail + Cweighted)
  let Cfinal : ℝ := max 1 (max (Cp * Ccore) Cminor)
  have hBq : 0 ≤ Bq := by
    dsimp [Bq]
    apply mul_nonneg
    · apply le_trans (by linarith) (le_max_left _ _)
    · exact Real.rpow_nonneg (by linarith) _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hCcore : 0 ≤ Ccore := by dsimp [Ccore]; positivity
  have hCtail : 0 ≤ Ctail := by dsimp [Ctail]; positivity
  have hCweighted : 0 ≤ Cweighted := by dsimp [Cweighted]; positivity
  have hCminor : 0 ≤ Cminor := by dsimp [Cminor]; positivity
  have hCfinal : 1 ≤ Cfinal := le_max_left _ _
  refine ⟨Cfinal, hCfinal, ?_⟩
  intro T hT R hR uL uM hgood Q hQ t ht
  let S := T + R
  let w : ℝ → ℂ := fun x ↦ uL (t, x) - uM (t, x)
  let f : ℝ → ℂ := lowPass R w
  let a : ℝ → ℂ := fun x ↦ Q (uL (t, x)) (uM (t, x))
  let g : ℝ → ℂ := fun x ↦ a x * f x
  let core : Set ℝ := Set.Icc (-R ^ 2) (R ^ 2)
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (sigmaWeight R x))
  have hS : 10 ≤ S := by dsimp [S]; linarith
  have hRS : R ≤ S := by dsimp [S]; linarith
  have hRpos : 0 < R := by linarith
  have hlogS : 1 ≤ Real.log S := by
    have he : Real.exp 1 ≤ S := by
      have h := Real.exp_one_lt_three
      linarith
    calc
      1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ Real.log S := Real.log_le_log (Real.exp_pos _) he
  have hlogSpos : 0 < Real.log S := lt_of_lt_of_le zero_lt_one hlogS
  have hq' : 0 ≤ 2 * (p - 1) / (p + 3) := by simpa [q] using hq
  have hγ' : 0 ≤ 2 / (p + 3) := by simpa [γ] using hγ
  have hv' : 0 ≤ 2 * p / (p + 3) := by simpa [v] using hv
  have hwcont : Continuous w := by
    dsimp [w]
    exact (uL.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (uM.continuous.comp (continuous_const.prodMk continuous_id))
  have hwpoint (x : ℝ) : ‖w x‖ ≤ (2 * A₀) * Real.log (S + jp x) ^ γ := by
    have hL := hgood.1.1 t ht x
    have hM := hgood.2.1 t ht x
    have hsub := norm_sub_le (uL (t, x)) (uM (t, x))
    dsimp [w, S, γ]
    linarith only [hL, hM, hsub]
  have hwL1 := hL1w S hS (2 * A₀) (by linarith) w hwpoint
  have hwL1top : weightedL1 10 w < ⊤ := hwL1.trans_lt ENNReal.ofReal_lt_top
  have hflow : Continuous f := by
    dsimp [f]
    have h := continuous_lowPassD 0 R hRpos 10 w hwcont.aestronglyMeasurable hwL1top
    have heq : lowPassD 0 R w = lowPass R w := by
      funext x
      exact lowPassD_zero R w x
    rw [← heq]
    exact h
  have hlowpoint (x : ℝ) : ‖f x‖ ≤ Cw * Real.log (S + jp x) ^ γ := by
    simpa [f, S, γ] using hlow T hT R hR uL uM hgood t ht R (by linarith) x
  have hacont : Continuous a := by
    dsimp [a]
    have huL : Continuous fun x : ℝ ↦ uL (t, x) :=
      uL.continuous.comp (continuous_const.prodMk continuous_id)
    have huM : Continuous fun x : ℝ ↦ uM (t, x) :=
      uM.continuous.comp (continuous_const.prodMk continuous_id)
    rcases hQ with hQ | hQ
    · rw [hQ]
      exact (continuous_nlsQplus p hp).comp (f := fun x : ℝ ↦ (uL (t, x), uM (t, x)))
        (huL.prodMk huM)
    · rw [hQ]
      exact ((continuous_nlsQminus p hp).comp (huL.prodMk huM)).star
  have hgcont : Continuous g := by
    dsimp [g]
    exact hacont.mul hflow
  have hgmeas : AEStronglyMeasurable g μ := hgcont.aestronglyMeasurable
  have hameas : AEStronglyMeasurable a μ := hacont.aestronglyMeasurable
  have hfmeas : AEStronglyMeasurable f μ := hflow.aestronglyMeasurable
  have hqbound (x : ℝ) : ‖a x‖ ≤ Bq * Real.log (S + jp x) ^ q := by
    simpa [a, Bq, S, q] using mass_raw_Q_bound p δ A₀ T R hp hA₀ hT hR
      uL uM hgood t ht Q hQ x
  have hgpoint (x : ℝ) : ‖g x‖ ≤ B * Real.log (S + R + jp x) ^ v := by
    have hL : 1 ≤ Real.log (S + jp x) := by
      exact mass_log_ge_one S x hS
    have hLpos : 0 < Real.log (S + jp x) := lt_of_lt_of_le zero_lt_one hL
    have hqf := hqbound x
    have hff := hlowpoint x
    have hmul : ‖a x * f x‖ ≤ Bq * Cw * Real.log (S + jp x) ^ (q + γ) := by
      rw [norm_mul]
      calc
        ‖a x‖ * ‖f x‖ ≤
            (Bq * Real.log (S + jp x) ^ q) *
              (Cw * Real.log (S + jp x) ^ γ) :=
          mul_le_mul hqf hff (norm_nonneg _) (by positivity)
        _ = Bq * Cw *
            (Real.log (S + jp x) ^ q * Real.log (S + jp x) ^ γ) := by ring_nf
        _ = Bq * Cw * Real.log (S + jp x) ^ (q + γ) := by
          rw [← Real.rpow_add hLpos]
    have hlogmono : Real.log (S + jp x) ≤ Real.log (S + R + jp x) :=
      Real.log_le_log (by linarith [mass_jp_one_le x]) (by linarith only [hRpos])
    have hpowScale := Real.rpow_le_rpow (by linarith [hL]) hlogmono hv'
    calc
      ‖g x‖ ≤ Bq * Cw * Real.log (S + jp x) ^ (q + γ) := by simpa [g] using hmul
      _ ≤ B * Real.log (S + R + jp x) ^ v := by
        simpa [B, hqγ] using
          mul_le_mul_of_nonneg_left hpowScale (mul_nonneg hBq (by linarith [hCw]))
  have hcoreCoeff (x : ℝ) (hx : x ∈ core) :
      ‖a x‖ ≤ Ccore * Real.log S ^ q := by
    have hRaw := hqbound x
    have hcoreLog := mass_log_on_core S R x hS (by linarith) hRS hx
    have hscaled : Real.log (S + jp x) ^ q ≤ (3 * Real.log S) ^ q :=
      Real.rpow_le_rpow (by linarith [mass_log_ge_one S x hS]) hcoreLog hq'
    have hmul : (3 * Real.log S) ^ q = 3 ^ q * Real.log S ^ q := by
      rw [Real.mul_rpow (by norm_num) (by linarith)]
    dsimp [Ccore]
    calc
      ‖a x‖ ≤ Bq * Real.log (S + jp x) ^ q := hRaw
      _ ≤ Bq * (3 * Real.log S) ^ q :=
        mul_le_mul_of_nonneg_left hscaled hBq
      _ = _ := by rw [hmul]; ring_nf
  have hcore : MeasurableSet core := measurableSet_Icc
  have hcoreMeas : AEStronglyMeasurable (core.indicator g) μ :=
    hgmeas.indicator₀ hcore.nullMeasurableSet
  have htailMeas : AEStronglyMeasurable (coreᶜ.indicator g) μ :=
    hgmeas.indicator₀ hcore.compl.nullMeasurableSet
  have hcoreBound (x : ℝ) :
      ‖core.indicator g x‖ ≤ ‖((Ccore * Real.log S ^ q : ℝ) : ℂ) * f x‖ := by
    by_cases hx : x ∈ core
    · have hcoef : 0 ≤ Ccore * Real.log S ^ q := by positivity
      calc
        ‖core.indicator g x‖ = ‖a x * f x‖ := by simp [Set.indicator_of_mem hx, g]
        _ = ‖a x‖ * ‖f x‖ := norm_mul _ _
        _ ≤ (Ccore * Real.log S ^ q) * ‖f x‖ :=
          mul_le_mul_of_nonneg_right (hcoreCoeff x hx) (norm_nonneg _)
        _ = ‖((Ccore * Real.log S ^ q : ℝ) : ℂ) * f x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef]
    · simp only [Set.indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  have hcoreLp :
      eLpNorm (core.indicator g) 2 μ ≤
        ENNReal.ofReal (Ccore * Real.log S ^ q) * eLpNorm f 2 μ := by
    have hmono := eLpNorm_mono (p := (2 : ℝ≥0∞)) (μ := μ) hcoreMeas hcoreBound
    have hcoef : 0 ≤ Ccore * Real.log S ^ q := by positivity
    have hcoefNorm : ‖((Ccore * Real.log S ^ q : ℝ) : ℂ)‖ₑ =
        ENNReal.ofReal (Ccore * Real.log S ^ q) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hcoef]
    calc
      eLpNorm (core.indicator g) 2 μ ≤
          eLpNorm (((Ccore * Real.log S ^ q : ℝ) : ℂ) • f) 2 μ := hmono
      _ = ‖((Ccore * Real.log S ^ q : ℝ) : ℂ)‖ₑ * eLpNorm f 2 μ := by
        rw [eLpNorm_const_smul]
      _ = ENNReal.ofReal (Ccore * Real.log S ^ q) * eLpNorm f 2 μ := by rw [hcoefNorm]
  have hroot : eLpNorm f 2 μ = weightedMass R w ^ (1 / 2 : ℝ) := by
    change sigmaL2 R f = _
    rw [weightedMass_eq_sigmaL2_sq R w hwcont.aestronglyMeasurable]
    change sigmaL2 R (lowPass R w) = (sigmaL2 R (lowPass R w) ^ 2) ^ (1 / 2 : ℝ)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hsplit : (fun x ↦ core.indicator g x + coreᶜ.indicator g x) = g := by
    funext x
    by_cases hx : x ∈ core <;> simp [hx]
  have hgvol : AEStronglyMeasurable g volume := hgcont.aestronglyMeasurable
  have htail := hσ S hS R hR B hB g hgvol hgpoint
  have htailNorm : sigmaL2 R (coreᶜ.indicator g) ≤
      ENNReal.ofReal (Cσ * B * Real.exp (-R / 4) * Real.log (S + R) ^ v) := by
    exact htail.2
  have htotalNorm : sigmaL2 R g ≤
      ENNReal.ofReal (Ccore * Real.log S ^ q) * weightedMass R w ^ (1 / 2 : ℝ) +
        ENNReal.ofReal
          (Cσ * B * Real.exp (-R / 4) * Real.log (S + R) ^ v) := by
    change eLpNorm g 2 μ ≤ _
    rw [← hsplit]
    have hadd := eLpNorm_add_le (μ := μ) (f := core.indicator g)
      (g := coreᶜ.indicator g) (by norm_num : 1 ≤ (2 : ℝ≥0∞))
    rw [hroot] at hcoreLp
    change eLpNorm (coreᶜ.indicator g) 2 μ ≤ _ at htailNorm
    exact hadd.trans (add_le_add hcoreLp htailNorm)
  have hSplusR : 10 ≤ S + R := by linarith
  have hWg := hL1 (S + R) hSplusR B hB g hgpoint
  have hWgBound : weightedL1 10 g ≤ ENNReal.ofReal (C1 * B * Real.log (S + R) ^ v) := hWg
  have hresult : sigmaL2 R (lowPass R g) ≤
      ENNReal.ofReal Cp *
        (sigmaL2 R g + ENNReal.ofReal (R ^ (-10 : ℝ)) * weightedL1 10 g) :=
    hPR R hR g hgvol
  have hlogScale : Real.log (S + R) ≤ 2 * Real.log S :=
    mass_log_scale S R hS (by linarith) hRS
  have hlogSRpos : 0 < Real.log (S + R) := by
    have harg : 1 < S + R := by linarith
    exact Real.log_pos harg
  have hexp := mass_exp_tail R hR
  have hlogPow : Real.log (S + R) ^ v ≤ 2 ^ v * Real.log S ^ v := by
    have hpow := Real.rpow_le_rpow hlogSRpos.le hlogScale hv'
    calc
      Real.log (S + R) ^ v ≤ (2 * Real.log S) ^ v := hpow
      _ = 2 ^ v * Real.log S ^ v := by rw [Real.mul_rpow (by norm_num) hlogSpos.le]
  have hRpow : 0 ≤ R ^ (-10 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hweightedTerm : ENNReal.ofReal (R ^ (-10 : ℝ)) * weightedL1 10 g ≤
      ENNReal.ofReal (C1 * B * 2 ^ v * Real.log S ^ v * R ^ (-10 : ℝ)) := by
    calc
      ENNReal.ofReal (R ^ (-10 : ℝ)) * weightedL1 10 g ≤
          ENNReal.ofReal (R ^ (-10 : ℝ)) *
            ENNReal.ofReal (C1 * B * Real.log (S + R) ^ v) :=
        mul_le_mul_of_nonneg_left hWgBound (by exact zero_le)
      _ = ENNReal.ofReal
          (R ^ (-10 : ℝ) * (C1 * B * Real.log (S + R) ^ v)) := by
        rw [← ENNReal.ofReal_mul hRpow]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          R ^ (-10 : ℝ) * (C1 * B * Real.log (S + R) ^ v) =
              C1 * B * Real.log (S + R) ^ v * R ^ (-10 : ℝ) := by ring_nf
          _ ≤ C1 * B * (2 ^ v * Real.log S ^ v) * R ^ (-10 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogPow (mul_nonneg hC1.le hB)) hRpow
          _ = C1 * B * 2 ^ v * Real.log S ^ v * R ^ (-10 : ℝ) := by ring_nf
  have htailSimpl : ENNReal.ofReal (Cσ * B * Real.exp (-R / 4) * Real.log (S + R) ^ v) ≤
      ENNReal.ofReal (Ctail * Real.log S ^ v * R ^ (-10 : ℝ)) := by
    apply ENNReal.ofReal_le_ofReal
    have hlog : 0 ≤ Real.log S ^ v := Real.rpow_nonneg (by linarith) _
    calc
      Cσ * B * Real.exp (-R / 4) * Real.log (S + R) ^ v ≤
          Cσ * B * ((Nat.factorial 10 : ℝ) * 8 ^ 10 * R ^ (-10 : ℝ)) *
            (2 ^ v * Real.log S ^ v) := by
        calc
          Cσ * B * Real.exp (-R / 4) * Real.log (S + R) ^ v ≤
              Cσ * B * ((Nat.factorial 10 : ℝ) * 8 ^ 10 * R ^ (-10 : ℝ)) *
                Real.log (S + R) ^ v :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp (mul_nonneg hCσ.le hB))
              (Real.rpow_nonneg (by linarith [hlogSRpos]) _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hlogPow (by positivity)
      _ = Ctail * Real.log S ^ v * R ^ (-10 : ℝ) := by
        dsimp [Ctail]
        ring_nf
  have hCcoreBound : Cp * Ccore ≤ Cfinal := by
    dsimp [Cfinal]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hCtailBound : Cp * Ctail ≤ Cfinal := by
    calc
      Cp * Ctail ≤ Cminor := by
        dsimp [Cminor]
        calc
          Cp * Ctail ≤ Cp * Ctail + Cp * Cweighted :=
            le_add_of_nonneg_right (mul_nonneg hCp.le hCweighted)
          _ = Cp * (Ctail + Cweighted) := by ring_nf
      _ ≤ max (Cp * Ccore) Cminor := le_max_right _ _
      _ ≤ Cfinal := le_max_right _ _
  have hCweightedBound : Cp * Cweighted ≤ Cfinal := by
    calc
      Cp * Cweighted ≤ Cminor := by
        dsimp [Cminor]
        calc
          Cp * Cweighted ≤ Cp * Ctail + Cp * Cweighted :=
            le_add_of_nonneg_left (mul_nonneg hCp.le hCtail)
          _ = Cp * (Ctail + Cweighted) := by ring_nf
      _ ≤ max (Cp * Ccore) Cminor := le_max_right _ _
      _ ≤ Cfinal := le_max_right _ _
  have hCminorBound : Cminor ≤ Cfinal := le_trans (le_max_right _ _) (le_max_right _ _)
  have hcoreTerm :
      ENNReal.ofReal Cp *
          (ENNReal.ofReal (Ccore * Real.log S ^ q) * weightedMass R w ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (Cfinal * Real.log S ^ q) * weightedMass R w ^ (1 / 2 : ℝ) := by
    have hreal : Cp * (Ccore * Real.log S ^ q) ≤ Cfinal * Real.log S ^ q := by
      calc
        Cp * (Ccore * Real.log S ^ q) = (Cp * Ccore) * Real.log S ^ q := by ring_nf
        _ ≤ Cfinal * Real.log S ^ q :=
          mul_le_mul_of_nonneg_right hCcoreBound
            (Real.rpow_nonneg (by linarith) _)
    calc
      _ = ENNReal.ofReal (Cp * (Ccore * Real.log S ^ q)) *
          weightedMass R w ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCp.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal hreal) (by positivity)
  have hminorReal :
      Cp * Ctail * Real.log S ^ v * R ^ (-10 : ℝ) +
        Cp * Cweighted * Real.log S ^ v * R ^ (-10 : ℝ) ≤
          Cfinal * Real.log S ^ v * R ^ (-10 : ℝ) := by
    calc
      _ = (Cp * (Ctail + Cweighted)) *
          (Real.log S ^ v * R ^ (-10 : ℝ)) := by ring_nf
      _ ≤ Cfinal * (Real.log S ^ v * R ^ (-10 : ℝ)) :=
        mul_le_mul_of_nonneg_right hCminorBound
          (mul_nonneg (Real.rpow_nonneg (by linarith) _) hRpow)
      _ = _ := by ring_nf
  have hminorTerm :
      ENNReal.ofReal Cp * ENNReal.ofReal (Ctail * Real.log S ^ v * R ^ (-10 : ℝ)) +
        ENNReal.ofReal Cp * ENNReal.ofReal (Cweighted * Real.log S ^ v * R ^ (-10 : ℝ)) ≤
          ENNReal.ofReal (Cfinal * Real.log S ^ v * R ^ (-10 : ℝ)) := by
    calc
      _ = ENNReal.ofReal
          (Cp * Ctail * Real.log S ^ v * R ^ (-10 : ℝ) +
            Cp * Cweighted * Real.log S ^ v * R ^ (-10 : ℝ)) := by
        rw [← ENNReal.ofReal_mul hCp.le, ← ENNReal.ofReal_mul hCp.le]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring_nf
      _ ≤ _ := ENNReal.ofReal_le_ofReal hminorReal
  have hinner : sigmaL2 R g + ENNReal.ofReal (R ^ (-10 : ℝ)) * weightedL1 10 g ≤
      (ENNReal.ofReal (Ccore * Real.log S ^ q) * weightedMass R w ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (Ctail * Real.log S ^ v * R ^ (-10 : ℝ))) +
        ENNReal.ofReal (Cweighted * Real.log S ^ v * R ^ (-10 : ℝ)) := by
    calc
      _ ≤ (ENNReal.ofReal (Ccore * Real.log S ^ q) * weightedMass R w ^ (1 / 2 : ℝ) +
            ENNReal.ofReal (Cσ * B * Real.exp (-R / 4) * Real.log (S + R) ^ v)) +
          ENNReal.ofReal (R ^ (-10 : ℝ)) * weightedL1 10 g :=
        add_le_add htotalNorm le_rfl
      _ ≤ _ := add_le_add (add_le_add_right htailSimpl
        (ENNReal.ofReal (Ccore * Real.log S ^ q) * weightedMass R w ^ (1 / 2 : ℝ)))
        hweightedTerm
  have hcombine : sigmaL2 R (lowPass R g) ≤
      ENNReal.ofReal (Cfinal * Real.log S ^ q) * weightedMass R w ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (Cfinal * Real.log S ^ v * R ^ (-10 : ℝ)) := by
    calc
      sigmaL2 R (lowPass R g) ≤
          ENNReal.ofReal Cp *
            (sigmaL2 R g + ENNReal.ofReal (R ^ (-10 : ℝ)) * weightedL1 10 g) := hresult
      _ ≤ ENNReal.ofReal Cp *
          ((ENNReal.ofReal (Ccore * Real.log S ^ q) * weightedMass R w ^ (1 / 2 : ℝ) +
              ENNReal.ofReal (Ctail * Real.log S ^ v * R ^ (-10 : ℝ))) +
            ENNReal.ofReal (Cweighted * Real.log S ^ v * R ^ (-10 : ℝ))) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (ENNReal.ofReal Cp *
            (ENNReal.ofReal (Ccore * Real.log S ^ q) * weightedMass R w ^ (1 / 2 : ℝ))) +
          (ENNReal.ofReal Cp * ENNReal.ofReal (Ctail * Real.log S ^ v * R ^ (-10 : ℝ)) +
            ENNReal.ofReal Cp * ENNReal.ofReal (Cweighted * Real.log S ^ v * R ^ (-10 : ℝ))) := by
        simp only [mul_add]
        ac_rfl
      _ ≤ _ := add_le_add hcoreTerm hminorTerm
  simpa [S, w, g, q, v] using hcombine

private lemma mass_sqrt_eq_sigma (R : ℝ) (w : ℝ → ℂ)
    (hw : AEStronglyMeasurable w volume) :
    weightedMass R w ^ (1 / 2 : ℝ) = sigmaL2 R (lowPass R w) := by
  rw [weightedMass_eq_sigmaL2_sq R w hw, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma mass_young_log (x y l : ℝ) (hl : 1 ≤ l) :
    2 * x ^ 2 + 2 * x * y ≤ 3 * l * x ^ 2 + y ^ 2 := by
  have h₁ : 0 ≤ (l - 1) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
  have h₂ : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  nlinarith

private lemma mass_young_log_scaled (x y l : ℝ) (hl : 1 ≤ l) :
    2 * l * x ^ 2 + 2 * x * y ≤ 3 * l * x ^ 2 + y ^ 2 := by
  have h₁ : 0 ≤ (l - 1) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
  have h₂ : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  nlinarith

private lemma mass_young (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

private lemma mass_absorb_two_coefficients (a c A x y : ℝ)
    (hA₁ : a ≤ A) (hA₂ : c ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * x + c * y ≤ A * (x + y) := by
  calc
    a * x + c * y ≤ A * x + A * y :=
      add_le_add (mul_le_mul_of_nonneg_right hA₁ hx)
        (mul_le_mul_of_nonneg_right hA₂ hy)
    _ = A * (x + y) := by ring

private lemma mass_nonlinearity_lowpass_bound (p : ℝ) (hp : 3 ≤ p) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R →
      ∀ uL uM : C(ℝ × ℝ, ℂ), goodEvent p δ A₀ T R uL uM →
      ∀ t ∈ Set.Icc (-T) T,
        sigmaL2 R (lowPass R fun y ↦ nlsNonlin p (uL (t, y)) - nlsNonlin p (uM (t, y))) ≤
          ENNReal.ofReal (C * Real.log (T + R) ^ (2 * (p - 1) / (p + 3))) *
              weightedMass R (fun z ↦ uL (t, z) - uM (t, z)) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal (C * Real.log (T + R) ^ (p / 2) *
              R ^ (-(1 / 2 : ℝ) + 4 * δ)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := sigmaL2_lowPass_mul_lowPass_le p hp δ hδ0 hδ A₀ hA₀
  obtain ⟨C₂, hC₂, h₂⟩ := sigmaL2_lowPass_mul_highPass_le p hp δ hδ0 hδ A₀ hA₀
  let C := 4 * max C₁ C₂
  have hC : 1 ≤ C := by
    dsimp [C]
    nlinarith [le_max_left C₁ C₂]
  refine ⟨C, hC, ?_⟩
  intro T hT R hR uL uM hgood t ht
  let S := T + R
  let γ := 2 / (p + 3)
  let q := 2 * (p - 1) / (p + 3)
  let v := 2 * p / (p + 3)
  let e := -(1 / 2 : ℝ) + 4 * δ
  let w : ℝ → ℂ := fun x ↦ uL (t, x) - uM (t, x)
  let f := lowPass R w
  let Qp : ℝ → ℂ := fun x ↦ nlsQplus p (uL (t, x)) (uM (t, x))
  let Qm : ℝ → ℂ := fun x ↦ starRingEnd ℂ (nlsQminus p (uL (t, x)) (uM (t, x)))
  let gp : ℝ → ℂ := fun x ↦ Qp x * w x
  let gm : ℝ → ℂ := fun x ↦ Qm x * w x
  let gp0 : ℝ → ℂ := fun x ↦ Qp x * f x
  let gp1 : ℝ → ℂ := fun x ↦ Qp x * (w x - f x)
  let gm0 : ℝ → ℂ := fun x ↦ Qm x * f x
  let gm1 : ℝ → ℂ := fun x ↦ Qm x * (w x - f x)
  have hS : 10 ≤ S := by dsimp [S]; linarith
  have hRpos : 0 < R := by linarith
  have hRone : 1 ≤ R := by linarith
  have hℓ : 1 ≤ Real.log S := by
    have he : Real.exp 1 ≤ S := by
      have h := Real.exp_one_lt_three
      linarith
    calc
      1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ Real.log S := Real.log_le_log (Real.exp_pos _) he
  have hℓpos : 0 < Real.log S := lt_of_lt_of_le zero_lt_one hℓ
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hq : 0 ≤ q := by
    dsimp [q]
    apply div_nonneg
    · linarith
    · linarith
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hvle : v ≤ p / 2 := by
    dsimp [v]
    apply (div_le_iff₀ (by linarith : 0 < p + 3)).mpr
    nlinarith [sq_nonneg (p - 1)]
  have hqγ : q + γ = v := by dsimp [q, γ, v]; ring_nf
  let Bq := max ((p + 1) / 2) ((p - 1) / 2) * (2 * A₀) ^ (p - 1)
  have hBq : 0 ≤ Bq := by
    dsimp [Bq]
    apply mul_nonneg
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact Real.rpow_nonneg (by linarith) _
  have hQp (x : ℝ) : ‖Qp x‖ ≤ Bq * Real.log (S + jp x) ^ q := by
    simpa [Qp, S, q, Bq] using
      mass_raw_Q_bound p δ A₀ T R hp hA₀ hT hR uL uM hgood t ht
        (nlsQplus p) (Or.inl rfl) x
  have hQm (x : ℝ) : ‖Qm x‖ ≤ Bq * Real.log (S + jp x) ^ q := by
    have hh := mass_raw_Q_bound p δ A₀ T R hp hA₀ hT hR uL uM hgood t ht
      (fun a b ↦ starRingEnd ℂ (nlsQminus p a b)) (Or.inr rfl) x
    simpa [Qm, S, q, Bq] using hh
  obtain ⟨Cw, hCw, hLowBound⟩ := good_lowPass_diff_le p hp δ hδ0 hδ A₀ hA₀
  let Bw := Cw
  have hBw : 0 ≤ Bw := le_trans (by norm_num) hCw
  have hw (x : ℝ) : ‖w x‖ ≤ 2 * A₀ * Real.log (S + jp x) ^ γ := by
    have hL := hgood.1.1 t ht x
    have hM := hgood.2.1 t ht x
    have hsub : ‖w x‖ ≤ ‖uL (t, x)‖ + ‖uM (t, x)‖ := norm_sub_le _ _
    dsimp [w, S, γ]
    nlinarith [hsub, hL, hM]
  have hlow : ∀ x, ‖f x‖ ≤ Bw * Real.log (S + jp x) ^ γ := by
    intro x
    have hh := hLowBound T hT R hR uL uM hgood t ht R hRone x
    simpa [f, w, S, γ, Bw] using hh
  have hLx (x : ℝ) : 1 ≤ Real.log (S + jp x) := mass_log_ge_one S x hS
  have hlogx (x : ℝ) : 0 < Real.log (S + jp x) := lt_of_lt_of_le zero_lt_one (hLx x)
  have hprod_bound (Q : ℝ → ℂ) (hQ : ∀ x, ‖Q x‖ ≤ Bq * Real.log (S + jp x) ^ q)
      (Bp : ℝ) (hBp : 0 ≤ Bp) (P : ℝ → ℂ)
      (hP : ∀ x, ‖P x‖ ≤ Bp * Real.log (S + jp x) ^ γ) (x : ℝ) :
      ‖Q x * P x‖ ≤ Bq * Bp * Real.log (S + jp x) ^ v := by
    rw [norm_mul]
    calc
      ‖Q x‖ * ‖P x‖ ≤
          (Bq * Real.log (S + jp x) ^ q) * (Bp * Real.log (S + jp x) ^ γ) :=
        mul_le_mul (hQ x) (hP x) (norm_nonneg _)
          (mul_nonneg hBq (Real.rpow_nonneg (by linarith [hLx x]) _))
      _ = Bq * Bp * (Real.log (S + jp x) ^ q * Real.log (S + jp x) ^ γ) := by
        ring_nf
      _ = Bq * Bp * Real.log (S + jp x) ^ v := by
        rw [← Real.rpow_add (hlogx x), hqγ]
  have hrawp (x : ℝ) : ‖gp x‖ ≤ Bq * (2 * A₀) * Real.log (S + jp x) ^ v := by
    simpa [gp, w] using hprod_bound Qp hQp (2 * A₀) (by positivity) w hw x
  have hrawm (x : ℝ) : ‖gm x‖ ≤ Bq * (2 * A₀) * Real.log (S + jp x) ^ v := by
    simpa [gm, w] using hprod_bound Qm hQm (2 * A₀) (by positivity) w hw x
  have hcorep (x : ℝ) : ‖gp0 x‖ ≤ Bq * Bw * Real.log (S + jp x) ^ v := by
    simpa [gp0, Bw] using hprod_bound Qp hQp Bw hBw f hlow x
  have hcorem (x : ℝ) : ‖gm0 x‖ ≤ Bq * Bw * Real.log (S + jp x) ^ v := by
    simpa [gm0, Bw] using hprod_bound Qm hQm Bw hBw f hlow x
  obtain ⟨Cg, hCg, hHighBound⟩ := good_highPass_diff_le p hp δ hδ0 hδ A₀ hA₀
  let a := (1 / 2 : ℝ) - δ
  have ha : 0 < a := by dsimp [a]; linarith
  have htailexp : 0 ≤ q + 1 / 2 := by linarith
  have htail (x : ℝ) : ‖w x - f x‖ ≤ Cg * R ^ (-a) *
      Real.log (S + jp x) ^ (1 / 2 : ℝ) := by
    have hh := hHighBound T hT R hR uL uM hgood t ht R hRone x
    have hRa : 0 < R ^ a := Real.rpow_pos_of_pos hRpos a
    have hh' : ‖w x - f x‖ * R ^ a ≤
        Cg * Real.log (S + jp x) ^ (1 / 2 : ℝ) := by
      simpa [w, f, a, S, mul_comm] using hh
    have hdiv : ‖w x - f x‖ ≤
        Cg * Real.log (S + jp x) ^ (1 / 2 : ℝ) / R ^ a :=
      (le_div_iff₀ hRa).2 hh'
    calc
      ‖w x - f x‖ ≤
          Cg * Real.log (S + jp x) ^ (1 / 2 : ℝ) / R ^ a := hdiv
      _ = Cg * R ^ (-a) * Real.log (S + jp x) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg hRpos.le]
        ring_nf
  have htailp (x : ℝ) : ‖gp1 x‖ ≤ Bq * Cg * R ^ (-a) *
      Real.log (S + jp x) ^ (q + 1 / 2) := by
    change ‖Qp x * (w x - f x)‖ ≤ _
    rw [norm_mul]
    calc
      ‖Qp x‖ * ‖w x - f x‖ ≤
          (Bq * Real.log (S + jp x) ^ q) *
            (Cg * R ^ (-a) * Real.log (S + jp x) ^ (1 / 2 : ℝ)) :=
        mul_le_mul (hQp x) (htail x) (norm_nonneg _)
          (mul_nonneg hBq (Real.rpow_nonneg (by linarith [hLx x]) _))
      _ = Bq * Cg * R ^ (-a) *
          (Real.log (S + jp x) ^ q * Real.log (S + jp x) ^ (1 / 2 : ℝ)) := by
        ring_nf
      _ = Bq * Cg * R ^ (-a) * Real.log (S + jp x) ^ (q + 1 / 2) := by
        rw [← Real.rpow_add (hlogx x)]
  have htailm (x : ℝ) : ‖gm1 x‖ ≤ Bq * Cg * R ^ (-a) *
      Real.log (S + jp x) ^ (q + 1 / 2) := by
    change ‖Qm x * (w x - f x)‖ ≤ _
    rw [norm_mul]
    calc
      ‖Qm x‖ * ‖w x - f x‖ ≤
          (Bq * Real.log (S + jp x) ^ q) *
            (Cg * R ^ (-a) * Real.log (S + jp x) ^ (1 / 2 : ℝ)) :=
        mul_le_mul (hQm x) (htail x) (norm_nonneg _)
          (mul_nonneg hBq (Real.rpow_nonneg (by linarith [hLx x]) _))
      _ = Bq * Cg * R ^ (-a) *
          (Real.log (S + jp x) ^ q * Real.log (S + jp x) ^ (1 / 2 : ℝ)) := by
        ring_nf
      _ = Bq * Cg * R ^ (-a) * Real.log (S + jp x) ^ (q + 1 / 2) := by
        rw [← Real.rpow_add (hlogx x)]
  have hwcont : Continuous w := by
    exact (uL.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (uM.continuous.comp (continuous_const.prodMk continuous_id))
  have hQpc : Continuous Qp := by
    exact (continuous_nlsQplus p hp).comp (f := fun x : ℝ ↦ (uL (t, x), uM (t, x)))
      ((uL.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
        (uM.continuous.comp (continuous_const.prodMk continuous_id)))
  have hQmc : Continuous Qm := by
    have hc : Continuous (fun x : ℝ ↦ nlsQminus p (uL (t, x)) (uM (t, x))) :=
      (continuous_nlsQminus p hp).comp (f := fun x : ℝ ↦ (uL (t, x), uM (t, x)))
        ((uL.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
          (uM.continuous.comp (continuous_const.prodMk continuous_id)))
    fun_prop
  have hWw : weightedL1 2 w < ⊤ :=
    mass_weightedL1_log_finite γ S (2 * A₀) hγ hS (by positivity) w hw
  have hfc : Continuous f := by
    have hh := mass_lowPass_continuous R hRpos w hwcont hWw
    simpa [f] using hh
  have hrawpc : Continuous gp := by fun_prop
  have hrawmc : Continuous gm := by fun_prop
  have hgp0c : Continuous gp0 := by fun_prop
  have hgp1c : Continuous gp1 := by fun_prop
  have hgm0c : Continuous gm0 := by fun_prop
  have hgm1c : Continuous gm1 := by fun_prop
  have hrawpL1 : weightedL1 2 gp < ⊤ :=
    mass_weightedL1_log_finite v S (Bq * (2 * A₀)) hv hS (by positivity) gp hrawp
  have hrawmL1 : weightedL1 2 gm < ⊤ :=
    mass_weightedL1_log_finite v S (Bq * (2 * A₀)) hv hS (by positivity) gm hrawm
  have hgp0L1 : weightedL1 2 gp0 < ⊤ :=
    mass_weightedL1_log_finite v S (Bq * Bw) hv hS (mul_nonneg hBq hBw) gp0 hcorep
  have hgm0L1 : weightedL1 2 gm0 < ⊤ :=
    mass_weightedL1_log_finite v S (Bq * Bw) hv hS (mul_nonneg hBq hBw) gm0 hcorem
  have hgp1L1 : weightedL1 2 gp1 < ⊤ :=
    mass_weightedL1_log_finite (q + 1 / 2) S (Bq * Cg * R ^ (-a)) htailexp hS
      (by positivity) gp1 htailp
  have hgm1L1 : weightedL1 2 gm1 < ⊤ :=
    mass_weightedL1_log_finite (q + 1 / 2) S (Bq * Cg * R ^ (-a)) htailexp hS
      (by positivity) gm1 htailm
  have hgpSplit : gp = gp0 + gp1 := by
    funext x
    simp [gp, gp0, gp1]
    ring
  have hgmSplit : gm = gm0 + gm1 := by
    funext x
    simp [gm, gm0, gm1]
    ring
  have hLPp : lowPass R gp = lowPass R gp0 + lowPass R gp1 := by
    funext x
    rw [hgpSplit]
    exact mass_lowPass_add R hRpos gp0 gp1 hgp0c.aestronglyMeasurable
      hgp1c.aestronglyMeasurable hgp0L1 hgp1L1 x
  have hLPm : lowPass R gm = lowPass R gm0 + lowPass R gm1 := by
    funext x
    rw [hgmSplit]
    exact mass_lowPass_add R hRpos gm0 gm1 hgm0c.aestronglyMeasurable
      hgm1c.aestronglyMeasurable hgm0L1 hgm1L1 x
  have hconjrawc : Continuous (fun x ↦ starRingEnd ℂ (gm x)) := by fun_prop
  have hconjrawbound (x : ℝ) :
      ‖starRingEnd ℂ (gm x)‖ ≤ Bq * (2 * A₀) * Real.log (S + jp x) ^ v := by
    simpa using hrawm x
  have hconjrawL1 : weightedL1 2 (fun x ↦ starRingEnd ℂ (gm x)) < ⊤ :=
    mass_weightedL1_log_finite v S (Bq * (2 * A₀)) hv hS (by positivity)
      (fun x ↦ starRingEnd ℂ (gm x)) hconjrawbound
  have hnonlinEq :
      (fun x ↦ nlsNonlin p (uL (t, x)) - nlsNonlin p (uM (t, x))) =
        fun x ↦ gp x + starRingEnd ℂ (gm x) := by
    funext x
    rw [nlsNonlin_sub_eq p hp]
    simp [gp, gm, Qp, Qm, w, map_mul]
  have hLPnonlin :
      lowPass R (fun x ↦ nlsNonlin p (uL (t, x)) - nlsNonlin p (uM (t, x))) =
        lowPass R gp + lowPass R (fun x ↦ starRingEnd ℂ (gm x)) := by
    funext x
    rw [hnonlinEq]
    exact mass_lowPass_add R hRpos gp (fun x ↦ starRingEnd ℂ (gm x))
      hrawpc.aestronglyMeasurable hconjrawc.aestronglyMeasurable hrawpL1 hconjrawL1 x
  have hLPgmConj :
      lowPass R (fun x ↦ starRingEnd ℂ (gm x)) =
        fun x ↦ starRingEnd ℂ (lowPass R gm x) := by
    funext x
    exact lowPass_conj R gm x
  have hLPmCont : Continuous (lowPass R gm) :=
    mass_lowPass_continuous R hRpos gm hrawmc hrawmL1
  have hnonlinSigma :
      sigmaL2 R (lowPass R (fun x ↦ nlsNonlin p (uL (t, x)) - nlsNonlin p (uM (t, x)))) ≤
        sigmaL2 R (lowPass R gp) + sigmaL2 R (lowPass R gm) := by
    rw [hLPnonlin, hLPgmConj]
    calc
      sigmaL2 R (fun x ↦ lowPass R gp x + starRingEnd ℂ (lowPass R gm x)) ≤
          sigmaL2 R (lowPass R gp) +
            sigmaL2 R (fun x ↦ starRingEnd ℂ (lowPass R gm x)) := mass_sigma_add R _ _
      _ = sigmaL2 R (lowPass R gp) + sigmaL2 R (lowPass R gm) := by
        rw [mass_sigma_conj R (lowPass R gm) hLPmCont]
  have hsplitp : sigmaL2 R (lowPass R gp) ≤
      sigmaL2 R (lowPass R gp0) + sigmaL2 R (lowPass R gp1) := by
    rw [hLPp]
    exact mass_sigma_add R _ _
  have hsplitm : sigmaL2 R (lowPass R gm) ≤
      sigmaL2 R (lowPass R gm0) + sigmaL2 R (lowPass R gm1) := by
    rw [hLPm]
    exact mass_sigma_add R _ _
  have hsum4 :
      sigmaL2 R (lowPass R (fun x ↦ nlsNonlin p (uL (t, x)) - nlsNonlin p (uM (t, x)))) ≤
        (sigmaL2 R (lowPass R gp0) + sigmaL2 R (lowPass R gp1)) +
          (sigmaL2 R (lowPass R gm0) + sigmaL2 R (lowPass R gm1)) := by
    exact hnonlinSigma.trans (add_le_add hsplitp hsplitm)
  have hcaseAp := h₁ T hT R hR uL uM hgood (nlsQplus p) (Or.inl rfl) t ht
  have hcaseAm := h₁ T hT R hR uL uM hgood
    (fun a b ↦ starRingEnd ℂ (nlsQminus p a b)) (Or.inr rfl) t ht
  have hcaseBp := h₂ T hT R hR uL uM hgood (nlsQplus p) (Or.inl rfl) t ht
  have hcaseBm := h₂ T hT R hR uL uM hgood
    (fun a b ↦ starRingEnd ℂ (nlsQminus p a b)) (Or.inr rfl) t ht
  have hcorep : sigmaL2 R (lowPass R gp0) ≤
      ENNReal.ofReal (C₁ * Real.log S ^ q) * weightedMass R w ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (C₁ * Real.log S ^ v * R ^ (-10 : ℝ)) := by
    simpa [gp0, Qp, f, w, S, q, v] using hcaseAp
  have hcorem : sigmaL2 R (lowPass R gm0) ≤
      ENNReal.ofReal (C₁ * Real.log S ^ q) * weightedMass R w ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (C₁ * Real.log S ^ v * R ^ (-10 : ℝ)) := by
    simpa [gm0, Qm, f, w, S, q, v] using hcaseAm
  have htailp : sigmaL2 R (lowPass R gp1) ≤
      ENNReal.ofReal (C₂ * Real.log S ^ q) * weightedMass R w ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (C₂ * Real.log S ^ (p / 2) * R ^ e) := by
    simpa [gp1, Qp, f, w, S, q, e] using hcaseBp
  have htailm : sigmaL2 R (lowPass R gm1) ≤
      ENNReal.ofReal (C₂ * Real.log S ^ q) * weightedMass R w ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (C₂ * Real.log S ^ (p / 2) * R ^ e) := by
    simpa [gm1, Qm, f, w, S, q, e] using hcaseBm
  let C₀ := max C₁ C₂
  let M := weightedMass R w ^ (1 / 2 : ℝ)
  let A := ENNReal.ofReal (C₀ * Real.log S ^ q) * M
  let B := ENNReal.ofReal (C₀ * Real.log S ^ (p / 2) * R ^ e)
  let Target := A + B
  have hC₀ : 0 ≤ C₀ := le_trans (by linarith) (le_max_left C₁ C₂)
  have hC₁₀ : C₁ ≤ C₀ := le_max_left C₁ C₂
  have hC₂₀ : C₂ ≤ C₀ := le_max_right C₁ C₂
  have hlogPow : Real.log S ^ v ≤ Real.log S ^ (p / 2) :=
    Real.rpow_le_rpow_of_exponent_le hℓ hvle
  have hRpow : R ^ (-10 : ℝ) ≤ R ^ e :=
    Real.rpow_le_rpow_of_exponent_le hRone (by dsimp [e]; linarith)
  have htail₁ : C₁ * Real.log S ^ v * R ^ (-10 : ℝ) ≤
      C₀ * Real.log S ^ (p / 2) * R ^ e := by
    calc
      C₁ * Real.log S ^ v * R ^ (-10 : ℝ) ≤
          C₀ * Real.log S ^ v * R ^ (-10 : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₁₀
            (Real.rpow_nonneg (by linarith : 0 ≤ Real.log S) _))
          (Real.rpow_nonneg hRpos.le _)
      _ ≤ C₀ * Real.log S ^ (p / 2) * R ^ (-10 : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogPow hC₀) (Real.rpow_nonneg hRpos.le _)
      _ ≤ C₀ * Real.log S ^ (p / 2) * R ^ e :=
        mul_le_mul_of_nonneg_left hRpow
          (mul_nonneg hC₀ (Real.rpow_nonneg (by linarith : 0 ≤ Real.log S) _))
  have htail₂ : C₂ * Real.log S ^ (p / 2) * R ^ e ≤
      C₀ * Real.log S ^ (p / 2) * R ^ e :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₂₀
        (Real.rpow_nonneg (by linarith : 0 ≤ Real.log S) _))
      (Real.rpow_nonneg hRpos.le _)
  have hmain₁ : ENNReal.ofReal (C₁ * Real.log S ^ q) * M ≤ A := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC₁₀
        (Real.rpow_nonneg (by linarith : 0 ≤ Real.log S) _))
  have hmain₂ : ENNReal.ofReal (C₂ * Real.log S ^ q) * M ≤ A := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC₂₀
        (Real.rpow_nonneg (by linarith : 0 ≤ Real.log S) _))
  have hrem₁ : ENNReal.ofReal (C₁ * Real.log S ^ v * R ^ (-10 : ℝ)) ≤ B :=
    ENNReal.ofReal_le_ofReal htail₁
  have hrem₂ : ENNReal.ofReal (C₂ * Real.log S ^ (p / 2) * R ^ e) ≤ B :=
    ENNReal.ofReal_le_ofReal htail₂
  have hcorep' : sigmaL2 R (lowPass R gp0) ≤ Target := by
    dsimp [Target, A, B, M]
    exact hcorep.trans (add_le_add hmain₁ hrem₁)
  have hcorem' : sigmaL2 R (lowPass R gm0) ≤ Target := by
    dsimp [Target, A, B, M]
    exact hcorem.trans (add_le_add hmain₁ hrem₁)
  have htailp' : sigmaL2 R (lowPass R gp1) ≤ Target := by
    dsimp [Target, A, B, M]
    exact htailp.trans (add_le_add hmain₂ hrem₂)
  have htailm' : sigmaL2 R (lowPass R gm1) ≤ Target := by
    dsimp [Target, A, B, M]
    exact htailm.trans (add_le_add hmain₂ hrem₂)
  have hfour : Target + Target + Target + Target =
      ENNReal.ofReal (C * Real.log S ^ q) * M +
        ENNReal.ofReal (C * Real.log S ^ (p / 2) * R ^ e) := by
    have hcoeff₁ : 4 * C₀ * Real.log S ^ q = C * Real.log S ^ q := by
      dsimp [C, C₀]
    have hcoeff₂ : 4 * C₀ * Real.log S ^ (p / 2) * R ^ e =
        C * Real.log S ^ (p / 2) * R ^ e := by
      dsimp [C, C₀]
    calc
      Target + Target + Target + Target = (4 : ℝ≥0∞) * Target := by ring
      _ = ENNReal.ofReal 4 * Target := by norm_num
      _ = ENNReal.ofReal (4 * C₀ * Real.log S ^ q) * M +
          ENNReal.ofReal (4 * C₀ * Real.log S ^ (p / 2) * R ^ e) := by
        dsimp [Target, A, B]
        rw [mul_add]
        congr 1
        · rw [← mul_assoc]
          rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
          congr 1
          ring_nf
        · rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
          congr 1
          ring_nf
      _ = _ := by
        rw [hcoeff₁, hcoeff₂]
  calc
    sigmaL2 R (lowPass R
        (fun y ↦ nlsNonlin p (uL (t, y)) - nlsNonlin p (uM (t, y)))) ≤
        Target + Target + Target + Target := by
      calc
        _ ≤ (sigmaL2 R (lowPass R gp0) + sigmaL2 R (lowPass R gp1)) +
            (sigmaL2 R (lowPass R gm0) + sigmaL2 R (lowPass R gm1)) := hsum4
        _ ≤ (Target + Target) + (Target + Target) :=
          add_le_add (add_le_add hcorep' htailp') (add_le_add hcorem' htailm')
        _ = Target + Target + Target + Target := by ring
    _ = ENNReal.ofReal (C * Real.log S ^ q) * M +
        ENNReal.ofReal (C * Real.log S ^ (p / 2) * R ^ e) := hfour
    _ = _ := by rfl

/-- The differential inequality (5.16) in the proof of Proposition 5.4 (lines 1501–1504). -/
theorem abs_deriv_weightedMass_le (p : ℝ) (hp : 3 ≤ p) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 4) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ L : ℝ, 0 < L → ∀ T : ℝ, 1 ≤ T →
      ∀ R : ℝ, 10 ≤ R →
      ∀ (uL uM : C(ℝ × ℝ, ℂ)) (φL φM : C(ℝ, ℂ)),
        IsPeriodicNLSSolution p L φL uL → IsPeriodicNLSSolution p (L / 2) φM uM →
        goodEvent p δ A₀ T R uL uM → ∀ t ∈ Set.Icc (-T) T,
          |deriv (fun s ↦
              (weightedMass R (fun y ↦ uL (s, y) - uM (s, y))).toReal) t| ≤
            A * (Real.log (T + R) ^ (2 * (p - 1) / (p + 3)) *
                (weightedMass R (fun y ↦ uL (t, y) - uM (t, y))).toReal +
              R ^ (-1 + 8 * δ) * Real.log (T + R) ^ p) := by
  obtain ⟨Cnl, hCnl, hnl⟩ :=
    mass_nonlinearity_lowpass_bound p hp δ hδ0 hδ A₀ hA₀
  obtain ⟨Cd, hCd, hder⟩ := sigmaL2_lowPassD_one_le 10 (by norm_num)
  obtain ⟨Cw, hCw, hwL1⟩ :=
    weightedL1_le_of_norm_le_log 10 (2 / (p + 3)) (by norm_num) (by positivity)
  obtain ⟨Cw₂, hCw₂, hwL12⟩ :=
    weightedL1_le_of_norm_le_log 2 (2 / (p + 3)) (by norm_num) (by positivity)
  let γ := 2 / (p + 3)
  let q := 2 * (p - 1) / (p + 3)
  let e := -(1 / 2 : ℝ) + 4 * δ
  let b := Cw * (2 * A₀)
  let A := 1 + 3 * Cd + 3 * Cnl + Cd * b ^ 2 + Cnl
  have hA : 1 ≤ A := by
    dsimp [A]
    have hCd0 : 0 ≤ Cd := le_of_lt hCd
    have hCnl0 : 0 ≤ Cnl := by linarith
    have hprod : 0 ≤ Cd * b ^ 2 := mul_nonneg hCd0 (sq_nonneg b)
    linarith
  refine ⟨A, hA, ?_⟩
  intro L hL T hT R hR uL uM φL φM hsL hsM hgood t ht
  let S := T + R
  let w : ℝ → ℂ := fun x ↦ uL (t, x) - uM (t, x)
  let f := lowPass R w
  let d := lowPassD 1 R w
  let n := lowPass R (fun x ↦ nlsNonlin p (uL (t, x)) - nlsNonlin p (uM (t, x)))
  let ℓ := Real.log S
  let X := (sigmaL2 R f).toReal
  have hRpos : 0 < R := by linarith
  have hS : 10 ≤ S := by dsimp [S]; linarith
  have hℓ : 1 ≤ ℓ := by
    dsimp [ℓ, S]
    have he : Real.exp 1 ≤ T + R := by
      have hexp := Real.exp_one_lt_three
      linarith
    calc
      1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ Real.log (T + R) := Real.log_le_log (Real.exp_pos _) he
  have hℓpos : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hq : 0 ≤ q := by
    dsimp [q]
    apply div_nonneg
    · linarith
    · linarith
  have hγp : 2 * γ ≤ p := by
    dsimp [γ]
    have hpden : 0 < p + 3 := by linarith
    rw [show 2 * (2 / (p + 3)) = 4 / (p + 3) by ring]
    apply (div_le_iff₀ hpden).2
    nlinarith
  have hlogγ : ℓ ^ (2 * γ) ≤ ℓ ^ p := Real.rpow_le_rpow_of_exponent_le hℓ hγp
  have hwcont : Continuous w :=
    (uL.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (uM.continuous.comp (continuous_const.prodMk continuous_id))
  have hwmeas : AEStronglyMeasurable w volume := hwcont.aestronglyMeasurable
  have hwpoint (x : ℝ) : ‖w x‖ ≤ 2 * A₀ * Real.log (S + jp x) ^ γ := by
    have hL := hgood.1.1 t ht x
    have hM := hgood.2.1 t ht x
    have hsub : ‖w x‖ ≤ ‖uL (t, x)‖ + ‖uM (t, x)‖ := norm_sub_le _ _
    dsimp [w, S, γ]
    linarith only [hL, hM, hsub]
  have hL1bound := hwL1 S hS (2 * A₀) (by positivity) w hwpoint
  have hL12bound := hwL12 S hS (2 * A₀) (by positivity) w hwpoint
  have hL1finite : weightedL1 10 w < ⊤ :=
    lt_of_le_of_lt hL1bound ENNReal.ofReal_lt_top
  have hL12finite : weightedL1 2 w < ⊤ :=
    lt_of_le_of_lt hL12bound ENNReal.ofReal_lt_top
  have hwboundReal : (weightedL1 10 w).toReal ≤ b * ℓ ^ γ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL1bound
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ Cw * (2 * A₀) * Real.log S ^ γ)] at hh
    simpa [b, γ, S] using hh
  have hmfinite := weightedMass_lt_top_of_periodic p L hL R hRpos uL uM φL φM hsL hsM t
  have hmassEq := weightedMass_eq_sigmaL2_sq R w hwmeas
  have hfFinite : sigmaL2 R f < ⊤ := by
    have hpow : sigmaL2 R f ^ 2 < ⊤ := by rw [← hmassEq]; exact hmfinite
    exact (ENNReal.pow_lt_top_iff.mp hpow).resolve_right (by norm_num)
  have hXnonneg : 0 ≤ X := ENNReal.toReal_nonneg
  have hmassX : (weightedMass R w).toReal = X ^ 2 := by
    dsimp [X, f]
    rw [hmassEq, ENNReal.toReal_pow]
  have hroot : weightedMass R w ^ (1 / 2 : ℝ) = sigmaL2 R f :=
    mass_sqrt_eq_sigma R w hwmeas
  have hnBound := hnl T hT R hR uL uM hgood t ht
  have hnFinite : sigmaL2 R n < ⊤ := by
    have hmain : ENNReal.ofReal (Cnl * ℓ ^ q) * weightedMass R w ^ (1 / 2 : ℝ) < ⊤ := by
      rw [hroot]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfFinite
    have htail : ENNReal.ofReal (Cnl * ℓ ^ (p / 2) * R ^ e) < ⊤ :=
      ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hnBound (ENNReal.add_lt_top.mpr ⟨hmain, htail⟩)
  have hDineq := hder R hR w hwmeas
  have hDfinite : sigmaL2 R d < ⊤ := by
    have hfirst : ENNReal.ofReal R * sigmaL2 R f < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfFinite
    have hsecond : ENNReal.ofReal (R ^ (-10 : ℝ)) * weightedL1 10 w < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL1finite
    have hsum := ENNReal.add_lt_top.mpr ⟨hfirst, hsecond⟩
    have htop := ENNReal.mul_lt_top (show ENNReal.ofReal Cd < ⊤ from ENNReal.ofReal_lt_top) hsum
    exact lt_of_le_of_lt hDineq htop
  have hDreal : (sigmaL2 R d).toReal ≤ Cd * (R * X + R ^ (-10 : ℝ) * b * ℓ ^ γ) := by
    have hfirst : ENNReal.ofReal R * sigmaL2 R f < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfFinite
    have hsecond : ENNReal.ofReal (R ^ (-10 : ℝ)) * weightedL1 10 w < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL1finite
    have hsum := ENNReal.add_lt_top.mpr ⟨hfirst, hsecond⟩
    have htop := ENNReal.mul_lt_top (show ENNReal.ofReal Cd < ⊤ from ENNReal.ofReal_lt_top) hsum
    have hh := ENNReal.toReal_mono htop.ne hDineq
    have hwRpow : 0 ≤ R ^ (-10 : ℝ) := Real.rpow_nonneg hRpos.le _
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hfirst.ne hsecond.ne,
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hCd.le, ENNReal.toReal_ofReal hRpos.le,
      ENNReal.toReal_ofReal hwRpow] at hh
    have hW := hwboundReal
    have hcoeff : 0 ≤ R ^ (-10 : ℝ) * Cd :=
      mul_nonneg (Real.rpow_nonneg hRpos.le _) (le_of_lt hCd)
    dsimp [X] at hh ⊢
    nlinarith [mul_le_mul_of_nonneg_left hW hcoeff]
  have hfcont : Continuous f := mass_lowPass_continuous R hRpos w hwcont hL12finite
  have hdcont : Continuous d :=
    continuous_lowPassD 1 R hRpos 2 w hwmeas hL12finite
  have hnc : Continuous fun x ↦
      nlsNonlin p (uL (t, x)) - nlsNonlin p (uM (t, x)) :=
    ((continuous_nlsNonlin p (by linarith : 1 ≤ p)).comp
      (uL.continuous.comp (continuous_const.prodMk continuous_id))).sub
    ((continuous_nlsNonlin p (by linarith : 1 ≤ p)).comp
      (uM.continuous.comp (continuous_const.prodMk continuous_id)))
  have hNpoint (x : ℝ) :
      ‖nlsNonlin p (uL (t, x)) - nlsNonlin p (uM (t, x))‖ ≤
        2 * A₀ ^ p * Real.log (S + jp x) ^ (γ * p) := by
    have hL := hgood.1.1 t ht x
    have hM := hgood.2.1 t ht x
    have hxlog : 1 ≤ Real.log (S + jp x) := mass_log_ge_one S x hS
    have hlognonneg : 0 ≤ Real.log (S + jp x) := by linarith
    have hLnonneg : 0 ≤ A₀ * Real.log (S + jp x) ^ γ :=
      mul_nonneg (le_trans (by norm_num) hA₀) (Real.rpow_nonneg hlognonneg _)
    have hLn := norm_nlsNonlin p (by linarith : 1 ≤ p) (uL (t, x))
    have hMn := norm_nlsNonlin p (by linarith : 1 ≤ p) (uM (t, x))
    have hLp : ‖uL (t, x)‖ ^ p ≤ (A₀ * Real.log (S + jp x) ^ γ) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hL (le_trans (by norm_num) hp)
    have hMp : ‖uM (t, x)‖ ^ p ≤ (A₀ * Real.log (S + jp x) ^ γ) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hM (le_trans (by norm_num) hp)
    have hfactor : (A₀ * Real.log (S + jp x) ^ γ) ^ p =
        A₀ ^ p * Real.log (S + jp x) ^ (γ * p) := by
      rw [Real.mul_rpow (le_trans (by norm_num) hA₀)
        (Real.rpow_nonneg hlognonneg γ)]
      rw [← Real.rpow_mul hlognonneg]
    calc
      _ ≤ ‖nlsNonlin p (uL (t, x))‖ + ‖nlsNonlin p (uM (t, x))‖ := norm_sub_le _ _
      _ = ‖uL (t, x)‖ ^ p + ‖uM (t, x)‖ ^ p := by rw [hLn, hMn]
      _ ≤ (A₀ * Real.log (S + jp x) ^ γ) ^ p +
          (A₀ * Real.log (S + jp x) ^ γ) ^ p := add_le_add hLp hMp
      _ = 2 * A₀ ^ p * Real.log (S + jp x) ^ (γ * p) := by rw [hfactor]; ring
  have hNfinite : weightedL1 2
      (fun x ↦ nlsNonlin p (uL (t, x)) - nlsNonlin p (uM (t, x))) < ⊤ :=
    mass_weightedL1_log_finite (γ * p) S (2 * A₀ ^ p)
      (by positivity) hS (by positivity) _ hNpoint
  have hncont : Continuous n := mass_lowPass_continuous R hRpos _ hnc hNfinite
  have hσcont : Continuous (sigmaWeight R) := by
    unfold sigmaWeight jp
    fun_prop
  have hσdiff : ContDiff ℝ 1 (sigmaWeight R) := by
    unfold sigmaWeight jp
    have hbase : ContDiff ℝ 1 (fun x : ℝ ↦ 1 + (x / R) ^ 2) := by fun_prop
    exact ((hbase.sqrt (fun x ↦ ne_of_gt (by positivity))).neg).exp
  have hσderivcont : Continuous (deriv (sigmaWeight R)) :=
    hσdiff.continuous_deriv_one
  let c : ℝ → ℝ := fun x ↦ deriv (sigmaWeight R) x / sigmaWeight R x
  have hccont : Continuous c := by
    dsimp [c]
    exact hσderivcont.div hσcont (fun x ↦ ne_of_gt (Real.exp_pos _))
  have hcbound (x : ℝ) : |c x| ≤ R⁻¹ := by
    dsimp [c]
    have hσpos : 0 < sigmaWeight R x := by
      unfold sigmaWeight
      exact Real.exp_pos _
    rw [abs_div, abs_of_pos hσpos]
    apply (div_le_iff₀ hσpos).2
    simpa [mul_comm] using abs_deriv_sigmaWeight_le R hRpos x
  let nl := fun x ↦ nlsQplus p (uL (t, x)) (uM (t, x)) * w x +
      nlsQminus p (uL (t, x)) (uM (t, x)) * starRingEnd ℂ (w x)
  have hnlEq (x : ℝ) : nl x =
      nlsNonlin p (uL (t, x)) - nlsNonlin p (uM (t, x)) := by
    symm
    exact nlsNonlin_sub_eq p hp (uL (t, x)) (uM (t, x))
  have hnlpass : lowPass R nl = n := by
    funext x
    rw [show nl = fun y ↦ nlsNonlin p (uL (t, y)) - nlsNonlin p (uM (t, y)) by
      funext y
      exact hnlEq y]
  have hderiv := hasDerivAt_weightedMass p hp L hL R hRpos uL uM φL φM hsL hsM t
  have hderivEq := hderiv.deriv
  have hlinEq :
      (∫ x, (starRingEnd ℂ (f x) * d x).im * deriv (sigmaWeight R) x) =
        ∫ x, (starRingEnd ℂ (f x) * d x).im * c x * sigmaWeight R x := by
    apply integral_congr_ae
    filter_upwards with x
    dsimp [c]
    have hσpos : 0 < sigmaWeight R x := by
      unfold sigmaWeight
      exact Real.exp_pos _
    field_simp [ne_of_gt hσpos]
  have hlin := mass_abs_weighted_im_integral_le R f d hfcont hdcont hfFinite hDfinite
    c hccont R⁻¹ (by positivity) hcbound
  have hlinBound :
      |∫ x, (starRingEnd ℂ (f x) * d x).im * deriv (sigmaWeight R) x| ≤
        R⁻¹ * X * (sigmaL2 R d).toReal := by
    rw [hlinEq]
    simpa [X, mul_assoc] using hlin
  have hnonlin := mass_abs_weighted_im_integral_le R f n hfcont hncont hfFinite hnFinite
    (fun _ ↦ 1) continuous_const 1 (by norm_num) (by intro x; norm_num)
  have hnonlinBound :
      |∫ x, (starRingEnd ℂ (f x) * n x).im * sigmaWeight R x| ≤
        X * (sigmaL2 R n).toReal := by
    simpa [X, mul_assoc] using hnonlin
  have hrootFinite : weightedMass R w ^ (1 / 2 : ℝ) < ⊤ := by
    rw [hroot]
    exact hfFinite
  have hnmainFinite :
      ENNReal.ofReal (Cnl * ℓ ^ q) * weightedMass R w ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrootFinite
  have hntailFinite : ENNReal.ofReal (Cnl * ℓ ^ (p / 2) * R ^ e) < ⊤ :=
    ENNReal.ofReal_lt_top
  have hnreal :
      (sigmaL2 R n).toReal ≤ Cnl * (ℓ ^ q * X + ℓ ^ (p / 2) * R ^ e) := by
    have hh := ENNReal.toReal_mono
      (ENNReal.add_lt_top.mpr ⟨hnmainFinite, hntailFinite⟩).ne hnBound
    have hmainpos : 0 ≤ Cnl * ℓ ^ q := by positivity
    have htailpos : 0 ≤ Cnl * ℓ ^ (p / 2) * R ^ e := by positivity
    rw [ENNReal.toReal_add hnmainFinite.ne hntailFinite.ne,
      ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hmainpos, ENNReal.toReal_ofReal htailpos,
      hroot] at hh
    dsimp [X] at hh ⊢
    linarith only [hh]
  have hℓq : 1 ≤ ℓ ^ q := Real.one_le_rpow hℓ hq
  have hRone : 1 ≤ R := by linarith
  let rtail := -1 + 8 * δ
  have htailExp : -22 ≤ rtail := by dsimp [rtail]; linarith
  have hRtail : R ^ (-22 : ℝ) ≤ R ^ rtail :=
    Real.rpow_le_rpow_of_exponent_le hRone htailExp
  have htailLog : R ^ (-22 : ℝ) * ℓ ^ (2 * γ) ≤ R ^ rtail * ℓ ^ p := by
    exact mul_le_mul hRtail hlogγ (Real.rpow_nonneg hℓpos.le _)
      (Real.rpow_nonneg hRpos.le _)
  have hInvProd : R⁻¹ * R ^ (-10 : ℝ) = R ^ (-11 : ℝ) := by
    rw [← Real.rpow_neg_one R, ← Real.rpow_add hRpos]
    congr 1
    norm_num
  let Y := b * R ^ (-11 : ℝ) * ℓ ^ γ
  have hYsq : Y ^ 2 = b ^ 2 * R ^ (-22 : ℝ) * ℓ ^ (2 * γ) := by
    dsimp [Y]
    rw [mul_pow, mul_pow]
    have hRpow : (R ^ (-11 : ℝ)) ^ 2 = R ^ (-22 : ℝ) := by
      rw [← Real.rpow_natCast (R ^ (-11 : ℝ)) 2, ← Real.rpow_mul hRpos.le]
      congr 1
      norm_num
    have hℓpow : (ℓ ^ γ) ^ 2 = ℓ ^ (2 * γ) := by
      rw [← Real.rpow_natCast (ℓ ^ γ) 2, ← Real.rpow_mul hℓpos.le]
      congr 1
      ring
    rw [hRpow, hℓpow]
  have hYbound : Y ^ 2 ≤ b ^ 2 * R ^ rtail * ℓ ^ p := by
    rw [hYsq]
    calc
      b ^ 2 * R ^ (-22 : ℝ) * ℓ ^ (2 * γ) =
          b ^ 2 * (R ^ (-22 : ℝ) * ℓ ^ (2 * γ)) := by ring
      _ ≤ b ^ 2 * (R ^ rtail * ℓ ^ p) :=
        mul_le_mul_of_nonneg_left htailLog (sq_nonneg b)
      _ = _ := by ring
  have hyoungY : 2 * X * Y ≤ X ^ 2 + Y ^ 2 := mass_young X Y
  have hlinExpand :
      2 * (R⁻¹ * X * (Cd * (R * X + R ^ (-10 : ℝ) * b * ℓ ^ γ))) =
        Cd * (2 * X ^ 2 + 2 * X * Y) := by
    calc
      _ = 2 * Cd * (R⁻¹ * R) * X ^ 2 +
          2 * Cd * b * (R⁻¹ * R ^ (-10 : ℝ)) * X * ℓ ^ γ := by ring
      _ = Cd * (2 * X ^ 2 + 2 * X * Y) := by
        rw [inv_mul_cancel₀ hRpos.ne', hInvProd]
        dsimp [Y]
        ring
  have hlinScalar :
      2 * (R⁻¹ * X * (Cd * (R * X + R ^ (-10 : ℝ) * b * ℓ ^ γ))) ≤
        3 * Cd * ℓ ^ q * X ^ 2 + Cd * b ^ 2 * R ^ rtail * ℓ ^ p := by
    rw [hlinExpand]
    calc
      Cd * (2 * X ^ 2 + 2 * X * Y) ≤ Cd * (3 * ℓ ^ q * X ^ 2 + Y ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hCd)
        exact mass_young_log X Y (ℓ ^ q) hℓq
      _ ≤ Cd * (3 * ℓ ^ q * X ^ 2 + b ^ 2 * R ^ rtail * ℓ ^ p) :=
        mul_le_mul_of_nonneg_left
          (by simpa [add_comm] using add_le_add_left hYbound (3 * ℓ ^ q * X ^ 2))
          (le_of_lt hCd)
      _ = 3 * Cd * ℓ ^ q * X ^ 2 + Cd * b ^ 2 * R ^ rtail * ℓ ^ p := by ring
  let Z := ℓ ^ (p / 2) * R ^ e
  have hZsq : Z ^ 2 = ℓ ^ p * R ^ rtail := by
    dsimp [Z]
    rw [mul_pow]
    have hℓpow : (ℓ ^ (p / 2)) ^ 2 = ℓ ^ p := by
      rw [← Real.rpow_natCast (ℓ ^ (p / 2)) 2, ← Real.rpow_mul hℓpos.le]
      congr 1
      ring
    have hRpow : (R ^ e) ^ 2 = R ^ rtail := by
      rw [← Real.rpow_natCast (R ^ e) 2, ← Real.rpow_mul hRpos.le]
      congr 1
      dsimp [rtail, e]
      ring
    rw [hℓpow, hRpow]
  have hyoungZ : 2 * X * Z ≤ X ^ 2 + Z ^ 2 := mass_young X Z
  have hnonlinScalar :
      2 * X * (Cnl * (ℓ ^ q * X + Z)) ≤
        3 * Cnl * ℓ ^ q * X ^ 2 + Cnl * R ^ rtail * ℓ ^ p := by
    calc
      2 * X * (Cnl * (ℓ ^ q * X + Z)) =
          Cnl * (2 * ℓ ^ q * X ^ 2 + 2 * X * Z) := by ring
      _ ≤ Cnl * (3 * ℓ ^ q * X ^ 2 + Z ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mass_young_log_scaled X Z (ℓ ^ q) hℓq
      _ = 3 * Cnl * ℓ ^ q * X ^ 2 + Cnl * R ^ rtail * ℓ ^ p := by
        rw [hZsq]
        ring
  let Ilin := ∫ x, (starRingEnd ℂ (f x) * d x).im * deriv (sigmaWeight R) x
  let Inl := ∫ x, (starRingEnd ℂ (f x) * n x).im * sigmaWeight R x
  have hnlpass' : lowPass R (fun x ↦
      nlsQplus p (uL (t, x)) (uM (t, x)) * (uL (t, x) - uM (t, x)) +
        nlsQminus p (uL (t, x)) (uM (t, x)) * starRingEnd ℂ (uL (t, x) - uM (t, x))) = n := by
    simpa [nl, w] using hnlpass
  have hderivEq' :
      deriv (fun s ↦ (weightedMass R (fun y ↦ uL (s, y) - uM (s, y))).toReal) t =
        2 * Ilin + 2 * Inl := by
    rw [hderivEq, hnlpass']
  have hderivAbs :
      |deriv (fun s ↦ (weightedMass R (fun y ↦ uL (s, y) - uM (s, y))).toReal) t| ≤
        2 * |Ilin| + 2 * |Inl| := by
    rw [hderivEq']
    calc
      |2 * Ilin + 2 * Inl| ≤ |2 * Ilin| + |2 * Inl| := abs_add_le _ _
      _ = 2 * |Ilin| + 2 * |Inl| := by rw [abs_mul, abs_mul]; norm_num
  have hlinearEstimate : 2 * |Ilin| ≤
      3 * Cd * ℓ ^ q * X ^ 2 + Cd * b ^ 2 * R ^ rtail * ℓ ^ p := by
    dsimp [Ilin]
    calc
      _ ≤ 2 * (R⁻¹ * X * (sigmaL2 R d).toReal) :=
        mul_le_mul_of_nonneg_left hlinBound (by norm_num)
      _ ≤ 2 * (R⁻¹ * X * (Cd * (R * X + R ^ (-10 : ℝ) * b * ℓ ^ γ))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hDreal (mul_nonneg (inv_nonneg.mpr hRpos.le) hXnonneg)
      _ ≤ _ := hlinScalar
  have hnonlinearEstimate : 2 * |Inl| ≤
      3 * Cnl * ℓ ^ q * X ^ 2 + Cnl * R ^ rtail * ℓ ^ p := by
    dsimp [Inl]
    calc
      _ ≤ 2 * (X * (sigmaL2 R n).toReal) :=
        mul_le_mul_of_nonneg_left hnonlinBound (by norm_num)
      _ ≤ 2 * (X * (Cnl * (ℓ ^ q * X + Z))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hnreal hXnonneg
      _ = 2 * X * (Cnl * (ℓ ^ q * X + Z)) := by ring
      _ ≤ _ := hnonlinScalar
  have hCnl0 : 0 ≤ Cnl := by linarith
  have hCd0 : 0 ≤ Cd := le_of_lt hCd
  have htail0 : 0 ≤ R ^ rtail * ℓ ^ p :=
    mul_nonneg (Real.rpow_nonneg hRpos.le _) (Real.rpow_nonneg hℓpos.le _)
  have hA₁ : 3 * Cd + 3 * Cnl ≤ A := by
    have heq : A = (3 * Cd + 3 * Cnl) + (1 + Cd * b ^ 2 + Cnl) := by
      dsimp [A]
      ring
    rw [heq]
    exact le_add_of_nonneg_right (by positivity)
  have hA₂ : Cd * b ^ 2 + Cnl ≤ A := by
    have heq : A = (Cd * b ^ 2 + Cnl) + (1 + 3 * Cd + 3 * Cnl) := by
      dsimp [A]
      ring
    rw [heq]
    exact le_add_of_nonneg_right (by positivity)
  have hmassFactor : 0 ≤ ℓ ^ q * X ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hℓpos.le _) (sq_nonneg X)
  have hderivBound :
      |deriv (fun s ↦ (weightedMass R (fun y ↦ uL (s, y) - uM (s, y))).toReal) t| ≤
        A * (ℓ ^ q * (weightedMass R w).toReal + R ^ rtail * ℓ ^ p) := by
    calc
      _ ≤ 2 * |Ilin| + 2 * |Inl| := hderivAbs
      _ ≤ (3 * Cd * ℓ ^ q * X ^ 2 + Cd * b ^ 2 * R ^ rtail * ℓ ^ p) +
          (3 * Cnl * ℓ ^ q * X ^ 2 + Cnl * R ^ rtail * ℓ ^ p) :=
        add_le_add hlinearEstimate hnonlinearEstimate
      _ = (3 * Cd + 3 * Cnl) * (ℓ ^ q * X ^ 2) +
          (Cd * b ^ 2 + Cnl) * (R ^ rtail * ℓ ^ p) := by ring
      _ ≤ A * (ℓ ^ q * X ^ 2 + R ^ rtail * ℓ ^ p) :=
        mass_absorb_two_coefficients _ _ _ _ _ hA₁ hA₂ hmassFactor htail0
      _ = A * (ℓ ^ q * (weightedMass R w).toReal + R ^ rtail * ℓ ^ p) := by
        rw [← hmassX]
  simpa [S, ℓ, q, rtail, w] using hderivBound

private lemma mass_gronwall_bound_le (m K ε d : ℝ) (hK : 1 ≤ K)
    (hε : 0 ≤ ε) (hd : 0 ≤ d) :
    gronwallBound m K ε d ≤ Real.exp (K * d) * (m + ε) := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hExp : 1 ≤ Real.exp (K * d) :=
    Real.one_le_exp (mul_nonneg hKpos.le hd)
  have hdiv : ε / K ≤ ε := by
    apply (div_le_iff₀ hKpos).2
    calc
      ε = ε * 1 := by ring
      _ ≤ ε * K := mul_le_mul_of_nonneg_left hK hε
  have hprod : ε / K * (Real.exp (K * d) - 1) ≤ ε * Real.exp (K * d) := by
    apply mul_le_mul hdiv (by linarith [hExp]) (by linarith [hExp]) hε
  rw [gronwallBound_of_K_ne_0 hKpos.ne']
  calc
    m * Real.exp (K * d) + ε / K * (Real.exp (K * d) - 1) ≤
        m * Real.exp (K * d) + ε * Real.exp (K * d) :=
      by simpa [add_comm] using add_le_add_right hprod (m * Real.exp (K * d))
    _ = Real.exp (K * d) * (m + ε) := by ring

/-- `difference:prop-main` (lines 1478–1491). -/
theorem weightedMass_le_of_goodEvent (p : ℝ) (hp : 3 ≤ p) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 4) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ A₂ : ℝ, 1 ≤ A₂ ∧ ∀ L : ℝ, 0 < L → ∀ T : ℝ, 1 ≤ T →
      ∀ R : ℝ, 10 ≤ R →
      ∀ (uL uM : C(ℝ × ℝ, ℂ)) (φL φM : C(ℝ, ℂ)),
        IsPeriodicNLSSolution p L φL uL → IsPeriodicNLSSolution p (L / 2) φM uM →
        goodEvent p δ A₀ T R uL uM → ∀ t ∈ Set.Icc (-T) T, ∀ t₀ ∈ Set.Icc (-T) T,
          weightedMass R (fun y ↦ uL (t, y) - uM (t, y)) ≤
            ENNReal.ofReal
                (Real.exp (A₂ * Real.log (T + R) ^ (2 * (p - 1) / (p + 3)) * |t - t₀|)) *
              (weightedMass R (fun y ↦ uL (t₀, y) - uM (t₀, y)) +
                ENNReal.ofReal (A₂ * R ^ (-1 + 8 * δ) * Real.log (T + R) ^ p)) := by
  obtain ⟨A₂, hA₂, hderivBound⟩ :=
    abs_deriv_weightedMass_le p hp δ hδ0 hδ A₀ hA₀
  refine ⟨A₂, hA₂, ?_⟩
  intro L hL T hT R hR uL uM φL φM hsL hsM hgood t ht t₀ ht₀
  let S := T + R
  let q := 2 * (p - 1) / (p + 3)
  let rtail := -1 + 8 * δ
  let m := fun s : ℝ ↦ (weightedMass R (fun y ↦ uL (s, y) - uM (s, y))).toReal
  let K := A₂ * Real.log S ^ q
  let ε := A₂ * R ^ rtail * Real.log S ^ p
  have hRpos : 0 < R := by linarith
  have hS : 10 ≤ S := by dsimp [S]; linarith
  have hℓ : 1 ≤ Real.log S := by
    dsimp [S]
    have hexp : Real.exp 1 ≤ T + R := by
      have hh := Real.exp_one_lt_three
      linarith
    calc
      1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ Real.log (T + R) := Real.log_le_log (Real.exp_pos _) hexp
  have hq : 0 ≤ q := by
    dsimp [q]
    apply div_nonneg
    · linarith
    · linarith
  have hℓq : 1 ≤ Real.log S ^ q := Real.one_le_rpow hℓ hq
  have hK : 1 ≤ K := by
    dsimp [K]
    calc
      1 = 1 * 1 := by ring
      _ ≤ A₂ * Real.log S ^ q :=
        mul_le_mul hA₂ hℓq (by norm_num) (by linarith)
  have hε : 0 ≤ ε := by
    dsimp [ε]
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hRpos.le _))
      (Real.rpow_nonneg (by linarith) _)
  have hmassNonneg (s : ℝ) : 0 ≤ m s := by
    dsimp [m]
    exact ENNReal.toReal_nonneg
  have hmassFinite (s : ℝ) :
      weightedMass R (fun y ↦ uL (s, y) - uM (s, y)) < ⊤ :=
    weightedMass_lt_top_of_periodic p L hL R hRpos uL uM φL φM hsL hsM s
  have hmassEq (s : ℝ) :
      weightedMass R (fun y ↦ uL (s, y) - uM (s, y)) = ENNReal.ofReal (m s) := by
    rw [← ENNReal.ofReal_toReal (ne_of_lt (hmassFinite s))]
  have hMassDeriv (s : ℝ) : HasDerivAt m (deriv m s) s := by
    have hh := hasDerivAt_weightedMass p hp L hL R hRpos uL uM φL φM hsL hsM s
    convert hh using 1
    simpa [m] using hh.deriv
  have hmcont : Continuous m :=
    continuous_iff_continuousAt.mpr fun s ↦ (hMassDeriv s).continuousAt
  have hdiff : ∀ s ∈ Set.Icc (-T) T,
      |deriv m s| ≤ A₂ * (Real.log S ^ q * m s + R ^ rtail * Real.log S ^ p) := by
    intro s hs
    have hh := hderivBound L hL T hT R hR uL uM φL φM hsL hsM hgood s hs
    simpa [m, S, q, rtail] using hh
  have hderivBoundNorm : ∀ s ∈ Set.Icc (-T) T,
      ‖deriv m s‖ ≤ K * ‖m s‖ + ε := by
    intro s hs
    have hh := hdiff s hs
    have hmnorm : ‖m s‖ = m s := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hmassNonneg s)]
    calc
      ‖deriv m s‖ = |deriv m s| := by rw [Real.norm_eq_abs]
      _ ≤ A₂ * (Real.log S ^ q * m s + R ^ rtail * Real.log S ^ p) := hh
      _ = K * ‖m s‖ + ε := by rw [hmnorm]; dsimp [K, ε]; ring
  have hReal : m t ≤ Real.exp (K * |t - t₀|) * (m t₀ + ε) := by
    by_cases hforward : t₀ ≤ t
    · have hForwardWithin (s : ℝ) (hs : s ∈ Set.Ico t₀ t) :
          HasDerivWithinAt m (deriv m s) (Set.Ici s) s :=
        (hMassDeriv s).hasDerivWithinAt
      have hForwardBound (s : ℝ) (hs : s ∈ Set.Ico t₀ t) :
          ‖deriv m s‖ ≤ K * ‖m s‖ + ε :=
        hderivBoundNorm s ⟨le_trans ht₀.1 hs.1, hs.2.le.trans ht.2⟩
      have hInit : ‖m t₀‖ ≤ m t₀ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hmassNonneg t₀)]
      have hGr := norm_le_gronwallBound_of_norm_deriv_right_le
        (δ := m t₀) (K := K) (ε := ε) (a := t₀) (b := t)
        hmcont.continuousOn hForwardWithin hInit hForwardBound
      have hG := hGr t ⟨hforward, le_rfl⟩
      have hd : 0 ≤ t - t₀ := sub_nonneg.mpr hforward
      have habs : |t - t₀| = t - t₀ := abs_of_nonneg hd
      have hmajor := mass_gronwall_bound_le (m t₀) K ε (t - t₀) hK hε hd
      have hmtnonneg := hmassNonneg t
      have hnorm : ‖m t‖ = m t := by rw [Real.norm_eq_abs, abs_of_nonneg hmtnonneg]
      rw [hnorm] at hG
      exact hG.trans (by simpa [habs] using hmajor)
    · have hback : t ≤ t₀ := le_of_not_ge hforward
      let mref := fun s : ℝ ↦ m (-s)
      have hRefFormula (s : ℝ) : HasDerivAt mref (-deriv m (-s)) s := by
        simpa [mref, Function.comp_def, mul_comm] using
          (hMassDeriv (-s)).comp s (hasDerivAt_neg s)
      have hRefHas (s : ℝ) : HasDerivAt mref (deriv mref s) s :=
        (hRefFormula s).congr_deriv (hRefFormula s).deriv.symm
      have hRefCont : Continuous mref := hmcont.comp continuous_neg
      have hRefWithin (s : ℝ) (hs : s ∈ Set.Ico (-t₀) (-t)) :
          HasDerivWithinAt mref (deriv mref s) (Set.Ici s) s :=
        (hRefHas s).hasDerivWithinAt
      have hRefBound : ∀ s ∈ Set.Ico (-t₀) (-t),
          ‖deriv mref s‖ ≤ K * ‖mref s‖ + ε := by
        intro s hs
        have htime : -s ∈ Set.Icc (-T) T := by
          constructor <;> have := hs.1 <;> have := hs.2 <;>
            have htlo := ht.1 <;> have hthigh := ht.2 <;>
            have ht₀lo := ht₀.1 <;> have ht₀high := ht₀.2 <;> linarith
        have hh := hderivBoundNorm (-s) htime
        have hderivEq : deriv mref s = -deriv m (-s) := (hRefFormula s).deriv
        have hmnorm : ‖mref s‖ = ‖m (-s)‖ := rfl
        rw [hderivEq, norm_neg, hmnorm]
        exact hh
      have hRefInit : ‖mref (-t₀)‖ ≤ m t₀ := by
        simp [mref, Real.norm_eq_abs, abs_of_nonneg (hmassNonneg t₀)]
      have hGr := norm_le_gronwallBound_of_norm_deriv_right_le
        (δ := m t₀) (K := K) (ε := ε) (a := -t₀) (b := -t)
        hRefCont.continuousOn hRefWithin hRefInit hRefBound
      have hG := hGr (-t) ⟨by linarith, le_rfl⟩
      have hd : 0 ≤ t₀ - t := sub_nonneg.mpr hback
      have habs : |t - t₀| = t₀ - t := by
        calc
          |t - t₀| = -(t - t₀) := abs_of_nonpos (sub_nonpos.mpr hback)
          _ = t₀ - t := by ring
      have hmajor := mass_gronwall_bound_le (m t₀) K ε (t₀ - t) hK hε hd
      have hmtnonneg := hmassNonneg t
      have hnorm : ‖mref (-t)‖ = m t := by
        simp [mref, Real.norm_eq_abs, abs_of_nonneg hmtnonneg]
      rw [hnorm] at hG
      rw [show -t - -t₀ = t₀ - t by ring] at hG
      have hmajor' : gronwallBound (m t₀) K ε (t₀ - t) ≤
          Real.exp (K * |t - t₀|) * (m t₀ + ε) := by
        rw [habs]
        exact hmajor
      exact hG.trans hmajor'
  have hfactorNonneg : 0 ≤ Real.exp (K * |t - t₀|) := Real.exp_nonneg _
  have hmass0Nonneg : 0 ≤ m t₀ := hmassNonneg t₀
  have hmassT := hmassEq t
  have hmassT₀ := hmassEq t₀
  calc
    weightedMass R (fun y ↦ uL (t, y) - uM (t, y)) = ENNReal.ofReal (m t) := hmassT
    _ ≤ ENNReal.ofReal (Real.exp (K * |t - t₀|) * (m t₀ + ε)) :=
      ENNReal.ofReal_le_ofReal hReal
    _ = ENNReal.ofReal (Real.exp (K * |t - t₀|)) *
        (ENNReal.ofReal (m t₀) + ENNReal.ofReal ε) := by
      rw [ENNReal.ofReal_mul hfactorNonneg, ENNReal.ofReal_add hmass0Nonneg hε]
    _ = ENNReal.ofReal (Real.exp (K * |t - t₀|)) *
        (weightedMass R (fun y ↦ uL (t₀, y) - uM (t₀, y)) + ENNReal.ofReal ε) := by
      rw [← hmassT₀]
    _ = _ := by simp [K, ε, S, q, rtail]

end InfiniteVolume

end
