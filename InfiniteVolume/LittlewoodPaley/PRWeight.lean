module

public import InfiniteVolume.LittlewoodPaley.Weighted

import InfiniteVolume.LittlewoodPaley.Reproducing
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomially weighted estimates for the weighted Littlewood–Paley projections

The three estimates of `prelim:lem-PR-weight` (source lines 328–381).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private lemma sigmaL2_sq_eq_lintegral (R : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) :
    sigmaL2 R f ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (sigmaWeight R x) := by
  let d : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (sigmaWeight R x)
  have hd : Measurable d := by
    apply ENNReal.measurable_ofReal.comp
    apply (Real.continuous_exp.comp ?_).measurable
    have hjp : Continuous jp := by fun_prop [jp]
    exact (hjp.comp (continuous_id.div_const R)).neg
  have hdFinite : ∀ᵐ x ∂volume, d x < ∞ := by
    filter_upwards with x
    simp only [d, ENNReal.ofReal_lt_top]
  have hf' : AEStronglyMeasurable f (volume.withDensity d) :=
    hf.mono_ac (withDensity_absolutelyContinuous volume d)
  have hnorm : sigmaL2 R f =
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(volume.withDensity d)) ^ (1 / 2 : ℝ) := by
    change eLpNorm f 2 (volume.withDensity d) = _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.coe_ne_top hf']
    norm_num
  have hpow (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hnorm, hpow]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable volume hd hdFinite]
  apply lintegral_congr
  intro x
  simp [d, mul_comm]

private lemma jp_sq (x : ℝ) : jp x ^ 2 = 1 + x ^ 2 := by
  rw [jp, Real.sq_sqrt]
  positivity

private lemma jp_one_le (x : ℝ) : 1 ≤ jp x := by
  have h := jp_sq x
  have hn : 0 ≤ jp x := by unfold jp; positivity
  nlinarith

private lemma jp_pos (x : ℝ) : 0 < jp x := lt_of_lt_of_le (by norm_num) (jp_one_le x)

private lemma jp_le_one_add_abs (x : ℝ) : jp x ≤ 1 + |x| := by
  have hjp : 0 ≤ jp x := by unfold jp; positivity
  have hsum : 0 ≤ 1 + |x| := by positivity
  have hsq : (1 + |x|) ^ 2 = 1 + 2 * |x| + x ^ 2 := by
    calc
      (1 + |x|) ^ 2 = 1 + 2 * |x| + |x| ^ 2 := by ring
      _ = 1 + 2 * |x| + x ^ 2 := by rw [sq_abs]
  apply (sq_le_sq₀ hjp hsum).mp
  rw [jp_sq]
  rw [hsq]
  nlinarith [abs_nonneg x]

private lemma integrable_jp_neg_two :
    Integrable (fun x : ℝ => jp x ^ (-(2 : ℝ))) volume := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ))
    (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)
  apply h.congr
  filter_upwards with x
  change (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ) / 2) = jp x ^ (-(2 : ℝ))
  rw [jp, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  ring_nf

private lemma lintegral_jp_neg_two_scale (N : ℝ) (hN : 0 < N) :
    (∫⁻ x : ℝ, ENNReal.ofReal (jp (N * x) ^ (-(2 : ℝ)))) =
      ENNReal.ofReal N⁻¹ * ∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (-(2 : ℝ))) := by
  have hcont : Measurable fun x : ℝ => ENNReal.ofReal (jp (N * x) ^ (-(2 : ℝ))) := by
    have hjp : Continuous jp := by fun_prop [jp]
    fun_prop
  conv_lhs => rw [← Real.smul_map_volume_mul_left (a := N⁻¹) (inv_ne_zero (ne_of_gt hN))]
  rw [lintegral_smul_measure]
  rw [lintegral_map hcont (by fun_prop : Measurable fun x : ℝ => N⁻¹ * x)]
  congr 1
  · simp [abs_of_pos (inv_pos.mpr hN)]
  · apply lintegral_congr
    intro x
    congr 2
    field_simp [hN.ne']

private lemma lintegral_lpKernelD_norm_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N →
      ∫⁻ z : ℝ, ‖lpKernelD k N z‖ₑ ≤ ENNReal.ofReal (C * N ^ k) := by
  obtain ⟨K, hK, hkernel⟩ := lpKernelD_norm_le k 2
  have hInt := integrable_jp_neg_two
  have hjpnonneg (x : ℝ) : 0 ≤ jp x ^ (-(2 : ℝ)) :=
    Real.rpow_nonneg (le_of_lt (jp_pos x)) _
  have hfinite : (∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (-(2 : ℝ)))) < ∞ := by
    have h := (hasFiniteIntegral_iff_enorm).mp hInt.hasFiniteIntegral
    rw [lintegral_enorm_of_nonneg hjpnonneg] at h
    exact h
  let I : ℝ≥0∞ := ∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (-(2 : ℝ)))
  let C : ℝ := K * (I.toReal + 1)
  have hIeq : I = ENNReal.ofReal I.toReal := by
    dsimp [I]
    exact (ENNReal.ofReal_toReal (ne_of_lt hfinite)).symm
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro N hN
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hpoint' (z : ℝ) : ‖lpKernelD k N z‖ₑ ≤
      ENNReal.ofReal (K * N ^ (k + 1)) *
        ENNReal.ofReal (jp (N * z) ^ (-(2 : ℝ))) := by
    calc
      ‖lpKernelD k N z‖ₑ ≤
          ENNReal.ofReal (K * N ^ (k + 1) * jp (N * z) ^ (-(2 : ℝ))) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (by
          have hjp_le : jp (N * z) ≤ 1 + N * |z| := by
            simpa [abs_of_pos hNpos] using jp_le_one_add_abs (N * z)
          have hdecay : (1 + N * |z|) ^ (-(2 : ℝ)) ≤
              jp (N * z) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (jp_pos _) hjp_le (by norm_num)
          calc
            ‖lpKernelD k N z‖ ≤ K * N ^ (k + 1) / (1 + N * |z|) ^ 2 :=
              hkernel N hNpos z
            _ = K * N ^ (k + 1) * (1 + N * |z|) ^ (-(2 : ℝ)) := by
              rw [div_eq_mul_inv, Real.rpow_neg]
              · rw [Real.rpow_two]
              · positivity
            _ ≤ K * N ^ (k + 1) * jp (N * z) ^ (-(2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hdecay (by positivity))
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
  calc
    ∫⁻ z : ℝ, ‖lpKernelD k N z‖ₑ ≤
        ∫⁻ z : ℝ, ENNReal.ofReal (K * N ^ (k + 1)) *
          ENNReal.ofReal (jp (N * z) ^ (-(2 : ℝ))) := lintegral_mono hpoint'
    _ = ENNReal.ofReal (K * N ^ (k + 1)) *
        (ENNReal.ofReal (N⁻¹) * I) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [lintegral_jp_neg_two_scale N hNpos]
    _ = ENNReal.ofReal (K * N ^ k * I.toReal) := by
      rw [hIeq]
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ N⁻¹)]
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ K * N ^ (k + 1))]
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ I.toReal)]
      congr 1
      have hpow : N ^ (k + 1) * N⁻¹ = N ^ k := by
        rw [pow_succ]
        field_simp [hNpos.ne']
      calc
        K * N ^ (k + 1) * (N⁻¹ * I.toReal) =
            K * (N ^ (k + 1) * N⁻¹) * I.toReal := by ring
        _ = K * N ^ k * I.toReal := by rw [hpow]
    _ ≤ ENNReal.ofReal (C * N ^ k) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp [C]
      have hcoeff : 0 ≤ K * N ^ k := by positivity
      calc
        K * N ^ k * I.toReal ≤ K * N ^ k * (I.toReal + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hcoeff
        _ = K * (I.toReal + 1) * N ^ k := by ring
end InfiniteVolume

namespace InfiniteVolume

private lemma integrable_jp_neg_three_halves :
    Integrable (fun x : ℝ => jp x ^ (-(3 / 2 : ℝ))) volume := by
  have hHaar : MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure ℝ) := by
    infer_instance
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ))
    (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 3 / 2)
  apply h.congr
  filter_upwards with x
  change (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) = jp x ^ (-(3 / 2 : ℝ))
  rw [jp, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  ring_nf

private lemma lintegral_jp_neg_three_halves_eq :
    (∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (-(3 / 2 : ℝ)))) =
      ENNReal.ofReal (∫ x : ℝ, jp x ^ (-(3 / 2 : ℝ))) := by
  have hInt := integrable_jp_neg_three_halves
  have hnonneg (x : ℝ) : 0 ≤ jp x ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_nonneg (le_trans (by norm_num) (jp_one_le x)) _
  have hnorm : (∫⁻ x : ℝ, ‖jp x ^ (-(3 / 2 : ℝ))‖ₑ) =
      ∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (-(3 / 2 : ℝ))) :=
    lintegral_enorm_of_nonneg hnonneg
  have hfinite :
      (∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (-(3 / 2 : ℝ)))) < ⊤ := by
    rw [← hnorm]
    exact (hasFiniteIntegral_iff_enorm).mp hInt.hasFiniteIntegral
  have hreal := integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hnonneg) hInt.aestronglyMeasurable
  rw [hreal, ENNReal.ofReal_toReal (ne_of_lt hfinite)]

private lemma lintegral_jp_scale (R : ℝ) (hR : 0 < R) :
    (∫⁻ x : ℝ, ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ)))) =
      ENNReal.ofReal R * ENNReal.ofReal
        (∫ x : ℝ, jp x ^ (-(3 / 2 : ℝ))) := by
  have hcont : Measurable fun x : ℝ =>
      ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ))) := by
    have hjp : Continuous jp := by fun_prop [jp]
    fun_prop
  conv_lhs => rw [← Real.smul_map_volume_mul_left hR.ne']
  rw [lintegral_smul_measure]
  rw [lintegral_map hcont (by fun_prop : Measurable fun y : ℝ => R * y)]
  have hchange : ∀ y : ℝ,
      ENNReal.ofReal (jp (R * y / R) ^ (-(3 / 2 : ℝ))) =
        ENNReal.ofReal (jp y ^ (-(3 / 2 : ℝ))) := by
    intro y
    congr 2
    field_simp [hR.ne']
  simp_rw [hchange]
  rw [lintegral_jp_neg_three_halves_eq]
  simp [smul_eq_mul, abs_of_pos hR]

private lemma lintegral_jp_scale_mul (R c : ℝ) (hR : 0 < R) (hc : 0 ≤ c) :
    (∫⁻ x : ℝ, ENNReal.ofReal c *
        ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ)))) =
      ENNReal.ofReal
        (c * R * ∫ x : ℝ, jp x ^ (-(3 / 2 : ℝ))) := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_jp_scale R hR]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ R)]
  rw [← ENNReal.ofReal_mul hc]
  congr 1
  ring_nf

private lemma abs_le_jp (x : ℝ) : |x| ≤ jp x := by
  have hjp : 0 ≤ jp x := by unfold jp; positivity
  have hsquare := jp_sq x
  nlinarith [sq_abs x, abs_nonneg x]

private lemma jp_sub_le (x z : ℝ) : jp (x - z) ≤ jp x + |z| := by
  have hleft : 0 ≤ jp (x - z) := by unfold jp; positivity
  have hright : 0 ≤ jp x + |z| := add_nonneg (jp_pos x).le (abs_nonneg z)
  have habsprod : |x * z| ≤ jp x * |z| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le_jp x) (abs_nonneg z)
  have hnegprod : -(x * z) ≤ jp x * |z| := by
    calc
      -(x * z) ≤ |x * z| := neg_le_abs _
      _ ≤ jp x * |z| := habsprod
  have hsq : 1 + (x - z) ^ 2 ≤ (jp x + |z|) ^ 2 := by
    rw [show (jp x + |z|) ^ 2 = jp x ^ 2 + 2 * jp x * |z| + |z| ^ 2 by ring,
      jp_sq x, sq_abs z]
    nlinarith [hnegprod]
  apply (sq_le_sq₀ hleft hright).mp
  rw [jp_sq (x - z)]
  exact hsq

private lemma jp_mul_scale (R y : ℝ) (hR : 1 ≤ R) : jp (R * y) ≤ R * jp y := by
  have hRpos : 0 ≤ R := le_trans (by norm_num) hR
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hjp : 0 ≤ jp (R * y) := by unfold jp; positivity
  have hRjp : 0 ≤ R * jp y := mul_nonneg hRpos (le_of_lt (jp_pos y))
  have hsq : jp (R * y) ^ 2 ≤ (R * jp y) ^ 2 := by
    rw [jp_sq (R * y), show (R * jp y) ^ 2 = R ^ 2 * jp y ^ 2 by ring,
      jp_sq y]
    nlinarith [sq_nonneg y, hR2]
  exact (sq_le_sq₀ hjp hRjp).mp hsq

private lemma sigmaWeight_shift_le (R x z : ℝ) (hR : 0 < R) (hz : |z| ≤ R) :
    sigmaWeight R x ≤ Real.exp 1 * sigmaWeight R (x - z) := by
  have hjp : jp (x / R) ≤ jp ((x - z) / R) + 1 := by
    have h := jp_sub_le ((x - z) / R) (-z / R)
    have hzR : |z / R| ≤ 1 := by
      rw [abs_div, abs_of_pos hR]
      exact (div_le_one hR).2 hz
    have heq : (x - z) / R - -z / R = x / R := by ring
    rw [heq] at h
    have habs : |-z / R| = |z / R| := by rw [show -z / R = -(z / R) by ring, abs_neg]
    calc
      jp (x / R) ≤ jp ((x - z) / R) + |z / R| := by
        rw [← habs]
        exact h
      _ ≤ jp ((x - z) / R) + 1 := add_le_add_right hzR _
  have hjp' : jp ((x - z) / R) ≤ jp (x / R) + 1 := by
    have h := jp_sub_le (x / R) (z / R)
    have hzR : |z / R| ≤ 1 := by
      rw [abs_div, abs_of_pos hR]
      exact (div_le_one hR).2 hz
    have heq : x / R - z / R = (x - z) / R := by ring
    rw [heq] at h
    calc
      jp ((x - z) / R) ≤ jp (x / R) + |z / R| := h
      _ ≤ jp (x / R) + 1 := add_le_add_right hzR _
  have hjpabs : |jp (x / R) - jp ((x - z) / R)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [sigmaWeight, sigmaWeight]
  calc
    Real.exp (-(jp (x / R))) ≤
        Real.exp (1 + -(jp ((x - z) / R))) :=
      Real.exp_le_exp.mpr (by
        have := hjpabs
        rw [abs_le] at this
        linarith)
    _ = Real.exp 1 * Real.exp (-(jp ((x - z) / R))) := by
      rw [Real.exp_add]

private lemma lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℝ≥0∞) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤
      (∫⁻ x, f x ∂μ) * (∫⁻ x, f x * g x ^ 2 ∂μ) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hholder := ENNReal.lintegral_mul_norm_pow_le hf
    (hf.mul (hg.pow_const 2)) hhalf hhalf hsum
  have hgpart (x : α) :
      (g x ^ 2) ^ (1 / 2 : ℝ) = g x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hfpart (x : α) :
      f x ^ (1 / 2 : ℝ) * f x ^ (1 / 2 : ℝ) = f x := by
    rw [← pow_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hpoint (x : α) :
      f x ^ (1 / 2 : ℝ) * (f x * g x ^ 2) ^ (1 / 2 : ℝ) = f x * g x := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf, hgpart, ← mul_assoc, hfpart]
  have hleft : (∫⁻ x, f x ^ (1 / 2 : ℝ) *
      (f x * g x ^ 2) ^ (1 / 2 : ℝ) ∂μ) = ∫⁻ x, f x * g x ∂μ := by
    apply lintegral_congr
    exact hpoint
  have hright :
      (∫⁻ x, f x ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, f x * g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) =
      ((∫⁻ x, f x ∂μ) *
        (∫⁻ x, f x * g x ^ 2 ∂μ)) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf]
  have hroot :
      (∫⁻ x, f x * g x ∂μ) ≤
        ((∫⁻ x, f x ∂μ) *
          (∫⁻ x, f x * g x ^ 2 ∂μ)) ^ (1 / 2 : ℝ) := by
    calc
      (∫⁻ x, f x * g x ∂μ) =
          ∫⁻ x, f x ^ (1 / 2 : ℝ) *
            (f x * g x ^ 2) ^ (1 / 2 : ℝ) ∂μ := hleft.symm
      _ ≤ (∫⁻ x, f x ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, f x * g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        simpa only [Pi.mul_apply] using hholder
      _ = _ := hright
  calc
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤
        (((∫⁻ x, f x ∂μ) *
          (∫⁻ x, f x * g x ^ 2 ∂μ)) ^ (1 / 2 : ℝ)) ^ 2 := by
      gcongr
    _ = (∫⁻ x, f x ∂μ) *
        (∫⁻ x, f x * g x ^ 2 ∂μ) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

private lemma rpow_mul_exp_neg_poly_le (q t : ℝ) (hq : 0 ≤ q) (ht : 1 ≤ t) :
    t ^ q * Real.exp (-t) ≤
      (2 * (q + 3 / 2)) ^ (q + 3 / 2) * t ^ (-(3 / 2 : ℝ)) := by
  let Q := q + 3 / 2
  let c := 2 * Q
  have htpos : 0 < t := by linarith
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have harg : t / c ≤ Real.exp (t / c) := by
    have h := Real.add_one_le_exp (t / c)
    linarith
  have hpow : (t / c) ^ Q ≤ Real.exp (t / c) ^ Q :=
    Real.rpow_le_rpow (by positivity) harg hQ.le
  have hpow' : (t / c) ^ Q ≤ Real.exp (t / 2) := by
    calc
      (t / c) ^ Q ≤ Real.exp (t / c) ^ Q := hpow
      _ = Real.exp (t / c * Q) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _) Q, Real.log_exp]
      _ = Real.exp (t / 2) := by
        congr 1
        dsimp [c, Q]
        field_simp
  have hscale : t ^ Q = c ^ Q * (t / c) ^ Q := by
    have htc : c * (t / c) = t := by field_simp [hc.ne']
    calc
      t ^ Q = (c * (t / c)) ^ Q := by rw [htc]
      _ = c ^ Q * (t / c) ^ Q := Real.mul_rpow hc.le (by positivity)
  have hpoly : t ^ Q * Real.exp (-t) ≤ c ^ Q := by
    rw [hscale]
    calc
      c ^ Q * (t / c) ^ Q * Real.exp (-t) ≤
          c ^ Q * Real.exp (t / 2) * Real.exp (-t) := by
        gcongr
      _ = c ^ Q * Real.exp (-t / 2) := by
        rw [show c ^ Q * Real.exp (t / 2) * Real.exp (-t) =
          c ^ Q * (Real.exp (t / 2) * Real.exp (-t)) by ring,
          ← Real.exp_add]
        congr 1
        ring_nf
      _ ≤ c ^ Q := by
        have he : Real.exp (-t / 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          linarith
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hc.le Q)
  have hpowId : t ^ q = t ^ Q * t ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add htpos, show Q + -(3 / 2 : ℝ) = q by
      dsimp [Q]
      ring_nf]
  rw [hpowId]
  calc
    (t ^ Q * t ^ (-(3 / 2 : ℝ))) * Real.exp (-t) =
        (t ^ Q * Real.exp (-t)) * t ^ (-(3 / 2 : ℝ)) := by ring
    _ ≤ c ^ Q * t ^ (-(3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hpoly
        (Real.rpow_nonneg (le_of_lt htpos) _)
    _ = (2 * (q + 3 / 2)) ^ (q + 3 / 2) *
        t ^ (-(3 / 2 : ℝ)) := by rfl

private lemma sigmaWeight_jp_moment (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (2 * D) * sigmaWeight R x) ≤
        ENNReal.ofReal (C * R ^ (2 * D + 1)) := by
  let q := 2 * D
  let C₀ := (2 * (q + 3 / 2)) ^ (q + 3 / 2)
  let I := ∫ x : ℝ, jp x ^ (-(3 / 2 : ℝ))
  let C := 1 + C₀ * I
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hC₀ : 0 < C₀ := by
    dsimp [C₀]
    exact Real.rpow_pos_of_pos (by dsimp [q]; positivity) _
  have hI : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun x =>
      Real.rpow_nonneg (jp_pos x).le _)
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hC₀.le hI)
  refine ⟨C, hC, ?_⟩
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hjpScale (x : ℝ) : jp x ≤ R * jp (x / R) := by
    have h := jp_mul_scale R (x / R) hR
    have heq : R * (x / R) = x := by field_simp [hRpos.ne']
    calc
      jp x = jp (R * (x / R)) := by rw [heq]
      _ ≤ R * jp (x / R) := h
  have hpoint (x : ℝ) :
      jp x ^ q * sigmaWeight R x ≤
        C₀ * R ^ q * jp (x / R) ^ (-(3 / 2 : ℝ)) := by
    let t := jp (x / R)
    have ht : 1 ≤ t := jp_one_le _
    have hscale : jp x ^ q ≤ (R * t) ^ q :=
      Real.rpow_le_rpow (jp_pos x).le (by simpa [t] using hjpScale x) hq
    have hdecay := rpow_mul_exp_neg_poly_le q t hq ht
    rw [sigmaWeight]
    calc
      jp x ^ q * Real.exp (-t) ≤ (R * t) ^ q * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hscale (Real.exp_nonneg _)
      _ = R ^ q * (t ^ q * Real.exp (-t)) := by
        rw [Real.mul_rpow hRpos.le (jp_pos _).le]
        dsimp [t]
        ring_nf
      _ ≤ R ^ q * (C₀ * t ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hdecay (Real.rpow_nonneg hRpos.le _)
      _ = C₀ * R ^ q * t ^ (-(3 / 2 : ℝ)) := by ring_nf
  have hpointENN (x : ℝ) :
      ENNReal.ofReal (jp x ^ q * sigmaWeight R x) ≤
        ENNReal.ofReal (C₀ * R ^ q) *
          ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ))) := by
    have hnonneg : 0 ≤ jp x ^ q * sigmaWeight R x := by
      rw [sigmaWeight]
      exact mul_nonneg (Real.rpow_nonneg (jp_pos x).le q) (Real.exp_nonneg _)
    have hcoeff : 0 ≤ C₀ * R ^ q :=
      mul_nonneg hC₀.le (Real.rpow_nonneg hRpos.le q)
    calc
      ENNReal.ofReal (jp x ^ q * sigmaWeight R x) ≤
          ENNReal.ofReal (C₀ * R ^ q * jp (x / R) ^ (-(3 / 2 : ℝ))) :=
        ENNReal.ofReal_le_ofReal (hpoint x)
      _ = ENNReal.ofReal (C₀ * R ^ q) *
          ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ))) := by
        rw [← ENNReal.ofReal_mul hcoeff]
  have hbound :
      (∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ q * sigmaWeight R x)) ≤
        ENNReal.ofReal (C * R ^ (q + 1)) := by
   calc
    (∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ q * sigmaWeight R x)) ≤
        ∫⁻ x : ℝ, ENNReal.ofReal (C₀ * R ^ q) *
          ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ))) := lintegral_mono hpointENN
    _ = ENNReal.ofReal (C₀ * R ^ q * R * I) := by
      simpa [I] using lintegral_jp_scale_mul R (C₀ * R ^ q) hRpos (by positivity)
    _ ≤ ENNReal.ofReal (C * R ^ (q + 1)) := by
      apply ENNReal.ofReal_le_ofReal
      have hpow : R ^ q * R = R ^ (q + 1) := by
        calc
          R ^ q * R = R ^ q * R ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = R ^ (q + 1) := by rw [← Real.rpow_add hRpos]
      rw [show C₀ * R ^ q * R * I = (C₀ * I) * (R ^ q * R) by ring, hpow]
      dsimp [C]
      have hRpow : 0 ≤ R ^ (q + 1) := Real.rpow_nonneg hRpos.le _
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) hRpow
  simpa [q] using hbound

end InfiniteVolume

namespace InfiniteVolume

private lemma lpKernelD_far_point_bound (D : ℝ) (hD : 1 ≤ D) (k : ℕ)
    : ∃ C : ℝ, 0 < C ∧ ∀ R N : ℝ, 10 ≤ R → R ≤ N →
      ∀ x y : ℝ, R < |x - y| →
      ‖lpKernelD k N (x - y)‖ ≤ C * R ^ (-(2 * D + 1)) * jp x ^ D * jp y ^ (-D) := by
  let a := Nat.ceil (2 * D + (k : ℝ) + 2)
  let b := Nat.ceil D
  let A := a + b
  obtain ⟨K, hK, hkernel⟩ := lpKernelD_norm_le k A
  have hDa : 2 * D + (k : ℝ) + 2 ≤ (a : ℝ) := by
    dsimp [a]
    exact Nat.le_ceil _
  have hDb : D ≤ (b : ℝ) := by
    dsimp [b]
    exact Nat.le_ceil _
  refine ⟨K * 2 ^ (D / 2), by positivity, ?_⟩
  intro R N hR hRN x y hfar
  have hRpos : 0 < R := by linarith
  have hRone : 1 ≤ R := by linarith
  have hNpos : 0 < N := lt_of_lt_of_le hRpos hRN
  have hNone : 1 ≤ N := le_trans hRone hRN
  let z := x - y
  have hz : 1 ≤ |z| := by dsimp [z]; linarith
  have hdenN : N ≤ 1 + N * |z| := by nlinarith [mul_le_mul_of_nonneg_left hz (le_of_lt hNpos)]
  have hdenJ : jp z ≤ 1 + N * |z| := by
    calc
      jp z ≤ 1 + |z| := jp_le_one_add_abs z
      _ ≤ 1 + N * |z| := by nlinarith [mul_le_mul_of_nonneg_right hNone (abs_nonneg z)]
  have hjpz : 0 < jp z := jp_pos z
  have hden : N ^ a * jp z ^ b ≤ (1 + N * |z|) ^ A := by
    dsimp [A]
    have hpowN : N ^ a ≤ (1 + N * |z|) ^ a := by gcongr
    have hpowJ : jp z ^ b ≤ (1 + N * |z|) ^ b := by gcongr
    calc
      N ^ a * jp z ^ b ≤ (1 + N * |z|) ^ a * (1 + N * |z|) ^ b :=
        mul_le_mul hpowN hpowJ (by positivity) (by positivity)
      _ = (1 + N * |z|) ^ (a + b) := by rw [← pow_add]
  have hratio : N ^ (k + 1) / N ^ a = N ^ ((k : ℝ) + 1 - (a : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hNpos]
    congr 1
    norm_cast
  have hexp : (k : ℝ) + 1 - (a : ℝ) ≤ -(2 * D + 1) := by
    dsimp [a] at hDa
    linarith
  have hNpow : N ^ ((k : ℝ) + 1 - (a : ℝ)) ≤ R ^ (-(2 * D + 1)) := by
    calc
      N ^ ((k : ℝ) + 1 - (a : ℝ)) ≤ N ^ (-(2 * D + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hNone hexp
      _ ≤ R ^ (-(2 * D + 1)) :=
        Real.rpow_le_rpow_of_nonpos hRpos hRN (by linarith)
  have hjpPow : jp z ^ (-(b : ℝ)) ≤ jp z ^ (-D) :=
    Real.rpow_le_rpow_of_exponent_le (jp_one_le z) (by linarith)
  have hdenInv : (jp z ^ (b : ℝ))⁻¹ ≤ jp z ^ (-D) := by
    rw [← Real.rpow_neg hjpz.le]
    exact hjpPow
  have hkernel' :
      ‖lpKernelD k N z‖ ≤ K * R ^ (-(2 * D + 1)) * jp z ^ (-D) := by
    calc
      ‖lpKernelD k N z‖ ≤ K * N ^ (k + 1) / (1 + N * |z|) ^ A :=
        hkernel N hNpos z
      _ ≤ K * N ^ (k + 1) / (N ^ a * jp z ^ b) := by
        have hdenPos : 0 < N ^ a * jp z ^ b := mul_pos (pow_pos hNpos _) (pow_pos hjpz _)
        exact div_le_div_of_nonneg_left (by positivity) hdenPos hden
      _ = K * (N ^ (k + 1) / N ^ a) * (jp z ^ (b : ℝ))⁻¹ := by
        have hcast : jp z ^ b = jp z ^ (b : ℝ) := (Real.rpow_natCast _ _).symm
        rw [hcast]
        field_simp
      _ ≤ K * R ^ (-(2 * D + 1)) * jp z ^ (-D) := by
        rw [hratio]
        gcongr
  have hpeetre : jp y ^ D ≤ 2 ^ (D / 2) * jp x ^ D * jp z ^ D := by
    have h := jp_rpow_le_peetre D (by linarith) x y
    have heven : jp (y - x) = jp z := by
      dsimp [jp, z]
      congr 2
      ring_nf
    simpa [heven] using h
  have hfactor :
      jp z ^ (-D) ≤ 2 ^ (D / 2) * jp x ^ D * jp y ^ (-D) := by
    rw [Real.rpow_neg (jp_pos z).le, Real.rpow_neg (jp_pos y).le]
    have hdiv : 1 / jp z ^ D ≤ (2 ^ (D / 2) * jp x ^ D) / jp y ^ D :=
      (div_le_div_iff₀ (a := 1) (b := jp z ^ D)
        (c := 2 ^ (D / 2) * jp x ^ D) (d := jp y ^ D)
        (Real.rpow_pos_of_pos (jp_pos z) D)
        (Real.rpow_pos_of_pos (jp_pos y) D)).2 (by simpa [mul_assoc] using hpeetre)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  calc
    ‖lpKernelD k N z‖ ≤ K * R ^ (-(2 * D + 1)) * jp z ^ (-D) := hkernel'
    _ ≤ K * R ^ (-(2 * D + 1)) *
          (2 ^ (D / 2) * jp x ^ D * jp y ^ (-D)) := by
      gcongr
    _ = K * 2 ^ (D / 2) * R ^ (-(2 * D + 1)) * jp x ^ D * jp y ^ (-D) := by ring

private lemma lintegral_far_lpKernelD_bound (D : ℝ) (hD : 1 ≤ D) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R N : ℝ, 10 ≤ R → R ≤ N → ∀ f : ℝ → ℂ, ∀ x : ℝ,
      (∫⁻ y in {y | R < |x - y|},
        ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ) ≤
        ENNReal.ofReal (C * R ^ (-(2 * D + 1)) * jp x ^ D) * weightedL1 D f := by
  obtain ⟨C, hC, hkernel⟩ := lpKernelD_far_point_bound D hD k
  refine ⟨C, hC, ?_⟩
  intro R N hR hRN f x
  let c := C * R ^ (-(2 * D + 1)) * jp x ^ D
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by linarith : 0 ≤ R) _))
      (Real.rpow_nonneg (jp_pos x).le _)
  have hfarSet : MeasurableSet {y : ℝ | R < |x - y|} := by
    apply measurableSet_lt measurable_const
    exact (continuous_const.sub continuous_id).abs.measurable
  have hkernelENN (y : ℝ) (hy : R < |x - y|) :
      ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ ≤
        ENNReal.ofReal c * (ENNReal.ofReal (jp y ^ (-D)) * ‖f y‖ₑ) := by
    have hreal := hkernel R N hR hRN x y hy
    calc
      ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ =
          ENNReal.ofReal ‖lpKernelD k N (x - y)‖ * ‖f y‖ₑ := by rw [← ofReal_norm]
      _ ≤ ENNReal.ofReal (c * jp y ^ (-D)) * ‖f y‖ₑ := by
        gcongr
      _ = ENNReal.ofReal c * (ENNReal.ofReal (jp y ^ (-D)) * ‖f y‖ₑ) := by
        rw [ENNReal.ofReal_mul hc]
        simp only [mul_assoc]
  calc
    (∫⁻ y in {y | R < |x - y|},
        ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ) ≤
        ∫⁻ y in {y | R < |x - y|},
          ENNReal.ofReal c * (ENNReal.ofReal (jp y ^ (-D)) * ‖f y‖ₑ) := by
      apply setLIntegral_mono' hfarSet
      intro y hy
      exact hkernelENN y hy
    _ ≤ ∫⁻ y : ℝ,
          ENNReal.ofReal c * (ENNReal.ofReal (jp y ^ (-D)) * ‖f y‖ₑ) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal c * weightedL1 D f := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, weightedL1]

private lemma lintegral_sub_left (g : ℝ → ℝ≥0∞) (z : ℝ) (hg : Measurable g) :
    (∫⁻ x : ℝ, g (z - x)) = ∫⁻ x : ℝ, g x := by
  exact (volume.measurePreserving_sub_left z).lintegral_comp hg

private lemma lintegral_shift (g : ℝ → ℝ≥0∞) (z : ℝ) (hg : Measurable g) :
    (∫⁻ x : ℝ, g (x - z)) = ∫⁻ x : ℝ, g x := by
  have hneg : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hsub : MeasurePreserving (fun x : ℝ => -z - x) volume volume :=
    volume.measurePreserving_sub_left (-z)
  have hmp : MeasurePreserving (fun x : ℝ => -z - (-x)) volume volume := hsub.comp hneg
  have heq : (fun x : ℝ => g (x - z)) = fun x => g (-z - (-x)) := by
    funext x
    congr 1
    ring
  rw [heq]
  exact hmp.lintegral_comp hg

private lemma lintegral_near_lpKernelD_bound (k : ℕ) (K : ℝ) (hK : 0 < K)
    (hKmass : ∀ N : ℝ, 1 ≤ N →
      ∫⁻ z : ℝ, ‖lpKernelD k N z‖ₑ ≤ ENNReal.ofReal (K * N ^ k))
    (R N : ℝ) (hR : 10 ≤ R) (hN : 1 ≤ N) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) :
      (∫⁻ x : ℝ,
        (∫⁻ y : ℝ,
          (if |x - y| ≤ R then ‖lpKernelD k N (x - y)‖ₑ else 0) * ‖f y‖ₑ) ^ 2 *
          ENNReal.ofReal (sigmaWeight R x)) ≤
        ENNReal.ofReal (Real.exp 1 * K ^ 2 * N ^ (2 * k)) * sigmaL2 R f ^ 2 := by
  let input : ℝ → ℝ≥0∞ := fun y => ‖f y‖ₑ
  let cut : ℝ × ℝ → ℝ≥0∞ := fun p =>
    if |p.1 - p.2| ≤ R then ‖lpKernelD k N (p.1 - p.2)‖ₑ else 0
  let near (x : ℝ) : ℝ≥0∞ := ∫⁻ y, cut (x, y) * input y
  let mass (x : ℝ) : ℝ≥0∞ := ∫⁻ y, cut (x, y) * input y ^ 2
  let F : ℝ × ℝ → ℝ≥0∞ := fun p =>
    input p.2 ^ 2 * (ENNReal.ofReal (sigmaWeight R p.1) * cut p)
  have hRpos : 0 < R := by linarith
  have hkernelCont : Continuous fun z : ℝ => lpKernelD k N z := by
    change Continuous fun z : ℝ => (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * z)
    fun_prop
  have hkernelMeas : Measurable fun p : ℝ × ℝ =>
      ‖lpKernelD k N (p.1 - p.2)‖ₑ := by
    exact (continuous_enorm.comp
      (hkernelCont.comp (continuous_fst.sub continuous_snd))).measurable
  have hcutSet : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| ≤ R} := by
    apply measurableSet_le
    · exact (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
    · exact measurable_const
  have hcutMeas : Measurable cut := by
    exact Measurable.ite hcutSet hkernelMeas measurable_const
  have hinput : AEMeasurable input volume := hf.enorm
  have hinputPair : AEMeasurable (fun p : ℝ × ℝ => input p.2) (volume.prod volume) :=
    hinput.comp_snd
  have hweight : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (sigmaWeight R p.1) := by
    have hσ : Continuous fun x : ℝ => sigmaWeight R x := by
      have hjp : Continuous jp := by fun_prop [jp]
      fun_prop [sigmaWeight]
    exact ENNReal.measurable_ofReal.comp (hσ.measurable.comp measurable_fst)
  have hFmeas : AEMeasurable F (volume.prod volume) := by
    exact hinputPair.pow_const 2 |>.mul (hweight.aemeasurable.mul hcutMeas.aemeasurable)
  have hA (x : ℝ) :
      (∫⁻ y, cut (x, y)) ≤ ENNReal.ofReal (K * N ^ k) := by
    calc
      (∫⁻ y, cut (x, y)) ≤
          ∫⁻ y : ℝ, ‖lpKernelD k N (x - y)‖ₑ := by
        apply lintegral_mono
        intro y
        dsimp [cut]
        split_ifs <;> simp
      _ = ∫⁻ z : ℝ, ‖lpKernelD k N z‖ₑ := by
        exact lintegral_sub_left (fun z : ℝ => ‖lpKernelD k N z‖ₑ) x
          (continuous_enorm.comp hkernelCont).measurable
      _ ≤ ENNReal.ofReal (K * N ^ k) := hKmass N hN
  have hCS (x : ℝ) : near x ^ 2 ≤ (∫⁻ y, cut (x, y)) * mass x := by
    have hcutx : AEMeasurable (fun y : ℝ => cut (x, y)) volume := by
      exact (hcutMeas.comp measurable_prodMk_left).aemeasurable
    have h := lintegral_mul_sq_le volume (fun y : ℝ => cut (x, y)) input hcutx hinput
    simpa [near, mass] using h
  have hJmeas (y : ℝ) :
      AEMeasurable (fun x : ℝ =>
        ENNReal.ofReal (sigmaWeight R x) * cut (x, y)) volume := by
    have hσ : Measurable fun x : ℝ => ENNReal.ofReal (sigmaWeight R x) := by
      have hjp : Continuous jp := by fun_prop [jp]
      apply ENNReal.measurable_ofReal.comp
      have : Continuous fun x : ℝ => sigmaWeight R x := by fun_prop [sigmaWeight]
      exact this.measurable
    exact hσ.aemeasurable.mul (hcutMeas.comp measurable_prodMk_right).aemeasurable
  have hFleft (x : ℝ) :
      (∫⁻ y, F (x, y)) = ENNReal.ofReal (sigmaWeight R x) * mass x := by
    dsimp [F, input, mass]
    have hpoint (y : ℝ) :
        ‖f y‖ₑ ^ 2 *
            (ENNReal.ofReal (sigmaWeight R x) * cut (x, y)) =
          ENNReal.ofReal (sigmaWeight R x) *
            (cut (x, y) * ‖f y‖ₑ ^ 2) := by ring
    have hfun : (fun y : ℝ => ‖f y‖ₑ ^ 2 *
        (ENNReal.ofReal (sigmaWeight R x) * cut (x, y))) =
        fun y => ENNReal.ofReal (sigmaWeight R x) *
          (cut (x, y) * ‖f y‖ₑ ^ 2) := funext hpoint
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hFright (y : ℝ) :
      (∫⁻ x, F (x, y)) = input y ^ 2 *
        (∫⁻ x, ENNReal.ofReal (sigmaWeight R x) * cut (x, y)) := by
    dsimp [F]
    rw [lintegral_const_mul'' _ (hJmeas y)]
  have hJpoint (y x : ℝ) :
      ENNReal.ofReal (sigmaWeight R x) * cut (x, y) ≤
        ENNReal.ofReal (Real.exp 1 * sigmaWeight R y) *
          ‖lpKernelD k N (x - y)‖ₑ := by
    by_cases hnear : |x - y| ≤ R
    · have hshift := sigmaWeight_shift_le R x (x - y) hRpos hnear
      have hxy : x - (x - y) = y := by ring
      rw [hxy] at hshift
      have hcutEq : cut (x, y) = ‖lpKernelD k N (x - y)‖ₑ := by
        simp [cut, hnear]
      rw [hcutEq]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal hshift) (by positivity)
    · simp [cut, hnear]
  have hJbound (y : ℝ) :
      (∫⁻ x, ENNReal.ofReal (sigmaWeight R x) * cut (x, y)) ≤
        ENNReal.ofReal (Real.exp 1 * sigmaWeight R y) * ENNReal.ofReal (K * N ^ k) := by
    calc
      (∫⁻ x, ENNReal.ofReal (sigmaWeight R x) * cut (x, y)) ≤
          ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp 1 * sigmaWeight R y) *
            ‖lpKernelD k N (x - y)‖ₑ := lintegral_mono (hJpoint y)
      _ = ENNReal.ofReal (Real.exp 1 * sigmaWeight R y) *
          ∫⁻ x : ℝ, ‖lpKernelD k N (x - y)‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (Real.exp 1 * sigmaWeight R y) *
          ∫⁻ z : ℝ, ‖lpKernelD k N z‖ₑ := by
        congr 1
        exact lintegral_shift (fun z : ℝ => ‖lpKernelD k N z‖ₑ) y
          (continuous_enorm.comp hkernelCont).measurable
      _ ≤ ENNReal.ofReal (Real.exp 1 * sigmaWeight R y) *
          ENNReal.ofReal (K * N ^ k) := by
        exact mul_le_mul_of_nonneg_left (hKmass N hN) (by positivity)
  have hFrightBound (y : ℝ) :
      (∫⁻ x, F (x, y)) ≤ input y ^ 2 *
        (ENNReal.ofReal (Real.exp 1 * sigmaWeight R y) *
          ENNReal.ofReal (K * N ^ k)) := by
    rw [hFright]
    exact mul_le_mul_of_nonneg_left (hJbound y) (by positivity)
  have hmassWeight :
      (∫⁻ x, mass x * ENNReal.ofReal (sigmaWeight R x)) ≤
        ENNReal.ofReal (Real.exp 1 * K * N ^ k) * sigmaL2 R f ^ 2 := by
    have hleft : (∫⁻ x, mass x * ENNReal.ofReal (sigmaWeight R x)) =
        ∫⁻ x, ∫⁻ y, F (x, y) := by
      apply lintegral_congr
      intro x
      rw [hFleft x]
      simp [mul_comm]
    calc
      (∫⁻ x, mass x * ENNReal.ofReal (sigmaWeight R x)) =
          ∫⁻ y, ∫⁻ x, F (x, y) := by
        rw [hleft, lintegral_lintegral_swap hFmeas]
      _ ≤ ∫⁻ y, input y ^ 2 *
          (ENNReal.ofReal (Real.exp 1 * sigmaWeight R y) *
            ENNReal.ofReal (K * N ^ k)) := lintegral_mono hFrightBound
      _ = ∫⁻ y, ENNReal.ofReal (K * N ^ k) *
          (ENNReal.ofReal (Real.exp 1) *
            (input y ^ 2 * ENNReal.ofReal (sigmaWeight R y))) := by
        apply lintegral_congr
        intro y
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp 1)]
        simp [mul_assoc, mul_left_comm, mul_comm]
      _ = ENNReal.ofReal (K * N ^ k) *
          ∫⁻ y, ENNReal.ofReal (Real.exp 1) *
            (input y ^ 2 * ENNReal.ofReal (sigmaWeight R y)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (K * N ^ k) *
          (ENNReal.ofReal (Real.exp 1) *
            ∫⁻ y, input y ^ 2 * ENNReal.ofReal (sigmaWeight R y)) := by
        congr 1
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (Real.exp 1 * K * N ^ k) * sigmaL2 R f ^ 2 := by
        rw [← sigmaL2_sq_eq_lintegral R f hf]
        have hcoef : ENNReal.ofReal (Real.exp 1 * K * N ^ k) =
            ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (K * N ^ k) := by
          rw [show Real.exp 1 * K * N ^ k = Real.exp 1 * (K * N ^ k) by ring_nf,
            ENNReal.ofReal_mul (by positivity)]
        rw [hcoef]
        simp [mul_left_comm, mul_comm]
  have hnearPoint (x : ℝ) :
      near x ^ 2 * ENNReal.ofReal (sigmaWeight R x) ≤
        ENNReal.ofReal (K * N ^ k) *
          (mass x * ENNReal.ofReal (sigmaWeight R x)) := by
    calc
      near x ^ 2 * ENNReal.ofReal (sigmaWeight R x) ≤
          ((∫⁻ y, cut (x, y)) * mass x) *
            ENNReal.ofReal (sigmaWeight R x) := mul_le_mul_of_nonneg_right (hCS x) (by positivity)
      _ ≤ ENNReal.ofReal (K * N ^ k) *
          (mass x * ENNReal.ofReal (sigmaWeight R x)) := by
        calc
          ((∫⁻ y, cut (x, y)) * mass x) * ENNReal.ofReal (sigmaWeight R x) ≤
              (ENNReal.ofReal (K * N ^ k) * mass x) *
                ENNReal.ofReal (sigmaWeight R x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hA x) (by positivity)) (by positivity)
          _ = ENNReal.ofReal (K * N ^ k) *
              (mass x * ENNReal.ofReal (sigmaWeight R x)) := by ac_rfl
  calc
    (∫⁻ x, near x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
        ∫⁻ x, ENNReal.ofReal (K * N ^ k) *
          (mass x * ENNReal.ofReal (sigmaWeight R x)) := lintegral_mono hnearPoint
    _ = ENNReal.ofReal (K * N ^ k) *
        ∫⁻ x, mass x * ENNReal.ofReal (sigmaWeight R x) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (K * N ^ k) *
        (ENNReal.ofReal (Real.exp 1 * K * N ^ k) * sigmaL2 R f ^ 2) :=
      mul_le_mul_of_nonneg_left hmassWeight (by positivity)
    _ = ENNReal.ofReal (Real.exp 1 * K ^ 2 * N ^ (2 * k)) * sigmaL2 R f ^ 2 := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ K * N ^ k)]
      have hpow : (N ^ k) ^ 2 = N ^ (2 * k) := by
        calc
          (N ^ k) ^ 2 = N ^ (k * 2) := (pow_mul N k 2).symm
          _ = N ^ (2 * k) := by rw [Nat.mul_comm]
      apply congrArg (fun a : ℝ≥0∞ => a * sigmaL2 R f ^ 2)
      apply congrArg ENNReal.ofReal
      calc
        K * N ^ k * (Real.exp 1 * K * N ^ k) =
            Real.exp 1 * K ^ 2 * (N ^ k) ^ 2 := by ring_nf
        _ = Real.exp 1 * K ^ 2 * N ^ (2 * k) := by rw [hpow]

private lemma ennreal_add_sq_le (a b : ℝ≥0∞) :
    (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  have hsum : a + b ≤ 2 * max a b := by
    calc
      a + b ≤ max a b + max a b := add_le_add (le_max_left a b) (le_max_right a b)
      _ = 2 * max a b := by rw [two_mul]
  have hmax : (max a b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    by_cases hab : a ≤ b
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (sq_nonneg a)
    · rw [max_eq_left (le_of_not_ge hab)]
      exact le_add_of_nonneg_right (sq_nonneg b)
  calc
    (a + b) ^ 2 ≤ (2 * max a b) ^ 2 := by gcongr
    _ = 4 * (max a b) ^ 2 := by ring
    _ ≤ 4 * (a ^ 2 + b ^ 2) := by gcongr

private lemma lintegral_far_lpKernelD_sq_bound (D : ℝ) (hD : 1 ≤ D) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R N : ℝ, 10 ≤ R → R ≤ N → ∀ f : ℝ → ℂ,
      weightedL1 D f < ⊤ →
      (∫⁻ x : ℝ,
        (∫⁻ y in {y | R < |x - y|},
          ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ) ^ 2 *
          ENNReal.ofReal (sigmaWeight R x)) ≤
        ENNReal.ofReal (C * R ^ (-2 * D)) * weightedL1 D f ^ 2 := by
  obtain ⟨K, hK, hfar⟩ := lintegral_far_lpKernelD_bound D hD k
  obtain ⟨M, hM, hmoment⟩ := sigmaWeight_jp_moment D (by linarith)
  refine ⟨K ^ 2 * M, by positivity, ?_⟩
  intro R N hR hRN f hw
  have hRpos : 0 < R := by linarith
  have hRone : 1 ≤ R := by linarith
  let W := weightedL1 D f
  have hWtop : W ≠ ⊤ := ne_of_lt hw
  have hWsq : W ^ 2 ≠ ⊤ := by simp [W, hWtop]
  let q := -(2 * D + 1)
  let A := K ^ 2 * R ^ (2 * q)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hcoeff (x : ℝ) :
      (K * R ^ q * jp x ^ D) ^ 2 = A * jp x ^ (2 * D) := by
    have hRpow : (R ^ q) ^ 2 = R ^ (2 * q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
      ring_nf
    have hjpow : (jp x ^ D) ^ 2 = jp x ^ (2 * D) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (jp_pos x).le]
      ring_nf
    dsimp [A]
    rw [mul_pow, mul_pow, hRpow, hjpow]
  let far (x : ℝ) :=
    ∫⁻ y in {y | R < |x - y|}, ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ
  have hfarPoint (x : ℝ) : far x ≤
      ENNReal.ofReal (K * R ^ q * jp x ^ D) * W := by
    change (∫⁻ y in {y | R < |x - y|},
      ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ) ≤
      ENNReal.ofReal (K * R ^ (-(2 * D + 1)) * jp x ^ D) * weightedL1 D f
    exact hfar R N hR hRN f x
  have hpoint (x : ℝ) : far x ^ 2 * ENNReal.ofReal (sigmaWeight R x) ≤
      ENNReal.ofReal A *
        ENNReal.ofReal (jp x ^ (2 * D) * sigmaWeight R x) * W ^ 2 := by
    have hsq : far x ^ 2 ≤
        (ENNReal.ofReal (K * R ^ q * jp x ^ D) * W) ^ 2 := by
      gcongr
      exact hfarPoint x
    have hfact :
        (ENNReal.ofReal (K * R ^ q * jp x ^ D) * W) ^ 2 *
            ENNReal.ofReal (sigmaWeight R x) =
          ENNReal.ofReal A *
            ENNReal.ofReal (jp x ^ (2 * D) * sigmaWeight R x) * W ^ 2 := by
      have ha : 0 ≤ K * R ^ q * jp x ^ D := by
        have hRq : 0 < R ^ q := Real.rpow_pos_of_pos hRpos q
        have hjD : 0 < jp x ^ D := Real.rpow_pos_of_pos (jp_pos x) D
        exact mul_nonneg (mul_nonneg hK.le hRq.le) hjD.le
      rw [mul_pow, ← ENNReal.ofReal_pow ha 2, hcoeff x]
      have hleft : ENNReal.ofReal (A * jp x ^ (2 * D)) =
          ENNReal.ofReal A * ENNReal.ofReal (jp x ^ (2 * D)) := by
        rw [ENNReal.ofReal_mul hA]
      have hjnonneg : 0 ≤ jp x ^ (2 * D) :=
        Real.rpow_nonneg (jp_pos x).le _
      have hmoment : ENNReal.ofReal (jp x ^ (2 * D) * sigmaWeight R x) =
          ENNReal.ofReal (jp x ^ (2 * D)) * ENNReal.ofReal (sigmaWeight R x) := by
        rw [ENNReal.ofReal_mul hjnonneg]
      rw [hleft, hmoment]
      ac_rfl
    calc
      far x ^ 2 * ENNReal.ofReal (sigmaWeight R x) ≤
          (ENNReal.ofReal (K * R ^ q * jp x ^ D) * W) ^ 2 *
            ENNReal.ofReal (sigmaWeight R x) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = ENNReal.ofReal A *
          ENNReal.ofReal (jp x ^ (2 * D) * sigmaWeight R x) * W ^ 2 := hfact
  have hlin :
      (∫⁻ x : ℝ, far x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
        ENNReal.ofReal A * W ^ 2 * ENNReal.ofReal (M * R ^ (2 * D + 1)) := by
    calc
      (∫⁻ x : ℝ, far x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
          ∫⁻ x : ℝ,
            ENNReal.ofReal A * ENNReal.ofReal (jp x ^ (2 * D) * sigmaWeight R x) * W ^ 2 :=
        lintegral_mono hpoint
      _ = ENNReal.ofReal A * W ^ 2 *
          ∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (2 * D) * sigmaWeight R x) := by
        calc
          (∫⁻ x : ℝ,
              ENNReal.ofReal A * ENNReal.ofReal (jp x ^ (2 * D) * sigmaWeight R x) * W ^ 2) =
              ∫⁻ x : ℝ, (ENNReal.ofReal A * W ^ 2) *
                ENNReal.ofReal (jp x ^ (2 * D) * sigmaWeight R x) := by
            apply lintegral_congr
            intro x
            ac_rfl
          _ = (ENNReal.ofReal A * W ^ 2) *
              ∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (2 * D) * sigmaWeight R x) :=
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWsq)
          _ = ENNReal.ofReal A * W ^ 2 *
              ∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (2 * D) * sigmaWeight R x) := rfl
      _ ≤ ENNReal.ofReal A * W ^ 2 * ENNReal.ofReal (M * R ^ (2 * D + 1)) := by
        exact mul_le_mul_of_nonneg_left (hmoment R (by linarith)) (by positivity)
  have hscale : R ^ (2 * q) * R ^ (2 * D + 1) ≤ R ^ (-2 * D) := by
    have heq : R ^ (2 * q) * R ^ (2 * D + 1) = R ^ (-2 * D - 1) := by
      rw [← Real.rpow_add hRpos]
      congr 1
      dsimp [q]
      ring_nf
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le hRone (by linarith)
  calc
    (∫⁻ x : ℝ, far x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
        ENNReal.ofReal A * W ^ 2 * ENNReal.ofReal (M * R ^ (2 * D + 1)) := hlin
    _ = ENNReal.ofReal (K ^ 2 * M * (R ^ (2 * q) * R ^ (2 * D + 1))) * W ^ 2 := by
      have hcoeff : A * (M * R ^ (2 * D + 1)) =
          K ^ 2 * M * (R ^ (2 * q) * R ^ (2 * D + 1)) := by
        dsimp [A]
        ring_nf
      calc
        ENNReal.ofReal A * W ^ 2 * ENNReal.ofReal (M * R ^ (2 * D + 1)) =
            (ENNReal.ofReal A * ENNReal.ofReal (M * R ^ (2 * D + 1))) * W ^ 2 := by ac_rfl
        _ = ENNReal.ofReal (A * (M * R ^ (2 * D + 1))) * W ^ 2 := by
          rw [← ENNReal.ofReal_mul hA]
        _ = ENNReal.ofReal (K ^ 2 * M * (R ^ (2 * q) * R ^ (2 * D + 1))) * W ^ 2 := by
          rw [hcoeff]
    _ ≤ ENNReal.ofReal (K ^ 2 * M * R ^ (-2 * D)) * W ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply ENNReal.ofReal_le_ofReal
      have hKM : 0 ≤ K ^ 2 * M := by positivity
      exact mul_le_mul_of_nonneg_left hscale hKM

private lemma aestronglyMeasurable_lowPassD (k : ℕ) (N : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (lowPassD k N f) volume := by
  have hkernel : Continuous fun p : ℝ × ℝ => lpKernelD k N (p.1 - p.2) := by
    have hcont : Continuous fun z : ℝ => lpKernelD k N z := by
      change Continuous fun z : ℝ => (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * z)
      fun_prop
    exact hcont.comp (continuous_fst.sub continuous_snd)
  have hprod : AEStronglyMeasurable
      (fun p : ℝ × ℝ => lpKernelD k N (p.1 - p.2) * f p.2) (volume.prod volume) :=
    hkernel.aestronglyMeasurable.mul hf.comp_snd
  have hmeas := hprod.integral_prod_right'
  have hEq : (fun x : ℝ => ∫ y : ℝ, lpKernelD k N (x - y) * f y) = lowPassD k N f := by
    funext x
    rfl
  rw [← hEq]
  exact hmeas

private lemma sigmaL2_lowPassD_nearFar_bound (D : ℝ) (hD : 1 ≤ D) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R N : ℝ, 10 ≤ R → R ≤ N → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume → weightedL1 D f < ⊤ →
      sigmaL2 R (lowPassD k N f) ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (N ^ k) * sigmaL2 R f +
          ENNReal.ofReal (R ^ (-D)) * weightedL1 D f) := by
  obtain ⟨K, hK, hKmass⟩ := lintegral_lpKernelD_norm_bound k
  obtain ⟨Cf, hCf, hfarAll⟩ := lintegral_far_lpKernelD_sq_bound D hD k
  let Cn := Real.exp 1 * K ^ 2
  let C := 4 * (Cn + Cf + 1)
  have hCn : 0 < Cn := by dsimp [Cn]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R N hR hRN f hf hw
  let near (x : ℝ) : ℝ≥0∞ := ∫⁻ y : ℝ,
    (if |x - y| ≤ R then ‖lpKernelD k N (x - y)‖ₑ else 0) * ‖f y‖ₑ
  let far (x : ℝ) : ℝ≥0∞ :=
    ∫⁻ y in {y | R < |x - y|}, ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ
  have hRpos : 0 < R := by linarith
  have hkernelCont : Continuous fun z : ℝ => lpKernelD k N z := by
    change Continuous fun z : ℝ => (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * z)
    fun_prop
  have hkernelMeas : Measurable fun p : ℝ × ℝ =>
      ‖lpKernelD k N (p.1 - p.2)‖ₑ := by
    exact (continuous_enorm.comp
      (hkernelCont.comp (continuous_fst.sub continuous_snd))).measurable
  have hinput : AEMeasurable (fun x : ℝ => ‖f x‖ₑ) volume := hf.enorm
  have hinputPair : AEMeasurable (fun p : ℝ × ℝ => ‖f p.2‖ₑ) (volume.prod volume) :=
    hinput.comp_snd
  have hnearSet : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| ≤ R} := by
    apply measurableSet_le
    · exact (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
    · exact measurable_const
  have hfarSet : MeasurableSet {p : ℝ × ℝ | R < |p.1 - p.2|} := by
    apply measurableSet_lt measurable_const
    exact (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
  let nearIntegrand : ℝ × ℝ → ℝ≥0∞ := fun p =>
    (if |p.1 - p.2| ≤ R then ‖lpKernelD k N (p.1 - p.2)‖ₑ else 0) * ‖f p.2‖ₑ
  let farIntegrand : ℝ × ℝ → ℝ≥0∞ := fun p =>
    (if R < |p.1 - p.2| then ‖lpKernelD k N (p.1 - p.2)‖ₑ else 0) * ‖f p.2‖ₑ
  have hnearIntegrand : AEMeasurable nearIntegrand (volume.prod volume) := by
    have hkernelCut : Measurable fun p : ℝ × ℝ =>
        (if |p.1 - p.2| ≤ R then ‖lpKernelD k N (p.1 - p.2)‖ₑ else 0) :=
      Measurable.ite hnearSet hkernelMeas measurable_const
    exact hkernelCut.aemeasurable.mul hinputPair
  have hfarIntegrand : AEMeasurable farIntegrand (volume.prod volume) := by
    have hkernelCut : Measurable fun p : ℝ × ℝ =>
        (if R < |p.1 - p.2| then ‖lpKernelD k N (p.1 - p.2)‖ₑ else 0) :=
      Measurable.ite hfarSet hkernelMeas measurable_const
    exact hkernelCut.aemeasurable.mul hinputPair
  have hnearAEM : AEMeasurable near volume := by
    have h := hnearIntegrand.lintegral_prod_right'
    simpa [near, nearIntegrand] using h
  have hfarAEM : AEMeasurable far volume := by
    have h := hfarIntegrand.lintegral_prod_right'
    have hEq (x : ℝ) :
        (∫⁻ y : ℝ, farIntegrand (x, y)) = far x := by
      dsimp [far, farIntegrand]
      rw [show (fun y : ℝ =>
          (if R < |x - y| then ‖lpKernelD k N (x - y)‖ₑ else 0) * ‖f y‖ₑ) =
          {y | R < |x - y|}.indicator
            (fun y : ℝ => ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ) by
          funext y
          by_cases hy : R < |x - y| <;> simp [hy]]
      rw [lintegral_indicator (by
        apply measurableSet_lt measurable_const
        exact (continuous_abs.comp (continuous_const.sub continuous_id)).measurable)]
    exact h.congr (Filter.Eventually.of_forall hEq)
  have hsplit (x : ℝ) :
      (∫⁻ y : ℝ, ‖lpKernelD k N (x - y) * f y‖ₑ) = near x + far x := by
    have hs : MeasurableSet {y : ℝ | |x - y| ≤ R} := by
      apply measurableSet_le
      · exact (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
      · exact measurable_const
    have hnearEq : near x =
        ∫⁻ y in {y : ℝ | |x - y| ≤ R},
          ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ := by
      dsimp [near]
      rw [show (fun y : ℝ =>
          (if |x - y| ≤ R then ‖lpKernelD k N (x - y)‖ₑ else 0) * ‖f y‖ₑ) =
          {y | |x - y| ≤ R}.indicator
            (fun y : ℝ => ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ) by
          funext y
          by_cases hy : |x - y| ≤ R <;> simp [hy]]
      rw [lintegral_indicator hs]
    have hcompl : {y : ℝ | |x - y| ≤ R}ᶜ = {y | R < |x - y|} := by
      ext y
      simp
    calc
      (∫⁻ y : ℝ, ‖lpKernelD k N (x - y) * f y‖ₑ) =
          ∫⁻ y : ℝ, ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ := by
        apply lintegral_congr
        intro y
        simp only [enorm_mul]
      _ =
          (∫⁻ y in {y : ℝ | |x - y| ≤ R},
            ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ) +
          ∫⁻ y in {y : ℝ | |x - y| ≤ R}ᶜ,
            ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ :=
        (lintegral_add_compl _ hs).symm
      _ = near x + far x := by rw [← hnearEq, hcompl]
  have hpoint (x : ℝ) : ‖lowPassD k N f x‖ₑ ≤ near x + far x := by
    calc
      ‖lowPassD k N f x‖ₑ = ‖∫ y : ℝ, lpKernelD k N (x - y) * f y‖ₑ := rfl
      _ ≤ ∫⁻ y : ℝ, ‖lpKernelD k N (x - y) * f y‖ₑ :=
        enorm_integral_le_lintegral_enorm
          (fun y : ℝ => lpKernelD k N (x - y) * f y)
      _ = near x + far x := hsplit x
  have hnearBound :
      (∫⁻ x : ℝ, near x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
        ENNReal.ofReal (Cn * N ^ (2 * k)) * sigmaL2 R f ^ 2 := by
    simpa [Cn, near] using lintegral_near_lpKernelD_bound k K hK hKmass R N hR
      (by linarith : 1 ≤ N) f hf
  have hfarBound :
      (∫⁻ x : ℝ, far x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
        ENNReal.ofReal (Cf * R ^ (-2 * D)) * weightedL1 D f ^ 2 := by
    simpa [far] using hfarAll R N hR hRN f hw
  have hweightMeas : Measurable fun x : ℝ => ENNReal.ofReal (sigmaWeight R x) := by
    have hjp : Continuous jp := by fun_prop [jp]
    have hσ : Continuous fun x : ℝ => sigmaWeight R x := by fun_prop [sigmaWeight]
    exact ENNReal.measurable_ofReal.comp hσ.measurable
  have hnearSqAEM : AEMeasurable (fun x : ℝ => near x ^ 2 *
      ENNReal.ofReal (sigmaWeight R x)) volume :=
    hnearAEM.pow_const 2 |>.mul hweightMeas.aemeasurable
  have hfarSqAEM : AEMeasurable (fun x : ℝ => far x ^ 2 *
      ENNReal.ofReal (sigmaWeight R x)) volume :=
    hfarAEM.pow_const 2 |>.mul hweightMeas.aemeasurable
  let X := ENNReal.ofReal (N ^ k) * sigmaL2 R f
  let Y := ENNReal.ofReal (R ^ (-D)) * weightedL1 D f
  have hNpow : (N ^ k) ^ 2 = N ^ (2 * k) := by
    calc
      (N ^ k) ^ 2 = N ^ (k * 2) := (pow_mul N k 2).symm
      _ = N ^ (2 * k) := by rw [Nat.mul_comm]
  have hNnonneg : 0 ≤ N := by linarith
  have hXsq : X ^ 2 = ENNReal.ofReal (N ^ (2 * k)) * sigmaL2 R f ^ 2 := by
    dsimp [X]
    rw [mul_pow, ← ENNReal.ofReal_pow (pow_nonneg hNnonneg k) 2, hNpow]
  have hRpow : (R ^ (-D)) ^ 2 = R ^ (-2 * D) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
    ring_nf
  have hYsq : Y ^ 2 = ENNReal.ofReal (R ^ (-2 * D)) * weightedL1 D f ^ 2 := by
    dsimp [Y]
    rw [mul_pow, ← ENNReal.ofReal_pow (by positivity : 0 ≤ R ^ (-D)) 2, hRpow]
  have hnearScaled :
      (∫⁻ x : ℝ, near x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
        ENNReal.ofReal Cn * X ^ 2 := by
    calc
      (∫⁻ x : ℝ, near x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
          ENNReal.ofReal (Cn * N ^ (2 * k)) * sigmaL2 R f ^ 2 := hnearBound
      _ = ENNReal.ofReal Cn * X ^ 2 := by
        rw [ENNReal.ofReal_mul hCn.le, hXsq]
        ac_rfl
  have hfarScaled :
      (∫⁻ x : ℝ, far x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
        ENNReal.ofReal Cf * Y ^ 2 := by
    calc
      (∫⁻ x : ℝ, far x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
          ENNReal.ofReal (Cf * R ^ (-2 * D)) * weightedL1 D f ^ 2 := hfarBound
      _ = ENNReal.ofReal Cf * Y ^ 2 := by
        rw [ENNReal.ofReal_mul hCf.le, hYsq]
        ac_rfl
  have hlowAEM := aestronglyMeasurable_lowPassD k N f hf
  have hlowSq := sigmaL2_sq_eq_lintegral R (lowPassD k N f) hlowAEM
  have hsumBound :
      sigmaL2 R (lowPassD k N f) ^ 2 ≤ 4 *
        (ENNReal.ofReal Cn * X ^ 2 + ENNReal.ofReal Cf * Y ^ 2) := by
    rw [hlowSq]
    calc
      (∫⁻ x : ℝ, ‖lowPassD k N f x‖ₑ ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
          ∫⁻ x : ℝ, (near x + far x) ^ 2 * ENNReal.ofReal (sigmaWeight R x) := by
        apply lintegral_mono
        intro x
        exact mul_le_mul_of_nonneg_right (by gcongr; exact hpoint x) (by positivity)
      _ ≤ 4 * ((∫⁻ x : ℝ, near x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) +
            ∫⁻ x : ℝ, far x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) := by
        calc
          (∫⁻ x : ℝ, (near x + far x) ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
              ∫⁻ x : ℝ, 4 * ((near x ^ 2 + far x ^ 2) *
                ENNReal.ofReal (sigmaWeight R x)) := by
            apply lintegral_mono
            intro x
            calc
              (near x + far x) ^ 2 * ENNReal.ofReal (sigmaWeight R x) ≤
                  4 * (near x ^ 2 + far x ^ 2) * ENNReal.ofReal (sigmaWeight R x) :=
                mul_le_mul_of_nonneg_right (ennreal_add_sq_le (near x) (far x)) (by positivity)
              _ = 4 * ((near x ^ 2 + far x ^ 2) *
                  ENNReal.ofReal (sigmaWeight R x)) := by ac_rfl
          _ = 4 * (∫⁻ x : ℝ, (near x ^ 2 + far x ^ 2) *
              ENNReal.ofReal (sigmaWeight R x)) := by
            rw [lintegral_const_mul' _ _ (by simp : (4 : ℝ≥0∞) ≠ ⊤)]
          _ = 4 * ((∫⁻ x : ℝ, near x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) +
              ∫⁻ x : ℝ, far x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) := by
            calc
              4 * (∫⁻ x : ℝ, (near x ^ 2 + far x ^ 2) *
                  ENNReal.ofReal (sigmaWeight R x)) =
                  4 * (∫⁻ x : ℝ, near x ^ 2 * ENNReal.ofReal (sigmaWeight R x) +
                    far x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) := by
                congr 1
                apply lintegral_congr
                intro x
                rw [add_mul]
              _ = 4 * ((∫⁻ x : ℝ, near x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) +
                  ∫⁻ x : ℝ, far x ^ 2 * ENNReal.ofReal (sigmaWeight R x)) := by
                rw [lintegral_add_left' hnearSqAEM]
      _ ≤ 4 * (ENNReal.ofReal Cn * X ^ 2 + ENNReal.ofReal Cf * Y ^ 2) := by
        gcongr
  have hCnC : 4 * Cn ≤ C ^ 2 := by
    have h₁ : 4 * Cn ≤ C := by dsimp [C]; nlinarith [hCn]
    have h₂ : 1 ≤ C := by dsimp [C]; nlinarith [hCn, hCf]
    have h₃ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ C)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4 * Cn)
    nlinarith [h₃, h₄]
  have hCfC : 4 * Cf ≤ C ^ 2 := by
    have h₁ : 4 * Cf ≤ C := by dsimp [C]; nlinarith [hCn, hCf]
    have h₂ : 1 ≤ C := by dsimp [C]; nlinarith [hCn, hCf]
    have h₃ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ C)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4 * Cf)
    nlinarith [h₃, h₄]
  have hcoefN : 4 * ENNReal.ofReal Cn ≤ ENNReal.ofReal (C ^ 2) := by
    have heq : 4 * ENNReal.ofReal Cn = ENNReal.ofReal (4 * Cn) := by
      calc
        4 * ENNReal.ofReal Cn = ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal Cn := by norm_num
        _ = ENNReal.ofReal (4 * Cn) :=
          (ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)) (q := Cn)).symm
    rw [heq]
    exact ENNReal.ofReal_le_ofReal hCnC
  have hcoefF : 4 * ENNReal.ofReal Cf ≤ ENNReal.ofReal (C ^ 2) := by
    have heq : 4 * ENNReal.ofReal Cf = ENNReal.ofReal (4 * Cf) := by
      calc
        4 * ENNReal.ofReal Cf = ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal Cf := by norm_num
        _ = ENNReal.ofReal (4 * Cf) :=
          (ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)) (q := Cf)).symm
    rw [heq]
    exact ENNReal.ofReal_le_ofReal hCfC
  have htargetSq :
      sigmaL2 R (lowPassD k N f) ^ 2 ≤ (ENNReal.ofReal C * (X + Y)) ^ 2 := by
    calc
      sigmaL2 R (lowPassD k N f) ^ 2 ≤
          4 * (ENNReal.ofReal Cn * X ^ 2 + ENNReal.ofReal Cf * Y ^ 2) := hsumBound
      _ ≤ ENNReal.ofReal (C ^ 2) * (X + Y) ^ 2 := by
        calc
          4 * (ENNReal.ofReal Cn * X ^ 2 + ENNReal.ofReal Cf * Y ^ 2) =
              (4 * ENNReal.ofReal Cn) * X ^ 2 +
                (4 * ENNReal.ofReal Cf) * Y ^ 2 := by rw [mul_add]; ac_rfl
          _ ≤ ENNReal.ofReal (C ^ 2) * X ^ 2 +
                ENNReal.ofReal (C ^ 2) * Y ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_right hcoefN (by positivity))
                (mul_le_mul_of_nonneg_right hcoefF (by positivity))
          _ ≤ ENNReal.ofReal (C ^ 2) * (X + Y) ^ 2 := by
            have hsumSq : X ^ 2 + Y ^ 2 ≤ (X + Y) ^ 2 := by
              rw [add_sq]
              calc
                X ^ 2 + Y ^ 2 ≤ (X ^ 2 + Y ^ 2) + 2 * X * Y :=
                  le_add_of_nonneg_right (by positivity)
                _ = X ^ 2 + 2 * X * Y + Y ^ 2 := by ring_nf
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left hsumSq
              (by positivity : 0 ≤ ENNReal.ofReal (C ^ 2))
      _ = (ENNReal.ofReal C * (X + Y)) ^ 2 := by
        rw [ENNReal.ofReal_pow hC.le 2, mul_pow]
  have hroot (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
    simpa using ENNReal.pow_rpow_inv_natCast (by norm_num : (2 : ℕ) ≠ 0) a
  have hsqrt := ENNReal.rpow_le_rpow htargetSq (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [hroot, hroot] at hsqrt
  simpa [X, Y] using hsqrt

end InfiniteVolume

namespace InfiniteVolume

private lemma sigmaWeight_le_of_le (R₁ R₂ x : ℝ) (hR₁ : 0 < R₁)
    (hR₁₂ : R₁ ≤ R₂) : sigmaWeight R₁ x ≤ sigmaWeight R₂ x := by
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hR₁₂
  have hratio : |x| / R₂ ≤ |x| / R₁ :=
    div_le_div_of_nonneg_left (abs_nonneg x) hR₁ hR₁₂
  have habs : |x / R₂| ≤ |x / R₁| := by
    simpa [abs_div, abs_of_pos hR₁, abs_of_pos hR₂] using hratio
  have hsq : (|x / R₂|) ^ 2 ≤ (|x / R₁|) ^ 2 := by
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 habs
  have hjp : jp (x / R₂) ≤ jp (x / R₁) := by
    have h₁ : 0 ≤ jp (x / R₂) := (jp_pos _).le
    have h₂ : 0 ≤ jp (x / R₁) := (jp_pos _).le
    have hsq' : (x / R₂) ^ 2 ≤ (x / R₁) ^ 2 := by
      simpa only [sq_abs] using hsq
    apply (sq_le_sq₀ h₁ h₂).mp
    rw [jp_sq, jp_sq]
    linarith
  rw [sigmaWeight, sigmaWeight]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma sigmaL2_le_of_sigmaWeight_le (R₁ R₂ : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume)
    (hweight : ∀ x, sigmaWeight R₁ x ≤ sigmaWeight R₂ x) :
    sigmaL2 R₁ f ≤ sigmaL2 R₂ f := by
  have hsquare : sigmaL2 R₁ f ^ 2 ≤ sigmaL2 R₂ f ^ 2 := by
    rw [sigmaL2_sq_eq_lintegral R₁ f hf, sigmaL2_sq_eq_lintegral R₂ f hf]
    exact lintegral_mono fun x => mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (hweight x)) (by positivity)
  have hroot (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
    simpa using ENNReal.pow_rpow_inv_natCast (by norm_num : (2 : ℕ) ≠ 0) a
  have h := ENNReal.rpow_le_rpow hsquare (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hroot, hroot] at h
  exact h

theorem sigmaL2_lowPass_le (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      sigmaL2 R (lowPass R f) ≤
        ENNReal.ofReal C * (sigmaL2 R f +
          ENNReal.ofReal (R ^ (-D)) * weightedL1 D f) := by
  obtain ⟨C, hC, hbound⟩ := sigmaL2_lowPassD_nearFar_bound D hD 0
  refine ⟨C, hC, ?_⟩
  intro R hR f hf
  by_cases hfinite : weightedL1 D f < ⊤
  · have h := hbound R R hR le_rfl f hf hfinite
    have hfun : lowPassD 0 R f = lowPass R f := by
      funext x
      exact lowPassD_zero R f x
    rw [hfun] at h
    simpa using h
  · have htop : weightedL1 D f = ⊤ := le_antisymm le_top (le_of_not_gt hfinite)
    have hcoef : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hC
    have hpow : ENNReal.ofReal (R ^ (-D)) ≠ 0 := by
      apply ENNReal.ofReal_ne_zero_iff.mpr
      exact Real.rpow_pos_of_pos (by linarith) _
    simp [htop, hcoef, hpow]

theorem sigmaL2_lowPassD_one_le (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      sigmaL2 R (lowPassD 1 R f) ≤
        ENNReal.ofReal C * (ENNReal.ofReal R * sigmaL2 R (lowPass R f) +
          ENNReal.ofReal (R ^ (-D)) * weightedL1 D f) := by
  obtain ⟨Cg, hCg, hgeneric⟩ := sigmaL2_lowPassD_nearFar_bound D hD 1
  obtain ⟨Cw, hCw, hwBound⟩ := weightedL1_lowPass_le D (by linarith)
  let C := Cg * (2 + Cw)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R hR f hf
  by_cases hfinite : weightedL1 D f < ⊤
  · let g := lowPass R f
    have hRpos : 0 < R := by linarith
    have hRone : 1 ≤ R := by linarith
    have hfun : lowPassD 0 R f = lowPass R f := by
      funext x
      exact lowPassD_zero R f x
    have hg : AEStronglyMeasurable g volume := by
      change AEStronglyMeasurable (lowPass R f) volume
      rw [← hfun]
      exact aestronglyMeasurable_lowPassD 0 R f hf
    have hWgBound : weightedL1 D g ≤ ENNReal.ofReal Cw * weightedL1 D f := by
      simpa [g] using hwBound R hRone f hf
    have hWg : weightedL1 D g < ⊤ :=
      lt_of_le_of_lt hWgBound
        (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top : ENNReal.ofReal Cw < ⊤) hfinite)
    have hrep : lowPassD 1 (2 * R) g = lowPassD 1 R f := by
      funext x
      simpa [g] using lowPassD_lowPass_of_le 1 R (2 * R) hRpos
        (by nlinarith) D f hf hfinite x
    have hbase' := hgeneric R (2 * R) hR (by nlinarith) g hg hWg
    rw [hrep] at hbase'
    have hbase : sigmaL2 R (lowPassD 1 R f) ≤
        ENNReal.ofReal Cg * (ENNReal.ofReal (2 * R) * sigmaL2 R g +
          ENNReal.ofReal (R ^ (-D)) * weightedL1 D g) := by
      simpa only [pow_one] using hbase'
    let X := ENNReal.ofReal R * sigmaL2 R g
    let Y := ENNReal.ofReal (R ^ (-D)) * weightedL1 D f
    have hhead : ENNReal.ofReal (2 * R) * sigmaL2 R g ≤ 2 * X := by
      dsimp [X]
      rw [show 2 * R = (2 : ℝ) * R by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [mul_assoc]
    have htail : ENNReal.ofReal (R ^ (-D)) * weightedL1 D g ≤
        ENNReal.ofReal Cw * Y := by
      calc
        ENNReal.ofReal (R ^ (-D)) * weightedL1 D g ≤
            ENNReal.ofReal (R ^ (-D)) *
            (ENNReal.ofReal Cw * weightedL1 D f) :=
          mul_le_mul_of_nonneg_left hWgBound (by positivity)
        _ = ENNReal.ofReal Cw * Y := by dsimp [Y]; ac_rfl
    have hcoef2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + Cw) := by
      calc
        2 = ENNReal.ofReal (2 : ℝ) := by norm_num
        _ ≤ ENNReal.ofReal (2 + Cw) := ENNReal.ofReal_le_ofReal (by linarith)
    have hcoefw : ENNReal.ofReal Cw ≤ ENNReal.ofReal (2 + Cw) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hsum : 2 * X + ENNReal.ofReal Cw * Y ≤
        ENNReal.ofReal (2 + Cw) * (X + Y) := by
      calc
        2 * X + ENNReal.ofReal Cw * Y ≤
            ENNReal.ofReal (2 + Cw) * X + ENNReal.ofReal (2 + Cw) * Y :=
          add_le_add (mul_le_mul_of_nonneg_right hcoef2 (by positivity))
            (mul_le_mul_of_nonneg_right hcoefw (by positivity))
        _ = ENNReal.ofReal (2 + Cw) * (X + Y) := by rw [mul_add]
    calc
      sigmaL2 R (lowPassD 1 R f) ≤
          ENNReal.ofReal Cg *
            (ENNReal.ofReal (2 * R) * sigmaL2 R g +
              ENNReal.ofReal (R ^ (-D)) * weightedL1 D g) := hbase
      _ ≤ ENNReal.ofReal Cg * (2 * X + ENNReal.ofReal Cw * Y) :=
        mul_le_mul_of_nonneg_left (add_le_add hhead htail) (by positivity)
      _ ≤ ENNReal.ofReal Cg *
            (ENNReal.ofReal (2 + Cw) * (X + Y)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ENNReal.ofReal C * (X + Y) := by
        rw [show C = Cg * (2 + Cw) by rfl, ENNReal.ofReal_mul (by positivity)]
        ac_rfl
  · have htop : weightedL1 D f = ⊤ := le_antisymm le_top (le_of_not_gt hfinite)
    have hcoef : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hC
    have hpow : ENNReal.ofReal (R ^ (-D)) ≠ 0 := by
      apply ENNReal.ofReal_ne_zero_iff.mpr
      exact Real.rpow_pos_of_pos (by linarith) _
    simp [htop, hcoef, hpow]

theorem sigmaL2_lowPass_le_of_le (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R₁ R₂ : ℝ, 10 ≤ R₁ → 4 * R₁ ≤ R₂ →
      ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      sigmaL2 R₁ (lowPass R₁ f) ≤
        ENNReal.ofReal C *
          (sigmaL2 R₂ (lowPass R₂ f) + ENNReal.ofReal (R₁ ^ (-D)) * weightedL1 D f) := by
  obtain ⟨C₁, hC₁, hlow⟩ := sigmaL2_lowPass_le D hD
  obtain ⟨Cw, hCw, hwBound⟩ := weightedL1_lowPass_le D (by linarith)
  let C := C₁ * (1 + Cw)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R₁ R₂ hR₁ hR₁₂ f hf
  by_cases hfinite : weightedL1 D f < ⊤
  · let g := lowPass R₂ f
    have hR₁pos : 0 < R₁ := by linarith
    have hR₂one : 1 ≤ R₂ := by nlinarith
    have hR₁R₂ : R₁ ≤ R₂ := by nlinarith
    have hsmall : 9 / 8 * R₁ ≤ R₂ := by nlinarith
    have hfun : lowPassD 0 R₂ f = lowPass R₂ f := by
      funext x
      exact lowPassD_zero R₂ f x
    have hg : AEStronglyMeasurable g volume := by
      change AEStronglyMeasurable (lowPass R₂ f) volume
      rw [← hfun]
      exact aestronglyMeasurable_lowPassD 0 R₂ f hf
    have hWgBound : weightedL1 D g ≤ ENNReal.ofReal Cw * weightedL1 D f := by
      simpa [g] using hwBound R₂ hR₂one f hf
    have hWg : weightedL1 D g < ⊤ :=
      lt_of_le_of_lt hWgBound
        (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top : ENNReal.ofReal Cw < ⊤) hfinite)
    have hrep : lowPass R₁ g = lowPass R₁ f := by
      funext x
      simpa [g] using lowPass_lowPass_of_le' R₁ R₂ hR₁pos hsmall D f hf hfinite x
    have hbase' := hlow R₁ hR₁ g hg
    rw [hrep] at hbase'
    have hbase : sigmaL2 R₁ (lowPass R₁ f) ≤
        ENNReal.ofReal C₁ *
          (sigmaL2 R₁ g + ENNReal.ofReal (R₁ ^ (-D)) * weightedL1 D g) := hbase'
    have hmono : sigmaL2 R₁ g ≤ sigmaL2 R₂ g :=
      sigmaL2_le_of_sigmaWeight_le R₁ R₂ g hg
        (fun x => sigmaWeight_le_of_le R₁ R₂ x hR₁pos hR₁R₂)
    let X := sigmaL2 R₂ g
    let Y := ENNReal.ofReal (R₁ ^ (-D)) * weightedL1 D f
    have htail : ENNReal.ofReal (R₁ ^ (-D)) * weightedL1 D g ≤
        ENNReal.ofReal Cw * Y := by
      calc
        ENNReal.ofReal (R₁ ^ (-D)) * weightedL1 D g ≤
            ENNReal.ofReal (R₁ ^ (-D)) *
              (ENNReal.ofReal Cw * weightedL1 D f) :=
          mul_le_mul_of_nonneg_left hWgBound (by positivity)
        _ = ENNReal.ofReal Cw * Y := by dsimp [Y]; ac_rfl
    have hcoef1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + Cw) := by
      calc
        1 = ENNReal.ofReal (1 : ℝ) := by norm_num
        _ ≤ ENNReal.ofReal (1 + Cw) := ENNReal.ofReal_le_ofReal (by linarith)
    have hcoefw : ENNReal.ofReal Cw ≤ ENNReal.ofReal (1 + Cw) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hsum : X + ENNReal.ofReal Cw * Y ≤ ENNReal.ofReal (1 + Cw) * (X + Y) := by
      calc
        X + ENNReal.ofReal Cw * Y ≤
            ENNReal.ofReal (1 + Cw) * X + ENNReal.ofReal (1 + Cw) * Y :=
          add_le_add (by simpa using mul_le_mul_of_nonneg_right hcoef1 (by positivity))
            (mul_le_mul_of_nonneg_right hcoefw (by positivity))
        _ = ENNReal.ofReal (1 + Cw) * (X + Y) := by rw [mul_add]
    calc
      sigmaL2 R₁ (lowPass R₁ f) ≤
          ENNReal.ofReal C₁ *
            (sigmaL2 R₁ (lowPass R₂ f) +
              ENNReal.ofReal (R₁ ^ (-D)) * weightedL1 D (lowPass R₂ f)) := hbase
      _ ≤ ENNReal.ofReal C₁ * (X + ENNReal.ofReal Cw * Y) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add hmono htail
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (1 + Cw) * (X + Y)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ENNReal.ofReal C * (X + Y) := by
        rw [show C = C₁ * (1 + Cw) by rfl,
          ENNReal.ofReal_mul (by positivity)]
        ac_rfl
  · have htop : weightedL1 D f = ⊤ := le_antisymm le_top (le_of_not_gt hfinite)
    have hcoef : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hC
    have hpow : ENNReal.ofReal (R₁ ^ (-D)) ≠ 0 := by
      apply ENNReal.ofReal_ne_zero_iff.mpr
      exact Real.rpow_pos_of_pos (by linarith) _
    simp [htop, hcoef, hpow]

end InfiniteVolume

end
