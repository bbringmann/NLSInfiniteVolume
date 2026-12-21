module

public import InfiniteVolume.LittlewoodPaley.Operators
public import InfiniteVolume.LittlewoodPaley.Norms

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.PSeries

/-!
# Bernstein estimates for Littlewood--Paley kernels

The operator Bernstein estimate and the local weighted estimates (Lemma 2.1 and its uses;
Deviation 16 in `docs/ERRATA-AND-DEVIATIONS.md`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private theorem eLpNorm_lpKernel_translate_le (r : ℝ) (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N → ∀ x : ℝ,
      eLpNorm (fun y : ℝ ↦ lpKernel N (x - y))
          (ENNReal.ofReal (Real.conjExponent r)) volume ≤
        ENNReal.ofReal (C * N ^ (1 / r)) := by
  let s := Real.conjExponent r
  have hs : 0 < s := by
    dsimp [s, Real.conjExponent]
    positivity
  let p : ℝ≥0∞ := ENNReal.ofReal s
  let E := eLpNorm lpKernelOne p volume
  have hEtop : E < ∞ := by
    dsimp [E, p]
    exact lpKernelOne.eLpNorm_lt_top _ volume
  let C : ℝ := E.toReal + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro N hN x
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 N hN.ne')).toMeasurableEquiv
  have he_apply (z : ℝ) : e z = N * z := by
    simp [e, smul_eq_mul]
  have hmap : volume.map e = ENNReal.ofReal (N⁻¹) • volume := by
    have hefun : (e : ℝ → ℝ) = fun z => N * z := by
      funext z
      exact he_apply z
    have h := MeasureTheory.Measure.map_addHaar_smul (volume : Measure ℝ) hN.ne'
    rw [hefun]
    simpa [smul_eq_mul, Module.finrank_self, abs_of_pos (inv_pos.mpr hN),
      ENNReal.ofReal_inv_of_pos hN] using h
  have hcomp : eLpNorm (fun z : ℝ ↦ lpKernelOne (e z)) p volume =
      eLpNorm lpKernelOne p (volume.map e) :=
    e.measurableEmbedding.eLpNorm_map_measure.symm
  have hscale : eLpNorm (fun z : ℝ ↦ lpKernel N z) p volume =
      ENNReal.ofReal N * (ENNReal.ofReal (N⁻¹)) ^ (1 / p).toReal * E := by
    calc
      eLpNorm (fun z : ℝ ↦ lpKernel N z) p volume =
          eLpNorm (fun z : ℝ ↦ (N : ℂ) • lpKernelOne (N * z)) p volume := by
            rfl
      _ = ENNReal.ofReal N * eLpNorm (fun z : ℝ ↦ lpKernelOne (N * z)) p volume := by
        change eLpNorm ((N : ℂ) • (fun z : ℝ ↦ lpKernelOne (N * z))) p volume = _
        rw [eLpNorm_const_smul]
        congr 1
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
      _ = ENNReal.ofReal N * eLpNorm lpKernelOne p (volume.map e) := by
        rw [show (fun z : ℝ ↦ lpKernelOne (N * z)) =
            (fun z : ℝ ↦ lpKernelOne (e z)) by funext z; rw [he_apply], hcomp]
      _ = ENNReal.ofReal N * eLpNorm lpKernelOne p
            (ENNReal.ofReal (N⁻¹) • volume) := by rw [hmap]
      _ = ENNReal.ofReal N * (ENNReal.ofReal (N⁻¹)) ^ (1 / p).toReal * E := by
        rw [eLpNorm_smul_measure_of_ne_zero
          (by exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr hN)).ne') lpKernelOne p volume]
        simp [E, p, mul_assoc]
  have hE : E ≤ ENNReal.ofReal C := by
    dsimp [C]
    calc
      E = ENNReal.ofReal E.toReal := (ENNReal.ofReal_toReal hEtop.ne).symm
      _ ≤ ENNReal.ofReal (E.toReal + 1) :=
        ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := E)])
  have hpow : (1 / p).toReal = 1 / s := by
    dsimp [p]
    simp [ENNReal.toReal_ofReal (le_of_lt hs)]
  have hexp : 1 - 1 / s = 1 / r := by
    dsimp [s, Real.conjExponent]
    field_simp
    ring
  have hreal : N * (N⁻¹) ^ (1 / s) = N ^ (1 / r) := by
    have hinv : (N⁻¹) ^ (1 / s) = N ^ (-(1 / s)) := by
      rw [← Real.rpow_neg_eq_inv_rpow N (1 / s)]
    calc
      N * (N⁻¹) ^ (1 / s) = N ^ (1 : ℝ) * N ^ (-(1 / s)) := by
        rw [Real.rpow_one, hinv]
      _ = N ^ (1 + -(1 / s)) := by rw [← Real.rpow_add hN]
      _ = N ^ (1 / r) := by rw [show 1 + -(1 / s) = 1 / r by linarith [hexp]]
  have hfinal : ENNReal.ofReal N * (ENNReal.ofReal (N⁻¹)) ^ (1 / p).toReal * E ≤
      ENNReal.ofReal (C * N ^ (1 / r)) := by
    rw [hpow, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hN.le)
      (by positivity : 0 ≤ 1 / s)]
    rw [← ENNReal.ofReal_mul (le_of_lt hN)]
    rw [hreal]
    calc
      ENNReal.ofReal (N ^ (1 / r)) * E ≤
          ENNReal.ofReal (N ^ (1 / r)) * ENNReal.ofReal C :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = ENNReal.ofReal (C * N ^ (1 / r)) := by
        rw [ENNReal.ofReal_mul hC.le]
        ring
  have htranslate : eLpNorm (fun y : ℝ ↦ lpKernel N (x - y)) p volume =
      eLpNorm (fun z : ℝ ↦ lpKernel N z) p volume := by
    let subLeft : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft x).toMeasurableEquiv
    have hmp := volume.measurePreserving_sub_left x
    calc
      eLpNorm (fun y : ℝ ↦ lpKernel N (x - y)) p volume =
          eLpNorm ((fun z : ℝ ↦ lpKernel N z) ∘ subLeft) p volume := by
            rfl
      _ = eLpNorm (fun z : ℝ ↦ lpKernel N z) p volume :=
        eLpNorm_comp_measurePreserving (by
          have hcont : Continuous (lpKernel N) := by
            change Continuous (fun z : ℝ ↦ (N : ℂ) * lpKernelOne (N * z))
            fun_prop
          exact hcont.aestronglyMeasurable) hmp
  rw [htranslate]
  have hq : p = ENNReal.ofReal (Real.conjExponent r) := rfl
  rw [hq]
  exact hscale.trans_le hfinal

private theorem lpKernel_norm_le_separated_cells (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ x₀ y₀ : ℝ, 4 < |x₀ - y₀| →
      ∀ x ∈ Set.Icc (x₀ - 1) (x₀ + 1), ∀ y ∈ Set.Icc (y₀ - 1) (y₀ + 1),
        ‖lpKernel N (x - y)‖ ≤ C * N * (N * |x₀ - y₀|) ^ (-(A : ℝ)) := by
  obtain ⟨K, hK, hdecay⟩ := lpKernel_norm_le A
  refine ⟨2 ^ A * K, mul_pos (by positivity) hK, ?_⟩
  intro N hN x₀ y₀ hsep x hx y hy
  have hNpos : 0 < N := by linarith
  have hx0x : |x₀ - x| ≤ 1 := by
    rcases hx with ⟨hx₁, hx₂⟩
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have hyy0 : |y - y₀| ≤ 1 := by
    rcases hy with ⟨hy₁, hy₂⟩
    rw [abs_le]
    constructor <;> linarith
  have hcenters : |x₀ - y₀| ≤ |x₀ - x| + |x - y| + |y - y₀| := by
    calc
      |x₀ - y₀| = |(x₀ - x) + (x - y) + (y - y₀)| := by congr 1; ring
      _ ≤ |x₀ - x| + |x - y| + |y - y₀| := by
        calc
          |(x₀ - x) + (x - y) + (y - y₀)| ≤
              |(x₀ - x) + (x - y)| + |y - y₀| := abs_add_le _ _
          _ ≤ |x₀ - x| + |x - y| + |y - y₀| := by gcongr; exact abs_add_le _ _
  have hdist : |x₀ - y₀| / 2 ≤ |x - y| := by linarith
  have hdenom : N * |x₀ - y₀| / 2 ≤ 1 + N * |x - y| := by
    have hmul := mul_le_mul_of_nonneg_left hdist (by linarith : 0 ≤ N)
    nlinarith [abs_nonneg (x - y)]
  have hbase : 0 < N * |x₀ - y₀| := by
    apply mul_pos hNpos
    apply abs_pos.mpr
    apply sub_ne_zero.mpr
    intro heq
    subst y₀
    norm_num at hsep
  have hdenom_pos : 0 < 1 + N * |x - y| := by positivity
  have hkernel := hdecay N hNpos (x - y)
  have hpower : (N * |x₀ - y₀| / 2) ^ A ≤ (1 + N * |x - y|) ^ A :=
    pow_le_pow_left₀ (by positivity) hdenom A
  have hnegative :
      (1 + N * |x - y|) ^ (-(A : ℝ)) ≤ 2 ^ A * (N * |x₀ - y₀|) ^ (-(A : ℝ)) := by
    have hrecip : 1 / (1 + N * |x - y|) ^ A ≤
        1 / (N * |x₀ - y₀| / 2) ^ A := by
      exact one_div_le_one_div_of_le
        (by positivity : 0 < (N * |x₀ - y₀| / 2) ^ A) hpower
    have hfactor : 1 / (N * |x₀ - y₀| / 2) ^ A =
        2 ^ A * (N * |x₀ - y₀|) ^ (-(A : ℝ)) := by
      rw [div_pow, Real.rpow_neg hbase.le, Real.rpow_natCast]
      field_simp
    calc
      (1 + N * |x - y|) ^ (-(A : ℝ)) = 1 / (1 + N * |x - y|) ^ A := by
        rw [Real.rpow_neg hdenom_pos.le, Real.rpow_natCast]
        simp [one_div]
      _ ≤ 1 / (N * |x₀ - y₀| / 2) ^ A := hrecip
      _ = 2 ^ A * (N * |x₀ - y₀|) ^ (-(A : ℝ)) := hfactor
  calc
    ‖lpKernel N (x - y)‖ ≤ K * N / (1 + N * |x - y|) ^ A := hkernel
    _ = K * N * (1 + N * |x - y|) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
      ring
    _ ≤ K * N * (2 ^ A * (N * |x₀ - y₀|) ^ (-(A : ℝ))) :=
      mul_le_mul_of_nonneg_left hnegative (mul_nonneg hK.le hNpos.le)
    _ = 2 ^ A * K * N * (N * |x₀ - y₀|) ^ (-(A : ℝ)) := by ring

/-- Operator Bernstein, `q = ∞` (the standard `L^r → L^∞` Bernstein inequality). -/
theorem norm_lowPass_le_eLpNorm (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N → ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume → ∀ x : ℝ,
      ‖lowPass N f x‖ₑ ≤
        ENNReal.ofReal (C * N ^ (1 / r)) * eLpNorm f (ENNReal.ofReal r) volume := by
  by_cases hr1 : r = 1
  · subst r
    obtain ⟨K, hK, hkernel⟩ := lpKernel_norm_le 0
    refine ⟨K, hK, ?_⟩
    intro N hN f hf x
    have hpoint : ∀ y : ℝ, ‖lpKernel N (x - y)‖ ≤ K * N := by
      intro y
      simpa using hkernel N hN (x - y)
    have hbound : ‖lowPass N f x‖ₑ ≤
        ENNReal.ofReal (K * N) * ∫⁻ y, ‖f y‖ₑ := by
      calc
        ‖lowPass N f x‖ₑ ≤ ∫⁻ y, ‖lpKernel N (x - y) * f y‖ₑ := by
          change ‖∫ y, lpKernel N (x - y) * f y‖ₑ ≤ _
          exact enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ y, ENNReal.ofReal (K * N) * ‖f y‖ₑ := by
          apply lintegral_mono
          intro y
          change ‖lpKernel N (x - y) * f y‖ₑ ≤ _
          rw [enorm_mul]
          calc
            ‖lpKernel N (x - y)‖ₑ * ‖f y‖ₑ =
                ENNReal.ofReal ‖lpKernel N (x - y)‖ * ‖f y‖ₑ := by rw [← ofReal_norm]
            _ ≤ ENNReal.ofReal (K * N) * ‖f y‖ₑ :=
              mul_le_mul_of_nonneg_right
                (ENNReal.ofReal_le_ofReal (hpoint y)) (by positivity)
        _ = ENNReal.ofReal (K * N) * ∫⁻ y, ‖f y‖ₑ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hbound' : ‖lowPass N f x‖ₑ ≤ ENNReal.ofReal (K * N) * eLpNorm f 1 volume := by
      rw [eLpNorm_one_eq_lintegral_enorm hf]
      exact hbound
    have hfinal : ENNReal.ofReal (K * N) * eLpNorm f 1 volume ≤
        ENNReal.ofReal (K * N ^ ((1 : ℝ) / 1)) * eLpNorm f (ENNReal.ofReal 1) volume := by
      rw [ENNReal.ofReal_one]
      have hpow : N ^ ((1 : ℝ) / 1) = N := by norm_num [Real.rpow_one]
      rw [hpow]
    exact hbound'.trans hfinal
  · have hrgt : 1 < r := lt_of_le_of_ne hr (Ne.symm hr1)
    have hrpos : 0 < r := lt_trans zero_lt_one hrgt
    obtain ⟨C, hC, hkernel⟩ := eLpNorm_lpKernel_translate_le r hrgt
    refine ⟨C, hC, ?_⟩
    intro N hN f hf x
    let s := Real.conjExponent r
    have hs : 0 < s := by dsimp [s, Real.conjExponent]; positivity
    have hconj : r.HolderConjugate s := Real.HolderConjugate.conjExponent hrgt
    have hconj' : s.HolderConjugate r := hconj.symm
    have hkernelCont : Continuous (fun y : ℝ ↦ lpKernel N (x - y)) := by
      have hK : Continuous (lpKernel N) := by
        change Continuous (fun z : ℝ ↦ (N : ℂ) * lpKernelOne (N * z))
        fun_prop
      exact hK.comp (continuous_const.sub continuous_id)
    have hkernelmeas : AEMeasurable
        (fun y : ℝ ↦ ‖lpKernel N (x - y)‖ₑ) volume :=
      hkernelCont.aemeasurable.enorm
    have hfmeas : AEMeasurable (fun y : ℝ ↦ ‖f y‖ₑ) volume :=
      hf.aemeasurable.enorm
    have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj' hkernelmeas hfmeas
    have hkernelNorm :
        (∫⁻ y, ‖lpKernel N (x - y)‖ₑ ^ s) ^ (1 / s) =
          eLpNorm (fun y : ℝ ↦ lpKernel N (x - y)) (ENNReal.ofReal s) volume := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
        (ne_of_gt (ENNReal.ofReal_pos.mpr hs)) ENNReal.ofReal_ne_top
          hkernelCont.aestronglyMeasurable]
      simp [ENNReal.toReal_ofReal (le_of_lt hs)]
    have hfnorm :
        (∫⁻ y, ‖f y‖ₑ ^ r) ^ (1 / r) = eLpNorm f (ENNReal.ofReal r) volume := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
        (ne_of_gt (ENNReal.ofReal_pos.mpr hrpos)) ENNReal.ofReal_ne_top hf]
      simp [ENNReal.toReal_ofReal hrpos.le]
    calc
      ‖lowPass N f x‖ₑ ≤ ∫⁻ y, ‖lpKernel N (x - y) * f y‖ₑ := by
        change ‖∫ y, lpKernel N (x - y) * f y‖ₑ ≤ _
        exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y, ‖lpKernel N (x - y)‖ₑ * ‖f y‖ₑ := by
        apply lintegral_congr
        intro y
        exact enorm_mul _ _
      _ ≤ (∫⁻ y, ‖lpKernel N (x - y)‖ₑ ^ s) ^ (1 / s) *
          (∫⁻ y, ‖f y‖ₑ ^ r) ^ (1 / r) := hHolder
      _ = eLpNorm (fun y : ℝ ↦ lpKernel N (x - y)) (ENNReal.ofReal s) volume *
          eLpNorm f (ENNReal.ofReal r) volume := by rw [hkernelNorm, hfnorm]
      _ ≤ ENNReal.ofReal (C * N ^ (1 / r)) * eLpNorm f (ENNReal.ofReal r) volume := by
        exact mul_le_mul_of_nonneg_right (hkernel N hN x) (by positivity)

/-- Mismatch estimate for separated cells ([DLM19, Lemma 5.10], pointwise form). -/
theorem norm_lowPass_le_of_far (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ x₀ y₀ : ℝ, 4 < |x₀ - y₀| → ∀ f : ℝ → ℂ,
      Function.support f ⊆ Set.Icc (y₀ - 1) (y₀ + 1) → ∀ x ∈ Set.Icc (x₀ - 1) (x₀ + 1),
        ‖lowPass N f x‖ₑ ≤
          ENNReal.ofReal (C * N * (N * |x₀ - y₀|) ^ (-(A : ℝ))) * ∫⁻ y, ‖f y‖ₑ := by
  obtain ⟨C, hC, hkernel⟩ := lpKernel_norm_le_separated_cells A
  refine ⟨C, hC, ?_⟩
  intro N hN x₀ y₀ hsep f hsupport x hx
  have hmajor : ∀ y : ℝ,
      ‖lpKernel N (x - y) * f y‖ₑ ≤
        ENNReal.ofReal (C * N * (N * |x₀ - y₀|) ^ (-(A : ℝ))) * ‖f y‖ₑ := by
    intro y
    by_cases hfy : f y = 0
    · simp [hfy]
    · have hysupp : y ∈ Function.support f := hfy
      have hycell : y ∈ Set.Icc (y₀ - 1) (y₀ + 1) := hsupport hysupp
      rw [enorm_mul]
      calc
        ‖lpKernel N (x - y)‖ₑ * ‖f y‖ₑ =
            ENNReal.ofReal ‖lpKernel N (x - y)‖ * ‖f y‖ₑ := by rw [← ofReal_norm]
        _ ≤ ENNReal.ofReal (C * N * (N * |x₀ - y₀|) ^ (-(A : ℝ))) * ‖f y‖ₑ :=
          mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (hkernel N hN x₀ y₀ hsep x hx y hycell))
            (by positivity)
  calc
    ‖lowPass N f x‖ₑ = ‖∫ y, lpKernel N (x - y) * f y‖ₑ := rfl
    _ ≤ ∫⁻ y, ‖lpKernel N (x - y) * f y‖ₑ := by
      exact enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y,
        ENNReal.ofReal (C * N * (N * |x₀ - y₀|) ^ (-(A : ℝ))) * ‖f y‖ₑ :=
      lintegral_mono hmajor
    _ = ENNReal.ofReal (C * N * (N * |x₀ - y₀|) ^ (-(A : ℝ))) * ∫⁻ y, ‖f y‖ₑ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem lintegral_lpKernel_mul_le (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N → ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume →
      ∀ x : ℝ, ∀ S : Set ℝ,
      (∫⁻ y in S, ‖lpKernel N (x - y) * f y‖ₑ) ≤
        ENNReal.ofReal (C * N ^ (1 / r)) *
          eLpNorm f (ENNReal.ofReal r) (volume.restrict S) := by
  by_cases hr1 : r = 1
  · subst r
    obtain ⟨K, hK, hkernel⟩ := lpKernel_norm_le 0
    refine ⟨K, hK, ?_⟩
    intro N hN f hf x S
    have hpoint : ∀ y : ℝ, ‖lpKernel N (x - y)‖ ≤ K * N := by
      intro y
      simpa using hkernel N hN (x - y)
    have hbound : (∫⁻ y in S, ‖lpKernel N (x - y) * f y‖ₑ) ≤
        ENNReal.ofReal (K * N) * ∫⁻ y in S, ‖f y‖ₑ := by
      calc
        (∫⁻ y in S, ‖lpKernel N (x - y) * f y‖ₑ) ≤ ∫⁻ y in S, ENNReal.ofReal (K * N) * ‖f y‖ₑ := by
          apply lintegral_mono
          intro y
          change ‖lpKernel N (x - y) * f y‖ₑ ≤ _
          rw [enorm_mul]
          calc
            ‖lpKernel N (x - y)‖ₑ * ‖f y‖ₑ =
                ENNReal.ofReal ‖lpKernel N (x - y)‖ * ‖f y‖ₑ := by rw [← ofReal_norm]
            _ ≤ ENNReal.ofReal (K * N) * ‖f y‖ₑ :=
              mul_le_mul_of_nonneg_right
                (ENNReal.ofReal_le_ofReal (hpoint y)) (by positivity)
        _ = ENNReal.ofReal (K * N) * ∫⁻ y in S, ‖f y‖ₑ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hbound' : (∫⁻ y in S, ‖lpKernel N (x - y) * f y‖ₑ) ≤
        ENNReal.ofReal (K * N) * eLpNorm f 1 (volume.restrict S) := by
      rw [eLpNorm_one_eq_lintegral_enorm hf.restrict]
      exact hbound
    have hfinal : ENNReal.ofReal (K * N) * eLpNorm f 1 (volume.restrict S) ≤
        ENNReal.ofReal (K * N ^ ((1 : ℝ) / 1)) *
          eLpNorm f (ENNReal.ofReal 1) (volume.restrict S) := by
      rw [ENNReal.ofReal_one]
      have hpow : N ^ ((1 : ℝ) / 1) = N := by norm_num [Real.rpow_one]
      rw [hpow]
    exact hbound'.trans hfinal
  · have hrgt : 1 < r := lt_of_le_of_ne hr (Ne.symm hr1)
    have hrpos : 0 < r := lt_trans zero_lt_one hrgt
    obtain ⟨C, hC, hkernel⟩ := eLpNorm_lpKernel_translate_le r hrgt
    refine ⟨C, hC, ?_⟩
    intro N hN f hf x S
    let s := Real.conjExponent r
    have hs : 0 < s := by dsimp [s, Real.conjExponent]; positivity
    have hconj : r.HolderConjugate s := Real.HolderConjugate.conjExponent hrgt
    have hconj' : s.HolderConjugate r := hconj.symm
    have hkernelCont : Continuous (fun y : ℝ ↦ lpKernel N (x - y)) := by
      have hK : Continuous (lpKernel N) := by
        change Continuous (fun z : ℝ ↦ (N : ℂ) * lpKernelOne (N * z))
        fun_prop
      exact hK.comp (continuous_const.sub continuous_id)
    have hkernelmeas : AEMeasurable
        (fun y : ℝ ↦ ‖lpKernel N (x - y)‖ₑ) (volume.restrict S) :=
      hkernelCont.aemeasurable.enorm.restrict
    have hfmeas : AEMeasurable (fun y : ℝ ↦ ‖f y‖ₑ) (volume.restrict S) :=
      hf.aemeasurable.enorm.restrict
    have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hconj' hkernelmeas hfmeas
    have hkernelNorm :
        (∫⁻ y in S, ‖lpKernel N (x - y)‖ₑ ^ s) ^ (1 / s) =
          eLpNorm (fun y : ℝ ↦ lpKernel N (x - y)) (ENNReal.ofReal s) (volume.restrict S) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
        (ne_of_gt (ENNReal.ofReal_pos.mpr hs)) ENNReal.ofReal_ne_top
          hkernelCont.aestronglyMeasurable.restrict]
      simp [ENNReal.toReal_ofReal (le_of_lt hs)]
    have hfnorm :
        (∫⁻ y in S, ‖f y‖ₑ ^ r) ^ (1 / r) = eLpNorm f (ENNReal.ofReal r) (volume.restrict S) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
        (ne_of_gt (ENNReal.ofReal_pos.mpr hrpos)) ENNReal.ofReal_ne_top hf.restrict]
      simp [ENNReal.toReal_ofReal hrpos.le]
    calc
      (∫⁻ y in S, ‖lpKernel N (x - y) * f y‖ₑ) = ∫⁻ y in S, ‖lpKernel N (x - y)‖ₑ * ‖f y‖ₑ := by
        apply lintegral_congr
        intro y
        exact enorm_mul _ _
      _ ≤ (∫⁻ y in S, ‖lpKernel N (x - y)‖ₑ ^ s) ^ (1 / s) *
          (∫⁻ y in S, ‖f y‖ₑ ^ r) ^ (1 / r) := hHolder
      _ = eLpNorm (fun y : ℝ ↦ lpKernel N (x - y)) (ENNReal.ofReal s) (volume.restrict S) *
          eLpNorm f (ENNReal.ofReal r) (volume.restrict S) := by rw [hkernelNorm, hfnorm]
      _ ≤ ENNReal.ofReal (C * N ^ (1 / r)) * eLpNorm f (ENNReal.ofReal r) (volume.restrict S) := by
        exact mul_le_mul_of_nonneg_right
          ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hkernel N hN x))
          (by positivity)

/-- The integral of `|f|` on a cell of length at most one is bounded by the local norm. -/
private theorem lintegral_cell_le_local (r : ℝ) (hr : 1 ≤ r) (I S : Set ℝ)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume) (a : ℝ)
    (hS : S ⊆ I ∩ Set.Icc (a - 1) (a + 1)) (hvol : volume S ≤ 1) :
    (∫⁻ y in S, ‖f y‖ₑ) ≤ localLpNorm (ENNReal.ofReal r) I f := by
  have hrpos : 0 < r := by linarith
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have he : 0 ≤ 1 - 1 / r := by
    have h := one_div_le_one_div_of_le zero_lt_one hr
    norm_num at h
    simpa only [one_div] using sub_nonneg.mpr h
  have hm : (volume.restrict S) Set.univ ≤ 1 := by simpa using hvol
  calc
    (∫⁻ y in S, ‖f y‖ₑ) = eLpNorm f 1 (volume.restrict S) :=
      (eLpNorm_one_eq_lintegral_enorm hf.restrict).symm
    _ ≤ eLpNorm f (ENNReal.ofReal r) (volume.restrict S) *
        (volume.restrict S) Set.univ ^ (1 - 1 / r) := by
      simpa only [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hrpos.le] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.restrict
    _ ≤ eLpNorm f (ENNReal.ofReal r) (volume.restrict S) * 1 := by
      gcongr
      exact ENNReal.rpow_le_one hm he
    _ ≤ localLpNorm (ENNReal.ofReal r) I f := by
      rw [mul_one]
      exact (eLpNorm_mono_measure f (volume.restrict_mono_set hS)).trans
        (le_iSup (fun a : ℝ => eLpNorm f (ENNReal.ofReal r)
          (volume.restrict (I ∩ Set.Icc (a - 1) (a + 1)))) a)

/-- In distant translated unit cells, quadratic decay is uniform in `N ≥ 1`. -/
private theorem lpKernel_cell_le (K : ℝ) (hK : 0 < K)
    (hk : ∀ N : ℝ, 0 < N → ∀ z : ℝ,
      ‖lpKernel N z‖ ≤ K * N / (1 + N * |z|) ^ 2)
    (N x y : ℝ) (hN : 1 ≤ N) (n : ℤ) (hn : 2 ≤ |n|)
    (hy : y ∈ Set.Ico (x + n) (x + n + 1)) :
    ‖lpKernel N (x - y)‖ ≤ 4 * K / (n : ℝ) ^ 2 := by
  have hNp : 0 < N := by linarith
  have hnR : 2 ≤ |(n : ℝ)| := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) ^ 2 := by
    exact sq_pos_of_ne_zero (by intro h; norm_num [h] at hnR)
  have hrem : |y - x - n| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  have htri : |(n : ℝ)| ≤ |x - y| + 1 := by
    calc
      |(n : ℝ)| = |(y - x) - (y - x - n)| := by congr 1; ring
      _ ≤ |y - x| + |y - x - n| := abs_sub _ _
      _ ≤ |x - y| + 1 := by rw [abs_sub_comm y x]; linarith
  have hdist : |(n : ℝ)| ≤ 2 * |x - y| := by linarith
  have hsquare : (n : ℝ) ^ 2 ≤ 4 * |x - y| ^ 2 := by
    nlinarith [sq_abs (n : ℝ), sq_nonneg (2 * |x - y| - |(n : ℝ)|)]
  have hN2 : N ≤ N ^ 2 := by nlinarith
  have hden : N * (n : ℝ) ^ 2 ≤ 4 * (1 + N * |x - y|) ^ 2 := by
    calc
      N * (n : ℝ) ^ 2 ≤ N ^ 2 * (n : ℝ) ^ 2 := by gcongr
      _ ≤ N ^ 2 * (4 * |x - y| ^ 2) := by gcongr
      _ ≤ 4 * (1 + N * |x - y|) ^ 2 := by
        nlinarith only [mul_nonneg hNp.le (abs_nonneg (x - y))]
  calc
    ‖lpKernel N (x - y)‖ ≤ K * N / (1 + N * |x - y|) ^ 2 := hk N hNp _
    _ ≤ 4 * K / (n : ℝ) ^ 2 := by
      apply (div_le_div_iff₀ (by positivity) hnpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hden hK.le]

/-- Cell decomposition on the inner interval; the summable majorant is independent of `x`. -/
private theorem lintegral_lpKernel_inner_le (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ I : Set ℝ, ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume → ∀ x : ℝ,
      (∫⁻ y in I, ‖lpKernel N (x - y) * f y‖ₑ) ≤
        ENNReal.ofReal (C * N ^ (1 / r)) * localLpNorm (ENNReal.ofReal r) I f := by
  obtain ⟨B, hB, hholder⟩ := lintegral_lpKernel_mul_le r hr
  obtain ⟨K, hK, hdecay⟩ := lpKernel_norm_le 2
  let w : ℤ → ℝ := fun n => 1 / (n : ℝ) ^ 2 + if n = 0 then 1 else 0
  have hw : ∀ n, 0 ≤ w n := by intro n; dsimp [w]; positivity
  have hws : Summable w := by
    apply (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).add
    exact summable_of_ne_finset_zero (s := {0}) (by simp)
  let T : ℝ := ∑' n, w n
  have hT : 0 < T := by
    have h := hws.le_tsum 0 (fun n _ => hw n)
    have hw0 : w 0 = 1 := by simp [w]
    rw [hw0] at h
    exact zero_lt_one.trans_le h
  let C : ℝ := (B + 4 * K) * T
  refine ⟨C, mul_pos (by positivity) hT, ?_⟩
  intro N hN I f hf x
  have hNp : 0 < N := by linarith
  have hpower : 1 ≤ N ^ (1 / r) := Real.one_le_rpow hN (by positivity)
  let S : ℤ → Set ℝ := fun n => I ∩ Set.Ico (x + n) (x + n + 1)
  have hcover : I ⊆ ⋃ n : ℤ, S n := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⌊y - x⌋, hy, ?_⟩
    exact ⟨by linarith [Int.floor_le (y - x)],
      by linarith [Int.lt_floor_add_one (y - x)]⟩
  have hcell (n : ℤ) :
      (∫⁻ y in S n, ‖lpKernel N (x - y) * f y‖ₑ) ≤
        ENNReal.ofReal ((B + 4 * K) * N ^ (1 / r) * w n) *
          localLpNorm (ENNReal.ofReal r) I f := by
    have hsubset : S n ⊆ I ∩ Set.Icc (x + n - 1) (x + n + 1) := by
      rintro y ⟨hyI, hy⟩
      exact ⟨hyI, by constructor <;> linarith [hy.1, hy.2]⟩
    have hflocal : eLpNorm f (ENNReal.ofReal r) (volume.restrict (S n)) ≤
        localLpNorm (ENNReal.ofReal r) I f :=
      (eLpNorm_mono_measure _ (volume.restrict_mono_set hsubset)).trans
        (le_iSup (fun a : ℝ => eLpNorm f (ENNReal.ofReal r)
          (volume.restrict (I ∩ Set.Icc (a - 1) (a + 1)))) (x + n))
    by_cases hn : 2 ≤ |n|
    · have hvol : volume (S n) ≤ 1 := by
        calc
          volume (S n) ≤ volume (Set.Ico (x + n) (x + n + 1)) :=
            measure_mono Set.inter_subset_right
          _ = 1 := by rw [Real.volume_Ico]; simp
      have hL1 := lintegral_cell_le_local r hr I (S n) f hf (x + n) hsubset hvol
      have hn0 : n ≠ 0 := by intro h; simp [h] at hn
      have hcoeff : 4 * K / (n : ℝ) ^ 2 ≤ (B + 4 * K) * N ^ (1 / r) * w n := by
        dsimp [w]
        rw [ite_eq_right hn0, add_zero]
        have hBK : 4 * K ≤ (B + 4 * K) * N ^ (1 / r) := by
          calc
            4 * K ≤ B + 4 * K := by linarith
            _ ≤ (B + 4 * K) * N ^ (1 / r) :=
              le_mul_of_one_le_right (by positivity) hpower
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_right hBK (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹)
      calc
        (∫⁻ y in S n, ‖lpKernel N (x - y) * f y‖ₑ) ≤
            ∫⁻ y in S n, ENNReal.ofReal (4 * K / (n : ℝ) ^ 2) * ‖f y‖ₑ := by
          apply lintegral_mono_ae
          have hmem : ∀ᵐ y ∂volume.restrict (S n),
              y ∈ Set.Ico (x + n) (x + n + 1) :=
            (ae_restrict_mem measurableSet_Ico).filter_mono
              (ae_mono (volume.restrict_mono_set Set.inter_subset_right))
          filter_upwards [hmem] with y hy
          rw [enorm_mul, ← ofReal_norm]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
            (lpKernel_cell_le K hK hdecay N x y hN n hn hy)) (by positivity)
        _ = ENNReal.ofReal (4 * K / (n : ℝ) ^ 2) * ∫⁻ y in S n, ‖f y‖ₑ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal ((B + 4 * K) * N ^ (1 / r) * w n) *
            localLpNorm (ENNReal.ofReal r) I f := by
          exact mul_le_mul (ENNReal.ofReal_le_ofReal hcoeff) hL1 (by positivity) (by positivity)
    · have hsmall : n = -1 ∨ n = 0 ∨ n = 1 := by
        have hb := abs_lt.mp (lt_of_not_ge hn)
        omega
      have hwn : w n = 1 := by rcases hsmall with h | h | h <;> simp [w, h]
      calc
        (∫⁻ y in S n, ‖lpKernel N (x - y) * f y‖ₑ) ≤
            ENNReal.ofReal (B * N ^ (1 / r)) * eLpNorm f (ENNReal.ofReal r)
              (volume.restrict (S n)) := hholder N hNp f hf x (S n)
        _ ≤ ENNReal.ofReal ((B + 4 * K) * N ^ (1 / r) * w n) *
            localLpNorm (ENNReal.ofReal r) I f := by
          rw [hwn, mul_one]
          gcongr
          · linarith
  calc
    (∫⁻ y in I, ‖lpKernel N (x - y) * f y‖ₑ) ≤
        ∫⁻ y in ⋃ n, S n, ‖lpKernel N (x - y) * f y‖ₑ :=
      lintegral_mono' (volume.restrict_mono_set hcover) le_rfl
    _ ≤ ∑' n, ∫⁻ y in S n, ‖lpKernel N (x - y) * f y‖ₑ := lintegral_iUnion_le _ _
    _ ≤ ∑' n, ENNReal.ofReal ((B + 4 * K) * N ^ (1 / r) * w n) *
        localLpNorm (ENNReal.ofReal r) I f := tsum_le_tsum hcell
    _ = ENNReal.ofReal (C * N ^ (1 / r)) * localLpNorm (ENNReal.ofReal r) I f := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (B + 4 * K) * N ^ (1 / r))]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg hw hws,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (B + 4 * K) * N ^ (1 / r))]
      congr 2
      dsimp [C, T]
      ring

/-- Outside the doubled interval, decay absorbs both the spatial weight and the tail scale. -/
private theorem lpKernel_tail_le (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ N R x y : ℝ, 1 ≤ N → 10 ≤ R →
      x ∈ Set.Icc (-R) R → y ∉ Set.Icc (-2 * R) (2 * R) →
      ‖lpKernel N (x - y)‖ ≤ C * (R * N) ^ (-D) * jp y ^ (-D) := by
  let A : ℕ := ⌈2 * D + 1⌉₊
  have hA : 2 * D + 1 ≤ (A : ℝ) := Nat.le_ceil _
  obtain ⟨K, hK, hkernel⟩ := lpKernel_norm_le A
  refine ⟨K * 3 ^ D, mul_pos hK (by positivity), ?_⟩
  intro N R x y hN hR hx hy
  have hNpos : 0 < N := by linarith
  have hRpos : 0 < R := by linarith
  have hDpos : 0 ≤ D := by linarith
  have hxabs : |x| ≤ R := abs_le.mpr hx
  have hyabs : 2 * R < |y| := by
    by_contra h
    have hb := abs_le.mp (le_of_not_gt h)
    exact hy ⟨by linarith [hb.1], hb.2⟩
  have htriangle : |y| ≤ |x - y| + |x| := by
    simpa [abs_sub_comm] using abs_add_le (y - x) x
  have hdistR : R ≤ |x - y| := by linarith
  have hdisty : |y| ≤ 2 * |x - y| := by linarith
  have hjppos : 0 < jp y := by unfold jp; positivity
  have hjp : jp y ≤ 1 + |y| := by
    unfold jp
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_abs y, abs_nonneg y]
  let t : ℝ := 1 + N * |x - y|
  have ht : 1 ≤ t := by
    dsimp [t]
    exact le_add_of_nonneg_right (mul_nonneg hNpos.le (abs_nonneg _))
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hNt : N ≤ t := by
    dsimp [t]
    nlinarith [mul_nonneg (show 0 ≤ N by linarith) (show 0 ≤ |x - y| - 1 by linarith)]
  have hRNt : R * N ≤ t := by
    dsimp [t]
    nlinarith [mul_le_mul_of_nonneg_left hdistR hNpos.le]
  have hjpt : jp y ≤ 3 * t := by
    have hd : |x - y| ≤ N * |x - y| := le_mul_of_one_le_left (abs_nonneg _) hN
    dsimp [t]
    linarith
  have hprod : (R * N) ^ D * jp y ^ D * N ≤ 3 ^ D * t ^ A := by
    calc
      (R * N) ^ D * jp y ^ D * N ≤ t ^ D * (3 * t) ^ D * t := by
        gcongr
      _ = 3 ^ D * t ^ (2 * D + 1) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) htpos.le,
          Real.rpow_add htpos, Real.rpow_one,
          show 2 * D = D + D by ring, Real.rpow_add htpos]
        ring
      _ ≤ 3 ^ D * t ^ A := by
        rw [← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hA)
          (by positivity)
  have hscale : N / t ^ A ≤ 3 ^ D * (R * N) ^ (-D) * jp y ^ (-D) := by
    rw [Real.rpow_neg (mul_pos hRpos hNpos).le, Real.rpow_neg hjppos.le]
    apply (div_le_iff₀ (pow_pos htpos A)).mpr
    have hp : 0 < (R * N) ^ D * jp y ^ D := by positivity
    apply (mul_le_mul_iff_right₀ hp).mp
    field_simp
    nlinarith only [hprod]
  calc
    ‖lpKernel N (x - y)‖ ≤ K * N / t ^ A := hkernel N hNpos (x - y)
    _ ≤ K * (3 ^ D * (R * N) ^ (-D) * jp y ^ (-D)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hscale hK.le
    _ = K * 3 ^ D * (R * N) ^ (-D) * jp y ^ (-D) := by ring

/-- Local Bernstein, kernel form with `f` on the right (`prelim:lem-bernstein`, `q = ∞`; the form
used in the proof of Lemma 3.5 at line 704; Deviation 16). -/
theorem norm_lowPass_le_local (D : ℝ) (hD : 1 ≤ D) (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ R : ℝ, 10 ≤ R → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume → ∀ x ∈ Set.Icc (-R) R,
        ‖lowPass N f x‖ₑ ≤
          ENNReal.ofReal (C * N ^ (1 / r)) *
              localLpNorm (ENNReal.ofReal r) (Set.Icc (-2 * R) (2 * R)) f +
            ENNReal.ofReal (C * (R * N) ^ (-D)) * weightedL1 D f := by
  obtain ⟨B, hB, hinner⟩ := lintegral_lpKernel_inner_le r hr
  obtain ⟨K, hK, htail⟩ := lpKernel_tail_le D hD
  refine ⟨B + K, add_pos hB hK, ?_⟩
  intro N hN R hR f hf x hx
  let I := Set.Icc (-2 * R) (2 * R)
  have hI : MeasurableSet I := measurableSet_Icc
  have hout : (∫⁻ y in Iᶜ, ‖lpKernel N (x - y) * f y‖ₑ) ≤
      ENNReal.ofReal (K * (R * N) ^ (-D)) * weightedL1 D f := by
    calc
      (∫⁻ y in Iᶜ, ‖lpKernel N (x - y) * f y‖ₑ) ≤
          ∫⁻ y in Iᶜ, ENNReal.ofReal (K * (R * N) ^ (-D)) *
            (ENNReal.ofReal (jp y ^ (-D)) * ‖f y‖ₑ) := by
        apply setLIntegral_mono' hI.compl
        intro y hy
        rw [enorm_mul, ← ofReal_norm, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ K * (R * N) ^ (-D))]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (htail N R x y hN hR hx hy)) (by positivity)
      _ = ENNReal.ofReal (K * (R * N) ^ (-D)) *
          ∫⁻ y in Iᶜ, ENNReal.ofReal (jp y ^ (-D)) * ‖f y‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (K * (R * N) ^ (-D)) * weightedL1 D f := by
        exact mul_le_mul_of_nonneg_left
          (lintegral_mono' Measure.restrict_le_self le_rfl) (by positivity)
  calc
    ‖lowPass N f x‖ₑ ≤ ∫⁻ y, ‖lpKernel N (x - y) * f y‖ₑ :=
      enorm_integral_le_lintegral_enorm _
    _ = (∫⁻ y in I, ‖lpKernel N (x - y) * f y‖ₑ) +
        ∫⁻ y in Iᶜ, ‖lpKernel N (x - y) * f y‖ₑ :=
      (lintegral_add_compl _ hI).symm
    _ ≤ ENNReal.ofReal (B * N ^ (1 / r)) * localLpNorm (ENNReal.ofReal r) I f +
        ENNReal.ofReal (K * (R * N) ^ (-D)) * weightedL1 D f :=
      add_le_add (hinner N hN I f hf x) hout
    _ ≤ ENNReal.ofReal ((B + K) * N ^ (1 / r)) * localLpNorm (ENNReal.ofReal r) I f +
        ENNReal.ofReal ((B + K) * (R * N) ^ (-D)) * weightedL1 D f := by
      gcongr <;> linarith

/-- Local Bernstein for `P_{<2^j}` on `[-R, R]` (`P_{<2^{j+1}} = P_{≤2^j}` by `lowFreq_succ`),
in the form used in the proof of Lemma 3.5 (`measure:lem-moments-maximum`, line 704). -/
theorem holderNorm_lowFreq_le (D : ℝ) (hD : 1 ≤ D) (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ R : ℝ, 10 ≤ R → ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume →
      holderNorm 0 (Set.Icc (-R) R) (lowFreq j f) ≤
        ENNReal.ofReal (C * (2 ^ j : ℝ) ^ (1 / r)) *
            localLpNorm (ENNReal.ofReal r) (Set.Icc (-2 * R) (2 * R)) f +
          ENNReal.ofReal (C * (R * 2 ^ j) ^ (-D)) * weightedL1 D f := by
  obtain ⟨C, hC, hlocal⟩ := norm_lowPass_le_local D hD r hr
  refine ⟨C * 2 ^ D, mul_pos hC (by positivity), ?_⟩
  intro j R hR f hf
  rw [holderNorm_zero_eq]
  refine iSup_le fun x => iSup_le fun hx => ?_
  cases j with
  | zero => simp only [lowFreq_zero, enorm_zero]; positivity
  | succ j =>
    rw [lowFreq_succ]
    have htwo : (1 : ℝ) ≤ 2 ^ D := Real.one_le_rpow (by norm_num) (by linarith)
    have hN : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hnear : C * ((2 : ℝ) ^ j) ^ (1 / r) ≤
        C * 2 ^ D * ((2 : ℝ) ^ (j + 1)) ^ (1 / r) := by
      have hpow : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := by
        rw [pow_succ]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
      calc
        C * ((2 : ℝ) ^ j) ^ (1 / r) ≤ C * ((2 : ℝ) ^ (j + 1)) ^ (1 / r) := by
          gcongr
        _ ≤ C * 2 ^ D * ((2 : ℝ) ^ (j + 1)) ^ (1 / r) := by
          gcongr
          exact le_mul_of_one_le_right hC.le htwo
    have htail : C * (R * (2 : ℝ) ^ j) ^ (-D) =
        C * 2 ^ D * (R * (2 : ℝ) ^ (j + 1)) ^ (-D) := by
      rw [pow_succ, ← mul_assoc R, Real.mul_rpow (by positivity : 0 ≤ R * (2 : ℝ) ^ j)
        (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have hpos : (2 : ℝ) ^ D ≠ 0 := ne_of_gt (by positivity)
      field_simp
    exact (hlocal (2 ^ j) hN R hR f hf x hx).trans
      (add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hnear) (by positivity))
        (by rw [htail]))

end InfiniteVolume
