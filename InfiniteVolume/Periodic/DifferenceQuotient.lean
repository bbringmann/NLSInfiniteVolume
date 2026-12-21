module

public import InfiniteVolume.Periodic.Fourier
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Difference quotients

The difference-quotient characterization of `H^s(𝕋_L)` (Lemma 2.3 of
`docs/notes/periodic-flow-strichartz.md`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- `[f]_s² = ∫_{-πL}^{πL} ∫_0^{2πL} |f(x+h) - f(x)|² dx |h|^{-1-2s} dh ∈ [0, ∞]`. -/
noncomputable def diffSeminormSq (L s : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
    ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
      ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖f (x + h) - f x‖ₑ ^ 2

/-- The frequency weight `w(n) = ∫_{-πL}^{πL} |e^{inh} - 1|² |h|^{-1-2s} dh`. -/
noncomputable def diffWeight (L s : ℝ) (k : ℤ) : ℝ≥0∞ :=
  ∫⁻ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
    ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
      ‖Complex.exp ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I) - 1‖ₑ ^ 2

private noncomputable def differenceKernel (s y : ℝ) : ℝ :=
  (2 * Real.sin (y / 2)) ^ 2 * |y| ^ (-(1 + 2 * s))

private noncomputable def differenceKernelMajorant (s y : ℝ) : ℝ :=
  if |y| ≤ 1 then |y| ^ (1 - 2 * s) else 4 * |y| ^ (-(1 + 2 * s))

private noncomputable def diffWeightRealIntegrand (t s h : ℝ) : ℝ :=
  |h| ^ (-(1 + 2 * s)) *
    ‖Complex.exp ((((t * h : ℝ) : ℂ) * Complex.I)) - 1‖ ^ 2

private lemma differenceKernel_nonneg (s y : ℝ) : 0 ≤ differenceKernel s y := by
  simp only [differenceKernel]
  exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)

private lemma differenceKernel_even (s y : ℝ) : differenceKernel s (-y) = differenceKernel s y := by
  simp only [differenceKernel, abs_neg]
  rw [show -y / 2 = -(y / 2) by ring, Real.sin_neg]
  ring

private lemma differenceKernel_exp (s y : ℝ) :
    differenceKernel s y = ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ ^ 2 *
      |y| ^ (-(1 + 2 * s)) := by
  rw [differenceKernel, show ((y : ℂ) * Complex.I) = Complex.I * (y : ℂ) by ring]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma differenceKernel_amp_le_sq (y : ℝ) :
    ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ ^ 2 ≤ y ^ 2 := by
  have hnorm : ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ =
      |2 * Real.sin (y / 2)| := by
    rw [show ((y : ℂ) * Complex.I) = Complex.I * (y : ℂ) by ring,
      Complex.norm_exp_I_mul_ofReal_sub_one]
    simp only [Real.norm_eq_abs]
  have hsin : |Real.sin (y / 2)| ≤ |y / 2| := Real.abs_sin_le_abs
  have hbound : |2 * Real.sin (y / 2)| ≤ |y| := by
    calc
      |2 * Real.sin (y / 2)| = 2 * |Real.sin (y / 2)| := by rw [abs_mul, abs_of_pos (by norm_num)]
      _ ≤ 2 * |y / 2| := mul_le_mul_of_nonneg_left hsin (by norm_num)
      _ = |y| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [hnorm]
  have hA : 0 ≤ |2 * Real.sin (y / 2)| := abs_nonneg _
  have hY : 0 ≤ |y| := abs_nonneg _
  nlinarith [mul_nonneg hA (sub_nonneg.mpr hbound),
    mul_nonneg hY (sub_nonneg.mpr hbound), sq_abs y]

private lemma differenceKernel_amp_le_four (y : ℝ) :
    ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ ^ 2 ≤ 4 := by
  have hnorm : ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ =
      |2 * Real.sin (y / 2)| := by
    rw [show ((y : ℂ) * Complex.I) = Complex.I * (y : ℂ) by ring,
      Complex.norm_exp_I_mul_ofReal_sub_one]
    simp only [Real.norm_eq_abs]
  rw [hnorm]
  have hsin : |Real.sin (y / 2)| ≤ 1 := Real.abs_sin_le_one (y / 2)
  have hbound : |2 * Real.sin (y / 2)| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  nlinarith [mul_nonneg (abs_nonneg (2 * Real.sin (y / 2)))
    (sub_nonneg.mpr hbound)]

private lemma differenceKernel_le_local {s y : ℝ} (hy : y ≠ 0) :
    differenceKernel s y ≤ |y| ^ (1 - 2 * s) := by
  rw [differenceKernel_exp]
  have hpow : y ^ 2 * |y| ^ (-(1 + 2 * s)) = |y| ^ (1 - 2 * s) := by
    have habs : |y| ^ (2 : ℝ) = y ^ 2 := by
      calc
        |y| ^ (2 : ℝ) = |y| ^ (2 : ℕ) := Real.rpow_natCast _ _
        _ = y ^ 2 := sq_abs y
    rw [← habs, ← Real.rpow_add (abs_pos.mpr hy)]
    congr 1
    ring
  calc
    ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ ^ 2 * |y| ^ (-(1 + 2 * s)) ≤
        y ^ 2 * |y| ^ (-(1 + 2 * s)) :=
      mul_le_mul_of_nonneg_right (differenceKernel_amp_le_sq y)
        (Real.rpow_nonneg (abs_nonneg y) _)
    _ = |y| ^ (1 - 2 * s) := hpow

private lemma differenceKernel_le_tail (s y : ℝ) :
    differenceKernel s y ≤ 4 * |y| ^ (-(1 + 2 * s)) := by
  rw [differenceKernel_exp]
  exact mul_le_mul_of_nonneg_right (differenceKernel_amp_le_four y)
    (Real.rpow_nonneg (abs_nonneg y) _)

private lemma differenceKernel_le_majorant (s y : ℝ) :
    differenceKernel s y ≤ differenceKernelMajorant s y := by
  by_cases hy : y = 0
  · subst y
    have hkernel : differenceKernel s 0 = 0 := by
      unfold differenceKernel
      rw [zero_div, Real.sin_zero, mul_zero, abs_zero]
      norm_num
    rw [hkernel]
    unfold differenceKernelMajorant
    split_ifs with h
    · rw [abs_zero]
      exact Real.rpow_nonneg (by norm_num : 0 ≤ (0 : ℝ)) _
    · exact (h (by norm_num : |(0 : ℝ)| ≤ 1)).elim
  · by_cases hsmall : |y| ≤ 1
    · simpa [differenceKernelMajorant, hsmall] using differenceKernel_le_local hy
    · simpa [differenceKernelMajorant, hsmall] using differenceKernel_le_tail s y

private lemma differenceKernelMajorant_even (s y : ℝ) :
    differenceKernelMajorant s (-y) = differenceKernelMajorant s y := by
  simp [differenceKernelMajorant, abs_neg]

private lemma differenceKernelMajorant_integrable (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable (differenceKernelMajorant s) volume := by
  have hlocal : IntegrableOn (fun y : ℝ => y ^ (1 - 2 * s)) (Set.Ioo 0 1) volume := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos]
    linarith
  have hlocalIoc : IntegrableOn (fun y : ℝ => y ^ (1 - 2 * s)) (Set.Ioc 0 1) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo' (by simp) (by simp)]
    exact hlocal
  have hsmall : IntegrableOn (differenceKernelMajorant s) (Set.Ioc 0 1) volume := by
    refine hlocalIoc.congr_fun ?_ measurableSet_Ioc
    intro y hy
    simp [differenceKernelMajorant, abs_of_pos hy.1, hy.2]
  have htailPow : IntegrableOn (fun y : ℝ => 4 * y ^ (-(1 + 2 * s))) (Set.Ioi 1) volume := by
    apply (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) one_pos).const_mul
  have htail : IntegrableOn (differenceKernelMajorant s) (Set.Ioi 1) volume := by
    refine htailPow.congr_fun ?_ measurableSet_Ioi
    intro y hy
    have hy1 : 1 < y := hy
    have hfalse : ¬ |y| ≤ 1 := by
      rw [abs_of_pos (by linarith : 0 < y)]
      linarith
    have hmajorant : differenceKernelMajorant s y = 4 * |y| ^ (-(1 + 2 * s)) := by
      unfold differenceKernelMajorant
      by_cases h : |y| ≤ 1
      · exact (hfalse h).elim
      · exact ite_eq_right h
    rw [hmajorant, abs_of_pos (by linarith : 0 < y)]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext y
    simp only [Set.mem_Ioi, Set.mem_Ioc, Set.mem_union]
    constructor
    · intro hy
      by_cases h : y ≤ 1
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hy, _⟩ | hy)
      · exact hy
      · linarith
  have hpos : IntegrableOn (differenceKernelMajorant s) (Set.Ioi 0) volume := by
    have hae : (Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1) =ᵐ[volume] Set.Ioi (0 : ℝ) :=
      Filter.EventuallyEqSet.of_eq hsplit.symm
    rw [IntegrableOn, ← Measure.restrict_congr_set (μ := volume) hae]
    exact hsmall.union htail
  have hneg : IntegrableOn (differenceKernelMajorant s) (Set.Iio 0) volume := by
    have hmp : MeasurePreserving (fun y : ℝ => -y) volume volume := by
      exact ⟨by fun_prop, Measure.map_neg_eq_self volume⟩
    have hcomp := (hmp.integrableOn_comp_preimage measurableEmbedding_neg).2 hpos
    have hpre : (fun y : ℝ => -y) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by
      ext y
      simp
    have heven : differenceKernelMajorant s ∘ (fun y : ℝ => -y) = differenceKernelMajorant s := by
      funext y
      exact differenceKernelMajorant_even s y
    rw [heven, hpre] at hcomp
    exact hcomp
  have hzero : IntegrableOn (differenceKernelMajorant s) {0} volume :=
    integrableOn_singleton (by finiteness) (by simp)
  have hparts := (hpos.union hneg).union hzero
  have hsets : (Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ)) ∪ ({0} : Set ℝ) = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_univ]
    rcases lt_trichotomy y 0 with h | h | h <;> simp [h]
  have hae : ((Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ)) ∪ ({0} : Set ℝ)) =ᵐ[volume] Set.univ :=
    Filter.EventuallyEqSet.of_eq hsets
  have hglobal : Integrable (differenceKernelMajorant s)
      (volume.restrict (Set.univ : Set ℝ)) := by
    rw [← Measure.restrict_congr_set (μ := volume) hae]
    exact hparts
  simpa only [Measure.restrict_univ] using hglobal

private lemma differenceKernel_integrable (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable (differenceKernel s) volume := by
  have hmeas : Measurable (differenceKernel s) := by
    unfold differenceKernel
    measurability
  refine (differenceKernelMajorant_integrable s hs0 hs1).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (differenceKernel_nonneg s y)]
  exact differenceKernel_le_majorant s y

private lemma differenceKernel_pos_on_one_two (s y : ℝ) (hy : y ∈ Set.Ioo 1 2) :
    0 < differenceKernel s y := by
  have hypos : 0 < y := by linarith [hy.1]
  have hsin : 0 < Real.sin (y / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith
    · have hpi := Real.pi_gt_three
      linarith [hy.2]
  unfold differenceKernel
  apply mul_pos
  · positivity
  · exact Real.rpow_pos_of_pos (abs_pos.mpr hypos.ne') _

private lemma diffWeightRealIntegrand_eq_scale (t s h : ℝ) (ht : t ≠ 0) :
    diffWeightRealIntegrand t s h = |t| ^ (1 + 2 * s) *
      differenceKernel s (|t| * h) := by
  let q := |t|
  let r := 1 + 2 * s
  have hq : 0 < q := abs_pos.mpr ht
  have hqpow : q ^ r * q ^ (-r) = 1 := by
    rw [← Real.rpow_add hq]
    simp only [add_neg_cancel, Real.rpow_zero]
  have hqinv : q⁻¹ = q ^ (-1 : ℝ) := by
    simpa only [Real.rpow_one] using (Real.rpow_neg hq.le (1 : ℝ)).symm
  have harg : differenceKernel s (t * h) = differenceKernel s (q * h) := by
    dsimp [q]
    by_cases ht0 : 0 ≤ t
    · rw [abs_of_nonneg ht0]
    · have htneg : t < 0 := lt_of_not_ge ht0
      have harg : |t| * h = -(t * h) := by rw [abs_of_neg htneg]; ring
      rw [harg, differenceKernel_even]
  have hkernel : differenceKernel s (t * h) =
      ‖Complex.exp ((((t * h : ℝ) : ℂ) * Complex.I)) - 1‖ ^ 2 *
        (q ^ (-r) * |h| ^ (-r)) := by
    rw [differenceKernel_exp, abs_mul, Real.mul_rpow (abs_nonneg t) (abs_nonneg h)]
  dsimp [diffWeightRealIntegrand, q, r]
  calc
    |h| ^ (-(1 + 2 * s)) *
        ‖Complex.exp ((((t * h : ℝ) : ℂ) * Complex.I)) - 1‖ ^ 2 =
      ‖Complex.exp ((((t * h : ℝ) : ℂ) * Complex.I)) - 1‖ ^ 2 * |h| ^ (-(1 + 2 * s)) := by ring
    _ = 1 * (‖Complex.exp ((((t * h : ℝ) : ℂ) * Complex.I)) - 1‖ ^ 2 *
        |h| ^ (-(1 + 2 * s))) := by ring
    _ = (q ^ (1 + 2 * s) * q ^ (-(1 + 2 * s))) *
        (‖Complex.exp ((((t * h : ℝ) : ℂ) * Complex.I)) - 1‖ ^ 2 *
          |h| ^ (-(1 + 2 * s))) := by rw [hqpow]
    _ = q ^ (1 + 2 * s) *
        (‖Complex.exp ((((t * h : ℝ) : ℂ) * Complex.I)) - 1‖ ^ 2 *
          (q ^ (-(1 + 2 * s)) * |h| ^ (-(1 + 2 * s)))) := by ring
    _ = q ^ (1 + 2 * s) * differenceKernel s (q * h) := by
      rw [← harg, hkernel]

private lemma diffWeight_eq_scaled_kernel_integral (L s : ℝ) (hL : 0 < L) (k : ℤ)
    (hk : k ≠ 0) (hs0 : 0 < s) (hs1 : s < 1) :
    diffWeight L s k = ENNReal.ofReal (
      |(k : ℝ) / L| ^ (2 * s) *
        ∫ y in -(Real.pi * |(k : ℝ)|)..Real.pi * |(k : ℝ)|, differenceKernel s y) := by
  let t := (k : ℝ) / L
  let q := |t|
  let r := 1 + 2 * s
  have ht : t ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hk) hL.ne'
  have hq : 0 < q := abs_pos.mpr ht
  have hqL : q * L = |(k : ℝ)| := by
    dsimp [q, t]
    rw [abs_div, abs_of_pos hL]
    exact div_mul_cancel₀ _ hL.ne'
  have hA : q * (Real.pi * L) = Real.pi * |(k : ℝ)| := by
    calc
      q * (Real.pi * L) = Real.pi * (q * L) := by ring
      _ = Real.pi * |(k : ℝ)| := by rw [hqL]
  have hApos : 0 < Real.pi * |(k : ℝ)| := by
    rw [← hA]
    exact mul_pos hq (mul_pos Real.pi_pos hL)
  have hq2 : 0 < q ^ (2 * s) := Real.rpow_pos_of_pos hq _
  have hqinv : q⁻¹ = q ^ (-1 : ℝ) := by
    simpa only [Real.rpow_one] using (Real.rpow_neg hq.le (1 : ℝ)).symm
  have hfactor : q ^ r * q⁻¹ = q ^ (2 * s) := by
    rw [hqinv, ← Real.rpow_add hq]
    congr 1
    dsimp [r]
    ring
  have hcomp : Integrable (fun h : ℝ => differenceKernel s (q * h)) volume :=
    (differenceKernel_integrable s hs0 hs1).comp_mul_left' hq.ne'
  have hint : IntegrableOn (diffWeightRealIntegrand t s)
      (Set.Ioc (-(Real.pi * L)) (Real.pi * L)) volume := by
    have hscaled := hcomp.const_mul (q ^ r)
    have hfun : diffWeightRealIntegrand t s = fun h => q ^ r * differenceKernel s (q * h) := by
      funext h
      exact diffWeightRealIntegrand_eq_scale t s h ht
    rw [hfun]
    exact hscaled.integrableOn.mono_set (Set.subset_univ _)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (-(Real.pi * L)) (Real.pi * L))]
      diffWeightRealIntegrand t s := Filter.Eventually.of_forall fun h =>
        mul_nonneg (Real.rpow_nonneg (abs_nonneg h) _) (sq_nonneg _)
  have hset := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  have hpoint (h : ℝ) :
      ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
          ‖Complex.exp ((((t * h : ℝ) : ℂ) * Complex.I)) - 1‖ₑ ^ 2 =
        ENNReal.ofReal (diffWeightRealIntegrand t s h) := by
    unfold diffWeightRealIntegrand
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg h) _),
      ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  have hweight : diffWeight L s k =
      ENNReal.ofReal (∫ h in (-(Real.pi * L))..Real.pi * L,
        diffWeightRealIntegrand t s h) := by
    unfold diffWeight
    calc
      ∫⁻ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
          ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
            ‖Complex.exp ((((t * h : ℝ) : ℂ) * Complex.I)) - 1‖ₑ ^ 2 =
          ∫⁻ h, ENNReal.ofReal (diffWeightRealIntegrand t s h)
            ∂volume.restrict (Set.Ioc (-(Real.pi * L)) (Real.pi * L)) := by
        apply lintegral_congr_ae
        filter_upwards with h
        exact hpoint h
      _ = ENNReal.ofReal (∫ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
          diffWeightRealIntegrand t s h) := hset.symm
      _ = ENNReal.ofReal (∫ h in (-(Real.pi * L))..Real.pi * L,
          diffWeightRealIntegrand t s h) := by
        congr 1
        rw [intervalIntegral.integral_of_le (by linarith [mul_pos Real.pi_pos hL])]
  have hfun : diffWeightRealIntegrand t s =
      fun h => q ^ r * differenceKernel s (q * h) := by
    funext h
    exact diffWeightRealIntegrand_eq_scale t s h ht
  have hscale :
      ∫ h in (-(Real.pi * L))..Real.pi * L, diffWeightRealIntegrand t s h =
        q ^ (2 * s) *
          ∫ y in -(Real.pi * |(k : ℝ)|)..Real.pi * |(k : ℝ)|, differenceKernel s y := by
    rw [hfun, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_left (differenceKernel s) hq.ne']
    rw [smul_eq_mul]
    rw [show q * (-(Real.pi * L)) = -(Real.pi * |(k : ℝ)|) by rw [← hA]; ring,
      hA, ← hfactor]
    ring
  rw [hweight, hscale]

/-- Lemma 2.3, uniform comparison of the weights; `c₁, c₂` depend only on `s`. -/
theorem diffWeight_comparison (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ L : ℝ, 0 < L → diffWeight L s 0 = 0 ∧
      ∀ k : ℤ, k ≠ 0 →
        ENNReal.ofReal (c₁ * |(k : ℝ) / L| ^ (2 * s)) ≤ diffWeight L s k ∧
          diffWeight L s k ≤ ENNReal.ofReal (c₂ * |(k : ℝ) / L| ^ (2 * s)) := by
  let c₁ := ∫ y in (1 : ℝ)..2, differenceKernel s y
  let c₂ := c₁ + ∫ y, differenceKernel s y
  have hKint := differenceKernel_integrable s hs0 hs1
  have hKnonneg : 0 ≤ᵐ[volume] differenceKernel s :=
    Filter.Eventually.of_forall fun y => differenceKernel_nonneg s y
  have hKtotal_nonneg : 0 ≤ ∫ y, differenceKernel s y := integral_nonneg_of_ae hKnonneg
  have hKoneTwo : 0 < c₁ := by
    dsimp [c₁]
    have hmeasure :
        0 < volume (Function.support (differenceKernel s) ∩ Set.Ioc (1 : ℝ) 2) := by
      have hsubset : Set.Ioo (1 : ℝ) 2 ⊆
          Function.support (differenceKernel s) ∩ Set.Ioc 1 2 := by
        intro y hy
        exact ⟨ne_of_gt (differenceKernel_pos_on_one_two s y hy), ⟨hy.1, hy.2.le⟩⟩
      calc
        0 < volume (Set.Ioo (1 : ℝ) 2) := by rw [Real.volume_Ioo]; norm_num
        _ ≤ volume (Function.support (differenceKernel s) ∩ Set.Ioc 1 2) := measure_mono hsubset
    exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae hKnonneg
      hKint.intervalIntegrable).2 ⟨by norm_num, hmeasure⟩
  have hc₁c₂ : c₁ ≤ c₂ := by
    dsimp [c₂]
    exact le_add_of_nonneg_right hKtotal_nonneg
  refine ⟨c₁, c₂, hKoneTwo, hc₁c₂, ?_⟩
  intro L hL
  constructor
  · unfold diffWeight
    simp only [neg_add_rev, Int.cast_zero, zero_div, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, sub_self, enorm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow,
      mul_zero, lintegral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
      Real.volume_Ioc, sub_neg_eq_add]
  · intro k hk
    have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
      have hn : 1 ≤ k.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Int.natAbs_pos.mpr hk))
      have hr : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hn
      have hcast : ((|k| : ℤ) : ℝ) = |(k : ℝ)| := by norm_cast
      rw [← hcast, Int.abs_eq_natAbs]
      exact hr
    let A := Real.pi * |(k : ℝ)|
    have hA3 : 3 < A := by
      have hmul := mul_le_mul_of_nonneg_left hkabs Real.pi_pos.le
      dsimp [A]
      nlinarith [Real.pi_gt_three]
    have hApos : 0 < A := by linarith
    have hsmallSubset : Set.Ioc (1 : ℝ) 2 ≤ᵐ[volume] Set.Ioc (-A) A :=
      Filter.Eventually.of_forall fun y hy => by
        rcases hy with ⟨hy1, hy2⟩
        exact ⟨by linarith, by linarith⟩
    have hbigIntegrable : IntegrableOn (differenceKernel s) (Set.Ioc (-A) A) volume :=
      hKint.integrableOn
    have hbigLower : c₁ ≤ ∫ y in (-A)..A, differenceKernel s y := by
      have h := setIntegral_mono_set hbigIntegrable
        (Filter.Eventually.of_forall fun y => differenceKernel_nonneg s y) hsmallSubset
      change (∫ y in (1 : ℝ)..2, differenceKernel s y) ≤ _
      calc
        ∫ y in (1 : ℝ)..2, differenceKernel s y =
            ∫ y in Set.Ioc (1 : ℝ) 2, differenceKernel s y := by
          rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
        _ ≤ ∫ y in Set.Ioc (-A) A, differenceKernel s y := h
        _ = ∫ y in (-A)..A, differenceKernel s y := by
          rw [intervalIntegral.integral_of_le (by linarith)]
    have hbigUpper : ∫ y in (-A)..A, differenceKernel s y ≤ ∫ y, differenceKernel s y := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hsubset : (Set.Ioc (-A) A : Set ℝ) ≤ᵐ[volume] Set.univ :=
        Filter.Eventually.of_forall fun y _ => Set.mem_univ y
      have h := setIntegral_mono_set (s := Set.Ioc (-A) A) (t := Set.univ)
        hKint.integrableOn
        (Filter.Eventually.of_forall fun y => differenceKernel_nonneg s y)
        hsubset
      simpa only [setIntegral_univ] using h
    have htotal_le_c₂ : ∫ y, differenceKernel s y ≤ c₂ := by
      dsimp [c₂]
      exact le_add_of_nonneg_left hKoneTwo.le
    have hweight := diffWeight_eq_scaled_kernel_integral L s hL k hk hs0 hs1
    have hfreq : 0 < |(k : ℝ) / L| ^ (2 * s) :=
      Real.rpow_pos_of_pos (abs_pos.mpr (div_ne_zero (Int.cast_ne_zero.mpr hk) hL.ne')) _
    constructor
    · rw [hweight]
      apply ENNReal.ofReal_le_ofReal
      calc
        c₁ * |(k : ℝ) / L| ^ (2 * s) =
            |(k : ℝ) / L| ^ (2 * s) * c₁ := by ring
        _ ≤ |(k : ℝ) / L| ^ (2 * s) *
            ∫ y in -(Real.pi * |(k : ℝ)|)..Real.pi * |(k : ℝ)|,
              differenceKernel s y := by
          apply mul_le_mul_of_nonneg_left _ hfreq.le
          simpa only [A] using hbigLower
    · rw [hweight]
      apply ENNReal.ofReal_le_ofReal
      calc
        |(k : ℝ) / L| ^ (2 * s) *
            ∫ y in -(Real.pi * |(k : ℝ)|)..Real.pi * |(k : ℝ)|,
              differenceKernel s y ≤
            |(k : ℝ) / L| ^ (2 * s) * ∫ y, differenceKernel s y := by
          apply mul_le_mul_of_nonneg_left _ hfreq.le
          simpa only [A] using hbigUpper
        _ ≤ c₂ * |(k : ℝ) / L| ^ (2 * s) := by
          rw [mul_comm c₂]
          exact mul_le_mul_of_nonneg_left htotal_le_c₂ hfreq.le

private lemma jp_rpow_le_one_add_abs_rpow (s x : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    jp x ^ (2 * s) ≤ 1 + |x| ^ (2 * s) := by
  have hjp_nonneg : 0 ≤ jp x := by
    unfold jp
    positivity
  have hjp : jp x ^ (2 * s) = (1 + x ^ 2) ^ s := by
    unfold jp
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 1 + x ^ 2)
      (1 / 2 : ℝ) (2 * s)]
    congr 1
    ring
  have hxpow : (x ^ 2) ^ s = |x| ^ (2 * s) := by
    rw [← sq_abs x]
    calc
      (|x| ^ (2 : ℕ)) ^ s = (|x| ^ (2 : ℝ)) ^ s := by
        exact congrArg (fun z : ℝ => z ^ s) (Real.rpow_natCast |x| 2).symm
      _ = |x| ^ (2 * s) := (Real.rpow_mul (abs_nonneg x) (2 : ℝ) s).symm
  calc
    jp x ^ (2 * s) = (1 + x ^ 2) ^ s := hjp
    _ ≤ 1 ^ s + (x ^ 2) ^ s :=
      Real.rpow_add_le_add_rpow (by norm_num) (sq_nonneg x) hs0.le hs1.le
    _ = 1 + |x| ^ (2 * s) := by rw [Real.one_rpow, hxpow]

private lemma sobolevNorm_sq_eq_tsum (L s : ℝ) (f : ℝ → ℂ) :
    sobolevNorm L s f ^ 2 =
      ∑' k : ℤ, ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) * ‖coeff L k f‖ₑ ^ 2 := by
  unfold sobolevNorm
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma diffInner_parseval (L : ℝ) (hL : 0 < L) (f : ℝ → ℂ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi * L)) (h : ℝ) :
    ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖f (x + h) - f x‖ₑ ^ 2 =
      ∑' k : ℤ, ‖Complex.exp ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I) - 1‖ₑ ^ 2 *
        ‖coeff L k f‖ₑ ^ 2 := by
  let g : ℝ → ℂ := fun x => f (x + h) - f x
  have hT : 0 < 2 * Real.pi * L := by positivity
  have hg : Continuous g := by
    dsimp [g]
    exact (hf.comp (continuous_id.add continuous_const)).sub hf
  have hgper : Function.Periodic g (2 * Real.pi * L) := by
    intro x
    dsimp [g]
    rw [show x + 2 * Real.pi * L + h = (x + h) + 2 * Real.pi * L by ring,
      hper (x + h), hper x]
  have hparse := hasSum_norm_coeff_sq L hL g hg hgper
  have hcoeff (k : ℤ) :
      coeff L k g =
        (Complex.exp ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I) - 1) * coeff L k f := by
    have hshift := coeff_comp_add L hL f hf hper h k
    have hneg : coeff L k (fun x => -f x) = -coeff L k f := by
      have hfun : (fun x => -f x) = (-1 : ℂ) • f := by
        funext x
        simp
      rw [hfun, coeff_const_smul]
      ring
    have hadd := coeff_add L k (fun x => f (x + h)) (fun x => -f x)
      (hf.comp (continuous_id.add continuous_const)) hf.neg
    change coeff L k ((fun x => f (x + h)) + fun x => -f x) = _
    rw [hadd, hshift, hneg]
    ring
  have hfi : Integrable (fun x : ℝ => ‖g x‖ ^ 2)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi * L))) := by
    have hcont : Continuous fun x : ℝ => ‖g x‖ ^ 2 := by fun_prop
    have hIcc : IntegrableOn (fun x : ℝ => ‖g x‖ ^ 2)
        (Set.Icc 0 (2 * Real.pi * L)) volume := hcont.integrableOn_Icc
    change IntegrableOn (fun x : ℝ => ‖g x‖ ^ 2)
      (Set.Ioc 0 (2 * Real.pi * L)) volume
    exact hIcc.mono_set (by
      intro x hx
      exact ⟨le_of_lt hx.1, hx.2⟩)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi * L))]
      fun x : ℝ => ‖g x‖ ^ 2 := Filter.Eventually.of_forall fun x => sq_nonneg _
  have hset := ofReal_integral_eq_lintegral_ofReal hfi hnonneg
  have hlin :
      ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖g x‖ₑ ^ 2 =
        ENNReal.ofReal (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖g x‖ ^ 2) := by
    calc
      ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖g x‖ₑ ^ 2 =
          ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2)
            ∂volume.restrict (Set.Ioc 0 (2 * Real.pi * L)) := by
        apply lintegral_congr_ae
        filter_upwards with x
        calc
          ‖g x‖ₑ ^ 2 = ENNReal.ofReal ‖g x‖ ^ 2 := by rw [← ofReal_norm]
          _ = ENNReal.ofReal (‖g x‖ ^ 2) := by
            rw [ENNReal.ofReal_pow (norm_nonneg _) 2]
      _ = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2
            ∂volume.restrict (Set.Ioc 0 (2 * Real.pi * L))) := hset.symm
      _ = ENNReal.ofReal (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖g x‖ ^ 2) := by
        congr 1
        rw [intervalIntegral.integral_of_le hT.le]
  have hsum :
      ∑' k : ℤ, ENNReal.ofReal (‖coeff L k g‖ ^ 2) =
        ENNReal.ofReal (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖g x‖ ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) hparse.summable,
      hparse.tsum_eq]
  calc
    ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖f (x + h) - f x‖ₑ ^ 2 =
        ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖g x‖ₑ ^ 2 := by
      apply lintegral_congr_ae
      filter_upwards with x
      rfl
    _ = ENNReal.ofReal (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖g x‖ ^ 2) := hlin
    _ = ∑' k : ℤ, ENNReal.ofReal (‖coeff L k g‖ ^ 2) := hsum.symm
    _ = ∑' k : ℤ, ‖coeff L k g‖ₑ ^ 2 := by
      apply tsum_congr
      intro k
      rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ← ofReal_norm]
    _ = ∑' k : ℤ,
        ‖Complex.exp ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I) - 1‖ₑ ^ 2 *
          ‖coeff L k f‖ₑ ^ 2 := by
      apply tsum_congr
      intro k
      rw [hcoeff, enorm_mul, mul_pow]

/-- Lemma 2.3, the identity in frequency (Tonelli, Lemma 2.1(c), SF1). -/
theorem diffSeminormSq_eq_tsum (L s : ℝ) (hL : 0 < L) (f : ℝ → ℂ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi * L)) :
    diffSeminormSq L s f = ∑' k : ℤ, diffWeight L s k * ‖coeff L k f‖ₑ ^ 2 := by
  unfold diffSeminormSq diffWeight
  calc
    ∫⁻ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
        ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
          ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖f (x + h) - f x‖ₑ ^ 2 =
        ∫⁻ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
          ∑' k : ℤ, ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
            (‖Complex.exp ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I) - 1‖ₑ ^ 2 *
              ‖coeff L k f‖ₑ ^ 2) := by
      apply lintegral_congr_ae
      filter_upwards with h
      rw [diffInner_parseval L hL f hf hper h, ← ENNReal.tsum_mul_left]
    _ = ∑' k : ℤ, ∫⁻ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
          ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
            (‖Complex.exp ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I) - 1‖ₑ ^ 2 *
              ‖coeff L k f‖ₑ ^ 2) := by
      rw [lintegral_tsum (f := fun (k : ℤ) (h : ℝ) =>
        ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
          (‖Complex.exp ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I) - 1‖ₑ ^ 2 *
            ‖coeff L k f‖ₑ ^ 2)) (fun k => by fun_prop)]
    _ = ∑' k : ℤ, (∫⁻ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
          ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
            ‖Complex.exp ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I) - 1‖ₑ ^ 2) *
              ‖coeff L k f‖ₑ ^ 2 := by
      apply tsum_congr
      intro k
      calc
        ∫⁻ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
            ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
              (‖Complex.exp ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I) - 1‖ₑ ^ 2 *
                ‖coeff L k f‖ₑ ^ 2) =
          ∫⁻ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
            (ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
              ‖Complex.exp ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I) - 1‖ₑ ^ 2) *
                ‖coeff L k f‖ₑ ^ 2 := by
          apply lintegral_congr_ae
          filter_upwards with h
          exact (mul_assoc _ _ _).symm
        _ = (∫⁻ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
            ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
              ‖Complex.exp ((((k : ℝ) / L * h : ℝ) : ℂ) * Complex.I) - 1‖ₑ ^ 2) *
                ‖coeff L k f‖ₑ ^ 2 := by
          rw [lintegral_mul_const _ (by fun_prop)]
    _ = ∑' k : ℤ, diffWeight L s k * ‖coeff L k f‖ₑ ^ 2 := rfl

/-- Lemma 2.3 (difference-quotient characterization), for continuous periodic `f` (the only
use: Lemmas 4.2–4.3 apply it to continuous functions). -/
theorem sobolevNorm_sq_le_and_diffSeminormSq_le (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ L : ℝ, 0 < L → ∀ f : ℝ → ℂ, Continuous f →
      Function.Periodic f (2 * Real.pi * L) →
        sobolevNorm L s f ^ 2 ≤ l2Norm L f ^ 2 + ENNReal.ofReal c₁⁻¹ * diffSeminormSq L s f ∧
          diffSeminormSq L s f ≤ ENNReal.ofReal c₂ * sobolevNorm L s f ^ 2 := by
  obtain ⟨c₁, c₂, hc₁, hc₁c₂, hweights⟩ := diffWeight_comparison s hs0 hs1
  refine ⟨c₁, c₂, hc₁, hc₁c₂, ?_⟩
  intro L hL f hf hper
  have hzero := sobolevNorm_zero_eq_l2Norm L hL f hf hper
  have hL2sq : l2Norm L f ^ 2 = ∑' k : ℤ, ‖coeff L k f‖ₑ ^ 2 := by
    rw [← hzero, sobolevNorm_sq_eq_tsum]
    apply tsum_congr
    intro k
    simp only [mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hsobSq := sobolevNorm_sq_eq_tsum L s f
  have hdiff := diffSeminormSq_eq_tsum L s hL f hf hper
  rcases hweights L hL with ⟨hwzero, hw⟩
  have hbase (k : ℤ) :
      ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) ≤
        1 + ENNReal.ofReal (|(k : ℝ) / L| ^ (2 * s)) := by
    calc
      ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) ≤
          ENNReal.ofReal (1 + |(k : ℝ) / L| ^ (2 * s)) :=
        ENNReal.ofReal_le_ofReal (jp_rpow_le_one_add_abs_rpow s _ hs0 hs1)
      _ = 1 + ENNReal.ofReal (|(k : ℝ) / L| ^ (2 * s)) := by
        rw [ENNReal.ofReal_add (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _),
          ENNReal.ofReal_one]
  have hfreqLower (k : ℤ) :
      ENNReal.ofReal (|(k : ℝ) / L| ^ (2 * s)) ≤
        ENNReal.ofReal c₁⁻¹ * diffWeight L s k := by
    by_cases hk : k = 0
    · subst k
      rw [hwzero]
      have hp : 0 < 2 * s := by positivity
      rw [Int.cast_zero, zero_div, abs_zero, Real.zero_rpow (ne_of_gt hp), ENNReal.ofReal_zero]
      simp only [mul_zero, le_refl]
    · have hlow := (hw k hk).1
      calc
        ENNReal.ofReal (|(k : ℝ) / L| ^ (2 * s)) =
            ENNReal.ofReal c₁⁻¹ * ENNReal.ofReal (c₁ * |(k : ℝ) / L| ^ (2 * s)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁.le)]
          congr 1
          field_simp [ne_of_gt hc₁]
        _ ≤ ENNReal.ofReal c₁⁻¹ * diffWeight L s k :=
          mul_le_mul_right hlow (ENNReal.ofReal c₁⁻¹)
  have hjp_lower (k : ℤ) :
      ENNReal.ofReal (|(k : ℝ) / L| ^ (2 * s)) ≤
        ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) := by
    have hjp_sq : jp ((k : ℝ) / L) ^ 2 = 1 + ((k : ℝ) / L) ^ 2 := by
      unfold jp
      rw [Real.sq_sqrt]
      positivity
    have habs_le : |(k : ℝ) / L| ≤ jp ((k : ℝ) / L) := by
      have hjp_nonneg : 0 ≤ jp ((k : ℝ) / L) := by
        unfold jp
        positivity
      nlinarith [sq_abs ((k : ℝ) / L), abs_nonneg ((k : ℝ) / L)]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (abs_nonneg _) habs_le (by linarith))
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁c₂
  have hfreqUpper (k : ℤ) : diffWeight L s k ≤
      ENNReal.ofReal c₂ * ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) := by
    by_cases hk : k = 0
    · subst k
      rw [hwzero]
      positivity
    · have hupp := (hw k hk).2
      calc
        diffWeight L s k ≤ ENNReal.ofReal (c₂ * |(k : ℝ) / L| ^ (2 * s)) := hupp
        _ ≤ ENNReal.ofReal c₂ * ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) := by
          calc
            ENNReal.ofReal (c₂ * |(k : ℝ) / L| ^ (2 * s)) =
                ENNReal.ofReal c₂ * ENNReal.ofReal (|(k : ℝ) / L| ^ (2 * s)) :=
              ENNReal.ofReal_mul (p := c₂)
                (q := |(k : ℝ) / L| ^ (2 * s)) hc₂.le
            _ ≤ ENNReal.ofReal c₂ * ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) :=
              mul_le_mul_right (hjp_lower k) _
  have htermLower (k : ℤ) :
      ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) * ‖coeff L k f‖ₑ ^ 2 ≤
        ‖coeff L k f‖ₑ ^ 2 +
          ENNReal.ofReal c₁⁻¹ *
            (diffWeight L s k * ‖coeff L k f‖ₑ ^ 2) := by
    calc
      ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) * ‖coeff L k f‖ₑ ^ 2 ≤
          (1 + ENNReal.ofReal (|(k : ℝ) / L| ^ (2 * s))) * ‖coeff L k f‖ₑ ^ 2 :=
        mul_le_mul_left (hbase k) _
      _ = ‖coeff L k f‖ₑ ^ 2 +
          ENNReal.ofReal (|(k : ℝ) / L| ^ (2 * s)) * ‖coeff L k f‖ₑ ^ 2 := by
        rw [add_mul, one_mul]
      _ ≤ ‖coeff L k f‖ₑ ^ 2 +
          (ENNReal.ofReal c₁⁻¹ * diffWeight L s k) * ‖coeff L k f‖ₑ ^ 2 :=
        add_le_add_right (mul_le_mul_left (hfreqLower k) _) _
      _ = ‖coeff L k f‖ₑ ^ 2 +
          ENNReal.ofReal c₁⁻¹ * (diffWeight L s k * ‖coeff L k f‖ₑ ^ 2) := by
        rw [mul_assoc]
  have htermUpper (k : ℤ) :
      diffWeight L s k * ‖coeff L k f‖ₑ ^ 2 ≤
        ENNReal.ofReal c₂ *
          (ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) * ‖coeff L k f‖ₑ ^ 2) := by
    calc
      diffWeight L s k * ‖coeff L k f‖ₑ ^ 2 ≤
          (ENNReal.ofReal c₂ * ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s))) *
            ‖coeff L k f‖ₑ ^ 2 := mul_le_mul_left (hfreqUpper k) _
      _ = ENNReal.ofReal c₂ *
          (ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) * ‖coeff L k f‖ₑ ^ 2) := by
        rw [mul_assoc]
  constructor
  · calc
      sobolevNorm L s f ^ 2 =
          ∑' k : ℤ, ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) *
            ‖coeff L k f‖ₑ ^ 2 := hsobSq
      _ ≤ ∑' k : ℤ, (‖coeff L k f‖ₑ ^ 2 + ENNReal.ofReal c₁⁻¹ *
            (diffWeight L s k * ‖coeff L k f‖ₑ ^ 2)) :=
        tsum_le_tsum (fun k => htermLower k)
      _ = l2Norm L f ^ 2 + ENNReal.ofReal c₁⁻¹ * diffSeminormSq L s f := by
        rw [tsum_add, ENNReal.tsum_mul_left, ← hL2sq, ← hdiff]
  · calc
      diffSeminormSq L s f =
          ∑' k : ℤ, diffWeight L s k * ‖coeff L k f‖ₑ ^ 2 := hdiff
      _ ≤ ∑' k : ℤ, ENNReal.ofReal c₂ *
            (ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * s)) * ‖coeff L k f‖ₑ ^ 2) :=
        tsum_le_tsum (fun k => htermUpper k)
      _ = ENNReal.ofReal c₂ * sobolevNorm L s f ^ 2 := by
        rw [ENNReal.tsum_mul_left, ← hsobSq]

end InfiniteVolume.Periodic

end
