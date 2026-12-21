module

public import InfiniteVolume.Periodic.Sobolev
public import InfiniteVolume.Periodic.DifferenceQuotient
public import InfiniteVolume.NLS.Nonlinearity

import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Pointwise and fractional Sobolev estimates for the NLS nonlinearity

The real derivative and its local Lipschitz bound control differences in physical space.
Integrating the resulting difference-quotient estimates gives uniform periodic Sobolev bounds.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- The NLS nonlinearity is continuously differentiable over the reals. -/
theorem contDiff_nlsNonlin (p : ℝ) (hp : 3 ≤ p) : ContDiff ℝ 1 (nlsNonlin p) := by
  have hh := (contDiff_norm_rpow (E := ℂ) (by linarith : 1 < p - 1)).smul
    (contDiff_id : ContDiff ℝ 1 (fun z : ℂ ↦ z))
  convert hh using 1
  funext z
  change ((‖z‖ ^ (p - 1) : ℝ) : ℂ) * z = (‖z‖ ^ (p - 1) : ℝ) • z
  exact Complex.real_smul.symm

private theorem norm_wirtinger_aux (A B : ℂ) :
    ‖A • ContinuousLinearMap.id ℝ ℂ + B • Complex.conjCLE.toContinuousLinearMap‖ ≤
      ‖A‖ + ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖A * z + B * starRingEnd ℂ z‖ ≤ (‖A‖ + ‖B‖) * ‖z‖
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_conj]; ring)

private theorem norm_power_aux {p : ℝ} (hp : 3 ≤ p) (z : ℂ) :
    ‖z‖ ^ (p - 3) * ‖z‖ ^ 2 = ‖z‖ ^ (p - 1) := by
  simpa only [show p - 3 + 2 = p - 1 by ring, Real.rpow_two] using
    (Real.rpow_add_of_nonneg (norm_nonneg z) (by linarith : 0 ≤ p - 3)
      (by norm_num : (0 : ℝ) ≤ 2)).symm

/-- The real derivative has the expected homogeneous operator-norm bound. -/
theorem norm_fderiv_nlsNonlin_le (p : ℝ) (hp : 3 ≤ p) (z : ℂ) :
    ‖fderiv ℝ (nlsNonlin p) z‖ ≤ p * ‖z‖ ^ (p - 1) := by
  have hp1 : 0 ≤ (p + 1) / 2 := by linarith
  have hp2 : 0 ≤ (p - 1) / 2 := by linarith
  rw [(hasFDerivAt_nlsNonlin p hp z).fderiv]
  apply (norm_wirtinger_aux _ _).trans_eq
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (p + 1) / 2 * ‖z‖ ^ (p - 1)),
    abs_of_nonneg (by positivity : 0 ≤ (p - 1) / 2 * ‖z‖ ^ (p - 3)), mul_assoc,
    norm_power_aux hp z]
  ring

/-- The nonlinearity is Lipschitz on each centered ball with the sharp radius factor. -/
theorem norm_nlsNonlin_sub_le (p : ℝ) (hp : 3 ≤ p) (a b : ℂ) :
    ‖nlsNonlin p a - nlsNonlin p b‖ ≤ p * max ‖a‖ ‖b‖ ^ (p - 1) * ‖a - b‖ := by
  apply (convex_closedBall (0 : ℂ) (max ‖a‖ ‖b‖)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun z _ ↦ (hasFDerivAt_nlsNonlin p hp z).differentiableAt) ?_
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_right ‖a‖ ‖b‖)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_left ‖a‖ ‖b‖)
  intro z hz
  apply (norm_fderiv_nlsNonlin_le p hp z).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact Real.rpow_le_rpow (norm_nonneg z)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz) (by linarith)

private theorem fderiv_eq_Q_aux (p : ℝ) (hp : 3 ≤ p) (z : ℂ) :
    fderiv ℝ (nlsNonlin p) z = nlsQplus p z z • ContinuousLinearMap.id ℝ ℂ +
      nlsQminus p z z • Complex.conjCLE.toContinuousLinearMap := by
  rw [(hasFDerivAt_nlsNonlin p hp z).fderiv]
  simp only [nlsQplus, nlsQminus, sub_self, mul_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, one_smul]

/-- The real derivative is locally Lipschitz with a constant depending only on the exponent. -/
theorem norm_fderiv_nlsNonlin_sub_le (p : ℝ) (hp : 3 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℂ, ‖fderiv ℝ (nlsNonlin p) a - fderiv ℝ (nlsNonlin p) b‖ ≤
      C * (‖a‖ + ‖b‖) ^ (p - 2) * ‖a - b‖ := by
  obtain ⟨Cp, hCp, hplus⟩ := norm_nlsQplus_sub_le p hp
  obtain ⟨Cm, hCm, hminus⟩ := norm_nlsQminus_sub_le p hp
  refine ⟨(Cp + Cm) * 2 ^ (p - 2) * 2, by positivity, ?_⟩
  intro a b
  have he : fderiv ℝ (nlsNonlin p) a - fderiv ℝ (nlsNonlin p) b =
      (nlsQplus p a a - nlsQplus p b b) • ContinuousLinearMap.id ℝ ℂ +
        (nlsQminus p a a - nlsQminus p b b) • Complex.conjCLE.toContinuousLinearMap := by
    rw [fderiv_eq_Q_aux p hp a, fderiv_eq_Q_aux p hp b]
    ext z
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [he]
  apply (norm_wirtinger_aux _ _).trans
  apply (add_le_add (hplus a a b b) (hminus a a b b)).trans_eq
  rw [show ‖a‖ + ‖b‖ + ‖a‖ + ‖b‖ = 2 * (‖a‖ + ‖b‖) by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
  ring

private theorem enorm_nonlin_sub_aux {p : ℝ} (hp : 3 ≤ p) (a b : ℂ) :
    ‖nlsNonlin p a - nlsNonlin p b‖ₑ ≤ ENNReal.ofReal p *
      max ‖a‖ₑ ‖b‖ₑ ^ (p - 1) * ‖a - b‖ₑ := by
  have hp0 : 0 ≤ p := by linarith
  have hq : 0 ≤ p - 1 := by linarith
  have hh := ENNReal.ofReal_le_ofReal (norm_nlsNonlin_sub_le p hp a b)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hp0,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq, ENNReal.ofReal_max,
    ofReal_norm, ofReal_norm, ofReal_norm, ofReal_norm] at hh
  exact hh

private theorem measurable_diff_energy_aux (L s : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    Measurable (fun h ↦ ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
      ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖f (x + h) - f x‖ₑ ^ 2) := by
  apply Measurable.mul
  · fun_prop
  · apply Measurable.lintegral_prod_right
    exact (((hf.comp (continuous_snd.add continuous_fst)).sub
      (hf.comp continuous_snd)).enorm.measurable.pow_const 2)

private theorem diffSeminormSq_le_mul_aux (L s : ℝ) (F f : ℝ → ℂ) (hf : Continuous f)
    (A : ℝ≥0∞) (hb : ∀ h x, ‖F (x + h) - F x‖ₑ ^ 2 ≤ A * ‖f (x + h) - f x‖ₑ ^ 2) :
    diffSeminormSq L s F ≤ A * diffSeminormSq L s f := by
  unfold diffSeminormSq
  calc
    _ ≤ ∫⁻ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
        ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
          (A * ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖f (x + h) - f x‖ₑ ^ 2) := by
      apply lintegral_mono
      intro h
      apply mul_le_mul' le_rfl
      apply (lintegral_mono (hb h)).trans_eq
      exact lintegral_const_mul'' A
        (((hf.comp (continuous_id.add continuous_const)).sub hf).enorm.aemeasurable.pow_const 2)
    _ = _ := by
      simp_rw [show ∀ h, ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
          (A * ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖f (x + h) - f x‖ₑ ^ 2) =
        A * (ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
          ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖f (x + h) - f x‖ₑ ^ 2) from fun h ↦ by ring]
      exact lintegral_const_mul'' A (measurable_diff_energy_aux L s f hf).aemeasurable

/-- The pointwise Lipschitz bound integrates to the fractional chain estimate. -/
theorem diffSeminormSq_nlsNonlin_le (p : ℝ) (hp : 3 ≤ p) (L s : ℝ) (f : ℝ → ℂ)
    (hf : Continuous f) :
    diffSeminormSq L s (fun x ↦ nlsNonlin p (f x)) ≤
      ENNReal.ofReal (p ^ 2) * supNorm f ^ (2 * (p - 1)) * diffSeminormSq L s f := by
  apply diffSeminormSq_le_mul_aux L s _ f hf
  intro h x
  have hb := enorm_nonlin_sub_aux hp (f (x + h)) (f x)
  have hm : max ‖f (x + h)‖ₑ ‖f x‖ₑ ≤ supNorm f :=
    max_le (le_iSup (fun y ↦ ‖f y‖ₑ) (x + h)) (le_iSup (fun y ↦ ‖f y‖ₑ) x)
  have hh := ENNReal.pow_le_pow_left (mul_le_mul' (mul_le_mul' le_rfl
    (ENNReal.rpow_le_rpow hm (by linarith))) le_rfl |>.trans' hb) (n := 2)
  apply hh.trans_eq
  rw [mul_pow, mul_pow, ← ENNReal.ofReal_pow (by linarith : 0 ≤ p),
    ← ENNReal.rpow_mul_natCast]
  norm_num only [Nat.cast_ofNat]
  rw [mul_comm (p - 1) (2 : ℝ)]

private theorem l2Norm_le_sobolev_aux (L : ℝ) (hL : 0 < L) (f : ℝ → ℂ)
    (hf : Continuous f) (hper : Function.Periodic f (2 * Real.pi * L)) :
    l2Norm L f ≤ sobolevNorm L sigma f := by
  rw [← sobolevNorm_zero_eq_l2Norm L hL f hf hper]
  unfold sobolevNorm
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply tsum_le_tsum
  intro k
  dsimp only
  rw [mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hj : 1 ≤ jp ((k : ℝ) / L) := by
    have hs : jp ((k : ℝ) / L) ^ 2 = 1 + ((k : ℝ) / L) ^ 2 := Real.sq_sqrt (by positivity)
    have hn : 0 ≤ jp ((k : ℝ) / L) := Real.sqrt_nonneg _
    nlinarith only [hs, hn, sq_nonneg ((k : ℝ) / L)]
  have hw : 1 ≤ ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hj (by unfold sigma; norm_num))
  exact le_mul_of_one_le_left' hw

private theorem l2Norm_nonlin_aux {p : ℝ} (hp : 3 ≤ p) (L : ℝ) (f : ℝ → ℂ)
    (hf : Continuous f) : l2Norm L (fun x ↦ nlsNonlin p (f x)) ≤
      supNorm f ^ (p - 1) * l2Norm L f := by
  have hn : Continuous (fun x ↦ nlsNonlin p (f x)) :=
    (continuous_nlsNonlin p (by linarith)).comp hf
  have hb (x : ℝ) : ‖nlsNonlin p (f x)‖ₑ ≤ supNorm f ^ (p - 1) * ‖f x‖ₑ := by
    rw [← ofReal_norm, norm_nlsNonlin p (by linarith),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
    have he : ‖f x‖ₑ ^ p = ‖f x‖ₑ ^ (p - 1) * ‖f x‖ₑ := by
      simpa only [sub_add_cancel, ENNReal.rpow_one] using
        ENNReal.rpow_add_of_nonneg (x := ‖f x‖ₑ) (p - 1) 1 (by linarith) (by norm_num)
    rw [he]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (le_iSup (fun y ↦ ‖f y‖ₑ) x) (by linarith)) le_rfl
  unfold l2Norm
  calc
    _ ≤ eLpNorm (fun x ↦ supNorm f ^ (p - 1) * ‖f x‖ₑ) 2
        (volume.restrict (Set.Ioc 0 (2 * Real.pi * L))) := by
      apply eLpNorm_mono_enorm hn.aestronglyMeasurable
      intro x
      rw [enorm_eq_self]
      exact hb x
    _ = _ := by
      rw [eLpNorm_const_mul_ennreal hf.enorm.aemeasurable.aestronglyMeasurable,
        eLpNorm_enorm f hf.aestronglyMeasurable]

/-- The periodic fractional chain rule, with constants uniform in the period. -/
theorem sobolevNorm_nlsNonlin_le (p : ℝ) (hp : 3 ≤ p) :
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ L : ℝ, 0 < L → ∀ f : ℝ → ℂ, Continuous f →
      Function.Periodic f (2 * Real.pi * L) →
        l2Norm L (fun x ↦ nlsNonlin p (f x)) ≤ supNorm f ^ (p - 1) * l2Norm L f ∧
        sobolevNorm L sigma (fun x ↦ nlsNonlin p (f x)) ≤
          ENNReal.ofReal C_F * supNorm f ^ (p - 1) * sobolevNorm L sigma f := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hchar⟩ := sobolevNorm_sq_le_and_diffSeminormSq_le sigma
    (by unfold sigma; norm_num) (by unfold sigma; norm_num)
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  let C := 1 + c₁⁻¹ * p ^ 2 * c₂
  have hC : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro L hL f hf hper
  refine ⟨l2Norm_nonlin_aux hp L f hf, ?_⟩
  have hn := (continuous_nlsNonlin p (by linarith)).comp hf
  have hnper := hper.comp (nlsNonlin p)
  have hc := (hchar L hL _ hn hnper).1
  have hd := (diffSeminormSq_nlsNonlin_le p hp L sigma f hf).trans
    (mul_le_mul' le_rfl (hchar L hL f hf hper).2)
  let K := ENNReal.ofReal C
  have hK : 1 ≤ K := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hC
  have hKe : K = 1 + ENNReal.ofReal c₁⁻¹ * ENNReal.ofReal (p ^ 2) * ENNReal.ofReal c₂ := by
    dsimp [K, C]
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  apply (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).mp
  calc
    _ ≤ l2Norm L (fun x ↦ nlsNonlin p (f x)) ^ 2 + ENNReal.ofReal c₁⁻¹ *
        diffSeminormSq L sigma (fun x ↦ nlsNonlin p (f x)) := hc
    _ ≤ (supNorm f ^ (p - 1) * sobolevNorm L sigma f) ^ 2 +
        ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal (p ^ 2) * supNorm f ^ (2 * (p - 1)) *
          (ENNReal.ofReal c₂ * sobolevNorm L sigma f ^ 2)) := by
      apply add_le_add
      · exact ENNReal.pow_le_pow_left ((l2Norm_nonlin_aux hp L f hf).trans
          (mul_le_mul' le_rfl (l2Norm_le_sobolev_aux L hL f hf hper)))
      · exact mul_le_mul' le_rfl hd
    _ = K * (supNorm f ^ (p - 1) * sobolevNorm L sigma f) ^ 2 := by
      rw [hKe, mul_pow, ← ENNReal.rpow_mul_natCast]
      norm_num only [Nat.cast_ofNat]
      rw [mul_comm (p - 1) (2 : ℝ)]
      ring
    _ ≤ (K * (supNorm f ^ (p - 1) * sobolevNorm L sigma f)) ^ 2 := by
      simp only [mul_pow]
      apply mul_le_mul' _ le_rfl
      calc
        K = K * 1 := (mul_one _).symm
        _ ≤ K * K := mul_le_mul' le_rfl hK
        _ = K ^ 2 := (pow_two _).symm
    _ = _ := by rw [mul_assoc]

private theorem diffSeminormSq_sum_bound_aux {ι : Type*} (S : Finset ι)
    (L s : ℝ) (F : ℝ → ℂ) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ S, Continuous (f i))
    (A : ι → ℝ≥0∞) (hA : ∀ i ∈ S, A i ≠ ⊤)
    (hb : ∀ h x, ‖F (x + h) - F x‖ₑ ^ 2 ≤ ∑ i ∈ S, A i * ‖f i (x + h) - f i x‖ₑ ^ 2) :
    diffSeminormSq L s F ≤ ∑ i ∈ S, A i * diffSeminormSq L s (f i) := by
  have hi (h : ℝ) : (∫⁻ x in Set.Ioc 0 (2 * Real.pi * L),
      ∑ i ∈ S, A i * ‖f i (x + h) - f i x‖ₑ ^ 2) =
      ∑ i ∈ S, A i * ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖f i (x + h) - f i x‖ₑ ^ 2 := by
    have hm (i : ι) (hin : i ∈ S) :
        Measurable (fun x ↦ A i * ‖f i (x + h) - f i x‖ₑ ^ 2) := by
      have hc : Continuous (fun x : ℝ ↦ f i (x + h) - f i x) :=
        ((hf i hin).comp (continuous_id.add continuous_const)).sub (hf i hin)
      exact (hc.enorm.measurable.pow_const 2).const_mul (A i)
    rw [lintegral_finsetSum S hm]
    apply Finset.sum_congr rfl
    intro i hin
    exact lintegral_const_mul' _ _ (hA i hin)
  unfold diffSeminormSq
  calc
    _ ≤ ∫⁻ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
        ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
          ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L),
            ∑ i ∈ S, A i * ‖f i (x + h) - f i x‖ₑ ^ 2 := by
      apply lintegral_mono
      intro h
      exact mul_le_mul' le_rfl (lintegral_mono (hb h))
    _ = ∑ i ∈ S, ∫⁻ h in Set.Ioc (-(Real.pi * L)) (Real.pi * L),
        A i * (ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
          ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖f i (x + h) - f i x‖ₑ ^ 2) := by
      have hcomm (h : ℝ) (i : ι) : ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
          (A i * ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖f i (x + h) - f i x‖ₑ ^ 2) =
          A i * (ENNReal.ofReal (|h| ^ (-(1 + 2 * s))) *
            ∫⁻ x in Set.Ioc 0 (2 * Real.pi * L), ‖f i (x + h) - f i x‖ₑ ^ 2) := by ring
      simp_rw [hi, Finset.mul_sum, hcomm]
      rw [lintegral_finsetSum S (fun i hin ↦
        (measurable_diff_energy_aux L s (f i) (hf i hin)).const_mul (A i))]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hin
      exact lintegral_const_mul' _ _ (hA i hin)

private theorem supNorm_finite_aux {L : ℝ} (hL : 0 < L) (f : ℝ → ℂ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi * L)) : supNorm f < ⊤ := by
  obtain ⟨B, hB⟩ := (hper.isBounded_of_continuous (by positivity) hf).exists_norm_le
  refine lt_of_le_of_lt (b := ENNReal.ofReal B) ?_ ENNReal.ofReal_lt_top
  apply iSup_le
  intro x
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hB (f x) ⟨x, rfl⟩)

private theorem norm_le_supNorm_real_aux {f : ℝ → ℂ} (hf : supNorm f < ⊤) (x : ℝ) :
    ‖f x‖ ≤ (supNorm f).toReal := by
  have hh := ENNReal.toReal_mono hf.ne (le_iSup (fun y ↦ ‖f y‖ₑ) x)
  simpa only [toReal_enorm] using hh

private theorem norm_wirtinger_apply_aux (A B z : ℂ) :
    ‖A * z + B * starRingEnd ℂ z‖ ≤ (‖A‖ + ‖B‖) * ‖z‖ := by
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_conj]; ring)

private theorem nonlinear_four_point_aux {p : ℝ} (hp : 3 ≤ p) {Cp Cm : ℝ}
    (hplus : ∀ a b a' b' : ℂ, ‖nlsQplus p a b - nlsQplus p a' b'‖ ≤
      Cp * (‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖) ^ (p - 2) * (‖a - a'‖ + ‖b - b'‖))
    (hminus : ∀ a b a' b' : ℂ, ‖nlsQminus p a b - nlsQminus p a' b'‖ ≤
      Cm * (‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖) ^ (p - 2) * (‖a - a'‖ + ‖b - b'‖))
    (hCp : 0 < Cp) (hCm : 0 < Cm) (a b c d : ℂ) {M D : ℝ}
    (hab : ‖a‖ + ‖b‖ ≤ M) (hcd : ‖c‖ + ‖d‖ ≤ M) (hd : ‖c - d‖ ≤ D) :
    ‖(nlsNonlin p a - nlsNonlin p b) - (nlsNonlin p c - nlsNonlin p d)‖ ≤
      p * M ^ (p - 1) * ‖a - b - (c - d)‖ +
        ((Cp + Cm) * (2 * M) ^ (p - 2) * D) * (‖a - c‖ + ‖b - d‖) := by
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖a‖ + ‖b‖).trans hab
  have hD : 0 ≤ D := (norm_nonneg _).trans hd
  have he : (nlsNonlin p a - nlsNonlin p b) - (nlsNonlin p c - nlsNonlin p d) =
      (nlsQplus p a b * (a - b - (c - d)) +
        nlsQminus p a b * starRingEnd ℂ (a - b - (c - d))) +
      ((nlsQplus p a b - nlsQplus p c d) * (c - d) +
        (nlsQminus p a b - nlsQminus p c d) * starRingEnd ℂ (c - d)) := by
    rw [nlsNonlin_sub_eq p hp a b, nlsNonlin_sub_eq p hp c d]
    simp only [map_sub]
    ring
  have hq : ‖nlsQplus p a b‖ + ‖nlsQminus p a b‖ ≤ p * M ^ (p - 1) := by
    apply (add_le_add (norm_nlsQplus_le p hp a b) (norm_nlsQminus_le p hp a b)).trans
    have hm := Real.rpow_le_rpow (by positivity : 0 ≤ ‖a‖ + ‖b‖) hab
      (by linarith : 0 ≤ p - 1)
    have he' : (p + 1) / 2 * (‖a‖ + ‖b‖) ^ (p - 1) +
        (p - 1) / 2 * (‖a‖ + ‖b‖) ^ (p - 1) = p * (‖a‖ + ‖b‖) ^ (p - 1) := by ring
    rw [he']
    exact mul_le_mul_of_nonneg_left hm (by linarith)
  have hqd : ‖nlsQplus p a b - nlsQplus p c d‖ + ‖nlsQminus p a b - nlsQminus p c d‖ ≤
      (Cp + Cm) * (2 * M) ^ (p - 2) * (‖a - c‖ + ‖b - d‖) := by
    apply (add_le_add (hplus a b c d) (hminus a b c d)).trans
    have hm := Real.rpow_le_rpow (by positivity : 0 ≤ ‖a‖ + ‖c‖ + ‖b‖ + ‖d‖)
      (by linarith : ‖a‖ + ‖c‖ + ‖b‖ + ‖d‖ ≤ 2 * M) (by linarith : 0 ≤ p - 2)
    calc
      _ = (Cp + Cm) * (‖a‖ + ‖c‖ + ‖b‖ + ‖d‖) ^ (p - 2) *
          (‖a - c‖ + ‖b - d‖) := by ring
      _ ≤ _ := by gcongr
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_wirtinger_apply_aux _ _ _) (norm_wirtinger_apply_aux _ _ _)).trans
  apply add_le_add (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  calc
    _ ≤ ((Cp + Cm) * (2 * M) ^ (p - 2) * (‖a - c‖ + ‖b - d‖)) * D :=
      mul_le_mul hqd hd (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem enorm_three_squares_aux (x y z : ℝ≥0∞) :
    x ^ 2 + y ^ 2 + z ^ 2 ≤ (x + y + z) ^ 2 := by
  calc
    _ ≤ x ^ 2 + y ^ 2 + z ^ 2 + (2 * x * y + 2 * x * z + 2 * y * z) := le_add_right le_rfl
    _ = _ := by ring

private theorem sobolev_from_three_aux {L : ℝ} (hL : 0 < L)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hchar : ∀ f : ℝ → ℂ, Continuous f → Function.Periodic f (2 * Real.pi * L) →
      sobolevNorm L sigma f ^ 2 ≤ l2Norm L f ^ 2 + ENNReal.ofReal c₁⁻¹ * diffSeminormSq L sigma f ∧
      diffSeminormSq L sigma f ≤ ENNReal.ofReal c₂ * sobolevNorm L sigma f ^ 2)
    (H d f g : ℝ → ℂ) (hH : Continuous H) (hd : Continuous d) (hf : Continuous f)
    (hg : Continuous g) (hHp : Function.Periodic H (2 * Real.pi * L))
    (hdp : Function.Periodic d (2 * Real.pi * L)) (hfp : Function.Periodic f (2 * Real.pi * L))
    (hgp : Function.Periodic g (2 * Real.pi * L)) (A B : ℝ≥0∞)
    (hL2 : l2Norm L H ≤ A * l2Norm L d)
    (hD : diffSeminormSq L sigma H ≤ 3 * A ^ 2 * diffSeminormSq L sigma d +
      3 * B ^ 2 * diffSeminormSq L sigma f + 3 * B ^ 2 * diffSeminormSq L sigma g) :
    sobolevNorm L sigma H ≤ ENNReal.ofReal (1 + 3 * c₁⁻¹ * c₂) *
      (A * sobolevNorm L sigma d + B * (sobolevNorm L sigma f + sobolevNorm L sigma g)) := by
  let S := A * sobolevNorm L sigma d + B * (sobolevNorm L sigma f + sobolevNorm L sigma g)
  let K := ENNReal.ofReal (1 + 3 * c₁⁻¹ * c₂)
  have hK : 1 ≤ K := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  have hKe : K = 1 + ENNReal.ofReal c₁⁻¹ * 3 * ENNReal.ofReal c₂ := by
    dsimp [K]
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    norm_num only [ENNReal.ofReal_ofNat]
    ring
  have hsum : A ^ 2 * sobolevNorm L sigma d ^ 2 + B ^ 2 * sobolevNorm L sigma f ^ 2 +
      B ^ 2 * sobolevNorm L sigma g ^ 2 ≤ S ^ 2 := by
    have hh := enorm_three_squares_aux (A * sobolevNorm L sigma d)
      (B * sobolevNorm L sigma f) (B * sobolevNorm L sigma g)
    simpa only [mul_pow, S, mul_add, add_assoc] using hh
  have hDl : diffSeminormSq L sigma H ≤ 3 * ENNReal.ofReal c₂ * S ^ 2 := by
    apply hD.trans
    calc
      _ ≤ 3 * A ^ 2 * (ENNReal.ofReal c₂ * sobolevNorm L sigma d ^ 2) +
          3 * B ^ 2 * (ENNReal.ofReal c₂ * sobolevNorm L sigma f ^ 2) +
          3 * B ^ 2 * (ENNReal.ofReal c₂ * sobolevNorm L sigma g ^ 2) :=
        add_le_add (add_le_add (mul_le_mul' le_rfl (hchar d hd hdp).2)
          (mul_le_mul' le_rfl (hchar f hf hfp).2)) (mul_le_mul' le_rfl (hchar g hg hgp).2)
      _ = 3 * ENNReal.ofReal c₂ * (A ^ 2 * sobolevNorm L sigma d ^ 2 +
          B ^ 2 * sobolevNorm L sigma f ^ 2 + B ^ 2 * sobolevNorm L sigma g ^ 2) := by ring
      _ ≤ _ := mul_le_mul' le_rfl hsum
  have hLl : l2Norm L H ^ 2 ≤ S ^ 2 := by
    apply ENNReal.pow_le_pow_left
    exact hL2.trans ((mul_le_mul' le_rfl (l2Norm_le_sobolev_aux L hL d hd hdp)).trans
      (le_add_right le_rfl))
  apply (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).mp
  calc
    _ ≤ l2Norm L H ^ 2 + ENNReal.ofReal c₁⁻¹ * diffSeminormSq L sigma H := (hchar H hH hHp).1
    _ ≤ S ^ 2 + ENNReal.ofReal c₁⁻¹ * (3 * ENNReal.ofReal c₂ * S ^ 2) :=
      add_le_add hLl (mul_le_mul' le_rfl hDl)
    _ = K * S ^ 2 := by rw [hKe]; ring
    _ ≤ (K * S) ^ 2 := by
      rw [mul_pow]
      apply mul_le_mul' _ le_rfl
      calc
        K = K * 1 := (mul_one _).symm
        _ ≤ K * K := mul_le_mul' le_rfl hK
        _ = K ^ 2 := (pow_two _).symm

private theorem l2Norm_le_mul_aux (L : ℝ) (F f : ℝ → ℂ) (hF : Continuous F)
    (hf : Continuous f) (A : ℝ≥0∞) (hb : ∀ x, ‖F x‖ₑ ≤ A * ‖f x‖ₑ) :
    l2Norm L F ≤ A * l2Norm L f := by
  unfold l2Norm
  calc
    _ ≤ eLpNorm (fun x ↦ A * ‖f x‖ₑ) 2
        (volume.restrict (Set.Ioc 0 (2 * Real.pi * L))) :=
      eLpNorm_mono_enorm hF.aestronglyMeasurable (fun x ↦ by rw [enorm_eq_self]; exact hb x)
    _ = _ := by
      rw [eLpNorm_const_mul_ennreal hf.enorm.aemeasurable.aestronglyMeasurable,
        eLpNorm_enorm f hf.aestronglyMeasurable]

private theorem real_three_squares_aux {a b c d : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (_hc : 0 ≤ c) (_hd : 0 ≤ d) (h : a ≤ b + c + d) : a ^ 2 ≤ 3 * (b ^ 2 + c ^ 2 + d ^ 2) := by
  have hh : a ^ 2 ≤ (b + c + d) ^ 2 := pow_le_pow_left₀ ha h 2
  nlinarith only [hh, sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private theorem ofReal_scaled_sq_aux {A : ℝ} (hA : 0 ≤ A) (z : ℂ) :
    ENNReal.ofReal ((A * ‖z‖) ^ 2) = ENNReal.ofReal A ^ 2 * ‖z‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (mul_nonneg hA (norm_nonneg _)), ENNReal.ofReal_mul hA,
    ofReal_norm, mul_pow]

/-- The tame difference estimate in the periodic fractional Sobolev norm. -/
theorem sobolevNorm_nlsNonlin_sub_le (p : ℝ) (hp : 3 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ f g : ℝ → ℂ, Continuous f → Continuous g →
      Function.Periodic f (2 * Real.pi * L) → Function.Periodic g (2 * Real.pi * L) →
        sobolevNorm L sigma (fun x ↦ nlsNonlin p (f x) - nlsNonlin p (g x)) ≤
          ENNReal.ofReal C * ((supNorm f + supNorm g) ^ (p - 1) * sobolevNorm L sigma (f - g) +
            (supNorm f + supNorm g) ^ (p - 2) *
              (sobolevNorm L sigma f + sobolevNorm L sigma g) * supNorm (f - g)) := by
  obtain ⟨Cp, hCp, hplus⟩ := norm_nlsQplus_sub_le p hp
  obtain ⟨Cm, hCm, hminus⟩ := norm_nlsQminus_sub_le p hp
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hchar⟩ := sobolevNorm_sq_le_and_diffSeminormSq_le sigma
    (by unfold sigma; norm_num) (by unfold sigma; norm_num)
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  let Q := (Cp + Cm) * 2 ^ (p - 2)
  let K := 1 + 3 * c₁⁻¹ * c₂
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * (p + Q), by positivity, ?_⟩
  intro L hL f g hf hg hfp hgp
  let d := f - g
  let H := fun x ↦ nlsNonlin p (f x) - nlsNonlin p (g x)
  have hd : Continuous d := hf.sub hg
  have hdp : Function.Periodic d (2 * Real.pi * L) := hfp.sub hgp
  have hH : Continuous H := ((continuous_nlsNonlin p (by linarith)).comp hf).sub
    ((continuous_nlsNonlin p (by linarith)).comp hg)
  have hHp : Function.Periodic H (2 * Real.pi * L) :=
    (hfp.comp (nlsNonlin p)).sub (hgp.comp (nlsNonlin p))
  have hfS := supNorm_finite_aux hL f hf hfp
  have hgS := supNorm_finite_aux hL g hg hgp
  have hdS := supNorm_finite_aux hL d hd hdp
  let M := (supNorm f + supNorm g).toReal
  let D := (supNorm d).toReal
  let A := p * M ^ (p - 1)
  let B := Q * M ^ (p - 2) * D
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hMe : ENNReal.ofReal M = supNorm f + supNorm g :=
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hfS.ne, hgS.ne⟩)
  have hDe : ENNReal.ofReal D = supNorm d := ENNReal.ofReal_toReal hdS.ne
  have hMbound (x : ℝ) : ‖f x‖ + ‖g x‖ ≤ M := by
    have hh := add_le_add (norm_le_supNorm_real_aux hfS x) (norm_le_supNorm_real_aux hgS x)
    simpa only [M, ENNReal.toReal_add hfS.ne hgS.ne] using hh
  have hDbound (x : ℝ) : ‖d x‖ ≤ D := norm_le_supNorm_real_aux hdS x
  have hpoint (h x : ℝ) : ‖H (x + h) - H x‖ ≤
      A * ‖d (x + h) - d x‖ + B * (‖f (x + h) - f x‖ + ‖g (x + h) - g x‖) := by
    have hh := nonlinear_four_point_aux hp hplus hminus hCp hCm
      (f (x + h)) (g (x + h)) (f x) (g x) (hMbound (x + h)) (hMbound x) (hDbound x)
    dsimp [A, B, Q]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hM] at hh
    simpa only [H, d, Pi.sub_apply, mul_assoc] using hh
  have hdiff : diffSeminormSq L sigma H ≤
      3 * ENNReal.ofReal A ^ 2 * diffSeminormSq L sigma d +
        3 * ENNReal.ofReal B ^ 2 * diffSeminormSq L sigma f +
        3 * ENNReal.ofReal B ^ 2 * diffSeminormSq L sigma g := by
    let fs : Fin 3 → ℝ → ℂ := ![d, f, g]
    let cs : Fin 3 → ℝ≥0∞ := ![3 * ENNReal.ofReal A ^ 2,
      3 * ENNReal.ofReal B ^ 2, 3 * ENNReal.ofReal B ^ 2]
    have hh := diffSeminormSq_sum_bound_aux Finset.univ L sigma H fs
      (by
        intro i hi
        fin_cases i
        · exact hd
        · exact hf
        · exact hg) cs
      (by intro i hi; fin_cases i <;> dsimp [cs] <;> finiteness) (by
        intro h x
        have hsq := real_three_squares_aux (norm_nonneg (H (x + h) - H x))
          (mul_nonneg hA (norm_nonneg (d (x + h) - d x)))
          (mul_nonneg hB (norm_nonneg (f (x + h) - f x)))
          (mul_nonneg hB (norm_nonneg (g (x + h) - g x))) (by
            calc
              _ ≤ _ := hpoint h x
              _ = _ := by ring)
        have he := ENNReal.ofReal_le_ofReal hsq
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          ofReal_scaled_sq_aux hA, ofReal_scaled_sq_aux hB,
          ofReal_scaled_sq_aux hB] at he
        norm_num only [ENNReal.ofReal_ofNat] at he
        simp only [Fin.sum_univ_three, fs, cs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        exact he.trans_eq (by ring))
    simpa only [Fin.sum_univ_three, fs, cs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hh
  have hL2 : l2Norm L H ≤ ENNReal.ofReal A * l2Norm L d := by
    apply l2Norm_le_mul_aux L H d hH hd
    intro x
    have hh := enorm_nonlin_sub_aux hp (f x) (g x)
    have hm : max ‖f x‖ₑ ‖g x‖ₑ ≤ ENNReal.ofReal M := by
      rw [hMe]
      exact max_le ((le_iSup (fun y ↦ ‖f y‖ₑ) x).trans (le_add_right le_rfl))
        ((le_iSup (fun y ↦ ‖g y‖ₑ) x).trans (le_add_left le_rfl))
    calc
      _ ≤ ENNReal.ofReal p * max ‖f x‖ₑ ‖g x‖ₑ ^ (p - 1) * ‖f x - g x‖ₑ := hh
      _ ≤ ENNReal.ofReal p * ENNReal.ofReal M ^ (p - 1) * ‖d x‖ₑ :=
        mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hm (by linarith))) le_rfl
      _ = _ := by rw [ENNReal.ofReal_rpow_of_nonneg hM (by linarith),
        ← ENNReal.ofReal_mul (by linarith : 0 ≤ p)]
  have hSob := sobolev_from_three_aux hL hc₁ hc₂ (hchar L hL) H d f g hH hd hf hg
    hHp hdp hfp hgp (ENNReal.ofReal A) (ENNReal.ofReal B) hL2 hdiff
  have hAe : ENNReal.ofReal A = ENNReal.ofReal p * (supNorm f + supNorm g) ^ (p - 1) := by
    rw [ENNReal.ofReal_mul (by linarith : 0 ≤ p),
      ← ENNReal.ofReal_rpow_of_nonneg hM (by linarith), hMe]
  have hBe : ENNReal.ofReal B = ENNReal.ofReal Q *
      (supNorm f + supNorm g) ^ (p - 2) * supNorm d := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hQ.le,
      ← ENNReal.ofReal_rpow_of_nonneg hM (by linarith), hMe, hDe]
  apply hSob.trans
  rw [hAe, hBe, ENNReal.ofReal_mul hK.le]
  have hpQ : ENNReal.ofReal p ≤ ENNReal.ofReal (p + Q) :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hQ.le)
  have hQp : ENNReal.ofReal Q ≤ ENNReal.ofReal (p + Q) :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by linarith))
  calc
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (p + Q) * (supNorm f + supNorm g) ^ (p - 1) *
          sobolevNorm L sigma d + ENNReal.ofReal (p + Q) * (supNorm f + supNorm g) ^ (p - 2) *
          supNorm d * (sobolevNorm L sigma f + sobolevNorm L sigma g)) := by
      gcongr
    _ = _ := by ring

end InfiniteVolume.Periodic

end
