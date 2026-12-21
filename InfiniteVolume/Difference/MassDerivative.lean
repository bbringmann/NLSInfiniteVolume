module

public import InfiniteVolume.LittlewoodPaley.Weighted
public import InfiniteVolume.NLS.Nonlinearity
public import InfiniteVolume.NLS.WeakTime

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Derivative of the frequency-truncated weighted mass

Finiteness, a real integral representation, differentiation under the integral, and
integration by parts for continuous periodic distributional solutions.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace InfiniteVolume

private theorem sigma_pos (R x : ℝ) : 0 < sigmaWeight R x := Real.exp_pos _

private theorem sigma_continuous (R : ℝ) : Continuous (sigmaWeight R) := by
  unfold sigmaWeight jp
  fun_prop

private theorem sigma_hasDerivAt (R x : ℝ) :
    HasDerivAt (sigmaWeight R) (deriv (sigmaWeight R) x) x := by
  apply DifferentiableAt.hasDerivAt
  unfold sigmaWeight jp
  fun_prop (disch := positivity)

private theorem exp_neg_jp_le (y : ℝ) : Real.exp (-jp y) ≤ Real.exp (-|y|) := by
  apply Real.exp_le_exp.mpr
  have hsq : jp y ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hnonneg : 0 ≤ jp y := Real.sqrt_nonneg _
  nlinarith only [hsq, hnonneg, sq_abs y, abs_nonneg y]

private theorem sigma_integrable (R : ℝ) (hR : 0 < R) : Integrable (sigmaWeight R) := by
  let g := fun x : ℝ ↦ Real.exp (-|x| / R)
  have hi : IntegrableOn g (Set.Iic 0) := by
    apply (integrableOn_exp_mul_Iic (inv_pos.mpr hR) 0).congr_fun _ measurableSet_Iic
    intro x hx
    dsimp [g]
    rw [abs_of_nonpos hx]
    congr 1
    ring
  have ho : IntegrableOn g (Set.Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr hR)) 0).congr_fun _
      measurableSet_Ioi
    intro x hx
    dsimp [g]
    rw [abs_of_pos hx]
    congr 1
    ring
  have hg : Integrable g := by
    simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hi.union ho
  apply hg.mono' (sigma_continuous R).aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (sigma_pos R x).le]
    change Real.exp (-jp (x / R)) ≤ Real.exp (-|x| / R)
    simpa only [abs_div, abs_of_pos hR, neg_div] using exp_neg_jp_le (x / R)

private theorem kernel_integrable (k : ℕ) (R : ℝ) (hR : 0 < R) :
    Integrable (lpKernelD k R) := by
  change Integrable (fun x : ℝ ↦ (R : ℂ) ^ (k + 1) * lpKernelDeriv k (R * x))
  exact ((lpKernelDeriv k).integrable.comp_mul_left' hR.ne').const_mul _

private theorem norm_lowPassD_le (k : ℕ) (R : ℝ) (hR : 0 < R) (f : ℝ → ℂ)
    (B : ℝ) (hf : ∀ y, ‖f y‖ ≤ B) (x : ℝ) :
    ‖lowPassD k R f x‖ ≤ (∫ z, ‖lpKernelD k R z‖) * B := by
  have hi := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable
    (kernel_integrable k R hR).norm
  have hbound := norm_integral_le_of_norm_le (f := fun y ↦ lpKernelD k R (x - y) * f y)
    (hi.mul_const B)
    (Eventually.of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf y) (norm_nonneg _))
  change ‖∫ y, lpKernelD k R (x - y) * f y‖ ≤ _
  refine hbound.trans_eq ?_
  rw [integral_mul_const]
  congr 1
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.ofInvolutive (fun y : ℝ ↦ x - y)
    (by intro y; dsimp; ring) (by fun_prop)
  exact (volume.measurePreserving_sub_left x).integral_comp e.measurableEmbedding
    (fun z : ℝ ↦ ‖lpKernelD k R z‖)

private theorem lowPassD_zero_fun (R : ℝ) (f : ℝ → ℂ) : lowPassD 0 R f = lowPass R f :=
  funext (lowPassD_zero R f)

private theorem weightedL1_lt_top_of_bound (f : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ B) : weightedL1 2 f < ⊤ := by
  obtain ⟨C, _, hC⟩ := weightedL1_le_of_norm_le_log 2 0 le_rfl le_rfl
  exact (hC 10 le_rfl B hB f (by simpa only [Real.rpow_zero, mul_one] using hf)).trans_lt
    ENNReal.ofReal_lt_top

private theorem lowPassD_continuous_of_bound (k : ℕ) (R : ℝ) (hR : 0 < R)
    (f : ℝ → ℂ) (hf : Continuous f) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B) :
    Continuous (lowPassD k R f) :=
  continuous_lowPassD k R hR 2 f hf.aestronglyMeasurable (weightedL1_lt_top_of_bound f B hB hb)

private theorem mass_integrable_of_bound (R : ℝ) (hR : 0 < R) (f : ℝ → ℂ)
    (hf : Continuous f) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B) :
    Integrable (fun x ↦ ‖lowPass R f x‖ ^ 2 * sigmaWeight R x) := by
  have hc : Continuous (lowPass R f) := by
    have heq : lowPassD 0 R f = lowPass R f := funext (lowPassD_zero R f)
    rw [← heq]
    exact lowPassD_continuous_of_bound 0 R hR f hf B hB hb
  apply ((sigma_integrable R hR).const_mul (((∫ z, ‖lpKernelD 0 R z‖) * B) ^ 2)).mono'
    ((hc.norm.pow 2).mul (sigma_continuous R)).aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by
    change ‖‖lowPass R f x‖ ^ 2 * sigmaWeight R x‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sigma_pos R x).le)]
    apply mul_le_mul_of_nonneg_right _ (sigma_pos R x).le
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      rw [← lowPassD_zero R f x]
      exact norm_lowPassD_le 0 R hR f B hb x) 2

private theorem mass_eq_ofReal_integral (R : ℝ) (hR : 0 < R) (f : ℝ → ℂ)
    (hf : Continuous f) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B) :
    weightedMass R f = ENNReal.ofReal (∫ x, ‖lowPass R f x‖ ^ 2 * sigmaWeight R x) := by
  rw [ofReal_integral_eq_lintegral_ofReal (mass_integrable_of_bound R hR f hf B hB hb)
    (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (sigma_pos R x).le)]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem solution_slab_bound (p L : ℝ) (hL : 0 < L) (u : C(ℝ × ℝ, ℂ))
    (φ : C(ℝ, ℂ)) (hs : IsPeriodicNLSSolution p L φ u) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ, ‖u (t, x)‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound_of_periodic u (2 * Real.pi * L) (by positivity) hs.1 T
  exact ⟨max B 0, le_max_right _ _, fun t ht x ↦ (hB t ht x).trans (le_max_left _ _)⟩

private theorem difference_slab_bound (p L : ℝ) (hL : 0 < L)
    (uL uM : C(ℝ × ℝ, ℂ)) (φL φM : C(ℝ, ℂ))
    (hsL : IsPeriodicNLSSolution p L φL uL) (hsM : IsPeriodicNLSSolution p (L / 2) φM uM)
    (T : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ,
      ‖uL (t, x) - uM (t, x)‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := solution_slab_bound p L hL uL φL hsL T
  obtain ⟨D, hD0, hD⟩ := solution_slab_bound p (L / 2) (by positivity) uM φM hsM T
  exact ⟨B + D, add_nonneg hB0 hD0, fun t ht x ↦
    (norm_sub_le _ _).trans (add_le_add (hB t ht x) (hD t ht x))⟩

/-- The frequency-truncated weighted mass of a periodic solution difference is finite. -/
theorem weightedMass_lt_top_of_periodic (p : ℝ) (L : ℝ) (hL : 0 < L) (R : ℝ) (hR : 0 < R)
    (uL uM : C(ℝ × ℝ, ℂ)) (φL φM : C(ℝ, ℂ)) (hsL : IsPeriodicNLSSolution p L φL uL)
    (hsM : IsPeriodicNLSSolution p (L / 2) φM uM) (t : ℝ) :
    weightedMass R (fun y ↦ uL (t, y) - uM (t, y)) < ⊤ := by
  obtain ⟨B, hB0, hB⟩ := difference_slab_bound p L hL uL uM φL φM hsL hsM |t|
  rw [mass_eq_ofReal_integral R hR (fun y ↦ uL (t, y) - uM (t, y))
    ((uL.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (uM.continuous.comp (continuous_const.prodMk continuous_id))) B hB0
    (hB t ⟨neg_abs_le t, le_abs_self t⟩)]
  exact ENNReal.ofReal_lt_top

private theorem sigma_deriv_continuous (R : ℝ) : Continuous (deriv (sigmaWeight R)) := by
  have hc : ContDiff ℝ 1 (sigmaWeight R) := by
    unfold sigmaWeight jp
    have hq : ContDiff ℝ 1 (fun x : ℝ ↦ 1 + (x / R) ^ 2) := by fun_prop
    exact ((hq.sqrt (fun x ↦ ne_of_gt (by positivity))).neg).exp
  exact hc.continuous_deriv_one

private theorem real_inner_complex (z w : ℂ) :
    inner ℝ z w = (starRingEnd ℂ z * w).re := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply']
  rfl

private theorem abs_conj_mul_re_le (z w : ℂ) :
    |(starRingEnd ℂ z * w).re| ≤ ‖z‖ * ‖w‖ := by
  simpa only [norm_mul, Complex.norm_conj] using Complex.abs_re_le_norm (starRingEnd ℂ z * w)

private theorem abs_conj_mul_im_le (z w : ℂ) :
    |(starRingEnd ℂ z * w).im| ≤ ‖z‖ * ‖w‖ := by
  simpa only [norm_mul, Complex.norm_conj] using Complex.abs_im_le_norm (starRingEnd ℂ z * w)

private theorem integrable_mul_sigma (R : ℝ) (hR : 0 < R) (a : ℝ → ℝ)
    (ha : Continuous a) (B : ℝ) (hb : ∀ x, |a x| ≤ B) :
    Integrable (fun x ↦ a x * sigmaWeight R x) :=
  (sigma_integrable R hR).bdd_mul ha.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ hb x)

private theorem integrable_mul_sigma_deriv (R : ℝ) (hR : 0 < R) (a : ℝ → ℝ)
    (ha : Continuous a) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, |a x| ≤ B) :
    Integrable (fun x ↦ a x * deriv (sigmaWeight R) x) := by
  apply ((sigma_integrable R hR).const_mul (B * R⁻¹)).mono'
    (ha.mul (sigma_deriv_continuous R)).aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by
    change |a x * deriv (sigmaWeight R) x| ≤ _
    rw [abs_mul]
    calc
      _ ≤ B * (R⁻¹ * sigmaWeight R x) := mul_le_mul (hb x)
        (abs_deriv_sigmaWeight_le R hR x) (abs_nonneg _) hB
      _ = _ := by ring

private theorem current_hasDerivAt (f f₁ f₂ : ℝ → ℂ) (x : ℝ)
    (hf : HasDerivAt f (f₁ x) x) (hf₁ : HasDerivAt f₁ (f₂ x) x) :
    HasDerivAt (fun y ↦ (starRingEnd ℂ (f y) * f₁ y).im)
      (starRingEnd ℂ (f x) * f₂ x).im x := by
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf.star.mul hf₁)
  convert hd using 1
  · funext y
    rfl
  · change (starRingEnd ℂ (f x) * f₂ x).im =
      (starRingEnd ℂ (f₁ x) * f₁ x + starRingEnd ℂ (f x) * f₂ x).im
    simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

private theorem integral_current_deriv (R : ℝ) (hR : 0 < R) (f f₁ f₂ : ℝ → ℂ)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : Continuous f₂) (B₀ B₁ B₂ : ℝ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (_hB₂ : 0 ≤ B₂)
    (hb₀ : ∀ x, ‖f x‖ ≤ B₀) (hb₁ : ∀ x, ‖f₁ x‖ ≤ B₁) (hb₂ : ∀ x, ‖f₂ x‖ ≤ B₂) :
    (∫ x, (starRingEnd ℂ (f x) * f₂ x).im * sigmaWeight R x) =
      -(∫ x, (starRingEnd ℂ (f x) * f₁ x).im * deriv (sigmaWeight R) x) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  have hf₁c : Continuous f₁ := continuous_iff_continuousAt.mpr fun x ↦ (hf₁ x).continuousAt
  have hc₁ : Continuous (fun x ↦ (starRingEnd ℂ (f x) * f₁ x).im) := by fun_prop
  have hc₂ : Continuous (fun x ↦ (starRingEnd ℂ (f x) * f₂ x).im) := by fun_prop
  have hb₁' (x : ℝ) : |(starRingEnd ℂ (f x) * f₁ x).im| ≤ B₀ * B₁ :=
    (abs_conj_mul_im_le _ _).trans (mul_le_mul (hb₀ x) (hb₁ x) (norm_nonneg _) hB₀)
  have hb₂' (x : ℝ) : |(starRingEnd ℂ (f x) * f₂ x).im| ≤ B₀ * B₂ :=
    (abs_conj_mul_im_le _ _).trans (mul_le_mul (hb₀ x) (hb₂ x) (norm_nonneg _) hB₀)
  have hi₁ := integrable_mul_sigma_deriv R hR _ hc₁ (B₀ * B₁)
    (mul_nonneg hB₀ hB₁) hb₁'
  have hi₂ := integrable_mul_sigma R hR _ hc₂ _ hb₂'
  have hi₀ := integrable_mul_sigma R hR _ hc₁ _ hb₁'
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x ↦ (starRingEnd ℂ (f x) * f₁ x).im) (v := sigmaWeight R)
    (fun x _ ↦ current_hasDerivAt f f₁ f₂ x (hf x) (hf₁ x))
    (fun x _ ↦ sigma_hasDerivAt R x) hi₁ hi₂ hi₀
  linarith only [hi]

private theorem normsq_sigma_integrable (R : ℝ) (hR : 0 < R) (f : ℝ → ℂ)
    (hf : Continuous f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
    Integrable (fun x ↦ ‖f x‖ ^ 2 * sigmaWeight R x) := by
  apply ((sigma_integrable R hR).const_mul (B ^ 2)).mono'
    ((hf.norm.pow 2).mul (sigma_continuous R)).aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by
    change ‖‖f x‖ ^ 2 * sigmaWeight R x‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sigma_pos R x).le)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
      (sigma_pos R x).le

private theorem weighted_normsq_hasDerivAt (R : ℝ) (hR : 0 < R)
    (f g : ℝ → ℝ → ℂ) (t : ℝ) (hf : ∀ s, Continuous (f s)) (hg : Continuous (g t))
    (hd : ∀ s x, HasDerivAt (fun τ ↦ f τ x) (g s x) s)
    (B D : ℝ) (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (hb : ∀ s ∈ Set.Ioo (t - 1) (t + 1), ∀ x, ‖f s x‖ ≤ B)
    (hdb : ∀ s ∈ Set.Ioo (t - 1) (t + 1), ∀ x, ‖g s x‖ ≤ D) :
    HasDerivAt (fun s ↦ ∫ x, ‖f s x‖ ^ 2 * sigmaWeight R x)
      (∫ x, 2 * (starRingEnd ℂ (f t x) * g t x).re * sigmaWeight R x) t := by
  have ht : t ∈ Set.Ioo (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hc : Continuous (fun x ↦ 2 * (starRingEnd ℂ (f t x) * g t x).re * sigmaWeight R x) := by
    have hft := hf t
    have hs := sigma_continuous R
    fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x ↦ ‖f s x‖ ^ 2 * sigmaWeight R x)
    (F' := fun s x ↦ 2 * (starRingEnd ℂ (f s x) * g s x).re * sigmaWeight R x)
    (isOpen_Ioo.mem_nhds ht)
    (Eventually.of_forall fun s ↦ (((hf s).norm.pow 2).mul
      (sigma_continuous R)).aestronglyMeasurable)
    (normsq_sigma_integrable R hR _ (hf t) B (hb t ht)) hc.aestronglyMeasurable
    (bound := fun x ↦ (2 * B * D) * sigmaWeight R x) ?_
    ((sigma_integrable R hR).const_mul _) ?_).2
  · exact Eventually.of_forall fun x s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (sigma_pos R x), abs_of_pos (by norm_num :
        (0 : ℝ) < 2)]
      have hbd := (abs_conj_mul_re_le (f s x) (g s x)).trans
        (mul_le_mul (hb s hs x) (hdb s hs x) (norm_nonneg _) hB)
      nlinarith only [hbd, (sigma_pos R x).le]
  · exact Eventually.of_forall fun x s _ ↦ by
      convert (hd s x).norm_sq.mul_const (sigmaWeight R x) using 1
      rw [real_inner_complex]

private theorem kernel_mul_integrable (k : ℕ) (R : ℝ) (hR : 0 < R)
    (f : ℝ → ℂ) (hf : Continuous f) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) (x : ℝ) :
    Integrable (fun y ↦ lpKernelD k R (x - y) * f y) :=
  ((volume.measurePreserving_sub_left x).integrable_comp_of_integrable (kernel_integrable k R hR))
    |>.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hb)

private theorem lowPassD_sub_of_bound (k : ℕ) (R : ℝ) (hR : 0 < R)
    (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) (B D : ℝ)
    (hb : ∀ x, ‖f x‖ ≤ B) (hd : ∀ x, ‖g x‖ ≤ D) (x : ℝ) :
    lowPassD k R (fun y ↦ f y - g y) x = lowPassD k R f x - lowPassD k R g x := by
  unfold lowPassD
  simp_rw [mul_sub]
  exact integral_sub (kernel_mul_integrable k R hR f hf B hb x)
    (kernel_mul_integrable k R hR g hg D hd x)

private theorem lowPass_sub_of_bound (R : ℝ) (hR : 0 < R)
    (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) (B D : ℝ)
    (hb : ∀ x, ‖f x‖ ≤ B) (hd : ∀ x, ‖g x‖ ≤ D) (x : ℝ) :
    lowPass R (fun y ↦ f y - g y) x = lowPass R f x - lowPass R g x := by
  simpa only [lowPassD_zero] using lowPassD_sub_of_bound 0 R hR f g hf hg B D hb hd x

private theorem norm_nonlin_le (p : ℝ) (hp : 1 ≤ p) (z : ℂ) (B : ℝ) (hz : ‖z‖ ≤ B) :
    ‖nlsNonlin p z‖ ≤ B ^ p := by
  rw [norm_nlsNonlin p hp]
  exact Real.rpow_le_rpow (norm_nonneg z) hz (zero_le_one.trans hp)

private theorem slice_continuous (u : C(ℝ × ℝ, ℂ)) (t : ℝ) :
    Continuous (fun x ↦ u (t, x)) :=
  u.continuous.comp (continuous_const.prodMk continuous_id)

private theorem pair_slab_bound (p L : ℝ) (hL : 0 < L)
    (uL uM : C(ℝ × ℝ, ℂ)) (φL φM : C(ℝ, ℂ))
    (hsL : IsPeriodicNLSSolution p L φL uL) (hsM : IsPeriodicNLSSolution p (L / 2) φM uM)
    (T : ℝ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ,
      ‖uL (t, x)‖ ≤ B ∧ ‖uM (t, x)‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := solution_slab_bound p L hL uL φL hsL T
  obtain ⟨D, hD0, hD⟩ := solution_slab_bound p (L / 2) (by positivity) uM φM hsM T
  refine ⟨max (B + D) 1, le_max_right _ _, fun t ht x ↦ ⟨?_, ?_⟩⟩
  · exact (hB t ht x).trans ((le_add_of_nonneg_right hD0).trans (le_max_left _ _))
  · exact (hD t ht x).trans ((le_add_of_nonneg_left hB0).trans (le_max_left _ _))

private theorem lowPass_difference_hasDerivAt (p : ℝ) (hp : 1 ≤ p) (L : ℝ) (hL : 0 < L)
    (R : ℝ) (hR : 0 < R) (uL uM : C(ℝ × ℝ, ℂ)) (φL φM : C(ℝ, ℂ))
    (hsL : IsPeriodicNLSSolution p L φL uL) (hsM : IsPeriodicNLSSolution p (L / 2) φM uM)
    (t x : ℝ) :
    HasDerivAt (fun s ↦ lowPass R (fun y ↦ uL (s, y) - uM (s, y)) x)
      (Complex.I * lowPassD 2 R (fun y ↦ uL (t, y) - uM (t, y)) x -
        Complex.I * lowPass R (fun y ↦ nlsNonlin p (uL (t, y)) -
          nlsNonlin p (uM (t, y))) x) t := by
  have hbL : ∀ T : ℝ, ∃ B : ℝ, ∀ s ∈ Set.Icc (-T) T, ∀ y : ℝ, ‖uL (s, y)‖ ≤ B :=
    fun T ↦ let ⟨B, _, hB⟩ := solution_slab_bound p L hL uL φL hsL T; ⟨B, hB⟩
  have hbM : ∀ T : ℝ, ∃ B : ℝ, ∀ s ∈ Set.Icc (-T) T, ∀ y : ℝ, ‖uM (s, y)‖ ≤ B :=
    fun T ↦ let ⟨B, _, hB⟩ := solution_slab_bound p (L / 2) (by positivity) uM φM hsM T; ⟨B, hB⟩
  have hd := (hasDerivAt_lowPass_of_solution p hp uL hsL.2.2 hbL R hR x t).sub
    (hasDerivAt_lowPass_of_solution p hp uM hsM.2.2 hbM R hR x t)
  have hsub (s : ℝ) : lowPass R (fun y ↦ uL (s, y) - uM (s, y)) x =
      lowPass R (fun y ↦ uL (s, y)) x - lowPass R (fun y ↦ uM (s, y)) x := by
    obtain ⟨B, _, hB⟩ := pair_slab_bound p L hL uL uM φL φM hsL hsM |s|
    exact lowPass_sub_of_bound R hR _ _ (slice_continuous uL s) (slice_continuous uM s)
      B B (fun y ↦ (hB s ⟨neg_abs_le s, le_abs_self s⟩ y).1)
      (fun y ↦ (hB s ⟨neg_abs_le s, le_abs_self s⟩ y).2) x
  have heq : (fun s ↦ lowPass R (fun y ↦ uL (s, y) - uM (s, y)) x) =
      fun s ↦ lowPass R (fun y ↦ uL (s, y)) x - lowPass R (fun y ↦ uM (s, y)) x := funext hsub
  rw [heq]
  obtain ⟨B, _, hB⟩ := pair_slab_bound p L hL uL uM φL φM hsL hsM |t|
  have ht : t ∈ Set.Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
  have hL := fun y ↦ (hB t ht y).1
  have hM := fun y ↦ (hB t ht y).2
  have heq₂ := lowPassD_sub_of_bound 2 R hR _ _ (slice_continuous uL t)
    (slice_continuous uM t) B B hL hM x
  have heqN := lowPass_sub_of_bound R hR
    (fun y ↦ nlsNonlin p (uL (t, y))) (fun y ↦ nlsNonlin p (uM (t, y)))
    ((continuous_nlsNonlin p hp).comp (slice_continuous uL t))
    ((continuous_nlsNonlin p hp).comp (slice_continuous uM t)) (B ^ p) (B ^ p)
    (fun y ↦ norm_nonlin_le p hp _ B (hL y)) (fun y ↦ norm_nonlin_le p hp _ B (hM y)) x
  rw [heq₂, heqN]
  convert hd using 1
  ring

private theorem mass_derivative_scalar (a c b : ℂ) (σ : ℝ) :
    2 * (starRingEnd ℂ a * (Complex.I * c - Complex.I * b)).re * σ =
      -2 * ((starRingEnd ℂ a * c).im * σ) + 2 * ((starRingEnd ℂ a * b).im * σ) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

/-- The derivative identity for the frequency-truncated weighted mass. -/
theorem hasDerivAt_weightedMass (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) (R : ℝ) (hR : 0 < R)
    (uL uM : C(ℝ × ℝ, ℂ)) (φL φM : C(ℝ, ℂ)) (hsL : IsPeriodicNLSSolution p L φL uL)
    (hsM : IsPeriodicNLSSolution p (L / 2) φM uM) (t : ℝ) :
    HasDerivAt (fun s ↦ (weightedMass R (fun y ↦ uL (s, y) - uM (s, y))).toReal)
      ((2 * ∫ x, (starRingEnd ℂ (lowPass R (fun y ↦ uL (t, y) - uM (t, y)) x) *
            lowPassD 1 R (fun y ↦ uL (t, y) - uM (t, y)) x).im * deriv (sigmaWeight R) x) +
        2 * ∫ x, (starRingEnd ℂ (lowPass R (fun y ↦ uL (t, y) - uM (t, y)) x) *
            lowPass R (fun y ↦ nlsQplus p (uL (t, y)) (uM (t, y)) * (uL (t, y) - uM (t, y)) +
              nlsQminus p (uL (t, y)) (uM (t, y)) * starRingEnd ℂ (uL (t, y) - uM (t, y))) x).im *
            sigmaWeight R x) t := by
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp
  let w := fun s y ↦ uL (s, y) - uM (s, y)
  let n := fun s y ↦ nlsNonlin p (uL (s, y)) - nlsNonlin p (uM (s, y))
  let f := fun s ↦ lowPass R (w s)
  let f₁ := fun s ↦ lowPassD 1 R (w s)
  let f₂ := fun s ↦ lowPassD 2 R (w s)
  let b := fun s ↦ lowPass R (n s)
  let g := fun s x ↦ Complex.I * f₂ s x - Complex.I * b s x
  have hwc (s : ℝ) : Continuous (w s) := (slice_continuous uL s).sub (slice_continuous uM s)
  have hnc (s : ℝ) : Continuous (n s) :=
    ((continuous_nlsNonlin p hp1).comp (slice_continuous uL s)).sub
      ((continuous_nlsNonlin p hp1).comp (slice_continuous uM s))
  have hwb (s : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖w s x‖ ≤ B := by
    obtain ⟨B, hB0, hB⟩ := difference_slab_bound p L hL uL uM φL φM hsL hsM |s|
    exact ⟨B, hB0, hB s ⟨neg_abs_le s, le_abs_self s⟩⟩
  have hnb (s : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖n s x‖ ≤ B := by
    obtain ⟨B, hB0, hB⟩ := pair_slab_bound p L hL uL uM φL φM hsL hsM |s|
    refine ⟨2 * B ^ p, mul_nonneg (by norm_num) (Real.rpow_nonneg
      (zero_le_one.trans hB0) _), fun x ↦ ?_⟩
    have h := hB s ⟨neg_abs_le s, le_abs_self s⟩ x
    exact (norm_sub_le _ _).trans (by
      nlinarith only [norm_nonlin_le p hp1 _ B h.1, norm_nonlin_le p hp1 _ B h.2])
  have hsp (k : ℕ) (s x : ℝ) :
      HasDerivAt (lowPassD k R (w s)) (lowPassD (k + 1) R (w s) x) x := by
    obtain ⟨B, hB0, hB⟩ := hwb s
    exact hasDerivAt_lowPassD k R hR 2 (w s) (hwc s).aestronglyMeasurable
      (weightedL1_lt_top_of_bound (w s) B hB0 hB) x
  have hfc (s : ℝ) : Continuous (f s) := by
    have hc := continuous_iff_continuousAt.mpr fun x ↦ (hsp 0 s x).continuousAt
    simpa only [lowPassD_zero_fun] using hc
  have hf₂c (s : ℝ) : Continuous (f₂ s) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hsp 2 s x).continuousAt
  have hbc (s : ℝ) : Continuous (b s) := by
    obtain ⟨B, hB0, hB⟩ := hnb s
    have hc := lowPassD_continuous_of_bound 0 R hR (n s) (hnc s) B hB0 hB
    simpa only [lowPassD_zero_fun] using hc
  have hgc : Continuous (g t) :=
    (continuous_const.mul (hf₂c t)).sub (continuous_const.mul (hbc t))
  have hdt (s x : ℝ) : HasDerivAt (fun τ ↦ f τ x) (g s x) s :=
    lowPass_difference_hasDerivAt p hp1 L hL R hR uL uM φL φM hsL hsM s x
  have hrep (s : ℝ) : (weightedMass R (w s)).toReal =
      ∫ x, ‖f s x‖ ^ 2 * sigmaWeight R x := by
    obtain ⟨B, hB0, hB⟩ := hwb s
    rw [mass_eq_ofReal_integral R hR (w s) (hwc s) B hB0 hB,
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦
        mul_nonneg (sq_nonneg _) (sigma_pos R x).le)]
  let T := |t| + 2
  obtain ⟨B, hB1, hB⟩ := pair_slab_bound p L hL uL uM φL φM hsL hsM T
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hτ (s : ℝ) (hs : s ∈ Set.Ioo (t - 1) (t + 1)) : s ∈ Set.Icc (-T) T := by
    constructor <;> dsimp [T] <;> linarith only [hs.1, hs.2, neg_abs_le t, le_abs_self t]
  have hwt (s : ℝ) (hs : s ∈ Set.Icc (-T) T) (x : ℝ) : ‖w s x‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by linarith only [(hB s hs x).1, (hB s hs x).2])
  have hnt (s : ℝ) (hs : s ∈ Set.Icc (-T) T) (x : ℝ) : ‖n s x‖ ≤ 2 * B ^ p :=
    (norm_sub_le _ _).trans (by
      linarith only [norm_nonlin_le p hp1 _ B (hB s hs x).1,
        norm_nonlin_le p hp1 _ B (hB s hs x).2])
  let K := fun k ↦ ∫ z, ‖lpKernelD k R z‖
  have hK (k : ℕ) : 0 ≤ K k := integral_nonneg fun z ↦ norm_nonneg _
  have hfbound (k : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (-T) T) (x : ℝ) :
      ‖lowPassD k R (w s) x‖ ≤ K k * (2 * B) := norm_lowPassD_le k R hR _ _ (hwt s hs) x
  have hbBound (s : ℝ) (hs : s ∈ Set.Icc (-T) T) (x : ℝ) :
      ‖b s x‖ ≤ K 0 * (2 * B ^ p) := by
    have hh := norm_lowPassD_le 0 R hR (n s) _ (hnt s hs) x
    simpa only [lowPassD_zero] using hh
  have hfBound (s : ℝ) (hs : s ∈ Set.Icc (-T) T) (x : ℝ) :
      ‖f s x‖ ≤ K 0 * (2 * B) := by simpa only [lowPassD_zero] using hfbound 0 s hs x
  have hgBound (s : ℝ) (hs : s ∈ Set.Icc (-T) T) (x : ℝ) :
      ‖g s x‖ ≤ K 2 * (2 * B) + K 0 * (2 * B ^ p) := by
    have hh := norm_sub_le (Complex.I * f₂ s x) (Complex.I * b s x)
    simp only [norm_mul, Complex.norm_I, one_mul] at hh
    exact hh.trans (add_le_add (hfbound 2 s hs x) (hbBound s hs x))
  have hd := weighted_normsq_hasDerivAt R hR f g t hfc hgc hdt
    (K 0 * (2 * B)) (K 2 * (2 * B) + K 0 * (2 * B ^ p)) (by positivity) (by positivity)
    (fun s hs ↦ hfBound s (hτ s hs)) (fun s hs ↦ hgBound s (hτ s hs))
  have htt : t ∈ Set.Icc (-T) T := hτ t ⟨by linarith, by linarith⟩
  have hibp := integral_current_deriv R hR (f t) (f₁ t) (f₂ t)
    (fun x ↦ by simpa only [lowPassD_zero_fun] using hsp 0 t x)
    (fun x ↦ hsp 1 t x) (hf₂c t) (K 0 * (2 * B)) (K 1 * (2 * B)) (K 2 * (2 * B))
    (by positivity) (by positivity) (by positivity) (hfBound t htt) (hfbound 1 t htt)
    (hfbound 2 t htt)
  have hic : Continuous (fun x ↦ (starRingEnd ℂ (f t x) * f₂ t x).im) := by
    have h1 := hfc t
    have h2 := hf₂c t
    fun_prop
  have hin : Continuous (fun x ↦ (starRingEnd ℂ (f t x) * b t x).im) := by
    have h1 := hfc t
    have h2 := hbc t
    fun_prop
  have hiC := integrable_mul_sigma R hR _ hic _ (fun x ↦
    (abs_conj_mul_im_le _ _).trans (mul_le_mul (hfBound t htt x) (hfbound 2 t htt x)
      (norm_nonneg _) (by positivity)))
  have hiN := integrable_mul_sigma R hR _ hin _ (fun x ↦
    (abs_conj_mul_im_le _ _).trans (mul_le_mul (hfBound t htt x) (hbBound t htt x)
      (norm_nonneg _) (by positivity)))
  have hder : (∫ x, 2 * (starRingEnd ℂ (f t x) * g t x).re * sigmaWeight R x) =
      2 * (∫ x, (starRingEnd ℂ (f t x) * f₁ t x).im * deriv (sigmaWeight R) x) +
        2 * (∫ x, (starRingEnd ℂ (f t x) * b t x).im * sigmaWeight R x) := by
    dsimp only [g]
    simp_rw [mass_derivative_scalar]
    rw [integral_add (hiC.const_mul (-2)) (hiN.const_mul 2), integral_const_mul,
      integral_const_mul, hibp]
    ring
  rw [hder] at hd
  have hfun : (fun s ↦ (weightedMass R (w s)).toReal) =
      fun s ↦ ∫ x, ‖f s x‖ ^ 2 * sigmaWeight R x := funext hrep
  rw [← hfun] at hd
  simpa only [w, f, f₁, b, n, nlsNonlin_sub_eq p hp] using hd

end InfiniteVolume
