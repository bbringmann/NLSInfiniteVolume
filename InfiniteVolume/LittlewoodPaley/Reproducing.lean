module

public import InfiniteVolume.LittlewoodPaley.Derivatives

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Reproducing and weighted estimates for Littlewood–Paley projections

The reproducing identities and weighted kernel bounds used in Sections 4–6.
-/

public section

open MeasureTheory
open Filter
open Topology
open scoped ComplexConjugate Convolution ENNReal FourierTransform SchwartzMap

namespace InfiniteVolume

private theorem lpKernelOne_conj (x : ℝ) : starRingEnd ℂ (lpKernelOne x) = lpKernelOne x := by
  have hbump (ξ : ℝ) : lpBumpSchwartz ξ = (lpBump (2 * Real.pi * ξ) : ℂ) := rfl
  have hrep : lpKernelOne x =
      ∫ ξ : ℝ, Complex.exp (Complex.I * (2 * Real.pi * ξ * x)) *
        (lpBump (2 * Real.pi * ξ) : ℂ) := by
    change 𝓕⁻ lpBumpSchwartz x = _
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards with ξ
    rw [smul_eq_mul, hbump]
    congr 1
    simp only [Real.inner_apply]
    push_cast
    ring_nf
  rw [hrep]
  have hfreq (ξ : ℝ) :
      starRingEnd ℂ (Complex.I * (2 * Real.pi * ξ * x)) =
        -(Complex.I * (2 * Real.pi * ξ * x)) := by
    rw [starRingEnd_apply]
    simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    rw [map_ofNat]
    ring
  have hexp (z : ℂ) :
      starRingEnd ℂ (Complex.exp z) = Complex.exp (starRingEnd ℂ z) := by
    change star (Complex.exp z) = Complex.exp (star z)
    simpa only [Complex.star_def] using (Complex.exp_conj z).symm
  calc
    starRingEnd ℂ
        (∫ ξ : ℝ, Complex.exp (Complex.I * (2 * Real.pi * ξ * x)) *
          (lpBump (2 * Real.pi * ξ) : ℂ)) =
        ∫ ξ : ℝ, starRingEnd ℂ
          (Complex.exp (Complex.I * (2 * Real.pi * ξ * x)) *
            (lpBump (2 * Real.pi * ξ) : ℂ)) := by rw [← integral_conj]
    _ = ∫ ξ : ℝ, Complex.exp (-(Complex.I * (2 * Real.pi * ξ * x))) *
          (lpBump (-(2 * Real.pi * ξ)) : ℂ) := by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [map_mul, hexp, hfreq]
      have hb : starRingEnd ℂ (lpBump (2 * Real.pi * ξ) : ℂ) =
          (lpBump (2 * Real.pi * ξ) : ℂ) := by simp
      rw [hb, lpBump_neg]
    _ = ∫ ξ : ℝ, Complex.exp (Complex.I * (2 * Real.pi * ξ * x)) *
          (lpBump (2 * Real.pi * ξ) : ℂ) := by
      rw [← integral_neg_eq_self (f := fun ξ : ℝ =>
        Complex.exp (Complex.I * (2 * Real.pi * ξ * x)) *
          (lpBump (2 * Real.pi * ξ) : ℂ))]
      apply integral_congr_ae
      filter_upwards with ξ
      congr 1 <;> push_cast <;> ring_nf

private theorem lpKernel_conj (N x : ℝ) :
    starRingEnd ℂ (lpKernel N x) = lpKernel N x := by
  rw [lpKernel, map_mul, Complex.conj_ofReal, lpKernelOne_conj]

theorem lowPass_conj (N : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    lowPass N (fun y ↦ starRingEnd ℂ (f y)) x = starRingEnd ℂ (lowPass N f x) := by
  unfold lowPass
  rw [← integral_conj]
  congr 1
  funext y
  rw [map_mul, lpKernel_conj]

theorem lowPass_comp_add (N a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    lowPass N (fun y ↦ f (y + a)) x = lowPass N f (x + a) := by
  unfold lowPass
  let g : ℝ → ℂ := fun z => lpKernel N (x + a - z) * f z
  calc
    (∫ y : ℝ, lpKernel N (x - y) * f (y + a)) = ∫ y : ℝ, g (a + y) := by
      congr 1
      funext y
      simp [g]
      congr 1 <;> ring_nf
    _ = ∫ z : ℝ, g z := by
      calc
        (∫ y : ℝ, g (a + y)) = ∫ y : ℝ, g (y - -a) := by
          congr 1
          funext y
          ring_nf
        _ = ∫ z : ℝ, g z := integral_sub_right_eq_self (f := g) (-a)
    _ = lowPass N f (x + a) := by rfl

private noncomputable def lpKernelSchwartz (N : ℝ) (hN : 0 < N) : 𝓢(ℝ, ℂ) :=
  let s : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight N
  (N : ℂ) • SchwartzMap.compCLM ℂ s.hasTemperateGrowth (by
    let M := max 1 N⁻¹
    refine ⟨1, M, ?_⟩
    intro x
    have hs : ‖s x‖ = N * |x| := by
      simp [s, ContinuousLinearMap.smulRight_apply, Real.norm_eq_abs, abs_of_pos hN,
        mul_comm]
    have hx : ‖x‖ = N⁻¹ * ‖s x‖ := by
      calc
        ‖x‖ = |x| := Real.norm_eq_abs x
        _ = N⁻¹ * ‖s x‖ := by rw [hs]; field_simp [hN.ne']
    calc
      ‖x‖ = N⁻¹ * ‖s x‖ := hx
      _ ≤ M * ‖s x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ ≤ M * (1 + ‖s x‖) ^ 1 := by
        rw [pow_one]
        gcongr
        linarith [norm_nonneg (s x)])
    lpKernelOne

private lemma lpKernelSchwartz_apply (N : ℝ) (hN : 0 < N) (x : ℝ) :
    lpKernelSchwartz N hN x = lpKernel N x := by
  simp [lpKernelSchwartz, lpKernel, SchwartzMap.compCLM_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm]

private lemma fourier_lpKernelSchwartz (N : ℝ) (hN : 0 < N) (η : ℝ) :
    𝓕 (lpKernelSchwartz N hN) η = (lpBump (2 * Real.pi * η / N) : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  calc
    (∫ z : ℝ,
        Complex.exp (↑(-2 * Real.pi * z * η) * Complex.I) • lpKernelSchwartz N hN z) =
      ∫ z : ℝ, lpKernel N z * Complex.exp (-(Complex.I * (2 * Real.pi * η) * z)) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [lpKernelSchwartz_apply, smul_eq_mul]
        have heq : (↑(-2 * Real.pi * z * η) : ℂ) * Complex.I =
            -(Complex.I * (2 * Real.pi * η) * z) := by
          push_cast
          ring
        rw [heq]
        ring
    _ = (lpBump (2 * Real.pi * η / N) : ℂ) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (integral_lpKernel_mul_exp N hN (2 * Real.pi * η))

private lemma lpBump_scaled_product (N N' : ℝ) (hN : 0 < N)
    (hNN' : 9 / 8 * N ≤ N') (η : ℝ) :
    lpBump (2 * Real.pi * η / N') * lpBump (2 * Real.pi * η / N) =
      lpBump (2 * Real.pi * η / N) := by
  let q := 2 * Real.pi * η / N
  have hN' : 0 < N' := by
    exact lt_of_lt_of_le (mul_pos (by norm_num) hN) hNN'
  by_cases hq : lpBump q = 0
  · simp [q, hq]
  · have hqbound : |q| < 9 / 8 := by
      by_contra h
      have h' : 9 / 8 ≤ |q| := le_of_not_gt h
      exact hq (lpBump_eq_zero h')
    have hratio : N / N' ≤ 8 / 9 := by
      apply (div_le_iff₀ hN').2
      nlinarith [hNN']
    have hscale : |2 * Real.pi * η / N'| = (N / N') * |q| := by
      dsimp [q]
      rw [abs_div, abs_of_pos hN', abs_div, abs_of_pos hN]
      field_simp [hN.ne', hN'.ne']
    have hplateau : |2 * Real.pi * η / N'| ≤ 1 := by
      rw [hscale]
      calc
        N / N' * |q| ≤ 8 / 9 * |q| := by gcongr
        _ ≤ 1 := by nlinarith [abs_nonneg q]
    rw [lpBump_eq_one hplateau]
    simp

private theorem lpKernelSchwartz_convolution (N N' : ℝ) (hN : 0 < N)
    (hN' : 0 < N') (hNN' : 9 / 8 * N ≤ N') (x : ℝ) :
    ∫ y : ℝ, lpKernel N' (x - y) * lpKernel N y = lpKernel N x := by
  let f := lpKernelSchwartz N' hN'
  let g := lpKernelSchwartz N hN
  let h := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g
  have hhat : 𝓕 h = 𝓕 (lpKernelSchwartz N hN) := by
    ext η
    rw [SchwartzMap.fourier_convolution]
    rw [SchwartzMap.pairing_apply_apply]
    change (𝓕 f η) * (𝓕 g η) = (𝓕 (lpKernelSchwartz N hN)) η
    rw [fourier_lpKernelSchwartz N' hN' η, fourier_lpKernelSchwartz N hN η]
    simpa only [Complex.ofReal_mul] using
      congrArg (fun r : ℝ => (r : ℂ)) (lpBump_scaled_product N N' hN hNN' η)
  have heq : h = lpKernelSchwartz N hN := by
    calc
      h = 𝓕⁻ (𝓕 h) := (FourierTransform.fourierInv_fourier_eq h).symm
      _ = 𝓕⁻ (𝓕 (lpKernelSchwartz N hN)) := congrArg _ hhat
      _ = lpKernelSchwartz N hN := FourierTransform.fourierInv_fourier_eq _
  have happly := congrArg (fun u : 𝓢(ℝ, ℂ) => u x) heq
  rw [lpKernelSchwartz_apply] at happly
  simpa [h, f, g, lpKernelSchwartz_apply, SchwartzMap.convolution_apply,
    convolution_eq_swap] using happly

private theorem hasDerivAt_kernelConvolution (k : ℕ) (N N' : ℝ)
    (hN' : 0 < N') (x : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ y : ℝ,
      lpKernelD k N' (t - y) * lpKernel N y)
      (∫ y : ℝ, lpKernelD (k + 1) N' (x - y) * lpKernel N y) x := by
  let F : ℝ → ℝ → ℂ := fun t y => lpKernelD k N' (t - y) * lpKernel N y
  let F' : ℝ → ℝ → ℂ := fun t y => lpKernelD (k + 1) N' (t - y) * lpKernel N y
  obtain ⟨C, hC, hkernel⟩ := lpKernelD_norm_le (k + 1) 0
  let M := C * N' ^ (k + 2)
  have hkernel' (t y : ℝ) : ‖lpKernelD (k + 1) N' (t - y)‖ ≤ M := by
    calc
      _ ≤ C * N' ^ (k + 2) / (1 + N' * |t - y|) ^ 0 := hkernel N' hN' (t - y)
      _ = M := by simp [M]
  have hbase := (integrable_lpKernel N).norm
  have hboundInt : Integrable (fun y : ℝ => M * ‖lpKernel N y‖) volume := by
    simpa [M, mul_assoc, mul_comm] using hbase.const_mul M
  obtain ⟨C₀, hC₀, hkernel₀⟩ := lpKernelD_norm_le k 0
  let M₀ := C₀ * N' ^ (k + 1)
  have hkernel₀' (y : ℝ) : ‖lpKernelD k N' (x - y)‖ ≤ M₀ := by
    calc
      _ ≤ C₀ * N' ^ (k + 1) / (1 + N' * |x - y|) ^ 0 := hkernel₀ N' hN' (x - y)
      _ = M₀ := by simp [M₀]
  have hboundInt₀ : Integrable (fun y : ℝ => M₀ * ‖lpKernel N y‖) volume := by
    simpa [M₀, mul_assoc, mul_comm] using hbase.const_mul M₀
  have hkernelCont (m : ℕ) : Continuous (lpKernelD m N') := by
    change Continuous (fun z : ℝ => (N' : ℂ) ^ (m + 1) * lpKernelDeriv m (N' * z))
    fun_prop
  have hkernelN : Continuous (lpKernel N) := by
    change Continuous (fun z : ℝ => (N : ℂ) * lpKernelOne (N * z))
    fun_prop
  have hFmeas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (F t) volume := by
    filter_upwards with t
    change AEStronglyMeasurable
      (fun y : ℝ => lpKernelD k N' (t - y) * lpKernel N y) volume
    exact (hkernelCont k).comp (continuous_const.sub continuous_id)
      |>.aestronglyMeasurable.mul hkernelN.aestronglyMeasurable
  have hFint : Integrable (F x) volume := by
    have hmeas : AEStronglyMeasurable (F x) volume := by
      change AEStronglyMeasurable
        (fun y : ℝ => lpKernelD k N' (x - y) * lpKernel N y) volume
      exact (hkernelCont k).comp (continuous_const.sub continuous_id)
        |>.aestronglyMeasurable.mul hkernelN.aestronglyMeasurable
    apply hboundInt₀.mono' hmeas
    filter_upwards with y
    change ‖lpKernelD k N' (x - y) * lpKernel N y‖ ≤ _
    calc
      _ ≤ ‖lpKernelD k N' (x - y)‖ * ‖lpKernel N y‖ := norm_mul_le _ _
      _ ≤ M₀ * ‖lpKernel N y‖ :=
        mul_le_mul_of_nonneg_right (by
          simpa using hkernel₀' y) (norm_nonneg _)
  have hF'meas : AEStronglyMeasurable (F' x) volume := by
    change AEStronglyMeasurable
      (fun y : ℝ => lpKernelD (k + 1) N' (x - y) * lpKernel N y) volume
    exact (hkernelCont (k + 1)).comp (continuous_const.sub continuous_id)
      |>.aestronglyMeasurable.mul hkernelN.aestronglyMeasurable
  have hbound : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball x 1,
      ‖F' t y‖ ≤ M * ‖lpKernel N y‖ := by
    filter_upwards with y
    intro t ht
    change ‖lpKernelD (k + 1) N' (t - y) * lpKernel N y‖ ≤ _
    calc
      _ ≤ ‖lpKernelD (k + 1) N' (t - y)‖ * ‖lpKernel N y‖ := norm_mul_le _ _
      _ ≤ M * ‖lpKernel N y‖ :=
        mul_le_mul_of_nonneg_right (hkernel' t y) (norm_nonneg _)
  have hdiff : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball x 1,
      HasDerivAt (F · y) (F' t y) t := by
    filter_upwards with y
    intro t ht
    have hkernel' : HasDerivAt (fun z : ℝ => lpKernelD k N' (z - y))
        (lpKernelD (k + 1) N' (t - y)) t := by
      convert (hasDerivAt_lpKernelD k N' (t - y)).scomp t
        ((hasDerivAt_id t).sub_const y) using 1
      · funext z
        simp
      · simp
    simpa [F, F'] using hkernel'.mul_const (lpKernel N y)
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Metric.ball x 1) (x₀ := x) (F := F) (bound := fun y =>
      M * ‖lpKernel N y‖) (Metric.ball_mem_nhds x (by norm_num)) hFmeas hFint
    hF'meas hbound hboundInt hdiff
  simpa [F, F'] using hresult.2

private theorem lpKernelD_kernel_convolution (k : ℕ) (N N' : ℝ) (hN : 0 < N)
    (hN' : 0 < N') (hNN' : 9 / 8 * N ≤ N') (x : ℝ) :
    ∫ y : ℝ, lpKernelD k N' (x - y) * lpKernel N y = lpKernelD k N x := by
  induction k generalizing x with
  | zero =>
      simpa only [lpKernelD_zero] using
        lpKernelSchwartz_convolution N N' hN hN' hNN' x
  | succ k ih =>
      have hfun : (fun t : ℝ =>
          ∫ y : ℝ, lpKernelD k N' (t - y) * lpKernel N y) = lpKernelD k N := by
        funext t
        exact ih t
      have hderiv := hasDerivAt_kernelConvolution k N N' hN' x
      rw [hfun] at hderiv
      exact hderiv.unique (hasDerivAt_lpKernelD k N x)

private lemma jp_pos (x : ℝ) : 0 < jp x := by
  unfold jp
  exact Real.sqrt_pos.2 (by positivity)

private lemma jp_neg (x : ℝ) : jp (-x) = jp x := by
  unfold jp
  congr 1
  ring

private lemma jp_sq (x : ℝ) : jp x ^ 2 = 1 + x ^ 2 := by
  rw [jp, Real.sq_sqrt]
  positivity

private lemma jp_one_le (x : ℝ) : 1 ≤ jp x := by
  have h := jp_sq x
  have hn : 0 ≤ jp x := le_of_lt (jp_pos x)
  nlinarith

private lemma integrable_jp_neg_two : Integrable (fun x : ℝ => jp x ^ (-2 : ℝ)) volume := by
  have hEq (x : ℝ) : jp x ^ (-2 : ℝ) = (1 + x ^ 2)⁻¹ := by
    rw [Real.rpow_neg (jp_pos x).le, Real.rpow_ofNat, jp_sq]
  exact Integrable.congr integrable_inv_one_add_sq
    (Filter.Eventually.of_forall fun x => (hEq x).symm)

private noncomputable def weightedInput (D : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (jp x ^ (-D) : ℝ) • f x

private lemma integrable_weightedInput (D : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hw : weightedL1 D f < ⊤) :
    Integrable (weightedInput D f) volume := by
  have hweight : Continuous fun x : ℝ => jp x ^ (-D) := by
    apply Continuous.rpow_const (by unfold jp; fun_prop)
    intro x
    exact Or.inl (jp_pos x).ne'
  have hmeas : AEStronglyMeasurable (weightedInput D f) volume := by
    exact hweight.aestronglyMeasurable.smul hf
  have hfinite : HasFiniteIntegral (weightedInput D f) volume := by
    change (∫⁻ x, ‖weightedInput D f x‖ₑ) < ⊤
    have hnonneg (x : ℝ) : 0 ≤ jp x ^ (-D) :=
      Real.rpow_nonneg (jp_pos x).le _
    have hnorm (x : ℝ) :
        ‖weightedInput D f x‖ₑ = ENNReal.ofReal (jp x ^ (-D)) * ‖f x‖ₑ := by
      rw [weightedInput, enorm_smul, ← ofReal_norm]
      rw [Real.norm_of_nonneg (hnonneg x)]
    simpa [weightedL1, hnorm] using hw
  exact ⟨hmeas, hfinite⟩

private lemma lpKernel_weighted_bound (N E : ℝ) (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ,
      ‖lpKernel N z‖ ≤ C * jp z ^ (-E) := by
  obtain ⟨C, hC, hbound⟩ := lpKernelD_weighted_bound 0 N E hN
  refine ⟨C, hC, fun z => ?_⟩
  simpa only [← lpKernelD_zero] using hbound z

private lemma jp_double_peetre (E : ℝ) (hE : 0 ≤ E) (x y z : ℝ) :
    jp z ^ E ≤ 2 ^ (E / 2) * 2 ^ (E / 2) * jp x ^ E * jp (x - y) ^ E *
      jp (y - z) ^ E := by
  have hzy := jp_rpow_le_peetre E hE y z
  have hyx := jp_rpow_le_peetre E hE x y
  calc
    jp z ^ E ≤ 2 ^ (E / 2) * jp y ^ E * jp (z - y) ^ E := hzy
    _ ≤ 2 ^ (E / 2) *
        (2 ^ (E / 2) * jp x ^ E * jp (y - x) ^ E) * jp (z - y) ^ E := by
      have hfac : 0 ≤ 2 ^ (E / 2) * jp (z - y) ^ E :=
        mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
          (Real.rpow_nonneg (jp_pos (z - y)).le _)
      calc
        2 ^ (E / 2) * jp y ^ E * jp (z - y) ^ E =
            (2 ^ (E / 2) * jp (z - y) ^ E) * jp y ^ E := by ring
        _ ≤ (2 ^ (E / 2) * jp (z - y) ^ E) *
            (2 ^ (E / 2) * jp x ^ E * jp (y - x) ^ E) :=
          mul_le_mul_of_nonneg_left hyx hfac
        _ = 2 ^ (E / 2) *
            (2 ^ (E / 2) * jp x ^ E * jp (y - x) ^ E) * jp (z - y) ^ E := by ring
    _ = 2 ^ (E / 2) * 2 ^ (E / 2) * jp x ^ E * jp (x - y) ^ E *
        jp (y - z) ^ E := by
      rw [show y - x = -(x - y) by ring, jp_neg,
        show z - y = -(y - z) by ring, jp_neg]
      ring

private lemma norm_le_jp_abs_mul_weight (D : ℝ) (f : ℝ → ℂ) (z : ℝ) :
    ‖f z‖ ≤ jp z ^ |D| * ‖weightedInput D f z‖ := by
  have hweight : 0 ≤ jp z ^ (-D) := Real.rpow_nonneg (jp_pos z).le _
  have hnorm : ‖weightedInput D f z‖ = jp z ^ (-D) * ‖f z‖ := by
    simp [weightedInput, Real.norm_of_nonneg hweight]
  have hpow : jp z ^ (|D| - D) = jp z ^ |D| * jp z ^ (-D) := by
    rw [sub_eq_add_neg, Real.rpow_add (jp_pos z)]
  have hfactor : 1 ≤ jp z ^ (|D| - D) :=
    Real.one_le_rpow (jp_one_le z) (by linarith [abs_nonneg D, le_abs_self D])
  calc
    ‖f z‖ = 1 * ‖f z‖ := by ring
    _ ≤ jp z ^ (|D| - D) * ‖f z‖ :=
      mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
    _ = jp z ^ |D| * ‖weightedInput D f z‖ := by rw [hpow, hnorm]; ring

private lemma jp_kernel_decay_product (K K' : ℝ → ℂ) (D x y z : ℝ)
    (f : ℝ → ℂ) (C C' : ℝ)
    (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hK : ‖K' (x - y)‖ ≤ C * jp (x - y) ^ (-(|D| + 2)))
    (hK' : ‖K (y - z)‖ ≤ C' * jp (y - z) ^ (-(|D| + 2))) :
    ‖K' (x - y)‖ * ‖K (y - z)‖ * ‖f z‖ ≤
      C * C' * 2 ^ (|D| / 2) * 2 ^ (|D| / 2) * jp x ^ |D| *
        jp (x - y) ^ (-2 : ℝ) * ‖weightedInput D f z‖ := by
  let E := |D|
  have hE : 0 ≤ E := abs_nonneg D
  have hPeetre := jp_double_peetre E hE x y z
  have hcombo (u : ℝ) :
      jp u ^ (-(E + 2)) * jp u ^ E = jp u ^ (-2 : ℝ) := by
    rw [← Real.rpow_add (jp_pos u), show -(E + 2) + E = (-2 : ℝ) by ring]
  have hJ : jp (y - z) ^ (-2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (jp_one_le (y - z)) (by norm_num)
  have hweight := norm_le_jp_abs_mul_weight D f z
  let P := jp (x - y) ^ (-(E + 2))
  let Q := jp (y - z) ^ (-(E + 2))
  let W := ‖weightedInput D f z‖
  have hP : 0 ≤ P := Real.rpow_nonneg (jp_pos (x - y)).le _
  have hQ : 0 ≤ Q := Real.rpow_nonneg (jp_pos (y - z)).le _
  have hA : 0 ≤ C * P := mul_nonneg hC hP
  have hB : 0 ≤ C' * Q := mul_nonneg hC' hQ
  have hproduct := mul_le_mul hK hK' (norm_nonneg _) hA
  have hfirst :
      ‖K' (x - y)‖ * ‖K (y - z)‖ * ‖f z‖ ≤
        C * C' * (P * Q * (jp z ^ E * W)) := by
    calc
      _ ≤ (C * P) * (C' * Q) * ‖f z‖ :=
        mul_le_mul_of_nonneg_right hproduct (norm_nonneg _)
      _ ≤ (C * P) * (C' * Q) * (jp z ^ E * W) :=
        mul_le_mul_of_nonneg_left hweight (mul_nonneg hA hB)
      _ = C * C' * (P * Q * (jp z ^ E * W)) := by ring
  have hcoeff : 0 ≤ C * C' * (P * Q * W) := by positivity
  have hpeetre' :
      C * C' * (P * Q * (jp z ^ E * W)) ≤
        C * C' * (P * Q *
          (2 ^ (E / 2) * 2 ^ (E / 2) * jp x ^ E *
            jp (x - y) ^ E * jp (y - z) ^ E) * W) := by
    calc
      _ = (C * C' * (P * Q * W)) * jp z ^ E := by ring
      _ ≤ (C * C' * (P * Q * W)) *
          (2 ^ (E / 2) * 2 ^ (E / 2) * jp x ^ E *
            jp (x - y) ^ E * jp (y - z) ^ E) :=
        mul_le_mul_of_nonneg_left hPeetre hcoeff
      _ = _ := by ring
  have hcancel :
      C * C' * (P * Q *
          (2 ^ (E / 2) * 2 ^ (E / 2) * jp x ^ E *
            jp (x - y) ^ E * jp (y - z) ^ E) * W) =
        C * C' * 2 ^ (E / 2) * 2 ^ (E / 2) * jp x ^ E *
          jp (x - y) ^ (-2 : ℝ) * jp (y - z) ^ (-2 : ℝ) * W := by
    calc
      _ = C * C' * 2 ^ (E / 2) * 2 ^ (E / 2) * jp x ^ E *
          (P * jp (x - y) ^ E) * (Q * jp (y - z) ^ E) * W := by
        dsimp [P, Q]
        ring_nf
      _ = _ := by
        rw [show P * jp (x - y) ^ E = jp (x - y) ^ (-2 : ℝ) by
          dsimp [P]
          exact hcombo (x - y)]
        rw [show Q * jp (y - z) ^ E = jp (y - z) ^ (-2 : ℝ) by
          dsimp [Q]
          exact hcombo (y - z)]
  have hbound :
      C * C' * 2 ^ (E / 2) * 2 ^ (E / 2) * jp x ^ E *
        jp (x - y) ^ (-2 : ℝ) * jp (y - z) ^ (-2 : ℝ) * W ≤
      C * C' * 2 ^ (E / 2) * 2 ^ (E / 2) * jp x ^ E *
        jp (x - y) ^ (-2 : ℝ) * W := by
    have hnonneg : 0 ≤ C * C' * 2 ^ (E / 2) * 2 ^ (E / 2) *
        jp x ^ E * jp (x - y) ^ (-2 : ℝ) * W := by
      have hCC : 0 ≤ C * C' := mul_nonneg hC hC'
      have h2 : 0 ≤ (2 : ℝ) ^ (E / 2) := Real.rpow_nonneg (by norm_num) _
      have hjx : 0 ≤ jp x ^ E := Real.rpow_nonneg (jp_pos x).le _
      have hjxy : 0 ≤ jp (x - y) ^ (-2 : ℝ) :=
        Real.rpow_nonneg (jp_pos (x - y)).le _
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCC h2) h2)
        hjx) hjxy) (norm_nonneg _)
    calc
      _ = (C * C' * 2 ^ (E / 2) * 2 ^ (E / 2) * jp x ^ E *
          jp (x - y) ^ (-2 : ℝ) * W) * jp (y - z) ^ (-2 : ℝ) := by ring
      _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hJ hnonneg
      _ = _ := by ring
  have hfinal := hfirst.trans (hpeetre'.trans (hcancel ▸ hbound))
  have hneg : jp (x - y) ^ (-2 : ℝ) = (jp (x - y) ^ (2 : ℝ))⁻¹ :=
    Real.rpow_neg (jp_pos (x - y)).le 2
  simpa [E, P, Q, W, hneg] using hfinal

private lemma integrable_jp_sub_neg_two (x : ℝ) :
    Integrable (fun y : ℝ => jp (x - y) ^ (-2 : ℝ)) volume := by
  have hcomp := ((volume.measurePreserving_sub_left x).integrable_comp
    integrable_jp_neg_two.aestronglyMeasurable).mpr integrable_jp_neg_two
  convert hcomp using 1
  funext y
  rfl

private lemma jp_kernel_decay_single (K : ℝ → ℂ) (D x z : ℝ)
    (f : ℝ → ℂ) (C : ℝ)
    (hC : 0 ≤ C)
    (hK : ‖K (x - z)‖ ≤ C * jp (x - z) ^ (-(|D| + 2))) :
    ‖K (x - z)‖ * ‖f z‖ ≤
      C * 2 ^ (|D| / 2) * jp x ^ |D| * jp (x - z) ^ (-2 : ℝ) *
        ‖weightedInput D f z‖ := by
  let E := |D|
  let P := jp (x - z) ^ (-(E + 2))
  let W := ‖weightedInput D f z‖
  have hE : 0 ≤ E := abs_nonneg D
  have hPeetre := jp_rpow_le_peetre E hE x z
  have hneg : jp (z - x) = jp (x - z) := by
    rw [show z - x = -(x - z) by ring, jp_neg]
  have hweight := norm_le_jp_abs_mul_weight D f z
  have hcombo : P * jp (x - z) ^ E = jp (x - z) ^ (-2 : ℝ) := by
    dsimp [P]
    rw [← Real.rpow_add (jp_pos (x - z)), show -(E + 2) + E = (-2 : ℝ) by ring]
  have hP : 0 ≤ P := Real.rpow_nonneg (jp_pos (x - z)).le _
  have hcoeff : 0 ≤ C * P * W := by positivity
  calc
    ‖K (x - z)‖ * ‖f z‖ ≤ (C * P) * (jp z ^ E * W) := by
      calc
        _ ≤ (C * P) * ‖f z‖ :=
          mul_le_mul_of_nonneg_right hK (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hweight (mul_nonneg hC hP)
    _ = (C * P * W) * jp z ^ E := by ring
    _ ≤ (C * P * W) * (2 ^ (E / 2) * jp x ^ E * jp (x - z) ^ E) :=
      mul_le_mul_of_nonneg_left (by simpa [hneg] using hPeetre) hcoeff
    _ = C * 2 ^ (E / 2) * jp x ^ E * (P * jp (x - z) ^ E) * W := by ring
    _ = C * 2 ^ (E / 2) * jp x ^ E * jp (x - z) ^ (-2 : ℝ) * W := by
      rw [hcombo]

private lemma jp_weight_ratio_le (D x z : ℝ) :
    jp x ^ (-D) * jp z ^ D ≤
      2 ^ (|D| / 2) * jp (x - z) ^ |D| := by
  by_cases hD : 0 ≤ D
  · have hPeetre := jp_rpow_le_peetre D hD x z
    have hcancel : jp x ^ (-D) * jp x ^ D = 1 := by
      rw [← Real.rpow_add (jp_pos x), show -D + D = 0 by ring, Real.rpow_zero]
    calc
      jp x ^ (-D) * jp z ^ D ≤
          jp x ^ (-D) * (2 ^ (D / 2) * jp x ^ D * jp (z - x) ^ D) :=
        mul_le_mul_of_nonneg_left hPeetre (Real.rpow_nonneg (jp_pos x).le _)
      _ = 2 ^ (|D| / 2) * jp (x - z) ^ |D| := by
        rw [abs_of_nonneg hD]
        rw [show jp (z - x) = jp (x - z) by
          rw [show z - x = -(x - z) by ring, jp_neg]]
        calc
          _ = 2 ^ (D / 2) * (jp x ^ (-D) * jp x ^ D) *
              jp (x - z) ^ D := by ring
          _ = 2 ^ (D / 2) * jp (x - z) ^ D := by rw [hcancel]; ring
  · have hE : 0 ≤ -D := neg_nonneg.mpr (le_of_not_ge hD)
    have hPeetre := jp_rpow_le_peetre (-D) hE z x
    have hcancel : jp z ^ (-D) * jp z ^ D = 1 := by
      rw [← Real.rpow_add (jp_pos z), show -D + D = 0 by ring, Real.rpow_zero]
    have hfactor : 0 ≤ jp z ^ D := Real.rpow_nonneg (jp_pos z).le _
    calc
      jp x ^ (-D) * jp z ^ D ≤
          (2 ^ ((-D) / 2) * jp z ^ (-D) * jp (x - z) ^ (-D)) * jp z ^ D :=
        mul_le_mul_of_nonneg_right hPeetre hfactor
      _ = 2 ^ (|D| / 2) * jp (x - z) ^ |D| := by
        rw [abs_of_nonpos (le_of_not_ge hD)]
        calc
          _ = 2 ^ ((-D) / 2) * jp (x - z) ^ (-D) *
              (jp z ^ (-D) * jp z ^ D) := by ring
          _ = 2 ^ ((-D) / 2) * jp (x - z) ^ (-D) := by rw [hcancel]; ring

private lemma lpKernel_weighted_moment (E : ℝ) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N →
      ∫ z : ℝ, ‖lpKernel N z‖ * jp z ^ E ≤ C := by
  obtain ⟨C₀, hC₀, hK₀⟩ := lpKernel_weighted_bound 1 (E + 2) (by norm_num)
  have hJ := integrable_jp_neg_two
  have hJnonneg (z : ℝ) : 0 ≤ jp z ^ (-2 : ℝ) :=
    Real.rpow_nonneg (jp_pos z).le _
  let G₀ : ℝ → ℝ := fun z => ‖lpKernel 1 z‖ * jp z ^ E
  have hG₀bound (z : ℝ) : G₀ z ≤ C₀ * jp z ^ (-2 : ℝ) := by
    have hcombo : jp z ^ (-(E + 2)) * jp z ^ E = jp z ^ (-2 : ℝ) := by
      rw [← Real.rpow_add (jp_pos z), show -(E + 2) + E = (-2 : ℝ) by ring]
    calc
      G₀ z ≤ (C₀ * jp z ^ (-(E + 2))) * jp z ^ E :=
        mul_le_mul_of_nonneg_right (hK₀ z) (Real.rpow_nonneg (jp_pos z).le _)
      _ = C₀ * jp z ^ (-2 : ℝ) := by rw [mul_assoc, hcombo]
  have hG₀meas : AEStronglyMeasurable G₀ volume := by
    have hKcont : Continuous (lpKernel 1) := by
      change Continuous (fun z : ℝ => (1 : ℂ) * lpKernelOne (1 * z))
      fun_prop
    have hJcont : Continuous jp := by fun_prop [jp]
    have hpow : Continuous fun z : ℝ => jp z ^ E :=
      hJcont.rpow_const fun z => Or.inl (jp_pos z).ne'
    exact (hKcont.norm.mul hpow).aestronglyMeasurable
  have hG₀ : Integrable G₀ volume := by
    apply (hJ.const_mul C₀).mono' hG₀meas
    filter_upwards with z
    have hnonneg : 0 ≤ G₀ z :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (jp_pos z).le _)
    calc
      ‖G₀ z‖ = G₀ z := Real.norm_of_nonneg hnonneg
      _ ≤ C₀ * jp z ^ (-2 : ℝ) := hG₀bound z
  have hG₀moment : ∫ z : ℝ, G₀ z ≤ C₀ * ∫ z : ℝ, jp z ^ (-2 : ℝ) := by
    calc
      ∫ z : ℝ, G₀ z ≤ ∫ z : ℝ, C₀ * jp z ^ (-2 : ℝ) :=
        integral_mono_ae hG₀ (hJ.const_mul C₀)
          (Filter.Eventually.of_forall hG₀bound)
      _ = C₀ * ∫ z : ℝ, jp z ^ (-2 : ℝ) := by rw [integral_const_mul]
  let I₀ : ℝ := ∫ z : ℝ, jp z ^ (-2 : ℝ)
  let C : ℝ := C₀ * I₀ + 1
  have hC : 0 < C := by
    change 0 < C₀ * I₀ + 1
    have hnonneg : 0 ≤ I₀ := by
      dsimp [I₀]
      exact integral_nonneg_of_ae (Filter.Eventually.of_forall hJnonneg)
    nlinarith
  refine ⟨C, hC, ?_⟩
  intro N hN
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  let G : ℝ → ℝ := fun z => ‖lpKernel N z‖ * jp z ^ E
  have hGmeas : AEStronglyMeasurable G volume := by
    have hKcont : Continuous (lpKernel N) := by
      change Continuous (fun z : ℝ => (N : ℂ) * lpKernelOne (N * z))
      fun_prop
    have hJcont : Continuous jp := by fun_prop [jp]
    have hpow : Continuous fun z : ℝ => jp z ^ E :=
      hJcont.rpow_const fun z => Or.inl (jp_pos z).ne'
    exact (hKcont.norm.mul hpow).aestronglyMeasurable
  have hbracket (z : ℝ) : jp z ≤ jp (N * z) := by
    unfold jp
    apply Real.sqrt_le_sqrt
    have hN2 : 1 ≤ N ^ 2 := by nlinarith [sq_nonneg (N - 1)]
    nlinarith [sq_nonneg z]
  have hkernelScale (z : ℝ) :
      ‖lpKernel N z‖ = N * ‖lpKernel 1 (N * z)‖ := by
    rw [lpKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) hN)]
    simp [lpKernel]
  have hpoint (z : ℝ) : G z ≤ N * G₀ (N * z) := by
    dsimp [G, G₀]
    rw [hkernelScale]
    calc
      N * ‖lpKernel 1 (N * z)‖ * jp z ^ E ≤
          N * ‖lpKernel 1 (N * z)‖ * jp (N * z) ^ E := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (jp_pos z).le (hbracket z) hE)
          (mul_nonneg hNpos.le (norm_nonneg _))
      _ = N * (‖lpKernel 1 (N * z)‖ * jp (N * z) ^ E) := by ring
  have hGscaled : Integrable (fun z : ℝ => N * G₀ (N * z)) volume := by
    have hcomp := hG₀.comp_mul_left' hNpos.ne'
    simpa only [mul_comm] using hcomp.const_mul N
  have hG : Integrable G volume := hGscaled.mono' hGmeas
    (Filter.Eventually.of_forall fun z => by
      have hnonnegG : 0 ≤ G z :=
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (jp_pos z).le _)
      calc
        ‖G z‖ = G z := Real.norm_of_nonneg hnonnegG
        _ ≤ N * G₀ (N * z) := hpoint z)
  have hmoment : ∫ z : ℝ, G z ≤ ∫ z : ℝ, N * G₀ (N * z) :=
    integral_mono_ae hG hGscaled (Filter.Eventually.of_forall hpoint)
  have hchange : ∫ z : ℝ, N * G₀ (N * z) = ∫ z : ℝ, G₀ z := by
    calc
      _ = N * ∫ z : ℝ, G₀ (N * z) := by rw [← integral_const_mul]
      _ = N * (N⁻¹ * ∫ z : ℝ, G₀ z) := by
        rw [Measure.integral_comp_mul_left G₀ N]
        simp [abs_of_pos hNpos, smul_eq_mul]
      _ = ∫ z : ℝ, G₀ z := by field_simp [hNpos.ne']
  calc
    ∫ z : ℝ, G z ≤ ∫ z : ℝ, G₀ z := hmoment.trans_eq hchange
    _ ≤ C₀ * ∫ z : ℝ, jp z ^ (-2 : ℝ) := hG₀moment
    _ ≤ C := by
      change C₀ * I₀ ≤ C₀ * I₀ + 1
      linarith

private lemma weightedL1_eq_lintegral_weightedInput (D : ℝ) (f : ℝ → ℂ) :
    weightedL1 D f = ∫⁻ x, ‖weightedInput D f x‖ₑ := by
  rw [weightedL1]
  apply lintegral_congr_ae
  filter_upwards with x
  have hweight : 0 ≤ jp x ^ (-D) := Real.rpow_nonneg (jp_pos x).le _
  rw [weightedInput, enorm_smul, ← ofReal_norm, ← ofReal_norm,
    Real.norm_of_nonneg hweight]

private lemma lintegral_shift (g : ℝ → ℝ≥0∞) (z : ℝ) (hg : Measurable g) :
    ∫⁻ x : ℝ, g (x - z) = ∫⁻ x : ℝ, g x := by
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

private lemma integrable_lpKernel_mul_weightedInput (N D : ℝ) (hN : 0 < N)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume) (hw : weightedL1 D f < ⊤)
    (x : ℝ) : Integrable (fun z : ℝ => lpKernel N (x - z) * f z) volume := by
  obtain ⟨C, hC, hK⟩ := lpKernel_weighted_bound N (|D| + 2) hN
  have hnorm := (integrable_weightedInput D f hf hw).norm
  let A := C * 2 ^ (|D| / 2) * jp x ^ |D|
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg (hC.le) (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (jp_pos x).le _)
  have hJle (z : ℝ) : jp (x - z) ^ (-2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (jp_one_le (x - z)) (by norm_num)
  have hprodMeas : AEStronglyMeasurable
      (fun z : ℝ => jp (x - z) ^ (-2 : ℝ) * ‖weightedInput D f z‖) volume := by
    have hjpcont : Continuous jp := by fun_prop [jp]
    have hcont : Continuous fun z : ℝ => jp (x - z) ^ (-2 : ℝ) :=
      (hjpcont.comp (continuous_const.sub continuous_id)).rpow_const fun z =>
        Or.inl (jp_pos (x - z)).ne'
    exact hcont.aestronglyMeasurable.mul hnorm.aestronglyMeasurable
  have hprod : Integrable
      (fun z : ℝ => jp (x - z) ^ (-2 : ℝ) * ‖weightedInput D f z‖) volume := by
    apply hnorm.mono' hprodMeas
    filter_upwards with z
    have hnonneg : 0 ≤ jp (x - z) ^ (-2 : ℝ) :=
      Real.rpow_nonneg (jp_pos (x - z)).le _
    calc
      ‖jp (x - z) ^ (-2 : ℝ) * ‖weightedInput D f z‖‖ =
          jp (x - z) ^ (-2 : ℝ) * ‖weightedInput D f z‖ := by
        rw [Real.norm_of_nonneg (mul_nonneg hnonneg (norm_nonneg _))]
      _ ≤ ‖weightedInput D f z‖ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hJle z) (norm_nonneg (weightedInput D f z))
  have hmajor : Integrable
      (fun z : ℝ => A * (jp (x - z) ^ (-2 : ℝ) * ‖weightedInput D f z‖)) volume := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hprod.const_mul A
  have hmeas : AEStronglyMeasurable (fun z : ℝ => lpKernel N (x - z) * f z) volume := by
    have hcont : Continuous (fun z : ℝ => lpKernel N (x - z)) := by
      change Continuous (fun z : ℝ => (N : ℂ) * lpKernelOne (N * (x - z)))
      fun_prop
    exact hcont.aestronglyMeasurable.mul hf
  apply hmajor.mono' hmeas
  filter_upwards with z
  change ‖lpKernel N (x - z) * f z‖ ≤ _
  calc
    ‖lpKernel N (x - z) * f z‖ ≤
        ‖lpKernel N (x - z)‖ * ‖f z‖ := norm_mul_le _ _
    _ ≤ C * 2 ^ (|D| / 2) * jp x ^ |D| * jp (x - z) ^ (-2 : ℝ) *
        ‖weightedInput D f z‖ := by
      simpa [A, mul_assoc] using
        jp_kernel_decay_single (lpKernel N) D x z f C hC.le (hK (x - z))
    _ = A * (jp (x - z) ^ (-2 : ℝ) * ‖weightedInput D f z‖) := by
      dsimp [A]
      ring

private lemma weightedInput_lowPass_pointwise (D : ℝ) (hD : 0 ≤ D) (N : ℝ)
    (hN : 0 < N) (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hw : weightedL1 D f < ⊤) (x : ℝ) :
    ‖weightedInput D (lowPass N f) x‖ ≤
      2 ^ (D / 2) * ∫ z : ℝ,
        (‖lpKernel N (x - z)‖ * jp (x - z) ^ D) *
          ‖weightedInput D f z‖ := by
  obtain ⟨Ck, hCk, hkernel⟩ := lpKernel_weighted_bound N (D + 2) hN
  have hW := (integrable_weightedInput D f hf hw).norm
  let G : ℝ → ℝ := fun u => ‖lpKernel N u‖ * jp u ^ D
  have hGbound (u : ℝ) : G u ≤ Ck * jp u ^ (-2 : ℝ) := by
    have hcancel : jp u ^ (-(D + 2)) * jp u ^ D = jp u ^ (-2 : ℝ) := by
      rw [← Real.rpow_add (jp_pos u), show -(D + 2) + D = (-2 : ℝ) by ring]
    calc
      G u ≤ (Ck * jp u ^ (-(D + 2))) * jp u ^ D := by
        dsimp [G]
        exact mul_le_mul_of_nonneg_right (hkernel u)
          (Real.rpow_nonneg (jp_pos u).le _)
      _ = Ck * jp u ^ (-2 : ℝ) := by rw [mul_assoc, hcancel]
  have hGcont : Continuous G := by
    have hKcont : Continuous (lpKernel N) := by
      change Continuous (fun u : ℝ => (N : ℂ) * lpKernelOne (N * u))
      fun_prop
    have hJcont : Continuous jp := by fun_prop [jp]
    have hpow : Continuous fun u : ℝ => jp u ^ D :=
      hJcont.rpow_const fun u => Or.inl (jp_pos u).ne'
    exact hKcont.norm.mul hpow
  let phi : ℝ → ℝ := fun z => G (x - z) * ‖weightedInput D f z‖
  have hphiMeas : AEStronglyMeasurable phi volume := by
    have hGx : Continuous fun z : ℝ => G (x - z) :=
      hGcont.comp (continuous_const.sub continuous_id)
    exact hGx.aestronglyMeasurable.mul hW.aestronglyMeasurable
  have hJle (z : ℝ) : jp (x - z) ^ (-2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (jp_one_le (x - z)) (by norm_num)
  have hphiBound (z : ℝ) : ‖phi z‖ ≤ Ck * ‖weightedInput D f z‖ := by
    have hWnonneg : 0 ≤ ‖weightedInput D f z‖ := norm_nonneg _
    have hGnonneg : 0 ≤ G (x - z) := by
      dsimp [G]
      exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (jp_pos (x - z)).le _)
    rw [Real.norm_of_nonneg (mul_nonneg hGnonneg hWnonneg)]
    calc
      G (x - z) * ‖weightedInput D f z‖ ≤
          (Ck * jp (x - z) ^ (-2 : ℝ)) * ‖weightedInput D f z‖ :=
        mul_le_mul_of_nonneg_right (hGbound _) hWnonneg
      _ ≤ Ck * ‖weightedInput D f z‖ := by
        calc
          (Ck * jp (x - z) ^ (-2 : ℝ)) * ‖weightedInput D f z‖ =
              Ck * (jp (x - z) ^ (-2 : ℝ) * ‖weightedInput D f z‖) := by ring
          _ ≤ Ck * ‖weightedInput D f z‖ :=
            mul_le_mul_of_nonneg_left
              (by simpa only [one_mul] using
                mul_le_mul_of_nonneg_right (hJle z) hWnonneg) hCk.le
  have hphi : Integrable phi volume := by
    apply (hW.const_mul Ck).mono' hphiMeas
    filter_upwards with z
    exact hphiBound z
  have hkernelInput := integrable_lpKernel_mul_weightedInput N D hN f hf hw x
  let H : ℝ → ℂ := fun z => ((jp x ^ (-D) : ℝ) : ℂ) *
    (lpKernel N (x - z) * f z)
  have hH : Integrable H volume := by
    have hscale := hkernelInput.const_mul ((jp x ^ (-D) : ℝ) : ℂ)
    simpa [H] using hscale
  have hrep : weightedInput D (lowPass N f) x = ∫ z : ℝ, H z := by
    change ((jp x ^ (-D) : ℝ) : ℂ) *
      (∫ z : ℝ, lpKernel N (x - z) * f z) =
        ∫ z : ℝ, ((jp x ^ (-D) : ℝ) : ℂ) * (lpKernel N (x - z) * f z)
    rw [← integral_const_mul]
  have hWle (z : ℝ) : ‖f z‖ ≤ jp z ^ D * ‖weightedInput D f z‖ := by
    have h := norm_le_jp_abs_mul_weight D f z
    rwa [abs_of_nonneg hD] at h
  have hratio (z : ℝ) : jp x ^ (-D) * jp z ^ D ≤
      2 ^ (D / 2) * jp (x - z) ^ D := by
    simpa [abs_of_nonneg hD] using jp_weight_ratio_le D x z
  have hpoint (z : ℝ) : ‖H z‖ ≤ 2 ^ (D / 2) * phi z := by
    have hweight : 0 ≤ jp x ^ (-D) := Real.rpow_nonneg (jp_pos x).le _
    have hnorm : ‖H z‖ = jp x ^ (-D) * (‖lpKernel N (x - z)‖ * ‖f z‖) := by
      dsimp [H]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hweight, norm_mul]
    rw [hnorm]
    calc
      jp x ^ (-D) * (‖lpKernel N (x - z)‖ * ‖f z‖) ≤
          jp x ^ (-D) * (‖lpKernel N (x - z)‖ *
            (jp z ^ D * ‖weightedInput D f z‖)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hWle z) (norm_nonneg _)) hweight
      _ = (jp x ^ (-D) * jp z ^ D) *
          (‖lpKernel N (x - z)‖ * ‖weightedInput D f z‖) := by ring
      _ ≤ (2 ^ (D / 2) * jp (x - z) ^ D) *
          (‖lpKernel N (x - z)‖ * ‖weightedInput D f z‖) :=
        mul_le_mul_of_nonneg_right (hratio z)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = 2 ^ (D / 2) * phi z := by dsimp [phi, G]; ring
  calc
    ‖weightedInput D (lowPass N f) x‖ = ‖∫ z : ℝ, H z‖ := by rw [hrep]
    _ ≤ ∫ z : ℝ, ‖H z‖ := norm_integral_le_integral_norm H
    _ ≤ ∫ z : ℝ, 2 ^ (D / 2) * phi z :=
      integral_mono_ae hH.norm (hphi.const_mul (2 ^ (D / 2)))
        (Filter.Eventually.of_forall hpoint)
    _ = 2 ^ (D / 2) * ∫ z : ℝ, phi z := by rw [integral_const_mul]

private theorem lowPass_comp_kernel (O I M : ℝ) (hO : 0 < O) (hI : 0 < I)
    (D : ℝ) (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hw : weightedL1 D f < ⊤) (x : ℝ)
    (hconv : ∀ t : ℝ, ∫ y : ℝ, lpKernel O (t - y) * lpKernel I y = lpKernel M t) :
    lowPass O (lowPass I f) x = lowPass M f x := by
  obtain ⟨C, hC, hKO⟩ := lpKernel_weighted_bound O (|D| + 2) hO
  obtain ⟨C', hC', hKI⟩ := lpKernel_weighted_bound I (|D| + 2) hI
  let F : ℝ × ℝ → ℂ := fun p =>
    lpKernel O (x - p.1) * (lpKernel I (p.1 - p.2) * f p.2)
  let A := C * C' * 2 ^ (|D| / 2) * 2 ^ (|D| / 2) * jp x ^ |D|
  let B : ℝ × ℝ → ℝ := fun p =>
    A * (jp (x - p.1) ^ (-2 : ℝ) * ‖weightedInput D f p.2‖)
  have hJ := integrable_jp_sub_neg_two x
  have hW := (integrable_weightedInput D f hf hw).norm
  have hB : Integrable B (volume.prod volume) := by
    have hprod := Integrable.mul_prod hJ hW
    simpa [B, A, mul_assoc, mul_left_comm, mul_comm] using hprod.const_mul A
  have hFmeas : AEStronglyMeasurable F (volume.prod volume) := by
    have houter : Continuous fun p : ℝ × ℝ => lpKernel O (x - p.1) := by
      change Continuous fun p : ℝ × ℝ =>
        (O : ℂ) * lpKernelOne (O * (x - p.1))
      fun_prop
    have hinner : Continuous fun p : ℝ × ℝ => lpKernel I (p.1 - p.2) := by
      change Continuous fun p : ℝ × ℝ =>
        (I : ℂ) * lpKernelOne (I * (p.1 - p.2))
      fun_prop
    have hfprod : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2)
        (volume.prod volume) := hf.comp_snd
    exact houter.aestronglyMeasurable.mul (hinner.aestronglyMeasurable.mul hfprod)
  have hF : Integrable F (volume.prod volume) := by
    apply hB.mono' hFmeas
    filter_upwards with p
    dsimp [F, B, A]
    rw [norm_mul, norm_mul]
    simpa [mul_assoc] using
      jp_kernel_decay_product (lpKernel I) (lpKernel O) D x p.1 p.2 f C C' hC.le hC'.le
        (hKO (x - p.1)) (hKI (p.1 - p.2))
  have hrewrite : lowPass O (lowPass I f) x =
      ∫ y : ℝ, ∫ z : ℝ, F (y, z) := by
    unfold lowPass
    congr 1
    funext y
    change lpKernel O (x - y) * (∫ z : ℝ, lpKernel I (y - z) * f z) = _
    rw [← integral_const_mul (lpKernel O (x - y))]
  rw [hrewrite, integral_integral_swap hF]
  have hinner (z : ℝ) :
      (∫ y : ℝ, F (y, z)) = lpKernel M (x - z) * f z := by
    dsimp [F]
    calc
      (∫ y : ℝ, lpKernel O (x - y) * (lpKernel I (y - z) * f z)) =
          (∫ y : ℝ, lpKernel O (x - y) * lpKernel I (y - z)) * f z := by
        rw [show (fun y : ℝ => lpKernel O (x - y) *
            (lpKernel I (y - z) * f z)) = fun y =>
              (lpKernel O (x - y) * lpKernel I (y - z)) * f z by
          funext y
          ring]
        exact integral_mul_const _ _
      _ = lpKernel M (x - z) * f z := by
        let g : ℝ → ℂ := fun t => lpKernel O ((x - z) - t) * lpKernel I t
        have hshift :
            (∫ y : ℝ, lpKernel O (x - y) * lpKernel I (y - z)) = ∫ t : ℝ, g t := by
          calc
            _ = ∫ y : ℝ, g (y - z) := by
              congr 1
              funext y
              dsimp [g]
              congr 1; ring_nf
            _ = ∫ t : ℝ, g t := integral_sub_right_eq_self (f := g) z
        rw [hshift]
        rw [hconv (x - z)]
  calc
    (∫ z : ℝ, ∫ y : ℝ, F (y, z)) = ∫ z : ℝ, lpKernel M (x - z) * f z := by
      congr 1
      funext z
      exact hinner z
    _ = lowPass M f x := by rfl

private theorem lowPassD_comp_kernel (k : ℕ) (O I M : ℝ) (hO : 0 < O)
    (hI : 0 < I) (D : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hw : weightedL1 D f < ⊤) (x : ℝ)
    (hconv : ∀ t : ℝ, ∫ y : ℝ,
      lpKernelD k O (t - y) * lpKernel I y = lpKernelD k M t) :
    lowPassD k O (lowPass I f) x = lowPassD k M f x := by
  obtain ⟨C, hC, hKO⟩ := lpKernelD_weighted_bound k O (|D| + 2) hO
  obtain ⟨C', hC', hKI⟩ := lpKernel_weighted_bound I (|D| + 2) hI
  let F : ℝ × ℝ → ℂ := fun p =>
    lpKernelD k O (x - p.1) * (lpKernel I (p.1 - p.2) * f p.2)
  let A := C * C' * 2 ^ (|D| / 2) * 2 ^ (|D| / 2) * jp x ^ |D|
  let B : ℝ × ℝ → ℝ := fun p =>
    A * (jp (x - p.1) ^ (-2 : ℝ) * ‖weightedInput D f p.2‖)
  have hJ := integrable_jp_sub_neg_two x
  have hW := (integrable_weightedInput D f hf hw).norm
  have hB : Integrable B (volume.prod volume) := by
    have hprod := Integrable.mul_prod hJ hW
    simpa [B, A, mul_assoc, mul_left_comm, mul_comm] using hprod.const_mul A
  have hFmeas : AEStronglyMeasurable F (volume.prod volume) := by
    have houter : Continuous fun p : ℝ × ℝ => lpKernelD k O (x - p.1) := by
      change Continuous fun p : ℝ × ℝ =>
        (O : ℂ) ^ (k + 1) * lpKernelDeriv k (O * (x - p.1))
      fun_prop
    have hinner : Continuous fun p : ℝ × ℝ => lpKernel I (p.1 - p.2) := by
      change Continuous fun p : ℝ × ℝ =>
        (I : ℂ) * lpKernelOne (I * (p.1 - p.2))
      fun_prop
    have hfprod : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2)
        (volume.prod volume) := hf.comp_snd
    exact houter.aestronglyMeasurable.mul (hinner.aestronglyMeasurable.mul hfprod)
  have hF : Integrable F (volume.prod volume) := by
    apply hB.mono' hFmeas
    filter_upwards with p
    dsimp [F, B, A]
    rw [norm_mul, norm_mul]
    simpa [mul_assoc] using
      jp_kernel_decay_product (lpKernel I) (lpKernelD k O) D x p.1 p.2 f C C'
        hC.le hC'.le (hKO (x - p.1)) (hKI (p.1 - p.2))
  have hrewrite : lowPassD k O (lowPass I f) x =
      ∫ y : ℝ, ∫ z : ℝ, F (y, z) := by
    unfold lowPassD lowPass
    congr 1
    funext y
    change lpKernelD k O (x - y) *
      (∫ z : ℝ, lpKernel I (y - z) * f z) = _
    rw [← integral_const_mul (lpKernelD k O (x - y))]
  rw [hrewrite, integral_integral_swap hF]
  have hinner (z : ℝ) :
      (∫ y : ℝ, F (y, z)) = lpKernelD k M (x - z) * f z := by
    dsimp [F]
    calc
      (∫ y : ℝ, lpKernelD k O (x - y) * (lpKernel I (y - z) * f z)) =
          (∫ y : ℝ, lpKernelD k O (x - y) * lpKernel I (y - z)) * f z := by
        rw [show (fun y : ℝ => lpKernelD k O (x - y) *
            (lpKernel I (y - z) * f z)) = fun y =>
              (lpKernelD k O (x - y) * lpKernel I (y - z)) * f z by
          funext y
          ring]
        exact integral_mul_const _ _
      _ = lpKernelD k M (x - z) * f z := by
        let g : ℝ → ℂ := fun t => lpKernelD k O ((x - z) - t) * lpKernel I t
        have hshift :
            (∫ y : ℝ, lpKernelD k O (x - y) * lpKernel I (y - z)) = ∫ t : ℝ, g t := by
          calc
            _ = ∫ y : ℝ, g (y - z) := by
              congr 1
              funext y
              dsimp [g]
              congr 1; ring_nf
            _ = ∫ t : ℝ, g t := integral_sub_right_eq_self (f := g) z
        rw [hshift, hconv (x - z)]
  calc
    (∫ z : ℝ, ∫ y : ℝ, F (y, z)) =
        ∫ z : ℝ, lpKernelD k M (x - z) * f z := by
      congr 1
      funext z
      exact hinner z
    _ = lowPassD k M f x := by rfl

/-- Reproducing identity for two nested low-pass projections. -/
theorem lowPass_lowPass_of_le (N N' : ℝ) (hN : 0 < N)
    (hNN' : 9 / 8 * N ≤ N') (D : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hw : weightedL1 D f < ⊤) (x : ℝ) :
    lowPass N' (lowPass N f) x = lowPass N f x := by
  have hN' : 0 < N' := lt_of_lt_of_le (mul_pos (by norm_num) hN) hNN'
  apply lowPass_comp_kernel N' N N hN' hN D f hf hw x
  exact lpKernelSchwartz_convolution N N' hN hN' hNN'

/-- Reproducing identity with the two projections in the opposite order. -/
theorem lowPass_lowPass_of_le' (N N' : ℝ) (hN : 0 < N)
    (hNN' : 9 / 8 * N ≤ N') (D : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hw : weightedL1 D f < ⊤) (x : ℝ) :
    lowPass N (lowPass N' f) x = lowPass N f x := by
  have hN' : 0 < N' := lt_of_lt_of_le (mul_pos (by norm_num) hN) hNN'
  apply lowPass_comp_kernel N N' N hN hN' D f hf hw x
  intro t
  let g : ℝ → ℂ := fun y => lpKernel N y * lpKernel N' (t - y)
  have hreverse :
      (∫ y : ℝ, lpKernel N (t - y) * lpKernel N' y) =
        ∫ y : ℝ, lpKernel N' (t - y) * lpKernel N y := by
    calc
      _ = ∫ y : ℝ, g (t - y) := by
        congr 1
        funext y
        dsimp [g]
        congr 1
        ring_nf
      _ = ∫ y : ℝ, g y := by
        simpa [g, Homeomorph.toMeasurableEquiv, Homeomorph.coe_subLeft,
          sub_sub_cancel] using
          (volume.measurePreserving_sub_left t).integral_comp'
            (f := (Homeomorph.subLeft t).toMeasurableEquiv) g
      _ = ∫ y : ℝ, lpKernel N' (t - y) * lpKernel N y := by
        congr 1
        funext y
        dsimp [g]
        ring
  exact hreverse.trans (lpKernelSchwartz_convolution N N' hN hN' hNN' t)

/-- Reproducing identity after differentiating the outer projection. -/
theorem lowPassD_lowPass_of_le (k : ℕ) (N N' : ℝ) (hN : 0 < N)
    (hNN' : 9 / 8 * N ≤ N') (D : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hw : weightedL1 D f < ⊤) (x : ℝ) :
    lowPassD k N' (lowPass N f) x = lowPassD k N f x := by
  have hN' : 0 < N' := lt_of_lt_of_le (mul_pos (by norm_num) hN) hNN'
  apply lowPassD_comp_kernel k N' N N hN' hN D f hf hw x
  exact lpKernelD_kernel_convolution k N N' hN hN' hNN'

/-- Weighted `L¹` boundedness of the low-pass projections, uniformly for `N ≥ 1`. -/
theorem weightedL1_lowPass_le (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      weightedL1 D (lowPass N f) ≤ ENNReal.ofReal C * weightedL1 D f := by
  obtain ⟨Cmom, hCmom, hmoment⟩ := lpKernel_weighted_moment D hD
  let c : ℝ := 2 ^ (D / 2)
  have hc : 0 < c := by
    dsimp [c]
    exact Real.rpow_pos_of_pos (by norm_num) _
  let C : ℝ := c * Cmom
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hc hCmom
  refine ⟨C, hC, ?_⟩
  intro N hN f hf
  by_cases htop : weightedL1 D f = ⊤
  · have hCenn : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hC
    simp [htop, hCenn]
  have hw : weightedL1 D f < ⊤ := lt_top_iff_ne_top.mpr htop
  have hWinput := integrable_weightedInput D f hf hw
  have hW := hWinput.norm
  obtain ⟨Ck, hCk, hkernel⟩ := lpKernel_weighted_bound N (D + 2) (by
    have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
    exact hNpos)
  let G : ℝ → ℝ := fun u => ‖lpKernel N u‖ * jp u ^ D
  have hGcont : Continuous G := by
    have hKcont : Continuous (lpKernel N) := by
      change Continuous (fun u : ℝ => (N : ℂ) * lpKernelOne (N * u))
      fun_prop
    have hJcont : Continuous jp := by fun_prop [jp]
    have hpow : Continuous fun u : ℝ => jp u ^ D :=
      hJcont.rpow_const fun u => Or.inl (jp_pos u).ne'
    exact hKcont.norm.mul hpow
  have hGbound (u : ℝ) : G u ≤ Ck * jp u ^ (-2 : ℝ) := by
    have hcancel : jp u ^ (-(D + 2)) * jp u ^ D = jp u ^ (-2 : ℝ) := by
      rw [← Real.rpow_add (jp_pos u), show -(D + 2) + D = (-2 : ℝ) by ring]
    calc
      G u ≤ (Ck * jp u ^ (-(D + 2))) * jp u ^ D := by
        dsimp [G]
        exact mul_le_mul_of_nonneg_right (hkernel u)
          (Real.rpow_nonneg (jp_pos u).le _)
      _ = Ck * jp u ^ (-2 : ℝ) := by rw [mul_assoc, hcancel]
  have hGnonneg (u : ℝ) : 0 ≤ G u := by
    dsimp [G]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (jp_pos u).le _)
  have hGint : Integrable G volume := by
    have hJ := integrable_jp_neg_two
    have hGmeas : AEStronglyMeasurable G volume := hGcont.aestronglyMeasurable
    apply (hJ.const_mul Ck).mono' hGmeas
    filter_upwards with u
    calc
      ‖G u‖ = G u := Real.norm_of_nonneg (hGnonneg u)
      _ ≤ Ck * jp u ^ (-2 : ℝ) := hGbound u
  have hGennMeas : Measurable (fun u : ℝ => ENNReal.ofReal (G u)) :=
    ENNReal.measurable_ofReal.comp hGcont.measurable
  have hWenn : AEMeasurable (fun z : ℝ => ‖weightedInput D f z‖ₑ) volume :=
    hWinput.aestronglyMeasurable.enorm
  let phi : ℝ × ℝ → ℝ := fun p => G (p.1 - p.2) *
    ‖weightedInput D f p.2‖
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (phi p)
  have hphiMeas : AEStronglyMeasurable phi (volume.prod volume) := by
    have hGsub : Continuous fun p : ℝ × ℝ => G (p.1 - p.2) :=
      hGcont.comp (continuous_fst.sub continuous_snd)
    exact hGsub.aestronglyMeasurable.mul (hW.aestronglyMeasurable.comp_snd)
  have hFmeas : AEMeasurable F (volume.prod volume) := by
    exact ENNReal.measurable_ofReal.comp_aemeasurable hphiMeas.aemeasurable
  have hphiInt (x : ℝ) :
      Integrable (fun z : ℝ => G (x - z) * ‖weightedInput D f z‖) volume := by
    let phix : ℝ → ℝ := fun z => G (x - z) * ‖weightedInput D f z‖
    have hmeas : AEStronglyMeasurable phix volume := by
      have hGx : Continuous fun z : ℝ => G (x - z) :=
        hGcont.comp (continuous_const.sub continuous_id)
      exact hGx.aestronglyMeasurable.mul hW.aestronglyMeasurable
    have hJle (z : ℝ) : jp (x - z) ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (jp_one_le (x - z)) (by norm_num)
    have hbound (z : ℝ) : ‖phix z‖ ≤ Ck * ‖weightedInput D f z‖ := by
      have hWnonneg : 0 ≤ ‖weightedInput D f z‖ := norm_nonneg _
      have hGnn := hGnonneg (x - z)
      rw [Real.norm_of_nonneg (mul_nonneg hGnn hWnonneg)]
      calc
        G (x - z) * ‖weightedInput D f z‖ ≤
            (Ck * jp (x - z) ^ (-2 : ℝ)) * ‖weightedInput D f z‖ :=
          mul_le_mul_of_nonneg_right (hGbound _) hWnonneg
        _ ≤ Ck * ‖weightedInput D f z‖ := by
          calc
            (Ck * jp (x - z) ^ (-2 : ℝ)) * ‖weightedInput D f z‖ =
                Ck * (jp (x - z) ^ (-2 : ℝ) * ‖weightedInput D f z‖) := by ring
            _ ≤ Ck * ‖weightedInput D f z‖ :=
              mul_le_mul_of_nonneg_left
                (by simpa only [one_mul] using
                  mul_le_mul_of_nonneg_right (hJle z) hWnonneg) hCk.le
    apply (hW.const_mul Ck).mono' hmeas
    filter_upwards with z
    exact hbound z
  have hpoint (x : ℝ) :
      ‖weightedInput D (lowPass N f) x‖ₑ ≤
        ENNReal.ofReal c * ∫⁻ z : ℝ, F (x, z) := by
    have hreal := weightedInput_lowPass_pointwise D hD N
      (lt_of_lt_of_le (by norm_num) hN) f hf hw x
    have hnonneg (z : ℝ) :
        0 ≤ G (x - z) * ‖weightedInput D f z‖ :=
      mul_nonneg (hGnonneg _) (norm_nonneg _)
    have hlin : ∫⁻ z : ℝ, F (x, z) =
        ENNReal.ofReal (∫ z : ℝ,
          G (x - z) * ‖weightedInput D f z‖) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hphiInt x)
        (Filter.Eventually.of_forall hnonneg)]
    calc
      ‖weightedInput D (lowPass N f) x‖ₑ =
          ENNReal.ofReal ‖weightedInput D (lowPass N f) x‖ := by
        rw [← ofReal_norm]
      _ ≤ ENNReal.ofReal (c *
          ∫ z : ℝ, G (x - z) * ‖weightedInput D f z‖) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal c *
          ENNReal.ofReal (∫ z : ℝ,
            G (x - z) * ‖weightedInput D f z‖) := by
        rw [ENNReal.ofReal_mul hc.le]
      _ = ENNReal.ofReal c * ∫⁻ z : ℝ, F (x, z) := by rw [← hlin]
  have hdouble : ∫⁻ x : ℝ, ∫⁻ z : ℝ, F (x, z) =
      ENNReal.ofReal (∫ z : ℝ, G z) * weightedL1 D f := by
    rw [lintegral_lintegral_swap hFmeas]
    have hfactor (x z : ℝ) : F (x, z) =
        ENNReal.ofReal (G (x - z)) * ‖weightedInput D f z‖ₑ := by
      dsimp [F, phi]
      rw [ENNReal.ofReal_mul (hGnonneg _), ← ofReal_norm]
    have hinner (z : ℝ) : ∫⁻ x : ℝ, F (x, z) =
        ENNReal.ofReal (∫ u : ℝ, G u) * ‖weightedInput D f z‖ₑ := by
      have hGshift := lintegral_shift (fun u : ℝ => ENNReal.ofReal (G u)) z
        hGennMeas
      rw [show (fun x : ℝ => F (x, z)) = fun x =>
          ENNReal.ofReal (G (x - z)) * ‖weightedInput D f z‖ₑ by
            funext x
            exact hfactor x z]
      calc
        _ = (∫⁻ x : ℝ, ENNReal.ofReal (G (x - z))) *
            ‖weightedInput D f z‖ₑ :=
          lintegral_mul_const _ (hGennMeas.comp (measurable_sub_const z))
        _ = ENNReal.ofReal (∫ u : ℝ, G u) * ‖weightedInput D f z‖ₑ := by
          rw [hGshift, ← ofReal_integral_eq_lintegral_ofReal hGint
            (Filter.Eventually.of_forall hGnonneg)]
    calc
      (∫⁻ z : ℝ, ∫⁻ x : ℝ, F (x, z)) =
          ∫⁻ z : ℝ, ENNReal.ofReal (∫ u : ℝ, G u) *
            ‖weightedInput D f z‖ₑ := by
        congr 1
        funext z
        exact hinner z
      _ = ENNReal.ofReal (∫ u : ℝ, G u) *
          ∫⁻ z : ℝ, ‖weightedInput D f z‖ₑ :=
        lintegral_const_mul'' _ hWenn
      _ = ENNReal.ofReal (∫ u : ℝ, G u) * weightedL1 D f := by
        rw [← weightedL1_eq_lintegral_weightedInput]
  have hmain : weightedL1 D (lowPass N f) ≤
      ENNReal.ofReal c *
        (ENNReal.ofReal (∫ z : ℝ, G z) * weightedL1 D f) := by
    rw [weightedL1_eq_lintegral_weightedInput]
    calc
      (∫⁻ x : ℝ, ‖weightedInput D (lowPass N f) x‖ₑ) ≤
          ∫⁻ x : ℝ, ENNReal.ofReal c * ∫⁻ z : ℝ, F (x, z) :=
        lintegral_mono hpoint
      _ = ENNReal.ofReal c * ∫⁻ x : ℝ, ∫⁻ z : ℝ, F (x, z) :=
        lintegral_const_mul'' _ (hFmeas.lintegral_prod_right)
      _ = ENNReal.ofReal c *
          (ENNReal.ofReal (∫ z : ℝ, G z) * weightedL1 D f) := by rw [hdouble]
  have hmomentENN : ENNReal.ofReal (∫ z : ℝ, G z) ≤ ENNReal.ofReal Cmom :=
    ENNReal.ofReal_le_ofReal (hmoment N hN)
  have hfinal : ENNReal.ofReal c *
      (ENNReal.ofReal (∫ z : ℝ, G z) * weightedL1 D f) ≤
        ENNReal.ofReal C * weightedL1 D f := by
    dsimp [C]
    rw [ENNReal.ofReal_mul hc.le]
    calc
      ENNReal.ofReal c *
          (ENNReal.ofReal (∫ z : ℝ, G z) * weightedL1 D f) ≤
          ENNReal.ofReal c * (ENNReal.ofReal Cmom * weightedL1 D f) := by
        gcongr
      _ = (ENNReal.ofReal c * ENNReal.ofReal Cmom) * weightedL1 D f := by
        rw [mul_assoc]
  exact hmain.trans hfinal

end InfiniteVolume

end
