module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Littlewood–Paley symbol and kernels

The bump `ρ` (source line 196), its rescaling as a Schwartz function and the kernels
`K₁ = 𝓕⁻(ρ(2π ·))`, `K_{≤N}(x) = N K₁(N x)` (source (2.4)).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff FourierTransform SchwartzMap

namespace InfiniteVolume

/-- The bump data of `ρ` (source line 196): `rIn = 1`, `rOut = 9/8`, centre `0`. -/
noncomputable def lpBumpData : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 9 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The Littlewood–Paley symbol `ρ`: smooth, even, `[0, 1]`-valued, `= 1` on `[-1, 1]`,
`= 0` outside `(-9/8, 9/8)` (source line 196). -/
noncomputable def lpBump (ξ : ℝ) : ℝ := lpBumpData ξ

theorem hasCompactSupport_lpBump_scaled :
    HasCompactSupport fun η : ℝ ↦ ((lpBump (2 * Real.pi * η) : ℝ) : ℂ) := by
  have h : HasCompactSupport fun η : ℝ ↦ lpBump ((2 * Real.pi) • η) :=
    lpBumpData.hasCompactSupport.comp_smul (by positivity)
  exact h.comp_left (g := fun r : ℝ ↦ (r : ℂ)) (by simp)

theorem contDiff_lpBump_scaled :
    ContDiff ℝ ∞ fun η : ℝ ↦ ((lpBump (2 * Real.pi * η) : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp
    (lpBumpData.contDiff.comp (contDiff_const.mul contDiff_id))

/-- `η ↦ ρ(2πη)`, the symbol in Mathlib's frequency variable, as a Schwartz function. -/
noncomputable def lpBumpSchwartz : 𝓢(ℝ, ℂ) :=
  hasCompactSupport_lpBump_scaled.toSchwartzMap contDiff_lpBump_scaled

/-- `K₁ = 𝓕⁻(ρ(2π ·))`, i.e. `K₁(x) = (2π)⁻¹ ∫ ρ(ξ) e^{iξx} dξ` (source (2.4), N = 1). -/
noncomputable def lpKernelOne : 𝓢(ℝ, ℂ) := 𝓕⁻ lpBumpSchwartz

/-- `K_{≤N}(x) = N K₁(N x)` (source (2.4), lines 202–204). -/
noncomputable def lpKernel (N x : ℝ) : ℂ := (N : ℂ) * lpKernelOne (N * x)

theorem lpBump_nonneg (ξ : ℝ) : 0 ≤ lpBump ξ := by
  exact lpBumpData.nonneg

theorem lpBump_le_one (ξ : ℝ) : lpBump ξ ≤ 1 := by
  exact lpBumpData.le_one

theorem lpBump_eq_one {ξ : ℝ} (h : |ξ| ≤ 1) : lpBump ξ = 1 := by
  apply lpBumpData.one_of_mem_closedBall
  simpa [lpBumpData, Real.norm_eq_abs] using h

theorem lpBump_eq_zero {ξ : ℝ} (h : 9 / 8 ≤ |ξ|) : lpBump ξ = 0 := by
  apply lpBumpData.zero_of_le_dist
  simpa [lpBumpData, Real.norm_eq_abs] using h

theorem lpBump_neg (ξ : ℝ) : lpBump (-ξ) = lpBump ξ := by
  exact lpBumpData.neg ξ

theorem contDiff_lpBump : ContDiff ℝ ∞ lpBump := by
  change ContDiff ℝ ∞ (fun ξ : ℝ => lpBumpData ξ)
  exact lpBumpData.contDiff

private theorem schwartz_decay_bound (f : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ A := by
  let s0 := SchwartzMap.seminorm ℝ 0 0 f
  let sA := SchwartzMap.seminorm ℝ A 0 f
  refine ⟨2 ^ A * (s0 + sA + 1), by positivity, ?_⟩
  intro x
  have h0 : ‖f x‖ ≤ s0 := by
    simpa [s0] using SchwartzMap.norm_le_seminorm ℝ f x
  have hA : |x| ^ A * ‖f x‖ ≤ sA := by
    simpa [sA] using f.le_seminorm' ℝ A 0 x
  have hpow := add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) (abs_nonneg x) A
  have hsum : (1 + |x|) ^ A ≤ 2 ^ A * (1 + |x| ^ A) := by
    calc
      (1 + |x|) ^ A ≤ 2 ^ (A - 1) * (1 ^ A + |x| ^ A) := hpow
      _ ≤ 2 ^ A * (1 + |x| ^ A) := by
        have hpow2 : 2 ^ (A - 1) ≤ (2 : ℝ) ^ A := by
          cases A with
          | zero => simp
          | succ n => simp [pow_succ]
        have hpos : 0 ≤ 1 + |x| ^ A := by positivity
        simpa using mul_le_mul_of_nonneg_right hpow2 hpos
  have hweighted : (1 + |x|) ^ A * ‖f x‖ ≤ 2 ^ A * (s0 + sA) := by
    calc
      (1 + |x|) ^ A * ‖f x‖ ≤ (2 ^ A * (1 + |x| ^ A)) * ‖f x‖ :=
        mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
      _ = 2 ^ A * (‖f x‖ + |x| ^ A * ‖f x‖) := by ring
      _ ≤ 2 ^ A * (s0 + sA) := by
        gcongr
  apply (le_div_iff₀ (by positivity : 0 < (1 + |x|) ^ A)).2
  calc
    ‖f x‖ * (1 + |x|) ^ A ≤ 2 ^ A * (s0 + sA) := by simpa [mul_comm] using hweighted
    _ ≤ 2 ^ A * (s0 + sA + 1) := by
      exact mul_le_mul_of_nonneg_left
        (by linarith : s0 + sA ≤ s0 + sA + 1) (by positivity : 0 ≤ (2 : ℝ) ^ A)

theorem lpKernel_norm_le (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N → ∀ x : ℝ,
      ‖lpKernel N x‖ ≤ C * N / (1 + N * |x|) ^ A := by
  obtain ⟨C, hC, hdecay⟩ := schwartz_decay_bound lpKernelOne A
  refine ⟨C, hC, ?_⟩
  intro N hN x
  have hscaled := hdecay (N * x)
  have habs : |N * x| = N * |x| := by rw [abs_mul, abs_of_pos hN]
  rw [habs] at hscaled
  rw [lpKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  calc
    N * ‖lpKernelOne (N * x)‖ ≤ N * (C / (1 + N * |x|) ^ A) :=
      mul_le_mul_of_nonneg_left hscaled hN.le
    _ = C * N / (1 + N * |x|) ^ A := by ring

private theorem lpKernelOne_deriv_bound_near (A : ℕ) (D : ℝ)
    (hD : 0 < D) (hdecay : ∀ t : ℝ,
      ‖(SchwartzMap.derivCLM ℝ ℂ lpKernelOne) t‖ ≤ D / (1 + |t|) ^ A)
    (u t : ℝ) (hnear : |u - t| ≤ 1) :
      ‖(SchwartzMap.derivCLM ℝ ℂ lpKernelOne) t‖ ≤
        D * 2 ^ A / (1 + |u|) ^ A := by
  have hweight : 1 + |u| ≤ 2 * (1 + |t|) := by
    have htriangle : |u| ≤ |u - t| + |t| := by
      calc
        |u| = |(u - t) + t| := by congr 1; ring
        _ ≤ |u - t| + |t| := by
          simpa only [Real.norm_eq_abs] using (norm_add_le (u - t) t)
    linarith [abs_nonneg t]
  have hpow : (1 + |u|) ^ A ≤ 2 ^ A * (1 + |t|) ^ A := by
    calc
      (1 + |u|) ^ A ≤ (2 * (1 + |t|)) ^ A := by gcongr
      _ = 2 ^ A * (1 + |t|) ^ A := by rw [mul_pow]
  apply (le_div_iff₀ (by positivity : 0 < (1 + |u|) ^ A)).2
  calc
    ‖(SchwartzMap.derivCLM ℝ ℂ lpKernelOne) t‖ * (1 + |u|) ^ A ≤
        (D / (1 + |t|) ^ A) * (1 + |u|) ^ A :=
      mul_le_mul_of_nonneg_right (hdecay t) (by positivity)
    _ ≤ D * 2 ^ A := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < (1 + |t|) ^ A)).2
      calc
        D * (1 + |u|) ^ A ≤ D * (2 ^ A * (1 + |t|) ^ A) :=
          mul_le_mul_of_nonneg_left hpow hD.le
        _ = (D * 2 ^ A) * (1 + |t|) ^ A := by ring

private theorem lpKernelOne_sub_norm_le (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℝ, |u - v| ≤ 1 →
      ‖lpKernelOne u - lpKernelOne v‖ ≤ C * |u - v| / (1 + |u|) ^ A := by
  let f' := SchwartzMap.derivCLM ℝ ℂ lpKernelOne
  obtain ⟨D, hD, hdecay⟩ := schwartz_decay_bound f' A
  refine ⟨D * 2 ^ A, mul_pos hD (by positivity), ?_⟩
  intro u v huv
  by_cases huv' : u ≤ v
  · have hf : ∀ t ∈ Set.Icc u v,
        HasDerivWithinAt lpKernelOne (f' t) (Set.Icc u v) t := by
      intro t ht
      exact (lpKernelOne.hasDerivAt t).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Ico u v,
        ‖f' t‖ ≤ D * 2 ^ A / (1 + |u|) ^ A := by
      intro t ht
      have hnear : |u - t| ≤ 1 := by
        calc
          |u - t| = t - u := by rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]; ring
          _ ≤ v - u := sub_le_sub_right ht.2.le u
          _ = |u - v| := by rw [abs_of_nonpos (sub_nonpos.mpr huv')]; ring
          _ ≤ 1 := huv
      simpa only [f'] using lpKernelOne_deriv_bound_near A D hD
        (fun s => by simpa [f'] using hdecay s) u t hnear
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound v
      ⟨huv', le_rfl⟩
    calc
      ‖lpKernelOne u - lpKernelOne v‖ = ‖lpKernelOne v - lpKernelOne u‖ := by
        rw [norm_sub_rev]
      _ ≤ D * 2 ^ A / (1 + |u|) ^ A * (v - u) := hseg
      _ = D * 2 ^ A * |u - v| / (1 + |u|) ^ A := by
        rw [abs_of_nonpos (by linarith : u - v ≤ 0)]
        ring
  · have hvu : v ≤ u := le_of_not_ge huv'
    have hf : ∀ t ∈ Set.Icc v u,
        HasDerivWithinAt lpKernelOne (f' t) (Set.Icc v u) t := by
      intro t ht
      exact (lpKernelOne.hasDerivAt t).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Ico v u,
        ‖f' t‖ ≤ D * 2 ^ A / (1 + |u|) ^ A := by
      intro t ht
      have hnear : |u - t| ≤ 1 := by
        calc
          |u - t| = u - t := by rw [abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
          _ ≤ u - v := sub_le_sub_left ht.1 u
          _ = |u - v| := by rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
          _ ≤ 1 := huv
      simpa only [f'] using lpKernelOne_deriv_bound_near A D hD
        (fun s => by simpa [f'] using hdecay s) u t hnear
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound u
      ⟨hvu, le_rfl⟩
    calc
      ‖lpKernelOne u - lpKernelOne v‖ ≤ D * 2 ^ A / (1 + |u|) ^ A * (u - v) := hseg
      _ = D * 2 ^ A * |u - v| / (1 + |u|) ^ A := by
        rw [abs_of_nonneg (by linarith : 0 ≤ u - v)]
        ring

theorem lpKernel_sub_norm_le (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N → ∀ x y : ℝ, |x - y| ≤ N⁻¹ →
      ‖lpKernel N x - lpKernel N y‖ ≤ C * N ^ 2 * |x - y| / (1 + N * |x|) ^ A := by
  obtain ⟨C, hC, hsub⟩ := lpKernelOne_sub_norm_le A
  refine ⟨C, hC, ?_⟩
  intro N hN x y hxy
  have hdist : |N * x - N * y| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos hN]
    calc
      N * |x - y| ≤ N * N⁻¹ := mul_le_mul_of_nonneg_left hxy hN.le
      _ = 1 := by field_simp
  have hscaled : ‖lpKernel N x - lpKernel N y‖ =
      N * ‖lpKernelOne (N * x) - lpKernelOne (N * y)‖ := by
    change ‖(N : ℂ) * lpKernelOne (N * x) - (N : ℂ) * lpKernelOne (N * y)‖ = _
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have habs : |N * x| = N * |x| := by rw [abs_mul, abs_of_pos hN]
  rw [hscaled]
  have hsub' := hsub (N * x) (N * y) hdist
  rw [habs] at hsub'
  calc
    N * ‖lpKernelOne (N * x) - lpKernelOne (N * y)‖ ≤
        N * (C * |N * x - N * y| / (1 + N * |x|) ^ A) :=
      mul_le_mul_of_nonneg_left hsub' hN.le
    _ = C * N ^ 2 * |x - y| / (1 + N * |x|) ^ A := by
      rw [← mul_sub, abs_mul, abs_of_pos hN]
      ring

theorem integrable_lpKernel (N : ℝ) : Integrable (lpKernel N) := by
  by_cases hN : N = 0
  · have hzero : lpKernel N = 0 := by
      funext x
      simp [lpKernel, hN]
    rw [hzero]
    exact integrable_zero ℝ ℂ volume
  · change Integrable (fun x : ℝ => (N : ℂ) * lpKernelOne (N * x))
    exact (lpKernelOne.integrable.comp_mul_left' hN).const_mul (N : ℂ)

/-- Evaluation of the Schwartz realization of the rescaled bump. -/
private theorem lpBumpSchwartz_apply (η : ℝ) :
    lpBumpSchwartz η = (lpBump (2 * Real.pi * η) : ℂ) := rfl

/-- The multiplier of `lpKernel` is the rescaled Littlewood–Paley bump. -/
theorem integral_lpKernel_mul_exp (N : ℝ) (hN : 0 < N) (ξ : ℝ) :
    ∫ z : ℝ, lpKernel N z * Complex.exp (-(Complex.I * ξ * z)) = (lpBump (ξ / N) : ℂ) := by
  let g : ℝ → ℂ := fun t => lpKernelOne t * Complex.exp (-(Complex.I * (ξ / N) * t))
  have hscale (z : ℝ) :
      -(Complex.I * ξ * z) = -(Complex.I * (ξ / N) * (N * z)) := by
    field_simp [hN.ne']
  have hchange :
      ∫ z : ℝ, lpKernel N z * Complex.exp (-(Complex.I * ξ * z)) = ∫ t : ℝ, g t := by
    calc
      ∫ z : ℝ, lpKernel N z * Complex.exp (-(Complex.I * ξ * z)) =
          ∫ z : ℝ, N • g (N * z) := by
        apply integral_congr_ae
        filter_upwards with z
        dsimp [g]
        rw [lpKernel, hscale z]
        push_cast
        ring
      _ = N • ∫ z : ℝ, g (N * z) := by rw [integral_smul]
      _ = N • ((|N⁻¹| : ℝ) • ∫ t : ℝ, g t) := by
        rw [MeasureTheory.Measure.integral_comp_mul_left]
      _ = ∫ t : ℝ, g t := by
        have hfactor : N * |N⁻¹| = 1 := by
          rw [abs_of_pos (inv_pos.mpr hN)]
          field_simp [hN.ne']
        rw [smul_smul, hfactor, one_smul]
  let w : ℝ := ξ / (2 * Real.pi * N)
  have hinv : 𝓕 lpKernelOne = lpBumpSchwartz := by
    simpa only [lpKernelOne] using
      (FourierTransform.fourier_fourierInv_eq lpBumpSchwartz)
  have heval := congrArg (fun f : 𝓢(ℝ, ℂ) => f w) hinv
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul] at heval
  have hexp (t : ℝ) :
      -(Complex.I * (ξ / N) * t) = (↑(-2 * Real.pi * t * w) : ℂ) * Complex.I := by
    dsimp [w]
    push_cast
    field_simp [hN.ne']
  have hFourier : ∫ t : ℝ, g t = lpBumpSchwartz w := by
    calc
      ∫ t : ℝ, g t =
          ∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I) • lpKernelOne t := by
        apply integral_congr_ae
        filter_upwards with t
        dsimp [g]
        rw [hexp t]
        ring
      _ = lpBumpSchwartz w := heval
  have hw : 2 * Real.pi * w = ξ / N := by
    dsimp [w]
    field_simp [hN.ne']
  calc
    ∫ z : ℝ, lpKernel N z * Complex.exp (-(Complex.I * ξ * z)) =
        lpBumpSchwartz w := hchange.trans hFourier
    _ = (lpBump (ξ / N) : ℂ) := by
      rw [lpBumpSchwartz_apply, hw]

theorem integral_lpKernel (N : ℝ) (hN : 0 < N) : ∫ z : ℝ, lpKernel N z = 1 := by
  have h := integral_lpKernel_mul_exp N hN 0
  simpa [lpBump_eq_one (ξ := 0) (by norm_num)] using h

end InfiniteVolume
