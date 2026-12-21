module

public import InfiniteVolume.LittlewoodPaley.Operators
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Derivatives of Littlewood–Paley kernels and projections

`∂ₓ^k K_{≤N}`, `∂ₓ^k P_{≤N}` and `∂ₓ^k P_{2^j}` as explicit kernel integrals
(source lines 263, 348–355, 888–890, 1507–1513).

Junk-value conventions: for `N ≤ 0` the kernel `lpKernelD k N` is not `∂ₓ^k K_{≤N}`
(every lemma assumes `0 < N`, except `hasDerivAt_lpKernelD`, which holds for all `N`);
`lowPassD` is a Bochner integral, hence `0` where the integrand is not integrable.
-/

@[expose] public section

open MeasureTheory
open Filter
open Topology
open scoped SchwartzMap

namespace InfiniteVolume

/-- `K₁^{(k)}`, the `k`-th derivative of the unit-scale kernel `K₁ = 𝓕⁻(ρ(2π·))`. -/
noncomputable def lpKernelDeriv (k : ℕ) : 𝓢(ℝ, ℂ) :=
  (SchwartzMap.derivCLM ℝ ℂ)^[k] lpKernelOne

/-- `∂ₓ^k K_{≤N}(x) = N^{k+1} K₁^{(k)}(N x)`. -/
noncomputable def lpKernelD (k : ℕ) (N x : ℝ) : ℂ :=
  (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * x)

/-- `∂ₓ^k P_{≤N} f = (∂ₓ^k K_{≤N}) * f` (Bochner integral, as `lowPass`). -/
noncomputable def lowPassD (k : ℕ) (N : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, lpKernelD k N (x - y) * f y

/-- `∂ₓ^k P_{2^j}` (same dyadic convention as `lpBlock`). -/
noncomputable def lpBlockD (k : ℕ) : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, f, x => lowPassD k 1 f x
  | j + 1, f, x => lowPassD k (2 ^ (j + 1)) f x - lowPassD k (2 ^ j) f x

private theorem schwartz_norm_decay_bound (f : 𝓢(ℝ, ℂ)) (A : ℕ) :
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
      _ ≤ 2 ^ A * (s0 + sA) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 hA) (by positivity)
  apply (le_div_iff₀ (by positivity : 0 < (1 + |x|) ^ A)).2
  calc
    ‖f x‖ * (1 + |x|) ^ A ≤ 2 ^ A * (s0 + sA) := by
      simpa [mul_comm] using hweighted
    _ ≤ 2 ^ A * (s0 + sA + 1) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem lpKernelDeriv_succ_apply (k : ℕ) (x : ℝ) :
    deriv (lpKernelDeriv k) x = lpKernelDeriv (k + 1) x := by
  simp [lpKernelDeriv, Function.iterate_succ_apply', SchwartzMap.derivCLM_apply]

private theorem integrable_lpKernelD (k : ℕ) (N : ℝ) (hN : 0 < N) :
    Integrable (lpKernelD k N) volume := by
  change Integrable (fun x : ℝ => (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * x)) volume
  have hcomp : Integrable (fun x : ℝ => lpKernelDeriv k (N * x)) volume :=
    (lpKernelDeriv k).integrable.comp_mul_left' hN.ne'
  exact hcomp.const_mul ((N : ℂ) ^ (k + 1))

private lemma jp_le_one_add_abs (x : ℝ) : jp x ≤ 1 + |x| := by
  unfold jp
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [sq_abs x, abs_nonneg x]

private lemma jp_sq (x : ℝ) : jp x ^ 2 = 1 + x ^ 2 := by
  rw [jp, Real.sq_sqrt]
  positivity

private lemma jp_one_le (x : ℝ) : 1 ≤ jp x := by
  have hnonneg : 0 ≤ jp x := by unfold jp; positivity
  nlinarith [jp_sq x]

private lemma jp_abs_le (x : ℝ) : |x| ≤ jp x := by
  have hnonneg : 0 ≤ jp x := by unfold jp; positivity
  nlinarith [jp_sq x, sq_abs x]


theorem lpKernelD_zero (N x : ℝ) : lpKernelD 0 N x = lpKernel N x := by
  simp [lpKernelD, lpKernelDeriv, lpKernel]

theorem lowPassD_zero (N : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    lowPassD 0 N f x = lowPass N f x := by
  simp [lowPassD, lowPass, lpKernelD_zero]

theorem lpBlockD_zero (j : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    lpBlockD 0 j f x = lpBlock j f x := by
  cases j <;> simp [lpBlockD, lpBlock, lowPassD_zero]

/-- Decay of the derivative kernels in the proof of Lemma 2.5 (`prelim:lem-PR-weight`,
lines 348–351), all orders. -/
theorem lpKernelD_norm_le (k A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N → ∀ x : ℝ,
      ‖lpKernelD k N x‖ ≤ C * N ^ (k + 1) / (1 + N * |x|) ^ A := by
  obtain ⟨C, hC, hdecay⟩ := schwartz_norm_decay_bound (lpKernelDeriv k) A
  refine ⟨C, hC, ?_⟩
  intro N hN x
  have hscale : ‖(N : ℂ) ^ (k + 1)‖ = N ^ (k + 1) := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have habs : |N * x| = N * |x| := by rw [abs_mul, abs_of_pos hN]
  calc
    ‖lpKernelD k N x‖ = N ^ (k + 1) * ‖lpKernelDeriv k (N * x)‖ := by
      rw [lpKernelD, norm_mul, hscale]
    _ ≤ N ^ (k + 1) * (C / (1 + N * |x|) ^ A) := by
      gcongr
      simpa [habs] using hdecay (N * x)
    _ = C * N ^ (k + 1) / (1 + N * |x|) ^ A := by ring

private theorem jp_rpow_denominator_bound {D N : ℝ} (hD : 0 ≤ D) (hN : 0 < N)
    (A : ℕ) (hA : D ≤ A) (z : ℝ) :
    jp z ^ D / (1 + N * |z|) ^ A ≤ max 1 N⁻¹ ^ D := by
  let M := max 1 N⁻¹
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMN : 1 ≤ M * N := by
    by_cases h : 1 ≤ N
    · calc
        1 ≤ N := h
        _ ≤ M * N := by
          have hN0 : 0 ≤ N := le_trans (by norm_num) h
          nlinarith [mul_le_mul_of_nonneg_right hM1 hN0]
    · have hInv : N⁻¹ ≤ M := le_max_right _ _
      have hpos : 0 < N := hN
      have hmul := mul_le_mul_of_nonneg_right hInv hpos.le
      have hEq : N⁻¹ * N = 1 := by field_simp [hpos.ne']
      nlinarith
  have hbase : 1 + |z| ≤ M * (1 + N * |z|) := by
    have hz : 0 ≤ |z| := abs_nonneg z
    nlinarith [mul_nonneg (sub_nonneg.mpr hM1) hz,
      mul_nonneg (sub_nonneg.mpr hMN) hz]
  have hjp : 0 ≤ jp z := by unfold jp; positivity
  have hbase0 : 0 ≤ 1 + N * |z| := by positivity
  have hbase1 : 1 ≤ 1 + N * |z| := by
    nlinarith [mul_nonneg (le_of_lt hN) (abs_nonneg z)]
  have hM0 : 0 ≤ M := le_trans (by norm_num) hM1
  have hpow : (1 + |z|) ^ D ≤ (M * (1 + N * |z|)) ^ D :=
    Real.rpow_le_rpow (by positivity) hbase hD
  have hmul : (M * (1 + N * |z|)) ^ D = M ^ D * (1 + N * |z|) ^ D :=
    Real.mul_rpow hM0 hbase0
  have hexp : (1 + N * |z|) ^ D ≤ (1 + N * |z|) ^ A := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hbase1 hA
  have hnum : jp z ^ D ≤ M ^ D * (1 + N * |z|) ^ A := by
    calc
      jp z ^ D ≤ (1 + |z|) ^ D :=
        Real.rpow_le_rpow hjp (by
          calc
            jp z ≤ 1 + |z| := jp_le_one_add_abs z) hD
      _ ≤ M ^ D * (1 + N * |z|) ^ D := by rw [← hmul]; exact hpow
      _ ≤ M ^ D * (1 + N * |z|) ^ A :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hM0 D)
  apply (div_le_iff₀ (by positivity : 0 < (1 + N * |z|) ^ A)).2
  calc
    jp z ^ D ≤ M ^ D * (1 + N * |z|) ^ A := hnum
    _ = max 1 N⁻¹ ^ D * (1 + N * |z|) ^ A := by rfl

private theorem lpKernelD_local_weight_bound (k : ℕ) (N D x₀ : ℝ) (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, |x - x₀| ≤ 1 →
      ‖lpKernelD k N (x - y)‖ ≤ C * jp y ^ (-D) := by
  by_cases hD : 0 ≤ D
  · let A := Nat.ceil D
    have hA : D ≤ (A : ℝ) := by dsimp [A]; exact Nat.le_ceil D
    obtain ⟨K, hK, hkernel⟩ := lpKernelD_norm_le k A
    let M := max 1 N⁻¹
    have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hjpx₀ : 0 < jp x₀ := by
      have h := jp_one_le x₀
      linarith
    let C := K * N ^ (k + 1) * 2 ^ (D / 2) * (3 * jp x₀) ^ D * M ^ D + 1
    have hC : 0 < C := by
      dsimp [C]
      positivity
    refine ⟨C, hC, ?_⟩
    intro x y hx
    have hxabs : |x| ≤ |x₀| + 1 := by
      calc
        |x| = |x₀ + (x - x₀)| := by congr 1; ring
        _ ≤ |x₀| + |x - x₀| := abs_add_le _ _
        _ ≤ |x₀| + 1 := by linarith
    have hjpx : jp x ≤ 3 * jp x₀ := by
      calc
        jp x ≤ 1 + |x| := jp_le_one_add_abs x
        _ ≤ 2 + |x₀| := by linarith
        _ ≤ 3 * jp x₀ := by
          have h1 := jp_one_le x₀
          have h2 := jp_abs_le x₀
          nlinarith
    have hjp0 : 0 ≤ jp x := by unfold jp; positivity
    have hpxpow : jp x ^ D ≤ (3 * jp x₀) ^ D :=
      Real.rpow_le_rpow hjp0 hjpx hD
    have hpeetre := jp_rpow_le_peetre D hD x y
    have hkernel' := hkernel N hN (x - y)
    have hscalar := jp_rpow_denominator_bound hD hN A hA (y - x)
    have hweight : ‖lpKernelD k N (x - y)‖ * jp y ^ D ≤
        K * N ^ (k + 1) * 2 ^ (D / 2) * (3 * jp x₀) ^ D * M ^ D := by
      have hden : (1 + N * |x - y|) ^ A = (1 + N * |y - x|) ^ A := by
        rw [abs_sub_comm]
      calc
        ‖lpKernelD k N (x - y)‖ * jp y ^ D ≤
            (K * N ^ (k + 1) / (1 + N * |x - y|) ^ A) *
              (2 ^ (D / 2) * jp x ^ D * jp (y - x) ^ D) :=
          mul_le_mul hkernel' hpeetre
            (Real.rpow_nonneg (by unfold jp; positivity) D) (by positivity)
        _ = K * N ^ (k + 1) * 2 ^ (D / 2) * jp x ^ D *
              (jp (y - x) ^ D / (1 + N * |y - x|) ^ A) := by
          rw [hden]
          ring
        _ ≤ K * N ^ (k + 1) * 2 ^ (D / 2) * jp x ^ D * M ^ D := by
          gcongr
        _ ≤ K * N ^ (k + 1) * 2 ^ (D / 2) * (3 * jp x₀) ^ D * M ^ D := by
          gcongr
    have hjpy : 0 < jp y := by
      have h := jp_one_le y
      linarith
    have hdiv : ‖lpKernelD k N (x - y)‖ ≤ C / jp y ^ D := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hjpy D)).2
      calc
        ‖lpKernelD k N (x - y)‖ * jp y ^ D ≤
            K * N ^ (k + 1) * 2 ^ (D / 2) * (3 * jp x₀) ^ D * M ^ D := hweight
        _ ≤ C := by dsimp [C]; linarith
    calc
      ‖lpKernelD k N (x - y)‖ ≤ C / jp y ^ D := hdiv
      _ = C * jp y ^ (-D) := by
        rw [Real.rpow_neg hjpy.le]
        ring
  · obtain ⟨K, hK, hkernel⟩ := lpKernelD_norm_le k 0
    let C := K * N ^ (k + 1) + 1
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨C, hC, ?_⟩
    intro x y hx
    have hkernel' := hkernel N hN (x - y)
    have hjpy : 1 ≤ jp y := jp_one_le y
    have hpow : 1 ≤ jp y ^ (-D) := Real.one_le_rpow hjpy (by linarith)
    calc
      ‖lpKernelD k N (x - y)‖ ≤ K * N ^ (k + 1) := by simpa using hkernel'
      _ ≤ C := by dsimp [C]; linarith
      _ = C * 1 := by ring
      _ ≤ C * jp y ^ (-D) := mul_le_mul_of_nonneg_left hpow hC.le

theorem lpKernelD_weighted_bound (k : ℕ) (N D : ℝ) (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖lpKernelD k N x‖ ≤ C * jp x ^ (-D) := by
  obtain ⟨C, hC, hbound⟩ := lpKernelD_local_weight_bound k N D 0 hN
  refine ⟨C, hC, ?_⟩
  intro x
  have hx := hbound 0 (-x) (by simp)
  simpa [lpKernelD_zero, jp] using hx

private theorem integrable_jp_neg_mul_norm (D : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hw : weightedL1 D f < ⊤) :
    Integrable (fun y : ℝ => jp y ^ (-D) * ‖f y‖) volume := by
  have hjp : Continuous jp := by fun_prop [jp]
  have hweight : Continuous (fun y : ℝ => jp y ^ (-D)) :=
    hjp.rpow_const fun y => Or.inl (ne_of_gt (by unfold jp; positivity))
  have hmeas : AEStronglyMeasurable (fun y : ℝ => jp y ^ (-D) * ‖f y‖) volume :=
    hweight.aestronglyMeasurable.mul hf.norm
  have hEq : (∫⁻ y, ‖jp y ^ (-D) * ‖f y‖‖ₑ) = weightedL1 D f := by
    rw [weightedL1]
    apply lintegral_congr_ae
    filter_upwards with y
    have hnonneg : 0 ≤ jp y ^ (-D) := Real.rpow_nonneg (by unfold jp; positivity) _
    rw [enorm_mul, ← ofReal_norm, ← ofReal_norm]
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    rw [← ofReal_norm]
  have hfinite : HasFiniteIntegral (fun y : ℝ => jp y ^ (-D) * ‖f y‖) volume := by
    rw [hasFiniteIntegral_iff_enorm, hEq]
    exact hw
  exact ⟨hmeas, hfinite⟩

private theorem integrable_lpKernelD_mul_weightedL1 (k : ℕ) (N D : ℝ) (hN : 0 < N)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume) (hw : weightedL1 D f < ⊤)
    (x : ℝ) : Integrable (fun y : ℝ => lpKernelD k N (x - y) * f y) volume := by
  obtain ⟨C, hC, hkernel⟩ := lpKernelD_local_weight_bound k N D x hN
  have hkernel' (y : ℝ) : ‖lpKernelD k N (x - y)‖ ≤ C * jp y ^ (-D) := by
    exact hkernel x y (by simp)
  have hcont : Continuous (fun y : ℝ => lpKernelD k N (x - y)) := by
    have hkernelCont : Continuous (lpKernelD k N) := by
      change Continuous (fun z : ℝ => (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * z))
      fun_prop
    exact hkernelCont.comp (continuous_const.sub continuous_id)
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ => lpKernelD k N (x - y) * f y) volume :=
    hcont.aestronglyMeasurable.mul hf
  have hbound : ∫⁻ y, ‖lpKernelD k N (x - y) * f y‖ₑ ≤
      ENNReal.ofReal C * weightedL1 D f := by
    calc
      ∫⁻ y, ‖lpKernelD k N (x - y) * f y‖ₑ ≤
          ∫⁻ y, ENNReal.ofReal C *
            (ENNReal.ofReal (jp y ^ (-D)) * ‖f y‖ₑ) := by
        apply lintegral_mono
        intro y
        change ‖lpKernelD k N (x - y) * f y‖ₑ ≤ _
        rw [enorm_mul]
        calc
          ‖lpKernelD k N (x - y)‖ₑ * ‖f y‖ₑ =
              ENNReal.ofReal ‖lpKernelD k N (x - y)‖ * ‖f y‖ₑ := by
            rw [← ofReal_norm]
          _ ≤ ENNReal.ofReal (C * jp y ^ (-D)) * ‖f y‖ₑ :=
            mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (hkernel' y)) (by positivity)
          _ = ENNReal.ofReal C *
                (ENNReal.ofReal (jp y ^ (-D)) * ‖f y‖ₑ) := by
            rw [ENNReal.ofReal_mul hC.le]
            ring
      _ = ENNReal.ofReal C * weightedL1 D f := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, weightedL1]
  have hfinite : HasFiniteIntegral
      (fun y : ℝ => lpKernelD k N (x - y) * f y) volume := by
    rw [hasFiniteIntegral_iff_enorm]
    exact lt_of_le_of_lt hbound
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top) hw)
  exact ⟨hmeas, hfinite⟩

theorem hasDerivAt_lpKernelD (k : ℕ) (N x : ℝ) :
    HasDerivAt (lpKernelD k N) (lpKernelD (k + 1) N x) x := by
  have hkernel : HasDerivAt (lpKernelDeriv k) (lpKernelDeriv (k + 1) (N * x)) (N * x) := by
    convert (lpKernelDeriv k).hasDerivAt (N * x) using 1
    simp [lpKernelDeriv_succ_apply]
  have hcomp : HasDerivAt (fun z : ℝ => lpKernelDeriv k (N * z))
      ((N : ℂ) * lpKernelDeriv (k + 1) (N * x)) x := by
    convert hkernel.scomp x (hasDerivAt_const_mul N) using 1
    funext z
    rfl
  have hmul := hcomp.const_mul ((N : ℂ) ^ (k + 1))
  convert hmul using 1
  · rfl
  · simp only [lpKernelD]
    change (N : ℂ) ^ Nat.succ (k + 1) * _ = _
    rw [pow_succ]
    ring

theorem integral_lpKernelD_succ (k : ℕ) (N : ℝ) (hN : 0 < N) :
    ∫ z : ℝ, lpKernelD (k + 1) N z = 0 := by
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun z => hasDerivAt_lpKernelD k N z)
    (integrable_lpKernelD (k + 1) N hN) (integrable_lpKernelD k N hN)

theorem hasDerivAt_lowPassD (k : ℕ) (N : ℝ) (hN : 0 < N) (D : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hw : weightedL1 D f < ⊤) (x : ℝ) :
    HasDerivAt (lowPassD k N f) (lowPassD (k + 1) N f x) x := by
  let F : ℝ → ℝ → ℂ := fun t y => lpKernelD k N (t - y) * f y
  let F' : ℝ → ℝ → ℂ := fun t y => lpKernelD (k + 1) N (t - y) * f y
  obtain ⟨C, hC, hkernel⟩ := lpKernelD_local_weight_bound (k + 1) N D x hN
  let bound : ℝ → ℝ := fun y => C * (jp y ^ (-D) * ‖f y‖)
  have hbaseInt := integrable_jp_neg_mul_norm D f hf hw
  have hboundInt : Integrable bound volume := by
    change Integrable (fun y => C * (jp y ^ (-D) * ‖f y‖)) volume
    exact hbaseInt.const_mul C
  have hkernelCont (m : ℕ) : Continuous (lpKernelD m N) := by
    change Continuous (fun z : ℝ => (N : ℂ) ^ (m + 1) * lpKernelDeriv m (N * z))
    fun_prop
  have hFmeas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (F t) volume := by
    filter_upwards with t
    change AEStronglyMeasurable (fun y => lpKernelD k N (t - y) * f y) volume
    exact (hkernelCont k).comp (continuous_const.sub continuous_id)
      |>.aestronglyMeasurable.mul hf
  have hFint : Integrable (F x) volume := by
    change Integrable (fun y => lpKernelD k N (x - y) * f y) volume
    exact integrable_lpKernelD_mul_weightedL1 k N D hN f hf hw x
  have hF'meas : AEStronglyMeasurable (F' x) volume := by
    change AEStronglyMeasurable
      (fun y => lpKernelD (k + 1) N (x - y) * f y) volume
    exact (hkernelCont (k + 1)).comp (continuous_const.sub continuous_id)
      |>.aestronglyMeasurable.mul hf
  have hbound : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball x 1,
      ‖F' t y‖ ≤ bound y := by
    filter_upwards with y
    intro t ht
    have ht' : |t - x| ≤ 1 := by
      have hdist : dist t x < 1 := Metric.mem_ball.mp ht
      simpa [Real.dist_eq, abs_sub_comm] using hdist.le
    have hkernel' := hkernel t y ht'
    change ‖lpKernelD (k + 1) N (t - y) * f y‖ ≤ _
    calc
      ‖lpKernelD (k + 1) N (t - y) * f y‖ ≤
          ‖lpKernelD (k + 1) N (t - y)‖ * ‖f y‖ := norm_mul_le _ _
      _ ≤ C * (jp y ^ (-D) * ‖f y‖) := by
        calc
          ‖lpKernelD (k + 1) N (t - y)‖ * ‖f y‖ ≤
              (C * jp y ^ (-D)) * ‖f y‖ :=
            mul_le_mul_of_nonneg_right hkernel' (norm_nonneg _)
          _ = C * (jp y ^ (-D) * ‖f y‖) := by ring
  have hdiff : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball x 1,
      HasDerivAt (F · y) (F' t y) t := by
    filter_upwards with y
    intro t ht
    have hkernel' : HasDerivAt (fun z : ℝ => lpKernelD k N (z - y))
        (lpKernelD (k + 1) N (t - y)) t := by
      convert (hasDerivAt_lpKernelD k N (t - y)).scomp t
        ((hasDerivAt_id t).sub_const y) using 1
      · funext z
        simp
      · simp
    simpa [F, F'] using hkernel'.mul_const (f y)
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Metric.ball x 1) (x₀ := x) (F := F) (bound := bound)
    (Metric.ball_mem_nhds x (by norm_num)) hFmeas hFint hF'meas hbound hboundInt hdiff
  convert hresult.2 using 1
  · funext t
    rfl
  · rfl

theorem continuous_lowPassD (k : ℕ) (N : ℝ) (hN : 0 < N) (D : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hw : weightedL1 D f < ⊤) :
    Continuous (lowPassD k N f) := by
  exact continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_lowPassD k N hN D f hf hw x).continuousAt

theorem hasDerivAt_lpBlockD (k j : ℕ) (D : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hw : weightedL1 D f < ⊤) (x : ℝ) :
    HasDerivAt (lpBlockD k j f) (lpBlockD (k + 1) j f x) x := by
  cases j with
  | zero =>
      change HasDerivAt (lowPassD k 1 f) (lowPassD (k + 1) 1 f x) x
      exact hasDerivAt_lowPassD k 1 (by norm_num) D f hf hw x
  | succ j =>
      have h₁ := hasDerivAt_lowPassD k (2 ^ (j + 1)) (by positivity) D f hf hw x
      have h₀ := hasDerivAt_lowPassD k (2 ^ j) (by positivity) D f hf hw x
      change HasDerivAt
        (lowPassD k (2 ^ (j + 1)) f - lowPassD k (2 ^ j) f)
        (lowPassD (k + 1) (2 ^ (j + 1)) f x - lowPassD (k + 1) (2 ^ j) f x) x
      exact h₁.sub h₀

end InfiniteVolume

end
