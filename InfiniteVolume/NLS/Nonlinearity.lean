module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import InfiniteVolume.Frozen.Defs.HolderNorm

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The NLS nonlinearity and the coefficients of the difference equation

`F(z) = |z|^{p-1} z` (equation (1.1)) and the coefficients `Q⁺`, `Q⁻` of the real-linear equation
for the difference of two solutions (difference:eq-Q-plus, difference:eq-Q-minus, lines 1345–1349),
written as integrals of the Wirtinger derivatives `∂_z F(z) = ((p+1)/2)|z|^{p-1}` and
`∂_{z̄} F(z) = ((p-1)/2)|z|^{p-3} z²` along `z_θ = b + θ(a - b)`, with `a = u_L`, `b = u_{L/2}`.

The characterizations `nlsNonlin_sub_eq` (the difference identity) and `hasFDerivAt_nlsNonlin`
(the Wirtinger split) together pin both coefficients.

Junk-value conventions: real powers `0 ^ x = 0` for `x ≠ 0`; for `p < 3` the integrand of
`nlsQminus` uses `0 ^ (p - 3) = 0` at the single `θ` with `z_θ = 0` (every lemma assumes `p ≥ 3`).
-/

@[expose] public section

namespace InfiniteVolume

/-- `F(z) = |z|^{p-1} z`, exactly the right-hand side of `IsDistributionalNLSSolution`. -/
noncomputable def nlsNonlin (p : ℝ) (z : ℂ) : ℂ := ((‖z‖ ^ (p - 1) : ℝ) : ℂ) * z

/-- `Q⁺(a, b) = ∫₀¹ (∂_z F)(b + θ(a - b)) dθ` with `∂_z F(z) = ((p+1)/2)|z|^{p-1}`
(difference:eq-Q-plus, lines 1345–1348; `a = u_L`, `b = u_{L/2}`). -/
noncomputable def nlsQplus (p : ℝ) (a b : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..1, (((p + 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1) : ℝ) : ℂ)

/-- `Q⁻(a, b) = ∫₀¹ (∂_{z̄} F)(b + θ(a - b)) dθ` with `∂_{z̄} F(z) = ((p-1)/2)|z|^{p-3} z²`
(difference:eq-Q-minus, lines 1345–1349). -/
noncomputable def nlsQminus (p : ℝ) (a b : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..1, (((p - 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 3) : ℝ) : ℂ) *
    (b + (θ : ℂ) * (a - b)) ^ 2

end InfiniteVolume

public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private lemma complex_inner_formula (z w : ℂ) :
    (inner ℝ z w : ℂ) = (starRingEnd ℂ z * w + z * starRingEnd ℂ w) / 2 := by
  apply Complex.ext <;>
    simp [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      <;> ring

private lemma complex_inner_mul (z w : ℂ) :
    (inner ℝ z w : ℂ) * z =
      ((‖z‖ ^ 2 : ℂ) * w + z ^ 2 * starRingEnd ℂ w) / 2 := by
  rw [complex_inner_formula]
  have hconj : starRingEnd ℂ z * z = (‖z‖ ^ 2 : ℂ) := by
    simpa using Complex.conj_mul' z
  calc
    ((starRingEnd ℂ z * w + z * starRingEnd ℂ w) / 2) * z =
        (w * (starRingEnd ℂ z * z) + z ^ 2 * starRingEnd ℂ w) / 2 := by ring
    _ = _ := by rw [hconj]; ring

theorem continuous_nlsNonlin (p : ℝ) (hp : 1 ≤ p) : Continuous (nlsNonlin p) := by
  have hpow : 0 ≤ p - 1 := by linarith
  have hnorm : Continuous fun z : ℂ ↦ ‖z‖ ^ (p - 1) :=
    continuous_norm.rpow_const fun z ↦ Or.inr hpow
  exact (Complex.continuous_ofReal.comp hnorm).mul continuous_id

theorem norm_nlsNonlin (p : ℝ) (hp : 1 ≤ p) (z : ℂ) :
    ‖nlsNonlin p z‖ = ‖z‖ ^ p := by
  by_cases hz : z = 0
  · subst z
    simp [nlsNonlin, Real.zero_rpow (by linarith : p ≠ 0)]
  · rw [nlsNonlin, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc
      ‖z‖ ^ (p - 1) * ‖z‖ = ‖z‖ ^ (p - 1) * ‖z‖ ^ (1 : ℝ) := by simp
      _ = ‖z‖ ^ ((p - 1) + 1) := (Real.rpow_add (norm_pos_iff.mpr hz) _ _).symm
      _ = ‖z‖ ^ p := by congr 1; ring

/-- The Wirtinger split of the real derivative of `nlsNonlin`. -/
theorem hasFDerivAt_nlsNonlin (p : ℝ) (hp : 3 ≤ p) (z : ℂ) :
    HasFDerivAt (nlsNonlin p)
      ((((p + 1) / 2 * ‖z‖ ^ (p - 1) : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ +
        ((((p - 1) / 2 * ‖z‖ ^ (p - 3) : ℝ) : ℂ) * z ^ 2) •
          Complex.conjCLE.toContinuousLinearMap) z := by
  have hpq : 1 < p - 1 := by linarith
  have hderiv := (hasFDerivAt_norm_rpow z hpq).smul (hasFDerivAt_id z)
  have hpow : ‖z‖ ^ (p - 1) = ‖z‖ ^ (p - 3) * ‖z‖ ^ 2 := by
    calc
      ‖z‖ ^ (p - 1) = ‖z‖ ^ ((p - 3) + (2 : ℝ)) := by
        rw [show p - 1 = p - 3 + (2 : ℝ) by ring]
      _ = ‖z‖ ^ (p - 3) * ‖z‖ ^ (2 : ℝ) :=
        Real.rpow_add_of_nonneg (norm_nonneg z) (by linarith) (by norm_num)
      _ = ‖z‖ ^ (p - 3) * ‖z‖ ^ 2 :=
        congrArg (fun t : ℝ ↦ ‖z‖ ^ (p - 3) * t) (Real.rpow_natCast ‖z‖ 2)
  have hpowC := congrArg (fun x : ℝ ↦ (x : ℂ)) hpow
  have hcoeff :
      (‖z‖ ^ (p - 1) : ℝ) • ContinuousLinearMap.id ℝ ℂ +
          (((p - 1) * ‖z‖ ^ (p - 1 - 2) : ℝ) • innerSL ℝ z).smulRight z =
        ((((p + 1) / 2 * ‖z‖ ^ (p - 1) : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ +
          ((((p - 1) / 2 * ‖z‖ ^ (p - 3) : ℝ) : ℂ) * z ^ 2) •
            Complex.conjCLE.toContinuousLinearMap) := by
    ext w
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, Complex.real_smul,
      smul_eq_mul]
    change (↑(‖z‖ ^ (p - 1) : ℝ) * w) +
        (↑((p - 1) * ‖z‖ ^ (p - 1 - 2) * inner ℝ z w : ℝ) * z) =
      (↑((p + 1) / 2 * ‖z‖ ^ (p - 1) : ℝ) * w) +
        (↑((p - 1) / 2 * ‖z‖ ^ (p - 3) : ℝ) * z ^ 2 * starRingEnd ℂ w)
    rw [show p - 1 - 2 = p - 3 by ring]
    push_cast
    rw [hpowC, mul_assoc, complex_inner_mul]
    push_cast
    ring
  have hfinal := hderiv.congr_fderiv hcoeff
  change HasFDerivAt (fun x : ℂ ↦ (‖x‖ ^ (p - 1) : ℝ) • x) _ z at hfinal
  have hfun : (fun x : ℂ ↦ (‖x‖ ^ (p - 1) : ℝ) • x) = nlsNonlin p := by
    funext x
    simp [nlsNonlin, Complex.real_smul]
  rw [hfun] at hfinal
  exact hfinal

/--
The pointwise difference identity obtained by integrating the real derivative along the segment.
-/
theorem nlsNonlin_sub_eq (p : ℝ) (hp : 3 ≤ p) (a b : ℂ) :
    nlsNonlin p a - nlsNonlin p b =
      nlsQplus p a b * (a - b) + nlsQminus p a b * starRingEnd ℂ (a - b) := by
  let d : ℂ := a - b
  let zseg : ℝ → ℂ := fun θ ↦ b + (θ : ℂ) * d
  let A : ℝ → ℂ := fun θ ↦ (((p + 1) / 2 * ‖zseg θ‖ ^ (p - 1) : ℝ) : ℂ)
  let B : ℝ → ℂ := fun θ ↦
    (((p - 1) / 2 * ‖zseg θ‖ ^ (p - 3) : ℝ) : ℂ) * (zseg θ) ^ 2
  let g : ℝ → ℂ := fun θ ↦ A θ * d + B θ * starRingEnd ℂ d
  have hcurve (θ : ℝ) : HasDerivAt zseg d θ := by
    have hcast : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := by
      exact HasDerivAt.ofReal_comp (hasDerivAt_id θ)
    have hmul := hcast.mul_const d
    change HasDerivAt (fun t : ℝ ↦ b + (t : ℂ) * d) d θ
    simpa [Complex.real_smul] using hmul.const_add b
  have hchain (θ : ℝ) : HasDerivAt (fun t ↦ nlsNonlin p (zseg t)) (g θ) θ := by
    have hc := (hasFDerivAt_nlsNonlin p hp (zseg θ)).comp_hasDerivAt θ (hcurve θ)
    simpa [Function.comp_def, g, A, B, zseg, d, Complex.real_smul, smul_eq_mul] using hc
  have hseg_cont : Continuous zseg := by
    dsimp [zseg]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hp1 : 0 ≤ p - 1 := by linarith
  have hp3 : 0 ≤ p - 3 := by linarith
  have hA : Continuous A := by
    dsimp [A]
    exact Complex.continuous_ofReal.comp
      (continuous_const.mul (hseg_cont.norm.rpow_const fun _ ↦ Or.inr hp1))
  have hB : Continuous B := by
    dsimp [B]
    exact (Complex.continuous_ofReal.comp
      (continuous_const.mul (hseg_cont.norm.rpow_const fun _ ↦ Or.inr hp3))).mul
        (hseg_cont.pow 2)
  have hg : Continuous g := by
    dsimp [g]
    exact (hA.mul continuous_const).add (hB.mul continuous_const)
  have hint : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable 0 1
  have hftc : (∫ θ in (0 : ℝ)..1, g θ) = nlsNonlin p a - nlsNonlin p b := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := 1) (f := fun θ ↦ nlsNonlin p (zseg θ)) (f' := g)
      (fun θ _ ↦ hchain θ) hint
    simpa [zseg, d] using hFTC
  have hIA : IntervalIntegrable A volume 0 1 := hA.intervalIntegrable 0 1
  have hIB : IntervalIntegrable B volume 0 1 := hB.intervalIntegrable 0 1
  have hsplit :
      (∫ θ in (0 : ℝ)..1, g θ) =
        (∫ θ in (0 : ℝ)..1, A θ) * d +
          (∫ θ in (0 : ℝ)..1, B θ) * starRingEnd ℂ d := by
    change (∫ θ in (0 : ℝ)..1, A θ * d + B θ * starRingEnd ℂ d) = _
    rw [intervalIntegral.integral_add (hIA.mul_const d) (hIB.mul_const _),
      intervalIntegral.integral_mul_const d, intervalIntegral.integral_mul_const]
  calc
    nlsNonlin p a - nlsNonlin p b = ∫ θ in (0 : ℝ)..1, g θ := hftc.symm
    _ = nlsQplus p a b * (a - b) + nlsQminus p a b * starRingEnd ℂ (a - b) := by
      rw [hsplit]
      simp [nlsQplus, nlsQminus, A, B, zseg, d]

theorem continuous_nlsQplus (p : ℝ) (hp : 3 ≤ p) :
    Continuous fun z : ℂ × ℂ ↦ nlsQplus p z.1 z.2 := by
  let f : ℂ × ℂ → ℝ → ℂ := fun ab θ ↦
    (((p + 1) / 2 * ‖ab.2 + (θ : ℂ) * (ab.1 - ab.2)‖ ^ (p - 1) : ℝ) : ℂ)
  have hf : Continuous f.uncurry := by
    change Continuous fun x : (ℂ × ℂ) × ℝ ↦
      (((p + 1) / 2 * ‖x.1.2 + (x.2 : ℂ) * (x.1.1 - x.1.2)‖ ^ (p - 1) : ℝ) : ℂ)
    have hz : Continuous fun x : (ℂ × ℂ) × ℝ ↦
        x.1.2 + (x.2 : ℂ) * (x.1.1 - x.1.2) := by fun_prop
    have hp1 : 0 ≤ p - 1 := by linarith
    exact Complex.continuous_ofReal.comp
      (continuous_const.mul (hz.norm.rpow_const fun _ ↦ Or.inr hp1))
  change Continuous fun ab : ℂ × ℂ ↦ ∫ θ in (0 : ℝ)..1, f ab θ
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1

theorem continuous_nlsQminus (p : ℝ) (hp : 3 ≤ p) :
    Continuous fun z : ℂ × ℂ ↦ nlsQminus p z.1 z.2 := by
  let f : ℂ × ℂ → ℝ → ℂ := fun ab θ ↦
    (((p - 1) / 2 * ‖ab.2 + (θ : ℂ) * (ab.1 - ab.2)‖ ^ (p - 3) : ℝ) : ℂ) *
      (ab.2 + (θ : ℂ) * (ab.1 - ab.2)) ^ 2
  have hf : Continuous f.uncurry := by
    change Continuous fun x : (ℂ × ℂ) × ℝ ↦
      (((p - 1) / 2 * ‖x.1.2 + (x.2 : ℂ) * (x.1.1 - x.1.2)‖ ^ (p - 3) : ℝ) : ℂ) *
        (x.1.2 + (x.2 : ℂ) * (x.1.1 - x.1.2)) ^ 2
    have hz : Continuous fun x : (ℂ × ℂ) × ℝ ↦
        x.1.2 + (x.2 : ℂ) * (x.1.1 - x.1.2) := by fun_prop
    have hp3 : 0 ≤ p - 3 := by linarith
    exact (Complex.continuous_ofReal.comp
      (continuous_const.mul (hz.norm.rpow_const fun _ ↦ Or.inr hp3))).mul (hz.pow 2)
  change Continuous fun ab : ℂ × ℂ ↦ ∫ θ in (0 : ℝ)..1, f ab θ
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1

private lemma nls_segment_norm_le (a b : ℂ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖b + (θ : ℂ) * (a - b)‖ ≤ ‖a‖ + ‖b‖ := by
  have hseg : b + (θ : ℂ) * (a - b) = ((1 - θ : ℝ) : ℂ) * b + (θ : ℂ) * a := by
    push_cast
    ring
  have hnorm₁ : ‖((1 - θ : ℝ) : ℂ)‖ = |1 - θ| := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
  have hnorm₂ : ‖(θ : ℂ)‖ = |θ| := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [hseg]
  calc
    ‖((1 - θ : ℝ) : ℂ) * b + (θ : ℂ) * a‖ ≤
        ‖((1 - θ : ℝ) : ℂ) * b‖ + ‖(θ : ℂ) * a‖ := norm_add_le _ _
    _ = |1 - θ| * ‖b‖ + |θ| * ‖a‖ := by rw [norm_mul, norm_mul, hnorm₁, hnorm₂]
    _ = (1 - θ) * ‖b‖ + θ * ‖a‖ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
    _ ≤ ‖a‖ + ‖b‖ := by nlinarith [norm_nonneg a, norm_nonneg b]

private lemma nls_rpow_mul_sq (r p : ℝ) (hr : 0 ≤ r) (hp : 3 ≤ p) :
    r ^ (p - 3) * r ^ 2 = r ^ (p - 1) := by
  have hsum : p - 3 + (2 : ℕ) ≠ 0 := by
    have hpos : 0 < p - 3 + (2 : ℕ) := by norm_num; linarith
    exact hpos.ne'
  calc
    r ^ (p - 3) * r ^ 2 = r ^ (p - 3 + (2 : ℕ)) :=
      (Real.rpow_add_natCast' hr hsum).symm
    _ = r ^ (p - 1) := by rw [show p - 3 + (2 : ℕ) = p - 1 by norm_num; ring]

private lemma nls_rpow_mono (x y q : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hq : 0 ≤ q) :
    x ^ q ≤ y ^ q :=
  Real.rpow_le_rpow hx hxy hq

private lemma nls_rpow_sub_le (x y q : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq : 1 ≤ q) :
    |x ^ q - y ^ q| ≤ q * (max x y) ^ (q - 1) * |x - y| := by
  let M : ℝ := max x y
  have hM0 : 0 ≤ M := le_trans hx (le_max_left _ _)
  have hxM : x ∈ Set.Icc (0 : ℝ) M := ⟨hx, le_max_left _ _⟩
  have hyM : y ∈ Set.Icc (0 : ℝ) M := ⟨hy, le_max_right _ _⟩
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) M) :
      DifferentiableAt ℝ (fun s : ℝ ↦ s ^ q) t := by
    apply (Real.hasDerivAt_rpow_const (x := t) (p := q) ?_).differentiableAt
    exact Or.inr hq
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) M) :
      ‖deriv (fun s : ℝ ↦ s ^ q) t‖ ≤ q * M ^ (q - 1) := by
    rw [Real.deriv_rpow_const, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht.1 _))]
    exact mul_le_mul_of_nonneg_left
      (nls_rpow_mono t M (q - 1) ht.1 ht.2 (by linarith)) (by linarith)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun t : ℝ ↦ t ^ q) (s := Set.Icc (0 : ℝ) M) (x := x) (y := y)
    hdiff hbound (convex_Icc _ _) hxM hyM
  simpa [Real.norm_eq_abs, abs_sub_comm, M] using hmv

private lemma nls_rpow_sq_diff_le (r s q : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hq : 0 ≤ q) :
    |r ^ q - s ^ q| * s ^ 2 ≤
      (q + 2) * (max r s) ^ (q + 1) * |r - s| := by
  have hq2 : 1 ≤ q + 2 := by linarith
  have hrpow : r ^ q * r ^ 2 = r ^ (q + 2) := by
    simpa only [show q + 3 - 3 = q by ring, show q + 3 - 1 = q + 2 by ring]
      using nls_rpow_mul_sq r (q + 3) hr (by linarith)
  have hspow : s ^ q * s ^ 2 = s ^ (q + 2) := by
    simpa only [show q + 3 - 3 = q by ring, show q + 3 - 1 = q + 2 by ring]
      using nls_rpow_mul_sq s (q + 3) hs (by linarith)
  have hcomp : s ^ 2 * |r ^ q - s ^ q| ≤ |r ^ (q + 2) - s ^ (q + 2)| := by
    rcases le_total s r with hsr | hrs
    · have hpow : 0 ≤ r ^ q - s ^ q := by
        exact sub_nonneg.mpr (nls_rpow_mono s r q hs hsr hq)
      have hpow2 : 0 ≤ r ^ (q + 2) - s ^ (q + 2) := by
        exact sub_nonneg.mpr (nls_rpow_mono s r (q + 2) hs hsr (by linarith))
      have hid : r ^ (q + 2) - s ^ (q + 2) -
          s ^ 2 * (r ^ q - s ^ q) = r ^ q * (r ^ 2 - s ^ 2) := by
        rw [← hrpow, ← hspow]
        ring
      rw [abs_of_nonneg hpow, abs_of_nonneg hpow2]
      have hsq : 0 ≤ r ^ 2 - s ^ 2 := by nlinarith
      have hrhs : 0 ≤ r ^ q * (r ^ 2 - s ^ 2) :=
        mul_nonneg (Real.rpow_nonneg hr _) hsq
      linarith
    · have hpow : 0 ≤ s ^ q - r ^ q := by
        exact sub_nonneg.mpr (nls_rpow_mono r s q hr hrs hq)
      have hpow2 : 0 ≤ s ^ (q + 2) - r ^ (q + 2) := by
        exact sub_nonneg.mpr (nls_rpow_mono r s (q + 2) hr hrs (by linarith))
      have hid : s ^ (q + 2) - r ^ (q + 2) -
          s ^ 2 * (s ^ q - r ^ q) = r ^ q * (s ^ 2 - r ^ 2) := by
        rw [← hrpow, ← hspow]
        ring
      rw [abs_sub_comm, abs_sub_comm (r ^ (q + 2)) (s ^ (q + 2)),
        abs_of_nonneg hpow, abs_of_nonneg hpow2]
      have hsq : 0 ≤ s ^ 2 - r ^ 2 := by nlinarith
      have hrhs : 0 ≤ r ^ q * (s ^ 2 - r ^ 2) :=
        mul_nonneg (Real.rpow_nonneg hr _) hsq
      linarith
  have hmv := nls_rpow_sub_le r s (q + 2) hr hs hq2
  have hmv' : |r ^ (q + 2) - s ^ (q + 2)| ≤
      (q + 2) * (max r s) ^ (q + 1) * |r - s| := by
    simpa only [show (q + 2) - 1 = q + 1 by ring] using hmv
  simpa [mul_comm] using hcomp.trans hmv'

private lemma nls_complex_rpow_mul_sq_sub_le (q : ℝ) (hq : 0 ≤ q) (z w : ℂ) :
    ‖((‖z‖ ^ q : ℝ) : ℂ) * z ^ 2 - ((‖w‖ ^ q : ℝ) : ℂ) * w ^ 2‖ ≤
      (q + 3) * (‖z‖ + ‖w‖) ^ (q + 1) * ‖z - w‖ := by
  let r := ‖z‖
  let s := ‖w‖
  let M := r + s
  let δ := ‖z - w‖
  have hr : 0 ≤ r := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  have hM : 0 ≤ M := by dsimp [M, r, s]; positivity
  have hq1 : 0 ≤ q + 1 := by linarith
  have hq2 : 0 ≤ q + 2 := by linarith
  have hδ : 0 ≤ δ := norm_nonneg _
  have hpowM : M ^ q * M = M ^ (q + 1) := by
    calc
      M ^ q * M = M ^ q * M ^ (1 : ℝ) := by simp
      _ = M ^ (q + 1) :=
        (Real.rpow_add_of_nonneg hM hq (by norm_num : 0 ≤ (1 : ℝ))).symm
  have hrM : r ^ q ≤ M ^ q :=
    nls_rpow_mono r M q hr (by dsimp [M]; linarith) hq
  have hmaxM : max r s ≤ M := by dsimp [M]; exact max_le (by linarith) (by linarith)
  have hpowmax : (max r s) ^ (q + 1) ≤ M ^ (q + 1) :=
    nls_rpow_mono (max r s) M (q + 1)
      (le_trans hr (le_max_left _ _)) hmaxM hq1
  have hdiff : |r - s| ≤ δ := by
    dsimp [r, s, δ]
    exact abs_norm_sub_norm_le _ _
  have hzsum : ‖z + w‖ ≤ M := by
    dsimp [M, r, s]
    exact norm_add_le _ _
  have hzsquare : ‖z ^ 2 - w ^ 2‖ ≤ δ * M := by
    have hfactor : z ^ 2 - w ^ 2 = (z - w) * (z + w) := by ring
    rw [hfactor, norm_mul]
    exact mul_le_mul_of_nonneg_left hzsum hδ
  have hfirst : r ^ q * ‖z ^ 2 - w ^ 2‖ ≤ M ^ (q + 1) * δ := by
    calc
      r ^ q * ‖z ^ 2 - w ^ 2‖ ≤ r ^ q * (δ * M) :=
        mul_le_mul_of_nonneg_left hzsquare (Real.rpow_nonneg hr _)
      _ ≤ M ^ q * (δ * M) :=
        mul_le_mul_of_nonneg_right hrM (mul_nonneg hδ hM)
      _ = M ^ (q + 1) * δ := by
        calc
          M ^ q * (δ * M) = (M ^ q * M) * δ := by ring
          _ = M ^ (q + 1) * δ := by rw [hpowM]
  have hsecond : |r ^ q - s ^ q| * s ^ 2 ≤
      (q + 2) * M ^ (q + 1) * δ := by
    have hsc := nls_rpow_sq_diff_le r s q hr hs hq
    calc
      |r ^ q - s ^ q| * s ^ 2 ≤
          (q + 2) * (max r s) ^ (q + 1) * |r - s| := hsc
      _ ≤ (q + 2) * M ^ (q + 1) * |r - s| := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hpowmax hq2
        · exact abs_nonneg _
      _ ≤ (q + 2) * M ^ (q + 1) * δ :=
        mul_le_mul_of_nonneg_left hdiff (mul_nonneg hq2 (Real.rpow_nonneg hM _))
  have hdecomp :
      ((r ^ q : ℝ) : ℂ) * z ^ 2 - ((s ^ q : ℝ) : ℂ) * w ^ 2 =
        ((r ^ q : ℝ) : ℂ) * (z ^ 2 - w ^ 2) +
          (((r ^ q - s ^ q : ℝ) : ℂ) * w ^ 2) := by
    push_cast
    ring
  have hnorm :
      ‖((r ^ q : ℝ) : ℂ) * (z ^ 2 - w ^ 2) +
        (((r ^ q - s ^ q : ℝ) : ℂ) * w ^ 2)‖ ≤
        r ^ q * ‖z ^ 2 - w ^ 2‖ + |r ^ q - s ^ q| * s ^ 2 := by
    calc
      _ ≤ ‖((r ^ q : ℝ) : ℂ) * (z ^ 2 - w ^ 2)‖ +
          ‖((r ^ q - s ^ q : ℝ) : ℂ) * w ^ 2‖ := norm_add_le _ _
      _ = r ^ q * ‖z ^ 2 - w ^ 2‖ + |r ^ q - s ^ q| * s ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, norm_pow]
        rw [abs_of_nonneg (Real.rpow_nonneg hr q)]
  calc
    ‖((‖z‖ ^ q : ℝ) : ℂ) * z ^ 2 - ((‖w‖ ^ q : ℝ) : ℂ) * w ^ 2‖ =
        ‖((r ^ q : ℝ) : ℂ) * (z ^ 2 - w ^ 2) +
          (((r ^ q - s ^ q : ℝ) : ℂ) * w ^ 2)‖ := by rw [hdecomp]
    _ ≤ r ^ q * ‖z ^ 2 - w ^ 2‖ + |r ^ q - s ^ q| * s ^ 2 := hnorm
    _ ≤ M ^ (q + 1) * δ + (q + 2) * M ^ (q + 1) * δ :=
      add_le_add hfirst hsecond
    _ = (q + 3) * (‖z‖ + ‖w‖) ^ (q + 1) * ‖z - w‖ := by
      simp [r, s, M, δ]
      ring

private lemma nls_segment_sub_norm_le (a b a' b' : ℂ) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖(b + (θ : ℂ) * (a - b)) - (b' + (θ : ℂ) * (a' - b'))‖ ≤
      ‖a - a'‖ + ‖b - b'‖ := by
  have hseg :
      (b + (θ : ℂ) * (a - b)) - (b' + (θ : ℂ) * (a' - b')) =
        ((1 - θ : ℝ) : ℂ) * (b - b') + (θ : ℂ) * (a - a') := by
    push_cast
    ring
  have hnorm₁ : ‖((1 - θ : ℝ) : ℂ)‖ = |1 - θ| := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
  have hnorm₂ : ‖(θ : ℂ)‖ = |θ| := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [hseg]
  calc
    ‖((1 - θ : ℝ) : ℂ) * (b - b') + (θ : ℂ) * (a - a')‖ ≤
        ‖((1 - θ : ℝ) : ℂ) * (b - b')‖ + ‖(θ : ℂ) * (a - a')‖ := norm_add_le _ _
    _ = |1 - θ| * ‖b - b'‖ + |θ| * ‖a - a'‖ := by
      rw [norm_mul, norm_mul, hnorm₁, hnorm₂]
    _ ≤ ‖b - b'‖ + ‖a - a'‖ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
      nlinarith [norm_nonneg (b - b'), norm_nonneg (a - a')]
    _ = ‖a - a'‖ + ‖b - b'‖ := by ring

private lemma continuous_nlsQplus_integrand (p : ℝ) (hp : 3 ≤ p) (a b : ℂ) :
    Continuous fun θ : ℝ ↦
      (((p + 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1) : ℝ) : ℂ) := by
  have hz : Continuous fun θ : ℝ ↦ b + (θ : ℂ) * (a - b) := by fun_prop
  have hp1 : 0 ≤ p - 1 := by linarith
  exact Complex.continuous_ofReal.comp
    (continuous_const.mul (hz.norm.rpow_const fun _ ↦ Or.inr hp1))

private lemma continuous_nlsQminus_integrand (p : ℝ) (hp : 3 ≤ p) (a b : ℂ) :
    Continuous fun θ : ℝ ↦
      (((p - 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 3) : ℝ) : ℂ) *
        (b + (θ : ℂ) * (a - b)) ^ 2 := by
  have hz : Continuous fun θ : ℝ ↦ b + (θ : ℂ) * (a - b) := by fun_prop
  have hp3 : 0 ≤ p - 3 := by linarith
  exact (Complex.continuous_ofReal.comp
    (continuous_const.mul (hz.norm.rpow_const fun _ ↦ Or.inr hp3))).mul (hz.pow 2)

private lemma enorm_le_ofReal_rpow_mul (z : ℂ) (c x y q : ℝ)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hq : 0 ≤ q)
    (h : ‖z‖ ≤ c * x ^ q * y) :
    ‖z‖ₑ ≤ ENNReal.ofReal c * ENNReal.ofReal x ^ q * ENNReal.ofReal y := by
  calc
    ‖z‖ₑ = ENNReal.ofReal ‖z‖ := by simp
    _ ≤ ENNReal.ofReal (c * x ^ q * y) := ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal c * ENNReal.ofReal x ^ q * ENNReal.ofReal y := by
      rw [show c * x ^ q * y = c * (x ^ q * y) by ring,
        ENNReal.ofReal_mul hc,
        ENNReal.ofReal_mul (Real.rpow_nonneg hx q)]
      rw [ENNReal.ofReal_rpow_of_nonneg hx hq]
      ac_rfl

private lemma holderNorm_point_le_zero (I : Set ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hx : x ∈ I) :
    ‖f x‖ₑ ≤ holderNorm 0 I f := by
  simpa [holderNorm] using
    (le_iSup_of_le x (le_iSup_of_le hx (le_rfl : ‖f x‖ₑ ≤ ‖f x‖ₑ)))

private lemma holderNorm_zero_le (α : ℝ) (I : Set ℝ) (f : ℝ → ℂ) :
    holderNorm 0 I f ≤ holderNorm α I f := by
  by_cases hα : α = 0
  · simp [holderNorm, hα]
  · simp [holderNorm, hα]

private lemma holderNorm_diff_le_mul (α : ℝ) (hα : α ≠ 0) (I : Set ℝ)
    (f : ℝ → ℂ) (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I)
    (hd : 0 < |x - y| ∧ |x - y| ≤ 1) :
    ‖f x - f y‖ₑ ≤ holderNorm α I f * ENNReal.ofReal (|x - y| ^ α) := by
  let W : ℝ≥0∞ := ENNReal.ofReal (|x - y| ^ α)
  have hquot :
      ‖f x - f y‖ₑ / W ≤
        ⨆ (x : ℝ) (_ : x ∈ I) (y : ℝ) (_ : y ∈ I)
          (_ : 0 < |x - y| ∧ |x - y| ≤ 1),
          ‖f x - f y‖ₑ / ENNReal.ofReal (|x - y| ^ α) := by
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y
      (le_iSup_of_le hy (le_iSup_of_le hd le_rfl))))
  have hseminorm :
      (⨆ (x : ℝ) (_ : x ∈ I) (y : ℝ) (_ : y ∈ I)
        (_ : 0 < |x - y| ∧ |x - y| ≤ 1),
        ‖f x - f y‖ₑ / ENNReal.ofReal (|x - y| ^ α)) ≤ holderNorm α I f := by
    unfold holderNorm
    split_ifs with h
    · exact (hα h).elim
    · exact le_add_of_nonneg_left
        (zero_le : 0 ≤ ⨆ x ∈ I, ‖f x‖ₑ)
  have hden0 : W ≠ 0 := by
    apply (ENNReal.ofReal_ne_zero_iff).2
    exact Real.rpow_pos_of_pos hd.1 _
  have hdenTop : W ≠ ∞ := ENNReal.ofReal_ne_top
  exact (ENNReal.div_le_iff hden0 hdenTop).1 (le_trans hquot hseminorm)

theorem norm_nlsQplus_le (p : ℝ) (hp : 3 ≤ p) (a b : ℂ) :
    ‖nlsQplus p a b‖ ≤ (p + 1) / 2 * (‖a‖ + ‖b‖) ^ (p - 1) := by
  unfold nlsQplus
  let C : ℝ := (p + 1) / 2 * (‖a‖ + ‖b‖) ^ (p - 1)
  have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      ‖(((p + 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1) : ℝ) : ℂ)‖ ≤ C := by
    intro θ hθ
    have hθ0 : 0 ≤ θ := by
      have h := hθ.1
      rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at h
      exact h.le
    have hθ1 : θ ≤ 1 := by
      have h := hθ.2
      rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at h
      exact h
    have hp1 : 0 ≤ p - 1 := by linarith
    have hc : 0 ≤ (p + 1) / 2 := by linarith
    have hnorm :
        ‖(((p + 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1) : ℝ) : ℂ)‖ =
          |(p + 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1)| := by
      simp only [Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖(((p + 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1) : ℝ) : ℂ)‖ =
          |(p + 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1)| := by
            exact hnorm
      _ = (p + 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1) :=
        abs_of_nonneg (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ C := by
        dsimp [C]
        exact mul_le_mul_of_nonneg_left
          (nls_rpow_mono _ _ _ (norm_nonneg _)
            (nls_segment_norm_le a b θ hθ0 hθ1) hp1) hc
  calc
    ‖∫ θ in (0 : ℝ)..1,
        (((p + 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1) : ℝ) : ℂ)‖ ≤
        C * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (p + 1) / 2 * (‖a‖ + ‖b‖) ^ (p - 1) := by simp [C]

theorem norm_nlsQminus_le (p : ℝ) (hp : 3 ≤ p) (a b : ℂ) :
    ‖nlsQminus p a b‖ ≤ (p - 1) / 2 * (‖a‖ + ‖b‖) ^ (p - 1) := by
  unfold nlsQminus
  let C : ℝ := (p - 1) / 2 * (‖a‖ + ‖b‖) ^ (p - 1)
  have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      ‖(((p - 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 3) : ℝ) : ℂ) *
          (b + (θ : ℂ) * (a - b)) ^ 2‖ ≤ C := by
    intro θ hθ
    have hθ0 : 0 ≤ θ := by
      have h := hθ.1
      rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at h
      exact h.le
    have hθ1 : θ ≤ 1 := by
      have h := hθ.2
      rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at h
      exact h
    have hp1 : 0 ≤ p - 1 := by linarith
    have hp3 : 0 ≤ p - 3 := by linarith
    have hc : 0 ≤ (p - 1) / 2 := by linarith
    have hr : 0 ≤ ‖b + (θ : ℂ) * (a - b)‖ := norm_nonneg _
    have hnorm :
        ‖(((p - 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 3) : ℝ) : ℂ)‖ =
          |(p - 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 3)| := by
      simp only [Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖(((p - 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 3) : ℝ) : ℂ) *
          (b + (θ : ℂ) * (a - b)) ^ 2‖ =
          |(p - 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 3)| *
            ‖b + (θ : ℂ) * (a - b)‖ ^ 2 := by
              rw [norm_mul, hnorm, norm_pow]
      _ = (p - 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 3) *
            ‖b + (θ : ℂ) * (a - b)‖ ^ 2 := by
              rw [abs_of_nonneg (mul_nonneg hc (Real.rpow_nonneg hr _))]
      _ = (p - 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1) := by
            calc
              (p - 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 3) *
                  ‖b + (θ : ℂ) * (a - b)‖ ^ 2 =
                  (p - 1) / 2 *
                    (‖b + (θ : ℂ) * (a - b)‖ ^ (p - 3) *
                      ‖b + (θ : ℂ) * (a - b)‖ ^ 2) := by ring
              _ = _ := by rw [nls_rpow_mul_sq _ _ hr hp]
      _ ≤ C := by
        dsimp [C]
        exact mul_le_mul_of_nonneg_left
          (nls_rpow_mono _ _ _ hr (nls_segment_norm_le a b θ hθ0 hθ1) hp1) hc
  calc
    ‖∫ θ in (0 : ℝ)..1,
        (((p - 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 3) : ℝ) : ℂ) *
          (b + (θ : ℂ) * (a - b)) ^ 2‖ ≤ C * |1 - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (p - 1) / 2 * (‖a‖ + ‖b‖) ^ (p - 1) := by simp [C]

/-- The plus coefficient varies locally Lipschitzly in its two endpoints. -/
theorem norm_nlsQplus_sub_le (p : ℝ) (hp : 3 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b a' b' : ℂ,
      ‖nlsQplus p a b - nlsQplus p a' b'‖ ≤
        C * (‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖) ^ (p - 2) *
          (‖a - a'‖ + ‖b - b'‖) := by
  let C : ℝ := (p + 1) / 2 * (p - 1)
  have hC : 0 < C := by
    dsimp [C]
    have hp1 : 0 < p - 1 := by linarith
    positivity
  refine ⟨C, hC, ?_⟩
  intro a b a' b'
  let A : ℝ → ℂ := fun θ ↦
    (((p + 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1) : ℝ) : ℂ)
  let A' : ℝ → ℂ := fun θ ↦
    (((p + 1) / 2 * ‖b' + (θ : ℂ) * (a' - b')‖ ^ (p - 1) : ℝ) : ℂ)
  have hA : Continuous A := by
    exact continuous_nlsQplus_integrand p hp a b
  have hA' : Continuous A' := by
    exact continuous_nlsQplus_integrand p hp a' b'
  have hAint : IntervalIntegrable A volume 0 1 := hA.intervalIntegrable 0 1
  have hA'int : IntervalIntegrable A' volume 0 1 := hA'.intervalIntegrable 0 1
  have hpq : 1 ≤ p - 1 := by linarith
  have hq0 : 0 ≤ p - 2 := by linarith
  have hM : 0 ≤ ‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖ := by positivity
  have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      ‖A θ - A' θ‖ ≤ C * (‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖) ^ (p - 2) *
        (‖a - a'‖ + ‖b - b'‖) := by
    intro θ hθ
    have hθ0 : 0 ≤ θ := by
      have h := hθ.1
      rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at h
      exact h.le
    have hθ1 : θ ≤ 1 := by
      have h := hθ.2
      rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at h
      exact h
    let x := ‖b + (θ : ℂ) * (a - b)‖
    let y := ‖b' + (θ : ℂ) * (a' - b')‖
    let M := ‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖
    let δ := ‖a - a'‖ + ‖b - b'‖
    have hx : 0 ≤ x := norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    have hxy : |x - y| ≤ δ := by
      dsimp [x, y, δ]
      calc
        |‖b + (θ : ℂ) * (a - b)‖ - ‖b' + (θ : ℂ) * (a' - b')‖| ≤
            ‖(b + (θ : ℂ) * (a - b)) - (b' + (θ : ℂ) * (a' - b'))‖ :=
              abs_norm_sub_norm_le _ _
        _ ≤ ‖a - a'‖ + ‖b - b'‖ := nls_segment_sub_norm_le a b a' b' θ hθ0 hθ1
    have hmax : max x y ≤ M := by
      dsimp [x, y, M]
      apply max_le
      · calc
          ‖b + (θ : ℂ) * (a - b)‖ ≤ ‖a‖ + ‖b‖ :=
            nls_segment_norm_le a b θ hθ0 hθ1
          _ ≤ ‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖ := by
            nlinarith [norm_nonneg a', norm_nonneg b']
      · calc
          ‖b' + (θ : ℂ) * (a' - b')‖ ≤ ‖a'‖ + ‖b'‖ :=
            nls_segment_norm_le a' b' θ hθ0 hθ1
          _ ≤ ‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖ := by
            nlinarith [norm_nonneg a, norm_nonneg b]
    have hpow := nls_rpow_sub_le x y (p - 1) hx hy hpq
    have hpow' : |x ^ (p - 1) - y ^ (p - 1)| ≤
        (p - 1) * M ^ (p - 2) * δ := by
      calc
        |x ^ (p - 1) - y ^ (p - 1)| ≤
            (p - 1) * (max x y) ^ ((p - 1) - 1) * |x - y| := hpow
        _ ≤ (p - 1) * M ^ (p - 2) * δ := by
          have hmono : (max x y) ^ ((p - 1) - 1) ≤ M ^ (p - 2) := by
            rw [show (p - 1) - 1 = p - 2 by ring]
            exact nls_rpow_mono (max x y) M (p - 2)
              (le_trans hx (le_max_left _ _)) hmax hq0
          have hc : 0 ≤ p - 1 := by linarith
          calc
            (p - 1) * (max x y) ^ ((p - 1) - 1) * |x - y| ≤
                (p - 1) * M ^ (p - 2) * |x - y| := by
                  apply mul_le_mul_of_nonneg_right
                  · exact mul_le_mul_of_nonneg_left hmono hc
                  · exact abs_nonneg _
            _ ≤ (p - 1) * M ^ (p - 2) * δ := by
                  exact mul_le_mul_of_nonneg_left hxy
                    (mul_nonneg hc (Real.rpow_nonneg hM _))
    have hcoef : 0 ≤ (p + 1) / 2 := by linarith
    have hnorm : ‖A θ - A' θ‖ =
        (p + 1) / 2 * |x ^ (p - 1) - y ^ (p - 1)| := by
      calc
        ‖A θ - A' θ‖ =
            |(p + 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1) -
              (p + 1) / 2 * ‖b' + (θ : ℂ) * (a' - b')‖ ^ (p - 1)| := by
                change ‖(((p + 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1) : ℝ) : ℂ) -
                  (((p + 1) / 2 * ‖b' + (θ : ℂ) * (a' - b')‖ ^ (p - 1) : ℝ) : ℂ)‖ = _
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        _ = (p + 1) / 2 * |x ^ (p - 1) - y ^ (p - 1)| := by
              rw [show (p + 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 1) -
                (p + 1) / 2 * ‖b' + (θ : ℂ) * (a' - b')‖ ^ (p - 1) =
                (p + 1) / 2 * (x ^ (p - 1) - y ^ (p - 1)) by ring,
                abs_mul, abs_of_nonneg hcoef]
    rw [hnorm]
    dsimp [C, M, δ]
    calc
      (p + 1) / 2 * |x ^ (p - 1) - y ^ (p - 1)| ≤
          (p + 1) / 2 * ((p - 1) * M ^ (p - 2) * δ) :=
        mul_le_mul_of_nonneg_left hpow' hcoef
      _ = ((p + 1) / 2 * (p - 1)) * M ^ (p - 2) * δ := by ring
  calc
    ‖nlsQplus p a b - nlsQplus p a' b'‖ =
        ‖∫ θ in (0 : ℝ)..1, (A θ - A' θ)‖ := by
          rw [nlsQplus, nlsQplus, ← intervalIntegral.integral_sub hAint hA'int]
    _ ≤ (C * (‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖) ^ (p - 2) *
          (‖a - a'‖ + ‖b - b'‖)) * |1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = C * (‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖) ^ (p - 2) *
          (‖a - a'‖ + ‖b - b'‖) := by simp

theorem norm_nlsQminus_sub_le (p : ℝ) (hp : 3 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b a' b' : ℂ,
      ‖nlsQminus p a b - nlsQminus p a' b'‖ ≤
        C * (‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖) ^ (p - 2) *
          (‖a - a'‖ + ‖b - b'‖) := by
  let C : ℝ := (p - 1) / 2 * p
  have hC : 0 < C := by
    dsimp [C]
    have hp3 : 0 < p := by linarith
    have hp1 : 0 < p - 1 := by linarith
    positivity
  refine ⟨C, hC, ?_⟩
  intro a b a' b'
  let B : ℝ → ℂ := fun θ ↦
    (((p - 1) / 2 * ‖b + (θ : ℂ) * (a - b)‖ ^ (p - 3) : ℝ) : ℂ) *
      (b + (θ : ℂ) * (a - b)) ^ 2
  let B' : ℝ → ℂ := fun θ ↦
    (((p - 1) / 2 * ‖b' + (θ : ℂ) * (a' - b')‖ ^ (p - 3) : ℝ) : ℂ) *
      (b' + (θ : ℂ) * (a' - b')) ^ 2
  have hB : Continuous B := continuous_nlsQminus_integrand p hp a b
  have hB' : Continuous B' := continuous_nlsQminus_integrand p hp a' b'
  have hBint : IntervalIntegrable B volume 0 1 := hB.intervalIntegrable 0 1
  have hB'int : IntervalIntegrable B' volume 0 1 := hB'.intervalIntegrable 0 1
  have hq : 0 ≤ p - 3 := by linarith
  have hM : 0 ≤ ‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖ := by positivity
  have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      ‖B θ - B' θ‖ ≤ C * (‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖) ^ (p - 2) *
        (‖a - a'‖ + ‖b - b'‖) := by
    intro θ hθ
    have hθ0 : 0 ≤ θ := by
      have h := hθ.1
      rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at h
      exact h.le
    have hθ1 : θ ≤ 1 := by
      have h := hθ.2
      rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at h
      exact h
    let z := b + (θ : ℂ) * (a - b)
    let z' := b' + (θ : ℂ) * (a' - b')
    let M := ‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖
    let δ := ‖a - a'‖ + ‖b - b'‖
    have hzM : ‖z‖ + ‖z'‖ ≤ M := by
      dsimp [z, z', M]
      have h₁ := nls_segment_norm_le a b θ hθ0 hθ1
      have h₂ := nls_segment_norm_le a' b' θ hθ0 hθ1
      nlinarith [norm_nonneg a, norm_nonneg a', norm_nonneg b, norm_nonneg b']
    have hδ : ‖z - z'‖ ≤ δ := by
      dsimp [z, z', δ]
      exact nls_segment_sub_norm_le a b a' b' θ hθ0 hθ1
    have hcoeff : 0 ≤ (p - 1) / 2 := by linarith
    have hG := nls_complex_rpow_mul_sq_sub_le (p - 3) hq z z'
    have hpow : (‖z‖ + ‖z'‖) ^ (p - 2) ≤ M ^ (p - 2) :=
      nls_rpow_mono _ _ _ (by positivity) hzM (by linarith)
    have hG' :
        ‖((‖z‖ ^ (p - 3) : ℝ) : ℂ) * z ^ 2 -
          ((‖z'‖ ^ (p - 3) : ℝ) : ℂ) * z' ^ 2‖ ≤
          p * (‖z‖ + ‖z'‖) ^ (p - 2) * ‖z - z'‖ := by
      simpa only [show p - 3 + 3 = p by ring, show p - 3 + 1 = p - 2 by ring]
        using hG
    have hnorm : ‖B θ - B' θ‖ =
        (p - 1) / 2 *
          ‖((‖z‖ ^ (p - 3) : ℝ) : ℂ) * z ^ 2 -
            ((‖z'‖ ^ (p - 3) : ℝ) : ℂ) * z' ^ 2‖ := by
      have hfactor : B θ - B' θ =
          (((p - 1) / 2 : ℝ) : ℂ) *
            (((‖z‖ ^ (p - 3) : ℝ) : ℂ) * z ^ 2 -
              ((‖z'‖ ^ (p - 3) : ℝ) : ℂ) * z' ^ 2) := by
        dsimp [B, B', z]
        push_cast
        ring
      rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hcoeff]
    rw [hnorm]
    dsimp [C, M, δ]
    calc
      (p - 1) / 2 *
          ‖((‖z‖ ^ (p - 3) : ℝ) : ℂ) * z ^ 2 -
            ((‖z'‖ ^ (p - 3) : ℝ) : ℂ) * z' ^ 2‖ ≤
          (p - 1) / 2 * ((p - 3 + 3) * (‖z‖ + ‖z'‖) ^ (p - 2) * ‖z - z'‖) :=
        by
          simpa only [show p - 3 + 3 = p by ring] using
            mul_le_mul_of_nonneg_left hG' hcoeff
      _ ≤ (p - 1) / 2 * (p - 3 + 3) * M ^ (p - 2) * δ := by
        have hpcoef : 0 ≤ p - 3 + 3 := by linarith
        have hpowδ : 0 ≤ (‖z‖ + ‖z'‖) ^ (p - 2) := by positivity
        calc
          (p - 1) / 2 * ((p - 3 + 3) *
              (‖z‖ + ‖z'‖) ^ (p - 2) * ‖z - z'‖) ≤
              (p - 1) / 2 * ((p - 3 + 3) *
                M ^ (p - 2) * ‖z - z'‖) := by
                  gcongr
          _ ≤ (p - 1) / 2 * ((p - 3 + 3) * M ^ (p - 2) * δ) := by
                gcongr
          _ = (p - 1) / 2 * (p - 3 + 3) * M ^ (p - 2) * δ := by ring
      _ = ((p - 1) / 2 * p) * M ^ (p - 2) * δ := by ring
  calc
    ‖nlsQminus p a b - nlsQminus p a' b'‖ =
        ‖∫ θ in (0 : ℝ)..1, (B θ - B' θ)‖ := by
          rw [nlsQminus, nlsQminus, ← intervalIntegral.integral_sub hBint hB'int]
    _ ≤ (C * (‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖) ^ (p - 2) *
          (‖a - a'‖ + ‖b - b'‖)) * |1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = C * (‖a‖ + ‖a'‖ + ‖b‖ + ‖b'‖) ^ (p - 2) *
          (‖a - a'‖ + ‖b - b'‖) := by simp

theorem holderNorm_nlsQ_comp_le (p : ℝ) (hp : 3 ≤ p) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℂ → ℂ → ℂ,
      (Q = nlsQplus p ∨ Q = nlsQminus p) →
      ∀ (I : Set ℝ) (f g : ℝ → ℂ),
        holderNorm α I (fun x ↦ Q (f x) (g x)) ≤
          ENNReal.ofReal C * (holderNorm 0 I f + holderNorm 0 I g) ^ (p - 2) *
            (holderNorm α I f + holderNorm α I g) := by
  have _hα_nonneg : 0 ≤ α := hα0
  have _hα_lt_one : α < 1 := hα1
  obtain ⟨Cp, hCp, hplus⟩ := norm_nlsQplus_sub_le p hp
  obtain ⟨Cm, hCm, hminus⟩ := norm_nlsQminus_sub_le p hp
  let q := p - 2
  let C0 := Cp + Cm
  let L := C0 * (1 + (2 : ℝ) ^ q)
  let C := 2 * L
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hC0 : 0 < C0 := by dsimp [C0]; linarith
  have htwoq : 0 ≤ (2 : ℝ) ^ q := Real.rpow_nonneg (by norm_num) _
  have hC0L : C0 ≤ L := by
    dsimp [L]
    nlinarith [mul_nonneg hC0.le htwoq]
  have hC0twoq : C0 * (2 : ℝ) ^ q ≤ L := by
    dsimp [L]
    nlinarith [mul_nonneg hC0.le htwoq]
  have hC : 0 < C := by dsimp [C, L]; positivity
  refine ⟨C, hC, ?_⟩
  intro Q hQ I f g
  let K := holderNorm 0 I f + holderNorm 0 I g
  let H := holderNorm α I f + holderNorm α I g
  let B0 := ENNReal.ofReal L * K ^ q * H
  have hKleH : K ≤ H := by
    dsimp [K, H]
    exact add_le_add (holderNorm_zero_le α I f) (holderNorm_zero_le α I g)
  have hpair (x : ℝ) (hx : x ∈ I) :
      ENNReal.ofReal (‖f x‖ + ‖g x‖) ≤ K := by
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    simpa [K] using add_le_add
      (holderNorm_point_le_zero I f x hx) (holderNorm_point_le_zero I g x hx)
  have hvalue (x : ℝ) (hx : x ∈ I) :
      ‖Q (f x) (g x)‖ₑ ≤ B0 := by
    let R := ‖f x‖ + ‖g x‖
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hreal : ‖Q (f x) (g x)‖ ≤ C0 * R ^ q * R := by
      rcases hQ with hplusQ | hminusQ
      · rw [hplusQ]
        have hraw := hplus (f x) (g x) 0 0
        have hzero : nlsQplus p 0 0 = 0 := by
          unfold nlsQplus
          have hp1 : p - 1 ≠ 0 := by linarith
          simp [Real.zero_rpow hp1]
        have hraw' : ‖nlsQplus p (f x) (g x)‖ ≤ Cp * R ^ q * R := by
          rw [hzero] at hraw
          simpa [R, q] using hraw
        have hcoeff : Cp ≤ C0 := by dsimp [C0]; linarith
        calc
          ‖nlsQplus p (f x) (g x)‖ ≤ Cp * R ^ q * R := hraw'
          _ ≤ C0 * R ^ q * R := by
            calc
              Cp * R ^ q * R = Cp * (R ^ q * R) := by ring
              _ ≤ C0 * (R ^ q * R) :=
                mul_le_mul_of_nonneg_right hcoeff
                  (mul_nonneg (Real.rpow_nonneg hR _) hR)
              _ = C0 * R ^ q * R := by ring
      · rw [hminusQ]
        have hraw := hminus (f x) (g x) 0 0
        have hzero : nlsQminus p 0 0 = 0 := by
          simp [nlsQminus]
        have hraw' : ‖nlsQminus p (f x) (g x)‖ ≤ Cm * R ^ q * R := by
          rw [hzero] at hraw
          simpa [R, q] using hraw
        have hcoeff : Cm ≤ C0 := by dsimp [C0]; linarith
        calc
          ‖nlsQminus p (f x) (g x)‖ ≤ Cm * R ^ q * R := hraw'
          _ ≤ C0 * R ^ q * R := by
            calc
              Cm * R ^ q * R = Cm * (R ^ q * R) := by ring
              _ ≤ C0 * (R ^ q * R) :=
                mul_le_mul_of_nonneg_right hcoeff
                  (mul_nonneg (Real.rpow_nonneg hR _) hR)
              _ = C0 * R ^ q * R := by ring
    have hE := enorm_le_ofReal_rpow_mul (Q (f x) (g x)) C0 R R q
      hC0.le hR hq hreal
    have hRle : ENNReal.ofReal R ≤ K := by
      simpa [R] using hpair x hx
    calc
      ‖Q (f x) (g x)‖ₑ ≤ ENNReal.ofReal C0 * ENNReal.ofReal R ^ q *
          ENNReal.ofReal R := hE
      _ ≤ ENNReal.ofReal C0 * K ^ q * H := by
        have hpow : ENNReal.ofReal R ^ q ≤ K ^ q :=
          ENNReal.rpow_le_rpow hRle hq
        have hlast : ENNReal.ofReal R ≤ H := hRle.trans hKleH
        calc
          ENNReal.ofReal C0 * ENNReal.ofReal R ^ q * ENNReal.ofReal R =
              ENNReal.ofReal C0 *
                (ENNReal.ofReal R ^ q * ENNReal.ofReal R) := by ring
          _ ≤ ENNReal.ofReal C0 * (K ^ q * H) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpow hlast
                (zero_le : 0 ≤ ENNReal.ofReal R)
                (zero_le : 0 ≤ K ^ q)) (zero_le)
          _ = ENNReal.ofReal C0 * K ^ q * H := by ring
      _ ≤ B0 := by
        dsimp [B0]
        gcongr
  have hsup :
      (⨆ x ∈ I, ‖Q (f x) (g x)‖ₑ) ≤ B0 := by
    refine iSup_le fun x => iSup_le fun hx => ?_
    exact hvalue x hx
  have hsemi (hα : α ≠ 0) :
      (⨆ (x : ℝ) (_ : x ∈ I) (y : ℝ) (_ : y ∈ I)
        (_ : 0 < |x - y| ∧ |x - y| ≤ 1),
        ‖Q (f x) (g x) - Q (f y) (g y)‖ₑ /
          ENNReal.ofReal (|x - y| ^ α)) ≤ B0 := by
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun y =>
      iSup_le fun hy => iSup_le fun hd => ?_
    let R := (‖f x‖ + ‖g x‖) + (‖f y‖ + ‖g y‖)
    let D := ‖f x - f y‖ + ‖g x - g y‖
    let W := ENNReal.ofReal (|x - y| ^ α)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hRle : ENNReal.ofReal R ≤ 2 * K := by
      have hxpair := hpair x hx
      have hypair := hpair y hy
      dsimp [R]
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      simpa [two_mul] using add_le_add hxpair hypair
    have hDle : ENNReal.ofReal D ≤ H * W := by
      have hfx := holderNorm_diff_le_mul α hα I f x y hx hy hd
      have hgx := holderNorm_diff_le_mul α hα I g x y hx hy hd
      dsimp [D, H, W]
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      calc
        ENNReal.ofReal ‖f x - f y‖ + ENNReal.ofReal ‖g x - g y‖ =
            ‖f x - f y‖ₑ + ‖g x - g y‖ₑ := by simp
        _ ≤
            holderNorm α I f * ENNReal.ofReal (|x - y| ^ α) +
              holderNorm α I g * ENNReal.ofReal (|x - y| ^ α) :=
          add_le_add hfx hgx
        _ = (holderNorm α I f + holderNorm α I g) *
            ENNReal.ofReal (|x - y| ^ α) := by rw [add_mul]
    have hreal : ‖Q (f x) (g x) - Q (f y) (g y)‖ ≤ C0 * R ^ q * D := by
      rcases hQ with hplusQ | hminusQ
      · rw [hplusQ]
        have hraw := hplus (f x) (g x) (f y) (g y)
        have hraw' : ‖nlsQplus p (f x) (g x) - nlsQplus p (f y) (g y)‖ ≤
            Cp * R ^ q * D := by
          simpa [R, D, add_comm, add_left_comm, add_assoc] using hraw
        have hcoeff : Cp ≤ C0 := by dsimp [C0]; linarith
        calc
          ‖nlsQplus p (f x) (g x) - nlsQplus p (f y) (g y)‖ ≤
              Cp * R ^ q * D := hraw'
          _ ≤ C0 * R ^ q * D := by
            calc
              Cp * R ^ q * D = Cp * (R ^ q * D) := by ring
              _ ≤ C0 * (R ^ q * D) :=
                mul_le_mul_of_nonneg_right hcoeff
                  (mul_nonneg (Real.rpow_nonneg hR _) hD)
              _ = C0 * R ^ q * D := by ring
      · rw [hminusQ]
        have hraw := hminus (f x) (g x) (f y) (g y)
        have hraw' : ‖nlsQminus p (f x) (g x) - nlsQminus p (f y) (g y)‖ ≤
            Cm * R ^ q * D := by
          simpa [R, D, add_comm, add_left_comm, add_assoc] using hraw
        have hcoeff : Cm ≤ C0 := by dsimp [C0]; linarith
        calc
          ‖nlsQminus p (f x) (g x) - nlsQminus p (f y) (g y)‖ ≤
              Cm * R ^ q * D := hraw'
          _ ≤ C0 * R ^ q * D := by
            calc
              Cm * R ^ q * D = Cm * (R ^ q * D) := by ring
              _ ≤ C0 * (R ^ q * D) :=
                mul_le_mul_of_nonneg_right hcoeff
                  (mul_nonneg (Real.rpow_nonneg hR _) hD)
              _ = C0 * R ^ q * D := by ring
    have hE := enorm_le_ofReal_rpow_mul
      (Q (f x) (g x) - Q (f y) (g y)) C0 R D q hC0.le hR hq hreal
    have hlarge :
        ‖Q (f x) (g x) - Q (f y) (g y)‖ₑ ≤
          ENNReal.ofReal C0 * (2 * K) ^ q * (H * W) := by
      calc
        ‖Q (f x) (g x) - Q (f y) (g y)‖ₑ ≤
            ENNReal.ofReal C0 * ENNReal.ofReal R ^ q * ENNReal.ofReal D := hE
        _ ≤ ENNReal.ofReal C0 * (2 * K) ^ q * (H * W) := by
          gcongr
    have hscale :
        ENNReal.ofReal C0 * (2 * K) ^ q * (H * W) ≤ B0 * W := by
      have hcoef : ENNReal.ofReal C0 * (2 : ℝ≥0∞) ^ q ≤ ENNReal.ofReal L := by
        have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
        rw [htwo, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hq,
          ← ENNReal.ofReal_mul hC0.le]
        exact ENNReal.ofReal_le_ofReal hC0twoq
      calc
        ENNReal.ofReal C0 * (2 * K) ^ q * (H * W) =
            (ENNReal.ofReal C0 * (2 : ℝ≥0∞) ^ q * K ^ q * H) * W := by
              rw [ENNReal.mul_rpow_of_nonneg (2 : ℝ≥0∞) K hq]
              ring
        _ ≤ B0 * W := by
          apply mul_le_mul_of_nonneg_right
          · dsimp [B0]
            calc
              ENNReal.ofReal C0 * (2 : ℝ≥0∞) ^ q * K ^ q * H ≤
                  ENNReal.ofReal L * K ^ q * H := by gcongr
              _ = ENNReal.ofReal L * K ^ q * H := rfl
          · exact zero_le
    have hWpos : 0 < |x - y| ^ α := Real.rpow_pos_of_pos hd.1 _
    have hW0 : W ≠ 0 := by
      apply (ENNReal.ofReal_ne_zero_iff).2
      exact hWpos
    have hWtop : W ≠ ∞ := ENNReal.ofReal_ne_top
    exact (ENNReal.div_le_iff hW0 hWtop).2 (hlarge.trans hscale)
  have hholder : holderNorm α I (fun x ↦ Q (f x) (g x)) ≤ B0 + B0 := by
    by_cases hα : α = 0
    · simpa [holderNorm, hα] using
        hsup.trans (le_add_of_nonneg_right (zero_le : 0 ≤ B0))
    · simpa [holderNorm, hα] using add_le_add hsup (hsemi hα)
  have hCof : ENNReal.ofReal C = 2 * ENNReal.ofReal L := by
    dsimp [C]
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  have htarget : B0 + B0 = ENNReal.ofReal C * K ^ q * H := by
    dsimp [B0]
    rw [hCof]
    ring
  rw [htarget] at hholder
  simpa [C, K, H, q] using hholder

end InfiniteVolume

end
