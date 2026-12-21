module

public import InfiniteVolume.Periodic.Fourier
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Fourier.AddCircle

/-!
# The Gaussian and periodic heat kernels

Lemma S2.1 of `docs/notes/stochastic-heat-langevin.md` (the Gaussian kernel, its derivatives and
majorants; SF8) and Lemma S2.2 (the periodic heat kernel `perHeat`: smoothness, positivity,
symmetry, periodicity, unfolding, Fourier coefficients and series, mass `e^{-t}`,
Chapman–Kolmogorov).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- `g_t(w) = (4πt)^{-1/2} e^{-w²/(4t)}` for `t > 0` (§1.1); junk `0` for `t ≤ 0`. -/
def gaussKer (t w : ℝ) : ℝ :=
  if 0 < t then (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(w ^ 2) / (4 * t)) else 0

/-- `q_t = e^{-t} g_t` (the paper's `q_r`, L1153). -/
def qKer (t w : ℝ) : ℝ := Real.exp (-t) * gaussKer t w

/-- The periodized kernel `H^M_t(x, y) = ∑_m q_t(x - y + 2πmM)` (§1.1, L1153); `0` for `t ≤ 0`
(every theorem assumes `0 < M`). -/
def perHeat (M t x y : ℝ) : ℝ := ∑' m : ℤ, qKer t (x - y + 2 * Real.pi * m * M)

private theorem gaussKer_integral (t : ℝ) (ht : 0 < t) :
    ∫ w, gaussKer t w = 1 := by
  have hform : (fun w : ℝ => gaussKer t w) =
      fun w => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(w ^ 2) / (4 * t)) := by
    funext w
    simp [gaussKer, ht]
  have hgauss : ∫ w : ℝ, Real.exp (-(w ^ 2) / (4 * t)) =
      Real.sqrt (Real.pi / (1 / (4 * t))) := by
    have hfun : (fun w : ℝ => Real.exp (-(w ^ 2) / (4 * t))) =
        fun w => Real.exp (-(1 / (4 * t)) * w ^ 2) := by
      funext w
      congr 1
      field_simp
    rw [hfun, integral_gaussian]
  rw [hform, integral_const_mul, hgauss]
  have hp : 0 < 4 * Real.pi * t := by positivity
  have hs : Real.sqrt (Real.pi / (1 / (4 * t))) = Real.sqrt (4 * Real.pi * t) := by
    congr 1
    field_simp
  rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_add hp]
  norm_num

private theorem rpow_neg_half_sq (z : ℝ) (hz : 0 < z) :
    (z ^ (-(1 / 2 : ℝ))) ^ 2 = z⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
  norm_num
  rw [Real.rpow_neg hz.le, Real.rpow_one]

private theorem iteratedDeriv_gaussKer_formula (k : ℕ) (t : ℝ) (ht : 0 < t) :
    ∀ w, iteratedDeriv k (gaussKer t) w =
      let A := (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))
      let c := (2 * t) ^ (-(1 / 2 : ℝ))
      A * (c ^ k * ((-1 : ℝ) ^ k * Polynomial.aeval (c * w) (Polynomial.hermite k) *
        Real.exp (-((c * w) ^ 2 / 2)))) := by
  let A : ℝ := (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))
  let c : ℝ := (2 * t) ^ (-(1 / 2 : ℝ))
  have hc : c ^ 2 = (2 * t)⁻¹ := by
    dsimp [c]
    exact rpow_neg_half_sq _ (by positivity)
  have hexp (w : ℝ) : -((c * w) ^ 2 / 2) = -(w ^ 2) / (4 * t) := by
    rw [mul_pow, hc]
    field_simp [ne_of_gt ht]
    ring_nf
  have hform : gaussKer t = fun w => A * Real.exp (-((c * w) ^ 2 / 2)) := by
    funext w
    rw [gaussKer, ite_eq_left ht]
    dsimp [A]
    rw [hexp]
  have hbase (m : ℕ) : ContDiff ℝ m (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) := by
    fun_prop
  intro w
  calc
    iteratedDeriv k (gaussKer t) w =
        iteratedDeriv k (fun y => A * Real.exp (-((c * y) ^ 2 / 2))) w := by rw [hform]
    _ = A * iteratedDeriv k (fun y => Real.exp (-((c * y) ^ 2 / 2))) w := by
      rw [iteratedDeriv_const_mul_field]
    _ = A * (c ^ k * iteratedDeriv k (fun y => Real.exp (-(y ^ 2 / 2))) (c * w)) := by
      rw [iteratedDeriv_comp_const_mul (hbase k) c]
    _ = A * (c ^ k * ((-1 : ℝ) ^ k * Polynomial.aeval (c * w)
          (Polynomial.hermite k) * Real.exp (-((c * w) ^ 2 / 2)))) := by
      rw [iteratedDeriv_eq_iterate, Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]

private theorem derivative_hermite_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.hermite n := by
  induction n with
  | zero => simp only [zero_add, Polynomial.hermite_one, Polynomial.derivative_X,
      Polynomial.hermite_zero, Nat.cast_one, Polynomial.C_1, mul_one]
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), Polynomial.derivative_sub,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, ih,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    rw [add_sub_assoc]
    rw [show Polynomial.X * (Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.hermite n) -
        Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.derivative (Polynomial.hermite n) =
        Polynomial.C ((n + 1 : ℕ) : ℤ) *
          (Polynomial.X * Polynomial.hermite n -
            Polynomial.derivative (Polynomial.hermite n)) by ring]
    rw [← Polynomial.hermite_succ]
    simp only [Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
    ring

private theorem hermite_recurrence (n : ℕ) :
    Polynomial.hermite (n + 2) =
      Polynomial.X * Polynomial.hermite (n + 1) -
        Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.hermite n := by
  rw [show n + 2 = (n + 1) + 1 by omega, Polynomial.hermite_succ,
    derivative_hermite_succ]

private theorem hasDerivAt_gaussian_profile (k : ℕ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => (-1 : ℝ) ^ k *
      Polynomial.aeval v (Polynomial.hermite k) * Real.exp (-(v ^ 2 / 2)))
      ((-1 : ℝ) ^ (k + 1) * Polynomial.aeval u (Polynomial.hermite (k + 1)) *
        Real.exp (-(u ^ 2 / 2))) u := by
  have he : HasDerivAt (fun v : ℝ => Real.exp (-(v ^ 2 / 2)))
      (-u * Real.exp (-(u ^ 2 / 2))) u := by
    convert ((((hasDerivAt_id u).pow 2).div_const 2).neg.exp) using 1
    · ext v
      simp only [id_eq, Pi.pow_apply, Pi.neg_apply]
    · simp only [id_eq, Pi.pow_apply, Pi.neg_apply]
      ring
  convert (((Polynomial.hermite k).hasDerivAt_aeval u).const_mul ((-1 : ℝ) ^ k)).mul he
    using 1
  rw [Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X, pow_succ]
  ring

private theorem hasDerivAt_kernel_scale (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun r : ℝ => (a * r) ^ (-(1 / 2 : ℝ)))
      (-((a * t) ^ (-(1 / 2 : ℝ))) / (2 * t)) t := by
  convert ((hasDerivAt_id t).const_mul a).rpow_const
    (p := -(1 / 2 : ℝ)) (Or.inl (ne_of_gt (mul_pos ha ht))) using 1 <;> dsimp only [id_eq]
  rw [Real.rpow_sub_one (ne_of_gt (mul_pos ha ht))]
  field_simp

private theorem pow_mul_gaussian_le (n : ℕ) (u : ℝ) :
    |u| ^ n * Real.exp (-(u ^ 2) / 4) ≤ Real.exp ((n : ℝ) ^ 2) := by
  have hp : |u| ^ n ≤ Real.exp ((n : ℝ) * |u|) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (abs_nonneg u)
    linarith [Real.add_one_le_exp |u|]
  calc
    |u| ^ n * Real.exp (-(u ^ 2) / 4) ≤
        Real.exp ((n : ℝ) * |u|) * Real.exp (-(u ^ 2) / 4) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * |u| - u ^ 2 / 4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp ((n : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (|u| - 2 * (n : ℝ)), sq_abs u]

private theorem polynomial_gaussian_le (p : Polynomial ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ,
      |Polynomial.aeval u p| * Real.exp (-(u ^ 2) / 2) ≤
        C * Real.exp (-(u ^ 2) / 4) := by
  let C : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1),
    |(p.coeff i : ℝ)| * Real.exp ((i : ℝ) ^ 2)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨C + 1, by positivity, fun u => ?_⟩
  have hpoly : |Polynomial.aeval u p| ≤
      ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)| * |u| ^ i := by
    rw [Polynomial.aeval_eq_sum_range]
    simpa only [zsmul_eq_mul, abs_mul, abs_pow] using
      (Finset.abs_sum_le_sum_abs
        (fun i => (p.coeff i : ℝ) * u ^ i) (Finset.range (p.natDegree + 1)))
  have hhalf : Real.exp (-(u ^ 2) / 2) =
      Real.exp (-(u ^ 2) / 4) * Real.exp (-(u ^ 2) / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    |Polynomial.aeval u p| * Real.exp (-(u ^ 2) / 2) ≤
        (∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℝ)| * |u| ^ i) *
          Real.exp (-(u ^ 2) / 2) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ ≤ C * Real.exp (-(u ^ 2) / 4) := by
      rw [Finset.sum_mul]
      dsimp [C]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [hhalf]
      calc
        |(p.coeff i : ℝ)| * |u| ^ i *
            (Real.exp (-(u ^ 2) / 4) * Real.exp (-(u ^ 2) / 4)) =
            |(p.coeff i : ℝ)| * (|u| ^ i * Real.exp (-(u ^ 2) / 4)) *
              Real.exp (-(u ^ 2) / 4) := by ring
        _ ≤ |(p.coeff i : ℝ)| * Real.exp ((i : ℝ) ^ 2) *
            Real.exp (-(u ^ 2) / 4) := by
          gcongr
          exact pow_mul_gaussian_le i u
    _ ≤ (C + 1) * Real.exp (-(u ^ 2) / 4) := by gcongr; linarith

private theorem gaussian_abs_first_moment (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ, |x| * Real.exp (-a * x ^ 2) = a⁻¹ := by
  have hhalf : ∫ x : ℝ in Set.Ioi 0, x * Real.exp (-a * x ^ 2) = (2 * a)⁻¹ := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    convert integral_mul_cexp_neg_mul_sq (b := (a : ℂ)) (by simpa using ha) using 1
    · congr 1
      ext x
      simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.ofReal_pow]
    · push_cast
      rfl
  calc
    ∫ x : ℝ, |x| * Real.exp (-a * x ^ 2) =
        ∫ x : ℝ, |x| * Real.exp (-a * |x| ^ 2) := by simp only [sq_abs]
    _ = 2 * ∫ x : ℝ in Set.Ioi 0, x * Real.exp (-a * x ^ 2)  :=
      integral_comp_abs (f := fun x : ℝ => x * Real.exp (-a * x ^ 2))
    _ = a⁻¹ := by rw [hhalf]; field_simp

private theorem gaussian_second_moment (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = Real.sqrt (Real.pi / a) / (2 * a) := by
  have hi : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) := by
    simpa only [Real.rpow_two] using
      (integrable_rpow_mul_exp_neg_mul_sq ha (s := 2) (by norm_num))
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y * Real.exp (-a * y ^ 2))
      (Real.exp (-a * x ^ 2) - 2 * a * (x ^ 2 * Real.exp (-a * x ^ 2))) x := by
    convert (hasDerivAt_id x).mul (((hasDerivAt_id x).pow 2).const_mul (-a)).exp
      using 1
    · rfl
    · simp only [id_eq, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat]
      ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((integrable_exp_neg_mul_sq ha).sub (hi.const_mul (2 * a)))
    (integrable_mul_exp_neg_mul_sq ha)
  rw [integral_sub (integrable_exp_neg_mul_sq ha) (hi.const_mul (2 * a)),
    integral_const_mul, integral_gaussian] at hz
  apply (eq_div_iff (by positivity : 2 * a ≠ 0)).mpr
  linarith

private theorem hasDerivAt_gaussKer_space (t w : ℝ) (ht : 0 < t) :
    HasDerivAt (gaussKer t) (-w / (2 * t) * gaussKer t w) w := by
  have hf : gaussKer t = fun x : ℝ => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(x ^ 2) / (4 * t)) := by
    funext x
    exact ite_eq_left ht
  rw [hf]
  convert (((((hasDerivAt_id w).pow 2).neg.div_const (4 * t)).exp).const_mul
    ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)))) using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply, Pi.neg_apply, Nat.reduceSub, Nat.cast_ofNat]
    ring

private theorem gaussKer_second_deriv (t w : ℝ) (ht : 0 < t) :
    iteratedDeriv 2 (gaussKer t) w =
      (w ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * gaussKer t w := by
  have hfirst : deriv (gaussKer t) = fun x => -x / (2 * t) * gaussKer t x :=
    funext fun x => (hasDerivAt_gaussKer_space t x ht).deriv
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hfirst]
  have h := (((hasDerivAt_id w).neg.div_const (2 * t)).mul
    (hasDerivAt_gaussKer_space t w ht)).deriv
  dsimp only [id_eq, Pi.mul_apply, Pi.neg_apply] at h
  change deriv ((fun x : ℝ => -x / (2 * t)) * gaussKer t) w = _
  rw [h]
  field_simp
  ring

private theorem gaussKer_convolution (t s x : ℝ) (ht : 0 < t) (hs : 0 < s) :
    ∫ y, gaussKer t (x - y) * gaussKer s y = gaussKer (t + s) x := by
  let v : ℝ := t + s
  let m : ℝ := s * x / v
  let c : ℝ := v / (4 * t * s)
  let A : ℝ := (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))
  let B : ℝ := (4 * Real.pi * s) ^ (-(1 / 2 : ℝ))
  have hv : 0 < v := by dsimp [v]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hcomplete (y : ℝ) :
      -(x - y) ^ 2 / (4 * t) - y ^ 2 / (4 * s) =
        -x ^ 2 / (4 * v) - c * (y - m) ^ 2 := by
    dsimp [v, m, c]
    field_simp [ne_of_gt ht, ne_of_gt hs, ne_of_gt (add_pos ht hs)]
    ring_nf
  have hpoint (y : ℝ) :
      gaussKer t (x - y) * gaussKer s y =
        (A * B * Real.exp (-x ^ 2 / (4 * v))) * Real.exp (-c * (y - m) ^ 2) := by
    unfold gaussKer
    rw [ite_eq_left ht, ite_eq_left hs]
    dsimp [A, B]
    calc
      _ = (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-(x - y) ^ 2 / (4 * t)) * Real.exp (-y ^ 2 / (4 * s))) := by ring_nf
      _ = (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(x - y) ^ 2 / (4 * t) - y ^ 2 / (4 * s)) := by
        rw [← Real.exp_add]
        congr 1
        ring_nf
      _ = (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-x ^ 2 / (4 * v) - c * (y - m) ^ 2) := by rw [hcomplete y]
      _ = (A * B * Real.exp (-x ^ 2 / (4 * v))) * Real.exp (-c * (y - m) ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add]
        dsimp [A, B]
        ring_nf
  have hshift : ∫ y : ℝ, Real.exp (-c * (y - m) ^ 2) = Real.sqrt (Real.pi / c) := by
    calc
      ∫ y : ℝ, Real.exp (-c * (y - m) ^ 2) = ∫ y, Real.exp (-c * y ^ 2) := by
        simpa only [sub_eq_add_neg] using
          (integral_add_right_eq_self (fun y : ℝ => Real.exp (-c * y ^ 2)) (-m))
      _ = Real.sqrt (Real.pi / c) := by rw [integral_gaussian]
  have rpow_sq (z : ℝ) (hz : 0 < z) : (z ^ (-(1 / 2 : ℝ))) ^ 2 = z⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    norm_num
    rw [Real.rpow_neg hz.le, Real.rpow_one]
  have hA2 : A ^ 2 = (4 * Real.pi * t)⁻¹ := by
    dsimp [A]
    exact rpow_sq _ (by positivity)
  have hB2 : B ^ 2 = (4 * Real.pi * s)⁻¹ := by
    dsimp [B]
    exact rpow_sq _ (by positivity)
  have hR2 : ((4 * Real.pi * v) ^ (-(1 / 2 : ℝ))) ^ 2 =
      (4 * Real.pi * v)⁻¹ := rpow_sq _ (by positivity)
  have hnorm : A * B * Real.sqrt (Real.pi / c) =
      (4 * Real.pi * v) ^ (-(1 / 2 : ℝ)) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hA2, hB2, hR2]
    dsimp [c, v]
    field_simp [ne_of_gt ht, ne_of_gt hs, ne_of_gt hv]
  calc
    ∫ y, gaussKer t (x - y) * gaussKer s y =
        (A * B * Real.exp (-x ^ 2 / (4 * v))) * ∫ y, Real.exp (-c * (y - m) ^ 2) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hpoint), integral_const_mul]
    _ = (A * B * Real.sqrt (Real.pi / c)) * Real.exp (-x ^ 2 / (4 * v)) := by
      rw [hshift]
      ring_nf
    _ = (4 * Real.pi * v) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * v)) := by
      rw [hnorm]
    _ = gaussKer v x := by simp [gaussKer, hv]
    _ = gaussKer (t + s) x := by rfl

/-- Lemma S2.1(a): positivity, mass `1`, semigroup. -/
theorem gaussKer_spec (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    (∀ w, 0 < gaussKer t w) ∧ ∫ w, gaussKer t w = 1 ∧
      ∀ x, ∫ y, gaussKer t (x - y) * gaussKer s y = gaussKer (t + s) x := by
  refine ⟨?_, gaussKer_integral t ht, ?_⟩
  · intro w
    simp only [gaussKer, ite_eq_left ht]
    positivity
  · intro x
    exact gaussKer_convolution t s x ht hs

/-- Lemma S2.1(c): the Fourier multiplier `e^{-tn²}`. -/
theorem integral_gaussKer_mul_exp (t n x : ℝ) (ht : 0 < t) :
    ∫ y, (gaussKer t (x - y) : ℂ) * Complex.exp ((n * y : ℝ) * Complex.I) =
      (Real.exp (-t * n ^ 2) : ℂ) * Complex.exp ((n * x : ℝ) * Complex.I) := by
  let A : ℝ := (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))
  let a : ℂ := -((1 / (4 * t) : ℝ) : ℂ)
  let c : ℂ := ((x / (2 * t) : ℝ) : ℂ) + (n : ℂ) * Complex.I
  let d : ℂ := -((x ^ 2 / (4 * t) : ℝ) : ℂ)
  have ha : a.re < 0 := by
    dsimp [a]
    exact neg_lt_zero.mpr (div_pos one_pos (by positivity))
  have hpoint (y : ℝ) :
      (gaussKer t (x - y) : ℂ) * Complex.exp ((n * y : ℝ) * Complex.I) =
        (A : ℂ) * Complex.exp (a * (y : ℂ) ^ 2 + c * (y : ℂ) + d) := by
    simp only [gaussKer, ite_eq_left ht, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [mul_assoc, ← Complex.exp_add]
    congr 1
    dsimp [a, c, d]
    push_cast
    ring_nf
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint), integral_const_mul,
    integral_cexp_quadratic ha]
  have hnorm : (A : ℂ) * (Real.pi / -a) ^ (1 / 2 : ℂ) = 1 := by
    have hp : 0 < 4 * Real.pi * t := by positivity
    dsimp [A, a]
    rw [neg_neg, Complex.ofReal_div]
    field_simp [ne_of_gt ht]
    rw [show (↑Real.pi * ↑(4 * t) / ↑(1 : ℝ) : ℂ) = ↑(4 * Real.pi * t) by
      push_cast
      ring_nf]
    have hpow : (↑(4 * Real.pi * t) : ℂ) ^ (1 / 2 : ℂ) =
        ↑((4 * Real.pi * t) ^ (1 / 2 : ℝ)) := by
      convert (Complex.ofReal_cpow hp.le (1 / 2 : ℝ)).symm using 1
      norm_num
    rw [hpow, ← Complex.ofReal_mul]
    norm_cast
    rw [← Real.rpow_add hp]
    norm_num
  have hexp : d - c ^ 2 / (4 * a) =
      (-t * n ^ 2 : ℝ) + (n * x : ℝ) * Complex.I := by
    dsimp [a, c, d]
    push_cast
    field_simp [ne_of_gt ht]
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
  rw [← mul_assoc, hnorm, hexp, Complex.exp_add, Complex.ofReal_exp]
  ring_nf

/-- Lemma S2.1(a),(d): `∂_t ∂_x^k g = ∂_x^{k+2} g` (for `k = 0` the heat equation). -/
theorem hasDerivAt_iteratedDeriv_gaussKer (k : ℕ) (t w : ℝ) (ht : 0 < t) :
    HasDerivAt (fun r ↦ iteratedDeriv k (gaussKer r) w)
      (iteratedDeriv (k + 2) (gaussKer t) w) t := by
  let A : ℝ → ℝ := fun r => (4 * Real.pi * r) ^ (-(1 / 2 : ℝ))
  let c : ℝ → ℝ := fun r => (2 * r) ^ (-(1 / 2 : ℝ))
  let F : ℕ → ℝ → ℝ := fun n u => (-1 : ℝ) ^ n *
    Polynomial.aeval u (Polynomial.hermite n) * Real.exp (-(u ^ 2 / 2))
  have hA : HasDerivAt A (-A t / (2 * t)) t :=
    hasDerivAt_kernel_scale _ _ (by positivity) ht
  have hc : HasDerivAt c (-c t / (2 * t)) t :=
    hasDerivAt_kernel_scale _ _ (by positivity) ht
  have hcp : HasDerivAt (fun r => c r ^ k) (-(k : ℝ) * c t ^ k / (2 * t)) t := by
    convert hc.pow k using 1
    cases k with
    | zero => simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div]
    | succ n =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have hF : HasDerivAt (fun r => F k (c r * w))
      (F (k + 1) (c t * w) * (-c t / (2 * t) * w)) t :=
    by simpa only [F, Function.comp_def] using
      (hasDerivAt_gaussian_profile k (c t * w)).comp t (hc.mul_const w)
  have hrec (u : ℝ) : F (k + 2) u = -u * F (k + 1) u - (k + 1 : ℝ) * F k u := by
    dsimp [F]
    rw [hermite_recurrence]
    simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Nat.cast_add, Nat.cast_one, pow_add, pow_one]
    norm_num only [Int.cast_ofNat, map_natCast, map_add, map_one]
    ring
  have hc2 : c t ^ 2 = (2 * t)⁻¹ := rpow_neg_half_sq _ (by positivity)
  have hder := (hA.mul hcp).mul hF
  have heq : (fun r => iteratedDeriv k (gaussKer r) w) =ᶠ[𝓝 t]
      fun r => (A r * c r ^ k) * F k (c r * w) := by
    filter_upwards [eventually_gt_nhds ht] with r hr
    rw [iteratedDeriv_gaussKer_formula k r hr w]
    dsimp [A, c, F]
    ring
  apply (hder.congr_of_eventuallyEq heq).congr_deriv
  rw [iteratedDeriv_gaussKer_formula (k + 2) t ht w]
  change _ = A t * (c t ^ (k + 2) * F (k + 2) (c t * w))
  rw [hrec, pow_add, hc2]
  dsimp only [Pi.mul_apply]
  field_simp
  ring

/-- Lemma S2.1(b): `∫|∂ₓg_t| = (πt)^{-1/2}` and `∫|∂ₓ²g_t| ≤ t⁻¹`. -/
theorem integral_abs_deriv_gaussKer (t : ℝ) (ht : 0 < t) :
    ∫ w, |deriv (gaussKer t) w| = (Real.pi * t) ^ (-(1 / 2 : ℝ)) ∧
      ∫ w, |iteratedDeriv 2 (gaussKer t) w| ≤ t⁻¹ := by
  let A : ℝ := (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))
  let a : ℝ := 1 / (4 * t)
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hg : gaussKer t = fun w : ℝ => A * Real.exp (-a * w ^ 2) := by
    funext w
    simp only [gaussKer, ite_eq_left ht]
    dsimp [A, a]
    congr 1
    field_simp
  have hm : A * Real.sqrt (Real.pi / a) = 1 := by
    have h := gaussKer_integral t ht
    rwa [hg, integral_const_mul, integral_gaussian] at h
  have hi0 : Integrable (gaussKer t) := by
    rw [hg]
    exact (integrable_exp_neg_mul_sq ha).const_mul A
  have hi2 : Integrable (fun w : ℝ => w ^ 2 * gaussKer t w) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq ha (s := 2) (by norm_num)).const_mul A
    convert h using 1
    ext w
    rw [hg, Real.rpow_two]
    ring
  have hm2 : ∫ w : ℝ, w ^ 2 * gaussKer t w = 2 * t := by
    calc
      ∫ w : ℝ, w ^ 2 * gaussKer t w =
          A * ∫ w : ℝ, w ^ 2 * Real.exp (-a * w ^ 2) := by
        rw [← integral_const_mul]
        congr 1
        ext w
        rw [hg]
        ring
      _ = 2 * t := by
        rw [gaussian_second_moment a ha, ← mul_div_assoc, hm]
        dsimp [a]
        field_simp
        norm_num
  constructor
  · have hpoint (w : ℝ) : |deriv (gaussKer t) w| =
        (A / (2 * t)) * (|w| * Real.exp (-a * w ^ 2)) := by
      rw [(hasDerivAt_gaussKer_space t w ht).deriv, hg,
        abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * t),
        abs_of_pos (mul_pos hA (Real.exp_pos _))]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpoint), integral_const_mul,
      gaussian_abs_first_moment a ha]
    have heq : A / (2 * t) * a⁻¹ = 2 * A := by
      dsimp [a]
      field_simp
      norm_num
    rw [heq]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, show A ^ 2 = (4 * Real.pi * t)⁻¹ from
      rpow_neg_half_sq _ (by positivity), rpow_neg_half_sq _ (by positivity)]
    field_simp
    ring
  · have hbound (w : ℝ) : |iteratedDeriv 2 (gaussKer t) w| ≤
        (1 / (4 * t ^ 2)) * (w ^ 2 * gaussKer t w) + (1 / (2 * t)) * gaussKer t w := by
      rw [gaussKer_second_deriv t w ht, abs_mul,
        abs_of_pos ((gaussKer_spec t t ht ht).1 w)]
      calc
        _ ≤ (w ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * gaussKer t w := by
          apply mul_le_mul_of_nonneg_right _ ((gaussKer_spec t t ht ht).1 w).le
          apply abs_le.mpr
          constructor <;> linarith [div_nonneg (sq_nonneg w)
            (by positivity : 0 ≤ 4 * t ^ 2),
              (by positivity : 0 < 1 / (2 * t))]
        _ = _ := by ring
    calc
      ∫ w, |iteratedDeriv 2 (gaussKer t) w| ≤
          ∫ w, (1 / (4 * t ^ 2)) * (w ^ 2 * gaussKer t w) +
            (1 / (2 * t)) * gaussKer t w :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => abs_nonneg _)
          ((hi2.const_mul _).add (hi0.const_mul _))
          (Filter.Eventually.of_forall hbound)
      _ = t⁻¹ := by
        rw [integral_add (hi2.const_mul _) (hi0.const_mul _), integral_const_mul,
          integral_const_mul, hm2, gaussKer_integral t ht]
        field_simp
        ring

/-- Lemma S2.1(d): Gaussian bounds for the spatial derivatives. -/
theorem abs_iteratedDeriv_gaussKer_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t w : ℝ, 0 < t →
      |iteratedDeriv k (gaussKer t) w| ≤
        C * t ^ (-((1 + k : ℝ) / 2)) * Real.exp (-(w ^ 2) / (8 * t)) := by
  obtain ⟨B, hB, hbound⟩ := polynomial_gaussian_le (Polynomial.hermite k)
  let D : ℝ := (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) / 2)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D * B, mul_pos hD hB, fun t w ht => ?_⟩
  let A : ℝ := (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))
  let c : ℝ := (2 * t) ^ (-(1 / 2 : ℝ))
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : c ^ 2 = (2 * t)⁻¹ := rpow_neg_half_sq _ (by positivity)
  have hscale : A * c ^ k = D * t ^ (-((1 + k : ℝ) / 2)) := by
    dsimp [A, c, D]
    rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) ht.le,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * t)]
    rw [show -(1 / 2 : ℝ) * (k : ℝ) = -(k : ℝ) / 2 by ring]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le]
    calc
      _ = ((4 * Real.pi) ^ (-(1 / 2 : ℝ)) * 2 ^ (-(k : ℝ) / 2)) *
          (t ^ (-(1 / 2 : ℝ)) * t ^ (-(k : ℝ) / 2)) := by ring_nf
      _ = _ := by
        rw [← Real.rpow_add ht]
        congr 2
        ring_nf
  have hexp : -((c * w) ^ 2) / 4 = -(w ^ 2) / (8 * t) := by
    rw [mul_pow, hc2]
    field_simp [ne_of_gt ht]
    ring_nf
  have hsign : |(-1 : ℝ) ^ k| = 1 := by rw [abs_pow]; norm_num
  calc
    |iteratedDeriv k (gaussKer t) w| =
        (A * c ^ k) * (|Polynomial.aeval (c * w) (Polynomial.hermite k)| *
          Real.exp (-((c * w) ^ 2) / 2)) := by
      rw [iteratedDeriv_gaussKer_formula k t ht w]
      change |A * (c ^ k * ((-1 : ℝ) ^ k *
        Polynomial.aeval (c * w) (Polynomial.hermite k) *
          Real.exp (-((c * w) ^ 2 / 2))))| = _
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hA,
        abs_of_pos (pow_pos hc k), hsign, one_mul, abs_of_pos (Real.exp_pos _)]
      ring_nf
    _ ≤ (A * c ^ k) * (B * Real.exp (-((c * w) ^ 2) / 4)) := by
      exact mul_le_mul_of_nonneg_left (hbound (c * w)) (by positivity)
    _ = (D * B) * t ^ (-((1 + k : ℝ) / 2)) *
        Real.exp (-(w ^ 2) / (8 * t)) := by
      rw [hscale, hexp]
      ring_nf

private theorem contDiffAt_gaussKer_iteratedDeriv (k : ℕ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => iteratedDeriv k (gaussKer q.1) q.2) p := by
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ =>
      (4 * Real.pi * q.1) ^ (-(1 / 2 : ℝ)) *
        (((2 * q.1) ^ (-(1 / 2 : ℝ))) ^ k *
          ((-1 : ℝ) ^ k * Polynomial.aeval ((2 * q.1) ^ (-(1 / 2 : ℝ)) * q.2)
            (Polynomial.hermite k) *
              Real.exp (-(((2 * q.1) ^ (-(1 / 2 : ℝ)) * q.2) ^ 2 / 2))))) p := by
    have hA : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ => (4 * Real.pi * q.1) ^ (-(1 / 2 : ℝ))) p := by
      fun_prop (disch := positivity)
    have hc : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ => (2 * q.1) ^ (-(1 / 2 : ℝ))) p := by
      fun_prop (disch := positivity)
    have hu := hc.mul contDiffAt_snd
    have hpoly := ((Polynomial.hermite k).contDiff_aeval (⊤ : ℕ∞)).contDiffAt.comp p hu
    exact hA.mul ((hc.pow k).mul
      ((contDiffAt_const.mul hpoly).mul (((hu.pow 2).div_const 2).neg.exp)))
  apply h.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto p).eventually (eventually_gt_nhds hp)] with q hq
  exact iteratedDeriv_gaussKer_formula k q.1 hq q.2

private theorem hasFDerivAt_of_real_partials (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (a b : ℝ)
    (hf : DifferentiableAt ℝ f p)
    (ht : HasDerivAt (fun t => f (t, p.2)) a p.1)
    (hx : HasDerivAt (fun x => f (p.1, x)) b p.2) :
    HasFDerivAt f (a • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : fderiv ℝ f p (1, 0) = a := by
    have h := hf.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact h.unique ht
  have h2 : fderiv ℝ f p (0, 1) = b := by
    have h := hf.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    exact h.unique hx
  apply hf.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro q
  have heq : q = q.1 • ((1, 0) : ℝ × ℝ) + q.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  conv_lhs => rw [heq]
  simp only [map_add, map_smul, h1, h2, add_apply, smul_apply, smul_eq_mul]
  change q.1 * a + q.2 * b = a * q.1 + b * q.2
  ring

private theorem hasDerivAt_gaussKer_iterated_space (k : ℕ) (t w : ℝ) (ht : 0 < t) :
    HasDerivAt (iteratedDeriv k (gaussKer t)) (iteratedDeriv (k + 1) (gaussKer t) w) w := by
  have hg : ContDiff ℝ (k + 1 : ℕ) (gaussKer t) := by
    have heq : gaussKer t = fun x : ℝ => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(x ^ 2) / (4 * t)) := funext fun _ => ite_eq_left ht
    rw [heq]
    fun_prop
  simpa only [iteratedDeriv_succ] using
    ((hg.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)) w).hasDerivAt

private theorem hasFDerivAt_damped_gaussDeriv (k : ℕ) (P : ℝ) (m : ℤ)
    (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasFDerivAt (fun q : ℝ × ℝ => Real.exp (-q.1) *
      iteratedDeriv k (gaussKer q.1) (q.2 + P * m))
      ((Real.exp (-p.1) * (iteratedDeriv (k + 2) (gaussKer p.1) (p.2 + P * m) -
        iteratedDeriv k (gaussKer p.1) (p.2 + P * m))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.exp (-p.1) * iteratedDeriv (k + 1) (gaussKer p.1) (p.2 + P * m)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  apply hasFDerivAt_of_real_partials
  · have hc := (contDiffAt_gaussKer_iteratedDeriv k (p.1, p.2 + P * m) hp).comp p
      (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))
    exact ((contDiffAt_fst.neg.exp).mul hc).differentiableAt (by simp)
  · convert (((hasDerivAt_id p.1).neg.exp).mul
      (hasDerivAt_iteratedDeriv_gaussKer k p.1 (p.2 + P * m) hp)) using 1
    · rfl
    · simp only [Pi.neg_apply, id_eq]
      ring
  · simpa only [Function.comp_def, id_eq, mul_one] using
      ((hasDerivAt_gaussKer_iterated_space k p.1 (p.2 + P * m) hp).comp p.2
        ((hasDerivAt_id p.2).add_const (P * m))).const_mul (Real.exp (-p.1))

private theorem uniform_gaussDeriv_majorant (k : ℕ) (P δ T R : ℝ)
    (hδ : 0 < δ) (_hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t z : ℝ, δ ≤ t → t ≤ T → |z| ≤ R → ∀ m : ℤ,
      |Real.exp (-t) * iteratedDeriv k (gaussKer t) (z + P * m)| ≤
        C * Real.exp (-(P ^ 2 / (16 * T)) * (m : ℝ) ^ 2) := by
  obtain ⟨B, hB, hbound⟩ := abs_iteratedDeriv_gaussKer_le k
  let r : ℝ := -((1 + k : ℝ) / 2)
  refine ⟨B * δ ^ r * Real.exp (R ^ 2 / (8 * δ)), by positivity, ?_⟩
  intro t z hδt htT hz m
  have ht : 0 < t := hδ.trans_le hδt
  have hr : r ≤ 0 := by
    dsimp [r]
    have hk : 0 ≤ (k : ℝ) := by positivity
    linarith
  have hpow : t ^ r ≤ δ ^ r := Real.rpow_le_rpow_of_nonpos hδ hδt hr
  have hsq : z ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  have h1 : Real.exp (z ^ 2 / (8 * t)) ≤ Real.exp (R ^ 2 / (8 * δ)) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div₀ (by positivity) hsq (by positivity) (by linarith)
  have h2 : Real.exp (-((P * (m : ℝ)) ^ 2 / (16 * t))) ≤
      Real.exp (-(P ^ 2 / (16 * T)) * (m : ℝ) ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [show -(P ^ 2 / (16 * T)) * (m : ℝ) ^ 2 =
      -((P * (m : ℝ)) ^ 2 / (16 * T)) by ring]
    apply neg_le_neg
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hs : Real.exp (-((z + P * m) ^ 2) / (8 * t)) ≤
      Real.exp (z ^ 2 / (8 * t)) * Real.exp (-((P * m) ^ 2 / (16 * t))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := sq_nonneg (z + P * (m : ℝ) / 2)
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 16 * t)).mp
    field_simp
    nlinarith
  calc
    _ = Real.exp (-t) * |iteratedDeriv k (gaussKer t) (z + P * m)| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ 1 * (B * t ^ r * Real.exp (-((z + P * m) ^ 2) / (8 * t))) :=
      mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) (hbound t _ ht)
        (abs_nonneg _) zero_le_one
    _ ≤ (B * δ ^ r) * (Real.exp (R ^ 2 / (8 * δ)) *
        Real.exp (-(P ^ 2 / (16 * T)) * (m : ℝ) ^ 2)) := by
      rw [one_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hB.le)
        (hs.trans (mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le))
        (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

private theorem smooth_series_of_derivative_family (s : Set (ℝ × ℝ))
    (hs : IsOpen s) (hsc : IsPreconnected s)
    (f : ℕ → ℤ → ℝ × ℝ → ℝ) (u : ℕ → ℤ → ℝ)
    (hu : ∀ k, Summable (u k))
    (hb : ∀ k m q, q ∈ s → ‖f k m q‖ ≤ u k m)
    (hd : ∀ k m q, q ∈ s → HasFDerivAt (f k m)
      ((f (k + 2) m q - f k m q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        f (k + 1) m q • ContinuousLinearMap.snd ℝ ℝ ℝ) q) :
    ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ∑' m, f k m q) s := by
  have hsum (k : ℕ) (q : ℝ × ℝ) (hq : q ∈ s) : Summable (fun m => f k m q) :=
    .of_norm_bounded (hu k) (fun m => hb k m q hq)
  have hc (k : ℕ) : ContinuousOn (fun q => ∑' m, f k m q) s :=
    continuousOn_tsum (fun m q hq => (hd k m q hq).continuousAt.continuousWithinAt)
      (hu k) (fun m q hq => hb k m q hq)
  have hder (k : ℕ) (q : ℝ × ℝ) (hq : q ∈ s) :
      HasFDerivAt (fun q => ∑' m, f k m q)
        (((∑' m, f (k + 2) m q) - ∑' m, f k m q) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
          (∑' m, f (k + 1) m q) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    let v : ℤ → ℝ := fun m => u (k + 2) m + u k m + u (k + 1) m
    have hv : Summable v := ((hu (k + 2)).add (hu k)).add (hu (k + 1))
    have hb' (m : ℤ) (p : ℝ × ℝ) (hp : p ∈ s) :
        ‖(f (k + 2) m p - f k m p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          f (k + 1) m p • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ v m := by
      calc
        _ ≤ ‖(f (k + 2) m p - f k m p) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            ‖f (k + 1) m p • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
        _ = ‖f (k + 2) m p - f k m p‖ + ‖f (k + 1) m p‖ := by
          rw [norm_smul, norm_smul, ContinuousLinearMap.norm_fst,
            ContinuousLinearMap.norm_snd, mul_one, mul_one]
        _ ≤ (‖f (k + 2) m p‖ + ‖f k m p‖) + ‖f (k + 1) m p‖ :=
          add_le_add (norm_sub_le (f (k + 2) m p) (f k m p)) le_rfl
        _ ≤ v m := add_le_add (add_le_add (hb (k + 2) m p hp) (hb k m p hp))
          (hb (k + 1) m p hp)
    have h := hasFDerivAt_tsum_of_isPreconnected hv hs hsc (hd k) hb' hq (hsum k q hq) hq
    have h1 := ((hsum (k + 2) q hq).sub (hsum k q hq)).smul_const
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h2 := (hsum (k + 1) q hq).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)
    rw [h1.tsum_add h2,
      ((hsum (k + 2) q hq).sub (hsum k q hq)).tsum_smul_const,
      (hsum (k + 1) q hq).tsum_smul_const,
      (hsum (k + 2) q hq).tsum_sub (hsum k q hq)] at h
    exact h
  have hn (n : ℕ) : ∀ k, ContDiffOn ℝ n (fun q => ∑' m, f k m q) s := by
    induction n with
    | zero => intro k; exact contDiffOn_zero.mpr (hc k)
    | succ n ih =>
      intro k
      rw [Nat.cast_add, Nat.cast_one]
      apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
        (𝕜 := ℝ) hs.uniqueDiffOn).2
      refine ⟨by simp, ?_⟩
      refine ⟨(fun q => ((∑' m, f (k + 2) m q) - ∑' m, f k m q) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
          (∑' m, f (k + 1) m q) • ContinuousLinearMap.snd ℝ ℝ ℝ), ?_, ?_⟩
      · exact (((ih (k + 2)).sub (ih k)).smul contDiffOn_const).add
          ((ih (k + 1)).smul contDiffOn_const)
      · intro q hq
        exact (hder k q hq).hasFDerivWithinAt
  intro k
  exact contDiffOn_infty.mpr (fun n => hn n k)

private theorem summable_gaussian_int (a : ℝ) (ha : 0 < a) :
    Summable (fun m : ℤ => Real.exp (-a * (m : ℝ) ^ 2)) := by
  have hn : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
    apply Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha)
    intro n
    cases n with
    | zero => norm_num
    | succ n =>
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  apply Summable.of_nat_of_neg <;>
    simpa only [Int.cast_natCast, Int.cast_neg, neg_sq] using hn

private theorem gaussian_shift_le (a z v : ℝ) (ha : 0 ≤ a) :
    Real.exp (-a * (z + v) ^ 2) ≤
      Real.exp (a * z ^ 2) * Real.exp (-(a / 2) * v ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ha (sq_nonneg (z + v / 2))]

private theorem summable_qKer_shift (M t z : ℝ) (hM : 0 < M) (ht : 0 < t) :
    Summable (fun m : ℤ => qKer t (z + 2 * Real.pi * m * M)) := by
  let P : ℝ := 2 * Real.pi * M
  let a : ℝ := 1 / (4 * t)
  let A : ℝ := Real.exp (-t) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ))
  have hP : 0 < P := by dsimp [P]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hsum := (summable_gaussian_int (a / 2 * P ^ 2) (by positivity)).mul_left
    (A * Real.exp (a * z ^ 2))
  apply hsum.of_nonneg_of_le
  · intro m
    dsimp [qKer, gaussKer]
    rw [ite_eq_left ht]
    positivity
  · intro m
    have heq : qKer t (z + 2 * Real.pi * m * M) =
        A * Real.exp (-a * (z + P * m) ^ 2) := by
      simp only [qKer, gaussKer, ite_eq_left ht]
      dsimp [A, a, P]
      rw [← mul_assoc]
      congr 1
      congr 1
      field_simp
    rw [heq]
    calc
      _ ≤ A * (Real.exp (a * z ^ 2) * Real.exp (-(a / 2) * (P * m) ^ 2)) :=
        mul_le_mul_of_nonneg_left (gaussian_shift_le a z (P * m) ha.le) hA.le
      _ = _ := by
        rw [show -(a / 2) * (P * (m : ℝ)) ^ 2 =
          -(a / 2 * P ^ 2) * (m : ℝ) ^ 2 by ring]
        ring

private theorem perHeat_pos (M t x y : ℝ) (hM : 0 < M) (ht : 0 < t) :
    0 < perHeat M t x y := by
  apply (summable_qKer_shift M t (x - y) hM ht).tsum_pos
  · intro m
    exact mul_nonneg (Real.exp_pos _).le ((gaussKer_spec t t ht ht).1 _).le
  · exact mul_pos (Real.exp_pos _) ((gaussKer_spec t t ht ht).1 _)
  · exact 0

private theorem perHeat_translate (M t x y a : ℝ) :
    perHeat M t (x + a) (y + a) = perHeat M t x y := by
  simp only [perHeat, add_sub_add_right_eq_sub]

private theorem perHeat_symm (M t x y : ℝ) :
    perHeat M t x y = perHeat M t y x := by
  have heven (w : ℝ) : qKer t (-w) = qKer t w := by
    simp only [qKer, gaussKer, neg_sq]
  rw [perHeat, perHeat]
  calc
    ∑' m : ℤ, qKer t (x - y + 2 * Real.pi * m * M) =
        ∑' m : ℤ, qKer t (x - y + 2 * Real.pi * (-m) * M) :=
      by simpa only [Equiv.neg_apply, Int.cast_neg] using
        ((Equiv.neg ℤ).tsum_eq
          (fun m : ℤ => qKer t (x - y + 2 * Real.pi * m * M))).symm
    _ = _ := by
      apply tsum_congr
      intro m
      rw [show x - y + 2 * Real.pi * -(m : ℝ) * M =
        -(y - x + 2 * Real.pi * m * M) by ring, heven]

private theorem perHeat_periodic (M t x y : ℝ) :
    perHeat M t (x + 2 * Real.pi * M) y = perHeat M t x y := by
  rw [perHeat, perHeat]
  calc
    _ = ∑' m : ℤ, qKer t (x - y + 2 * Real.pi * (m + 1) * M) := by
      apply tsum_congr
      intro m
      congr 1
      ring
    _ = _ := by
      simpa only [Equiv.coe_addRight, Int.cast_add, Int.cast_one] using
        (Equiv.addRight (1 : ℤ)).tsum_eq
          (fun m : ℤ => qKer t (x - y + 2 * Real.pi * m * M))

private theorem integral_periodization {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P a : ℝ) (hP : 0 < P) (f : ℝ → E) (hf : Integrable f) :
    ∫ x, f x = ∑' m : ℤ, ∫ x in a..a + P, f (x + P * m) := by
  have h := (isAddFundamentalDomain_Ioc hP a).integral_eq_tsum'' f hf
  rw [h]
  let e := (AddSubgroup.zmultiplesEquivInt (ne_of_gt hP)).symm.toEquiv
  rw [← e.tsum_eq]
  apply tsum_congr
  intro m
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ a + P)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  apply congrArg f
  change ((e m : AddSubgroup.zmultiples P) : ℝ) + x = x + P * m
  dsimp [e]
  rw [AddSubgroup.coe_zmultiplesEquivInt_symm_apply]
  simp only [zsmul_eq_mul]
  ring

private theorem lintegral_periodization (P a : ℝ) (hP : 0 < P) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x = ∑' m : ℤ, ∫⁻ x in Set.Ioc a (a + P), f (x + P * m) := by
  have h := (isAddFundamentalDomain_Ioc hP a).lintegral_eq_tsum'' f
  rw [h]
  let e := (AddSubgroup.zmultiplesEquivInt (ne_of_gt hP)).symm.toEquiv
  rw [← e.tsum_eq]
  apply tsum_congr
  intro m
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro x _
  apply congrArg f
  change ((e m : AddSubgroup.zmultiples P) : ℝ) + x = x + P * m
  dsimp [e]
  rw [AddSubgroup.coe_zmultiplesEquivInt_symm_apply]
  simp only [zsmul_eq_mul]
  ring

private theorem integral_tsum_periodization (P a : ℝ) (hP : 0 < P)
    (f : ℝ → ℂ) (hf : Integrable f) :
    ∫ x, f x = ∫ x in a..a + P, ∑' m : ℤ, f (x + P * m) := by
  rw [integral_periodization P a hP f hf]
  simp only [intervalIntegral.integral_of_le (by linarith : a ≤ a + P)]
  rw [integral_tsum]
  · intro m
    exact (hf.comp_add_right (P * m)).aestronglyMeasurable.restrict
  · rw [← lintegral_periodization P a hP (fun x => ‖f x‖ₑ)]
    exact hf.hasFiniteIntegral.ne

/-- Lemma S2.2(b) (unfolding). -/
theorem integral_qKer_mul_eq_perHeat (M t x : ℝ) (hM : 0 < M) (ht : 0 < t) (f : ℝ → ℂ)
    (hf : Measurable f) (hfb : ∃ C, ∀ y, ‖f y‖ ≤ C)
    (hfp : Function.Periodic f (2 * Real.pi * M)) :
    ∫ y, (qKer t (x - y) : ℂ) * f y =
      ∫ y in -(Real.pi * M)..Real.pi * M, (perHeat M t x y : ℂ) * f y := by
  let P : ℝ := 2 * Real.pi * M
  let a : ℝ := -(Real.pi * M)
  have hP : 0 < P := by dsimp [P]; positivity
  have hper (m : ℤ) (y : ℝ) : f (y + P * m) = f y := by
    simpa only [P, zsmul_eq_mul, mul_comm (m : ℝ)] using hfp.int_mul m y
  have hiq : Integrable (fun y : ℝ => qKer t (x - y)) := by
    have hg : Integrable (gaussKer t) := by
      have hmass := gaussKer_integral t ht
      by_contra hn
      rw [integral_undef hn] at hmass
      norm_num at hmass
    have heven : (fun y : ℝ => gaussKer t (x - y)) = fun y => gaussKer t (y - x) := by
      ext y
      simp only [gaussKer, ite_eq_left ht]
      congr 1
      congr 1
      ring
    have hs : Integrable (fun y : ℝ => gaussKer t (x - y)) := by
      rw [heven]
      exact hg.comp_sub_right x
    exact hs.const_mul (Real.exp (-t))
  obtain ⟨C, hC⟩ := hfb
  have hi : Integrable (fun y : ℝ => (qKer t (x - y) : ℂ) * f y) := by
    have h := hiq.smul_bdd C hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)
    change Integrable (fun y => qKer t (x - y) • f y) at h
    simpa only [Complex.real_smul] using h
  have heq (y : ℝ) : (∑' m : ℤ, (qKer t (x - (y + P * m)) : ℂ) * f (y + P * m)) =
      (perHeat M t x y : ℂ) * f y := by
    simp only [hper]
    rw [tsum_mul_right]
    apply congrArg (fun z : ℂ => z * f y)
    rw [perHeat, Complex.ofReal_tsum]
    calc
      _ = ∑' m : ℤ, (qKer t (x - y + 2 * Real.pi * (-m) * M) : ℂ) := by
        apply tsum_congr
        intro m
        congr 2
        dsimp [P]
        ring
      _ = _ := by
        simpa only [Equiv.neg_apply, Int.cast_neg] using
          (Equiv.neg ℤ).tsum_eq
            (fun m : ℤ => (qKer t (x - y + 2 * Real.pi * m * M) : ℂ))
  rw [integral_tsum_periodization P a hP _ hi]
  have hend : a + P = Real.pi * M := by dsimp [a, P]; ring
  rw [hend]
  apply intervalIntegral.integral_congr
  intro y _
  exact heq y

private theorem contDiffAt_periodized_gaussian (P : ℝ) (hP : 0 < P)
    (p : ℝ × ℝ) (hp : 0 < p.1) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => ∑' m : ℤ, Real.exp (-q.1) * gaussKer q.1 (q.2 + P * m)) p := by
  let δ := p.1 / 2
  let T := 2 * p.1
  let R := |p.2| + 1
  let s : Set (ℝ × ℝ) := Set.Ioo δ T ×ˢ Set.Ioo (-R) R
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hps : p ∈ s := by
    dsimp [s, δ, T, R]
    constructor
    · constructor <;> linarith
    · constructor <;> linarith [le_abs_self p.2, neg_abs_le p.2]
  have hs : IsOpen s := isOpen_Ioo.prod isOpen_Ioo
  have hsc : IsPreconnected s :=
    ((convex_Ioo δ T : Convex ℝ (Set.Ioo δ T)).prod (convex_Ioo (-R) R)).isPreconnected
  choose C hC hbound using fun k => uniform_gaussDeriv_majorant k P δ T R hδ hT
  let f : ℕ → ℤ → ℝ × ℝ → ℝ := fun k m q =>
    Real.exp (-q.1) * iteratedDeriv k (gaussKer q.1) (q.2 + P * m)
  let u : ℕ → ℤ → ℝ := fun k m => C k *
    Real.exp (-(P ^ 2 / (16 * T)) * (m : ℝ) ^ 2)
  have hu (k : ℕ) : Summable (u k) :=
    (summable_gaussian_int _ (by positivity)).mul_left (C k)
  have hb (k : ℕ) (m : ℤ) (q : ℝ × ℝ) (hq : q ∈ s) : ‖f k m q‖ ≤ u k m := by
    have hz : |q.2| ≤ R := abs_le.mpr ⟨hq.2.1.le, hq.2.2.le⟩
    exact hbound k q.1 q.2 hq.1.1.le hq.1.2.le hz m
  have hd (k : ℕ) (m : ℤ) (q : ℝ × ℝ) (hq : q ∈ s) :
      HasFDerivAt (f k m)
        ((f (k + 2) m q - f k m q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          f (k + 1) m q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have hpos : 0 < q.1 := hδ.trans hq.1.1
    simpa only [f, mul_sub] using hasFDerivAt_damped_gaussDeriv k P m q hpos
  have h := (smooth_series_of_derivative_family s hs hsc f u hu hb hd 0) p hps
  have h' := h.contDiffAt (hs.mem_nhds hps)
  simpa only [f, iteratedDeriv_zero] using h'

/-- Lemma S2.2(a): `H^M` is smooth on `t > 0`, positive, symmetric, translation invariant and
`2πM`-periodic (the heat equation clause is not consumed and not formalized). -/
theorem perHeat_spec (M : ℝ) (hM : 0 < M) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun q : ℝ × ℝ × ℝ ↦ perHeat M q.1 q.2.1 q.2.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
      (∀ t x y, 0 < t → 0 < perHeat M t x y) ∧
      (∀ t x y, perHeat M t x y = perHeat M t y x) ∧
      (∀ t x y a, perHeat M t (x + a) (y + a) = perHeat M t x y) ∧
      ∀ t x y, perHeat M t (x + 2 * Real.pi * M) y = perHeat M t x y := by
  refine ⟨?_, fun t x y ht => perHeat_pos M t x y hM ht,
    perHeat_symm M, perHeat_translate M, perHeat_periodic M⟩
  have heq : (fun q : ℝ × ℝ × ℝ => perHeat M q.1 q.2.1 q.2.2) =
      fun q => ∑' m : ℤ, Real.exp (-q.1) *
        gaussKer q.1 (q.2.1 - q.2.2 + (2 * Real.pi * M) * m) := by
    funext q
    apply tsum_congr
    intro m
    dsimp [qKer]
    congr 2
    ring
  rw [heq]
  intro q hq
  have hg : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun r : ℝ × ℝ × ℝ => (r.1, r.2.1 - r.2.2)) q := by fun_prop
  exact ((contDiffAt_periodized_gaussian (2 * Real.pi * M) (by positivity)
    (q.1, q.2.1 - q.2.2) hq.1).comp q hg).contDiffWithinAt

private theorem integral_qKer_mul_exp (t n x : ℝ) (ht : 0 < t) :
    ∫ y, (qKer t (x - y) : ℂ) * Complex.exp (((-n) * y : ℝ) * Complex.I) =
      (Real.exp (-t * jp n ^ 2) : ℂ) * Complex.exp (((-n) * x : ℝ) * Complex.I) := by
  have hjp : jp n ^ 2 = 1 + n ^ 2 := Real.sq_sqrt (by positivity)
  calc
    _ = (Real.exp (-t) : ℂ) *
        ∫ y, (gaussKer t (x - y) : ℂ) * Complex.exp (((-n) * y : ℝ) * Complex.I) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [qKer, Complex.ofReal_mul]
      ring
    _ = _ := by
      rw [integral_gaussKer_mul_exp t (-n) x ht, ← mul_assoc,
        ← Complex.ofReal_mul, ← Real.exp_add, hjp]
      rw [show -t + -t * (-n) ^ 2 = -t * (1 + n ^ 2) by ring]

private theorem continuous_perHeat_slice (M t x : ℝ) (hM : 0 < M) (ht : 0 < t) :
    Continuous (fun y => perHeat M t x y) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have h := (perHeat_spec M hM).1 (t, x, y) ⟨ht, Set.mem_univ _⟩
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ => (t, x, z)) y := by fun_prop
  have h' := h.contDiffAt (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ) ⟨ht, mem_univ _⟩)
  exact (h'.comp y hg).continuousAt

private theorem perHeat_exp_integral (M t x : ℝ) (hM : 0 < M) (ht : 0 < t) (k : ℤ) :
    ∫ y in -(Real.pi * M)..Real.pi * M, (perHeat M t x y : ℂ) *
      Complex.exp (((-(k : ℝ) / M) * y : ℝ) * Complex.I) =
        (Real.exp (-t * jp (k / M) ^ 2) : ℂ) *
          Complex.exp (((-(k : ℝ) / M) * x : ℝ) * Complex.I) := by
  let f : ℝ → ℂ := fun y => Complex.exp (((-(k : ℝ) / M) * y : ℝ) * Complex.I)
  have hfp : Function.Periodic f (2 * Real.pi * M) := by
    have hmode := Periodic.periodic_mode M hM (-k)
    intro y
    have h := hmode y
    simp only [Periodic.mode, ContinuousMap.coe_mk] at h
    have hA : ((((2 * Real.pi * M) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))
    exact mul_left_cancel₀ hA (by simpa only [f, Int.cast_neg] using h)
  have hfb : ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C :=
    ⟨1, fun y => (Complex.norm_exp_ofReal_mul_I _).le⟩
  have h := integral_qKer_mul_eq_perHeat M t x hM ht f (by fun_prop) hfb hfp
  rw [← h]
  simpa only [f, neg_div] using integral_qKer_mul_exp t (k / M) x ht

private theorem circle_fourier_exp (M : ℝ) (k : ℤ) (y : ℝ) :
    @fourier (2 * Real.pi * M) k (y : AddCircle (2 * Real.pi * M)) =
      Complex.exp (((k : ℝ) / M * y : ℝ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

/-- Lemma S2.2(c): Fourier coefficients and Fourier series of `H^M_t(x, ·)`
(`λ_n = ⟨n⟩² = jp (k/M)²`, `n = k/M`). -/
theorem perHeat_fourier (M t x : ℝ) (hM : 0 < M) (ht : 0 < t) :
    (∀ k : ℤ, ∫ y in -(Real.pi * M)..Real.pi * M,
        (perHeat M t x y : ℂ) * starRingEnd ℂ (Periodic.mode M k y) =
          (Real.exp (-t * jp (k / M) ^ 2) : ℂ) * starRingEnd ℂ (Periodic.mode M k x)) ∧
      ∀ y, HasSum (fun k : ℤ ↦ (2 * Real.pi * M)⁻¹ * Real.exp (-t * jp (k / M) ^ 2) *
        Real.cos (k / M * (x - y))) (perHeat M t x y) := by
  let P := 2 * Real.pi * M
  have hP : 0 < P := by dsimp [P]; positivity
  let _ : Fact (0 < P) := ⟨hP⟩
  have hper : Function.Periodic (fun y => (perHeat M t x y : ℂ)) P := by
    intro y
    change (perHeat M t x (y + P) : ℂ) = (perHeat M t x y : ℂ)
    rw [perHeat_symm M t x (y + P), perHeat_periodic M t y x, perHeat_symm M t y x]
  have hc : Continuous (fun y => (perHeat M t x y : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_perHeat_slice M t x hM ht)
  let F : C(AddCircle P, ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hc⟩
  have hfc (k : ℤ) : fourierCoeff F k =
      ((1 / P : ℝ) : ℂ) * ((Real.exp (-t * jp (k / M) ^ 2) : ℂ) *
        Complex.exp (((-(k : ℝ) / M) * x : ℝ) * Complex.I)) := by
    rw [fourierCoeff_eq_intervalIntegral F k (-(Real.pi * M))]
    have hend : -(Real.pi * M) + P = Real.pi * M := by dsimp [P]; ring
    rw [hend]
    have hi : (∫ y in -(Real.pi * M)..Real.pi * M,
        @fourier P (-k) y • F (y : AddCircle P)) =
        ∫ y in -(Real.pi * M)..Real.pi * M, (perHeat M t x y : ℂ) *
          Complex.exp (((-(k : ℝ) / M) * y : ℝ) * Complex.I) := by
      apply intervalIntegral.integral_congr
      intro y _
      simp only [F, ContinuousMap.coe_mk, Function.Periodic.lift_coe, smul_eq_mul]
      rw [circle_fourier_exp]
      simp only [Int.cast_neg]
      ring_nf
    rw [hi, perHeat_exp_integral M t x hM ht k, Complex.real_smul]
  have hsum : Summable (fourierCoeff F) := by
    apply Summable.of_norm
    have hg := (summable_gaussian_int (t / M ^ 2) (by positivity)).mul_left
      ((1 / P) * Real.exp (-t))
    convert hg using 1
    ext k
    rw [hfc, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / P), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hjp : jp (k / M) ^ 2 = 1 + ((k : ℝ) / M) ^ 2 := Real.sq_sqrt (by positivity)
    rw [hjp, show -t * (1 + ((k : ℝ) / M) ^ 2) =
      -t + -(t / M ^ 2) * (k : ℝ) ^ 2 by field_simp; ring_nf, Real.exp_add]
    ring
  constructor
  · intro k
    have hmode (y : ℝ) : starRingEnd ℂ (Periodic.mode M k y) =
        (((2 * Real.pi * M) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((-(k : ℝ) / M) * y : ℝ) * Complex.I) := by
      simp only [Periodic.mode, ContinuousMap.coe_mk, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_I]
      congr 1
      push_cast
      ring_nf
    calc
      _ = (((2 * Real.pi * M) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∫ y in -(Real.pi * M)..Real.pi * M, (perHeat M t x y : ℂ) *
            Complex.exp (((-(k : ℝ) / M) * y : ℝ) * Complex.I) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro y _
        change (perHeat M t x y : ℂ) * starRingEnd ℂ (Periodic.mode M k y) = _
        rw [hmode]
        ring_nf
      _ = _ := by rw [perHeat_exp_integral M t x hM ht k, hmode]; ring_nf
  · intro y
    have h := Complex.reCLM.hasSum
      (has_pointwise_sum_fourier_series_of_summable hsum (y : AddCircle P))
    convert h using 1
    · funext k
      rw [hfc]
      simp only [smul_eq_mul]
      rw [circle_fourier_exp]
      have he : Complex.exp (((-(k : ℝ) / M) * x : ℝ) * Complex.I) *
          Complex.exp ((((k : ℝ) / M) * y : ℝ) * Complex.I) =
            Complex.exp ((((k : ℝ) / M) * (y - x) : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring_nf
      conv_rhs => rw [mul_assoc, mul_assoc, he]
      simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        P, one_div]
      rw [show (k : ℝ) / M * (y - x) = -((k : ℝ) / M * (x - y)) by ring_nf, Real.cos_neg]
      ring_nf
    · simp only [F, ContinuousMap.coe_mk, Function.Periodic.lift_coe,
        Complex.reCLM_apply, Complex.ofReal_re]

private theorem summable_heat_amplitude (M t : ℝ) (hM : 0 < M) (ht : 0 < t) :
    Summable (fun k : ℤ => (2 * Real.pi * M)⁻¹ * Real.exp (-t * jp (k / M) ^ 2)) := by
  have h := (summable_gaussian_int (t / M ^ 2) (by positivity)).mul_left
    ((2 * Real.pi * M)⁻¹ * Real.exp (-t))
  convert h using 1
  ext k
  have hjp : jp (k / M) ^ 2 = 1 + ((k : ℝ) / M) ^ 2 := Real.sq_sqrt (by positivity)
  rw [hjp, show -t * (1 + ((k : ℝ) / M) ^ 2) =
    -t + -(t / M ^ 2) * (k : ℝ) ^ 2 by field_simp; ring_nf, Real.exp_add]
  ring_nf

private theorem perHeat_cos_integral (M t x z : ℝ) (hM : 0 < M) (ht : 0 < t) (k : ℤ) :
    ∫ y in -(Real.pi * M)..Real.pi * M, perHeat M t x y *
      Real.cos ((k : ℝ) / M * (y - z)) =
        Real.exp (-t * jp (k / M) ^ 2) * Real.cos ((k : ℝ) / M * (x - z)) := by
  let n : ℝ := k / M
  have he (y : ℝ) : Complex.exp (((-n) * y : ℝ) * Complex.I) *
      Complex.exp ((n * z : ℝ) * Complex.I) =
        Complex.exp ((n * (z - y) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hf : Continuous (fun y => (perHeat M t x y : ℂ) *
      Complex.exp (((-n) * y : ℝ) * Complex.I) * Complex.exp ((n * z : ℝ) * Complex.I)) :=
    ((Complex.continuous_ofReal.comp (continuous_perHeat_slice M t x hM ht)).mul
      (by fun_prop)).mul continuous_const
  have h := congrArg (fun c : ℂ => (c * Complex.exp ((n * z : ℝ) * Complex.I)).re)
    (perHeat_exp_integral M t x hM ht k)
  rw [show -(k : ℝ) / M = -n by dsimp [n]; ring] at h
  rw [← intervalIntegral.integral_mul_const] at h
  change Complex.reCLM (∫ y in -(Real.pi * M)..Real.pi * M,
    (perHeat M t x y : ℂ) * Complex.exp (((-n) * y : ℝ) * Complex.I) *
      Complex.exp ((n * z : ℝ) * Complex.I)) = _ at h
  rw [← Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)] at h
  have hl (y : ℝ) : ((perHeat M t x y : ℂ) *
      Complex.exp (((-n) * y : ℝ) * Complex.I) * Complex.exp ((n * z : ℝ) * Complex.I)).re =
        perHeat M t x y * Real.cos (n * (y - z)) := by
    rw [mul_assoc, he, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      show n * (z - y) = -(n * (y - z)) by ring, Real.cos_neg]
  have hr : ((Real.exp (-t * jp (k / M) ^ 2) : ℂ) *
      Complex.exp (((-n) * x : ℝ) * Complex.I) * Complex.exp ((n * z : ℝ) * Complex.I)).re =
        Real.exp (-t * jp (k / M) ^ 2) * Real.cos (n * (x - z)) := by
    rw [mul_assoc, he, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      show n * (z - x) = -(n * (x - z)) by ring, Real.cos_neg]
  simpa only [n, neg_div, hl, hr, Complex.reCLM_apply] using h

/-- Lemma S2.2(d): mass `e^{-t}` and Chapman–Kolmogorov. -/
theorem perHeat_mass_chapman (M t s x y' : ℝ) (hM : 0 < M) (ht : 0 < t) (hs : 0 < s) :
    ∫ y in -(Real.pi * M)..Real.pi * M, perHeat M t x y = Real.exp (-t) ∧
      ∫ y in -(Real.pi * M)..Real.pi * M, perHeat M t x y * perHeat M s y y' =
        perHeat M (t + s) x y' := by
  have hab : -(Real.pi * M) ≤ Real.pi * M := by
    have hpos : 0 < Real.pi * M := by positivity
    linarith
  constructor
  · have h := perHeat_exp_integral M t x hM ht 0
    norm_num [jp, intervalIntegral.integral_ofReal] at h
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_exp, Complex.ofReal_neg] using h
  · let A : ℤ → ℝ := fun k =>
      (2 * Real.pi * M)⁻¹ * Real.exp (-s * jp (k / M) ^ 2)
    let H : ℝ → ℝ := fun y => perHeat M t x y
    let f : ℤ → ℝ → ℝ := fun k y => H y * (A k * Real.cos ((k : ℝ) / M * (y - y')))
    let bound : ℤ → ℝ → ℝ := fun k y => A k * H y
    have hA : Summable A := summable_heat_amplitude M s hM hs
    have hApos (k : ℤ) : 0 < A k := by dsimp [A]; positivity
    have hH : Continuous H := continuous_perHeat_slice M t x hM ht
    have hHpos (y : ℝ) : 0 < H y := perHeat_pos M t x y hM ht
    have hmeas (k : ℤ) : AEStronglyMeasurable (f k)
        (volume.restrict (Set.Ioc (-(Real.pi * M)) (Real.pi * M))) := by
      apply Continuous.aestronglyMeasurable
      exact hH.mul (continuous_const.mul (by fun_prop))
    have hb (k : ℤ) : ∀ᵐ y ∂volume.restrict (Set.Ioc (-(Real.pi * M)) (Real.pi * M)),
        ‖f k y‖ ≤ bound k y := by
      apply Filter.Eventually.of_forall
      intro y
      dsimp [f, bound]
      rw [abs_mul, abs_mul, abs_of_pos (hHpos y), abs_of_pos (hApos k)]
      calc
        H y * (A k * |Real.cos ((k : ℝ) / M * (y - y'))|) ≤ H y * (A k * 1) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hApos k).le) (hHpos y).le
        _ = _ := by ring
    have hbs : ∀ᵐ y ∂volume.restrict (Set.Ioc (-(Real.pi * M)) (Real.pi * M)),
        Summable (fun k => bound k y) := Filter.Eventually.of_forall fun y => hA.mul_right (H y)
    have hbi : Integrable (fun y => ∑' k, bound k y)
        (volume.restrict (Set.Ioc (-(Real.pi * M)) (Real.pi * M))) := by
      have heq : (fun y => ∑' k, bound k y) = fun y => (∑' k, A k) * H y := by
        funext y
        exact tsum_mul_right
      rw [heq]
      exact ((hH.const_mul _).intervalIntegrable _ _).1
    have hlim : ∀ᵐ y ∂volume.restrict (Set.Ioc (-(Real.pi * M)) (Real.pi * M)),
        HasSum (fun k => f k y) (H y * perHeat M s y y') := by
      apply Filter.Eventually.of_forall
      intro y
      exact ((perHeat_fourier M s y hM hs).2 y').mul_left (H y)
    have h := hasSum_integral_of_dominated_convergence bound hmeas hb hbs hbi hlim
    have hi (k : ℤ) : (∫ y in Set.Ioc (-(Real.pi * M)) (Real.pi * M), f k y) =
        (2 * Real.pi * M)⁻¹ * Real.exp (-(t + s) * jp (k / M) ^ 2) *
          Real.cos ((k : ℝ) / M * (x - y')) := by
      rw [← intervalIntegral.integral_of_le hab]
      calc
        ∫ y in -(Real.pi * M)..Real.pi * M, f k y = A k *
            ∫ y in -(Real.pi * M)..Real.pi * M,
              perHeat M t x y * Real.cos ((k : ℝ) / M * (y - y')) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro y _
          dsimp [f, H]
          ring_nf
        _ = _ := by
          rw [perHeat_cos_integral M t x y' hM ht k]
          dsimp [A]
          rw [← mul_assoc, mul_assoc ((2 * Real.pi * M)⁻¹), ← Real.exp_add]
          congr 2
          ring_nf
    simp only [hi] at h
    rw [← intervalIntegral.integral_of_le hab] at h
    exact h.unique ((perHeat_fourier M (t + s) x hM (add_pos ht hs)).2 y')

end InfiniteVolume.Stochastic
