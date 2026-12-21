module

public import InfiniteVolume.Stochastic.KernelBounds
public import InfiniteVolume.Stochastic.LinearObject
public import InfiniteVolume.Stochastic.DifferentiableVersion

import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import InfiniteVolume.Stochastic.SyncCoupling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Interior noise decay

The kernels of the interior noise term in the proof of Lemma 3.14 (lines 1162–1171), including
smooth cancelled-image kernels, Hilbert-valued derivatives, uniform Gaussian-tail bounds, and
probabilistic interior decay. The argument follows the paper's route: a differentiable version
and two one-dimensional Sobolev inequalities.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- `Ξ(τ, x, y) = 1_{[-πK,πK)}(y)H^K_τ(x, y) - 1_{[-πL,πL)}(y)H^L_τ(x, y)` for `τ > 0`, `0` for
`τ ≤ 0` (Lemma S6.8). -/
def xiKer (K L τ x y : ℝ) : ℝ :=
  if 0 < τ then
    (Set.Ico (-(Real.pi * K)) (Real.pi * K)).indicator (fun y ↦ perHeat K τ x y) y -
      (Set.Ico (-(Real.pi * L)) (Real.pi * L)).indicator (fun y ↦ perHeat L τ x y) y
  else 0

/-- The derivatives `∂_τ^a ∂_x^b Ξ`, `a, b ∈ {0, 1}` (Lemma S6.8(a)); the catch-all branch (`a ≥ 2`
or `b ≥ 2`) is never reached: every theorem assumes `a, b ≤ 1`. -/
def xiD (K L : ℝ) : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, 0 => fun τ x y ↦ xiKer K L τ x y
  | 1, 0 => fun τ x y ↦ deriv (fun σ ↦ xiKer K L σ x y) τ
  | 0, 1 => fun τ x y ↦ deriv (fun w ↦ xiKer K L τ w y) x
  | _, _ => fun τ x y ↦ deriv (fun w ↦ deriv (fun σ ↦ xiKer K L σ w y) τ) x

/-- The kernels `∂_t^a ∂_x^b κ(t, x)(r, y) = 1_{0<r<t}
∂_τ^a ∂_x^b Ξ(t - r, x, y)` (Lemma S6.8(b)). -/
def kappaD (K L : ℝ) (a b : ℕ) (t x : ℝ) (z : ℝ × ℝ) : ℝ :=
  if 0 < z.1 ∧ z.1 < t then xiD K L a b (t - z.1) x z.2 else 0

/-- `κ = k^K - k^L`. -/
theorem kappaD_zero_zero (K L t x : ℝ) (hK : 0 < K) (hL : 0 < L) :
    kappaD K L 0 0 t x = fun z ↦ heatKerM K t x z - heatKerM L t x z := by
  rcases And.intro hK hL with ⟨_, _⟩
  funext z
  by_cases ht : 0 < z.1 ∧ z.1 < t
  · simp only [kappaD, ht, ite_true, xiD, xiKer, sub_pos.mpr ht.2, heatKerM,
      Set.indicator_apply, Set.mem_prod, Set.mem_Ioo, and_self, true_and]
  · have hk : z ∉ Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * K)) (Real.pi * K) :=
      fun hz => ht hz.1
    have hl : z ∉ Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * L)) (Real.pi * L) :=
      fun hz => ht hz.1
    rw [kappaD, ite_eq_right ht, heatKerM, heatKerM,
      Set.indicator_of_notMem hk, Set.indicator_of_notMem hl, sub_self]

private theorem sobolev_norm_sub_le (a b : ℝ) (hab : a < b) (f f' : ℝ → ℂ)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hf' : ContinuousOn f' (Set.Icc a b)) (x y : ℝ)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    ‖f x - f y‖ ≤ ∫ z in a..b, ‖f' z‖ := by
  have hc : ContinuousOn f (Set.Icc a b) := fun z hz => (hf z hz).continuousWithinAt
  have hseg (u v : ℝ) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : u ≤ v) :
      ‖f v - f u‖ ≤ ∫ z in a..b, ‖f' z‖ := by
    have hs : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    have hi : IntervalIntegrable f' volume u v :=
      (show ContinuousOn f' (Set.uIcc u v) by
        simpa only [Set.uIcc_of_le huv] using hf'.mono hs).intervalIntegrable
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv (hc.mono hs)
      (fun z hz => (hf z ⟨hu.1.trans hz.1.le, hz.2.le.trans hv.2⟩).hasDerivAt
        (Icc_mem_nhds (hu.1.trans_lt hz.1) (hz.2.trans_le hv.2))) hi
    rw [← he]
    exact (intervalIntegral.norm_integral_le_integral_norm huv).trans
      (intervalIntegral.integral_mono_interval hu.1 huv hv.2
        (Eventually.of_forall fun z => norm_nonneg _)
        ((show ContinuousOn (fun z => ‖f' z‖) (Set.uIcc a b) by
          simpa only [Set.uIcc_of_le hab.le] using hf'.norm).intervalIntegrable))
  rcases le_total y x with h | h
  · exact hseg y x hy hx h
  · rw [norm_sub_rev]
    exact hseg x y hx hy h

private theorem sobolev_integral_norm_le (a b : ℝ) (hab : a < b) (g : ℝ → ℂ)
    (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ y in a..b, ‖g y‖) ≤ Real.sqrt (b - a) * Real.sqrt (∫ y in a..b, ‖g y‖ ^ 2) := by
  let A := ∫ y in a..b, ‖g y‖
  let B := ∫ y in a..b, ‖g y‖ ^ 2
  let l := b - a
  have hl : 0 < l := sub_pos.mpr hab
  have hi : IntervalIntegrable (fun z => ‖g z‖) volume a b :=
    (show ContinuousOn (fun z => ‖g z‖) (Set.uIcc a b) by
    simpa only [Set.uIcc_of_le hab.le] using hg.norm).intervalIntegrable
  have hc2 : ContinuousOn (fun z => ‖g z‖ ^ 2) (Set.Icc a b) := by
    have heq : (fun z => ‖g z‖) ^ 2 = (fun z => ‖g z‖ ^ 2) := by
      funext z
      exact Pi.pow_apply _ _ _
    rw [← heq]
    exact hg.norm.pow 2
  have hi2 : IntervalIntegrable (fun z => ‖g z‖ ^ 2) volume a b :=
    hc2.intervalIntegrable_of_Icc hab.le
  have hnon : 0 ≤ ∫ y in a..b, (‖g y‖ - A / l) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun y _ => sq_nonneg _)
  have heq : (∫ y in a..b, (‖g y‖ - A / l) ^ 2) = B - 2 * (A / l) * A + l * (A / l) ^ 2 := by
    have hp : (fun y => (‖g y‖ - A / l) ^ 2) =
        fun y => ‖g y‖ ^ 2 - 2 * (A / l) * ‖g y‖ + (A / l) ^ 2 := by
      funext y
      ring
    rw [hp, intervalIntegral.integral_add (hi2.sub (hi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 (hi.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    rfl
  rw [heq] at hnon
  have hc : A ^ 2 ≤ l * B := by
    have he : l * (B - 2 * (A / l) * A + l * (A / l) ^ 2) = l * B - A ^ 2 := by
      field_simp [hl.ne']; ring
    have hh := mul_nonneg hl.le hnon
    rw [he] at hh
    linarith
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab.le (fun y _ => sq_nonneg _)
  have hs : (Real.sqrt l * Real.sqrt B) ^ 2 = l * B := by
    rw [mul_pow, Real.sq_sqrt hl.le, Real.sq_sqrt hB]
  have hpos : 0 ≤ Real.sqrt l * Real.sqrt B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change A ≤ Real.sqrt l * Real.sqrt B
  nlinarith

/-- The one-dimensional Sobolev inequality:
`sup_{[a,b]}|f| ≤ (b-a)^{-1/2}‖f‖_{L²} + (b-a)^{1/2}‖f'‖_{L²}`. -/
theorem norm_le_sobolev_1d (a b : ℝ) (hab : a < b) (f f' : ℝ → ℂ)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hf' : ContinuousOn f' (Set.Icc a b)) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    ‖f x‖ ≤ (b - a) ^ (-(1 / 2 : ℝ)) * (∫ y in a..b, ‖f y‖ ^ 2) ^ (1 / 2 : ℝ) +
      (b - a) ^ (1 / 2 : ℝ) * (∫ y in a..b, ‖f' y‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hc : ContinuousOn f (Set.Icc a b) := fun y hy => (hf y hy).continuousWithinAt
  have hi : IntervalIntegrable (fun y => ‖f y‖) volume a b :=
    hc.norm.intervalIntegrable_of_Icc hab.le
  have hi' : IntervalIntegrable (fun y => ‖f' y‖) volume a b :=
    hf'.norm.intervalIntegrable_of_Icc hab.le
  have hp (y : ℝ) (hy : y ∈ Set.Icc a b) :
      ‖f x‖ ≤ ‖f y‖ + ∫ z in a..b, ‖f' z‖ := by
    have hs := sobolev_norm_sub_le a b hab f f' hf hf' x y hx hy
    have hh : ‖f x‖ ≤ ‖f x - f y‖ + ‖f y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f x - f y) (f y)
    linarith
  have hmean := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
    (hi.add intervalIntegrable_const) hp
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const] at hmean
  simp only [smul_eq_mul] at hmean
  have hf2 := sobolev_integral_norm_le a b hab f hc
  have hfp2 := sobolev_integral_norm_le a b hab f' hf'
  have hl : 0 < b - a := sub_pos.mpr hab
  have hscale : (b - a) * (b - a) ^ (-(1 / 2 : ℝ)) = Real.sqrt (b - a) := by
    calc
      _ = (b - a) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := by
        rw [Real.rpow_add hl, Real.rpow_one]
      _ = _ := by norm_num only [show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by norm_num]
                  rw [Real.sqrt_eq_rpow]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  apply (mul_le_mul_iff_right₀ hl).mp
  calc
    _ ≤ (∫ y in a..b, ‖f y‖) + (b - a) * (∫ y in a..b, ‖f' y‖) := hmean
    _ ≤ Real.sqrt (b - a) * Real.sqrt (∫ y in a..b, ‖f y‖ ^ 2) +
        (b - a) * (Real.sqrt (b - a) * Real.sqrt (∫ y in a..b, ‖f' y‖ ^ 2)) :=
      add_le_add hf2 (mul_le_mul_of_nonneg_left hfp2 hl.le)
    _ = _ := by
      rw [mul_add, ← mul_assoc (b - a) ((b - a) ^ (-(1 / 2 : ℝ))), hscale]

private theorem power_gaussian_bound (n : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    v ^ n * Real.exp (-(v ^ 2) / 16) ≤ Real.exp (4 * (n : ℝ) ^ 2) := by
  have hp : v ^ n ≤ Real.exp ((n : ℝ) * v) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ hv
    linarith [Real.add_one_le_exp v]
  calc
    _ ≤ Real.exp ((n : ℝ) * v) * Real.exp (-(v ^ 2) / 16) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * v - v ^ 2 / 16) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (v - 8 * (n : ℝ))]

private theorem gaussDeriv_away_power_bound (k r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t w : ℝ, 0 < t → t ≤ T → 1 ≤ |w| →
      |iteratedDeriv k (gaussKer t) w| ≤ C * t ^ r * Real.exp (-(w ^ 2) / (16 * T)) := by
  obtain ⟨B, hB, hb⟩ := abs_iteratedDeriv_gaussKer_le k
  refine ⟨B * Real.exp (4 * ((k + 1 + 2 * r : ℕ) : ℝ) ^ 2), by positivity, ?_⟩
  intro T t w ht htT hw
  let v := t ^ (-(1 / 2 : ℝ))
  have hv : 0 ≤ v := Real.rpow_nonneg ht.le _
  have hv2 : v ^ 2 = t⁻¹ := by
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num only [Nat.cast_ofNat, neg_div, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Real.rpow_neg_one]
  have hscale : t ^ (-((1 + k : ℝ) / 2)) = t ^ r * v ^ (k + 1 + 2 * r) := by
    dsimp only [v]
    calc
      _ = t ^ ((r : ℝ) + (-(1 / 2 : ℝ)) * ((k + 1 + 2 * r : ℕ) : ℝ)) := by
        congr 1
        push_cast
        ring
      _ = _ := by
        rw [Real.rpow_add ht, Real.rpow_mul ht.le, Real.rpow_natCast,
          Real.rpow_natCast]
  have hw2 : 1 ≤ w ^ 2 := by nlinarith [sq_abs w]
  have hfirst : Real.exp (-(w ^ 2) / (16 * t)) ≤ Real.exp (-(v ^ 2) / 16) := by
    apply Real.exp_le_exp.mpr
    rw [hv2]
    have he : -(t⁻¹) / 16 = -1 / (16 * t) := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (neg_le_neg hw2) (by positivity)
  have hsecond : Real.exp (-(w ^ 2) / (16 * t)) ≤
      Real.exp (-(w ^ 2) / (16 * T)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by linarith))
  have he : Real.exp (-(w ^ 2) / (8 * t)) =
      Real.exp (-(w ^ 2) / (16 * t)) * Real.exp (-(w ^ 2) / (16 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ B * t ^ (-((1 + k : ℝ) / 2)) * Real.exp (-(w ^ 2) / (8 * t)) := hb t w ht
    _ = B * t ^ r * (v ^ (k + 1 + 2 * r) * Real.exp (-(w ^ 2) / (16 * t))) *
        Real.exp (-(w ^ 2) / (16 * t)) := by rw [he, hscale]; ring
    _ ≤ B * t ^ r * (v ^ (k + 1 + 2 * r) * Real.exp (-(v ^ 2) / 16)) *
        Real.exp (-(w ^ 2) / (16 * T)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hfirst (pow_nonneg hv _)) (by positivity))
        hsecond (Real.exp_pos _).le (by positivity)
    _ ≤ (B * t ^ r * Real.exp (4 * ((k + 1 + 2 * r : ℕ) : ℝ) ^ 2)) *
        Real.exp (-(w ^ 2) / (16 * T)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (power_gaussian_bound (k + 1 + 2 * r) v hv)
          (by positivity)) (Real.exp_pos _).le
    _ = _ := by ring

private theorem abs_sub_le_sum (u v : ℝ) : |u - v| ≤ |u| + |v| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)

private theorem exterior_distance (L x y : ℝ) (hx : |x| ≤ Real.pi * L / 2)
    (hy : Real.pi * L ≤ |y|) : Real.pi * L / 2 ≤ |x - y| := by
  have hh : |y| ≤ |x - y| + |x| := by
    calc
      _ = |x - (x - y)| := by congr 1; ring
      _ ≤ _ := by simpa only [abs_sub_comm, add_comm] using abs_sub_le_sum x (x - y)
  linarith

private theorem summable_gaussian_images (a : ℝ) (ha : 0 < a) :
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

private theorem gaussian_image_sum_bound (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 10 ≤ M →
      (∑' m : ℤ, if m = 0 then 0 else Real.exp (-a * (m : ℝ) ^ 2 * M ^ 2)) ≤
        C * Real.exp (-a * M ^ 2 / 2) := by
  let G (m : ℤ) := Real.exp (-(50 * a) * (m : ℝ) ^ 2)
  have hG : Summable G := summable_gaussian_images (50 * a) (by positivity)
  refine ⟨1 + ∑' m, G m, by positivity, ?_⟩
  intro M hM
  let c := Real.exp (-a * M ^ 2 / 2)
  have hc : 0 < c := Real.exp_pos _
  have hbound (m : ℤ) :
      (if m = 0 then 0 else Real.exp (-a * (m : ℝ) ^ 2 * M ^ 2)) ≤ G m * c := by
    by_cases hm : m = 0
    · rw [ite_eq_left hm]
      positivity
    · rw [ite_eq_right hm]
      dsimp only [G, c]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have hm2 : 1 ≤ (m : ℝ) ^ 2 := by nlinarith [sq_abs (m : ℝ)]
      have hM2 : 100 ≤ M ^ 2 := by nlinarith
      have hs : M ^ 2 / 2 + 50 * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * M ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hm2) (sub_nonneg.mpr hM2)]
      nlinarith
  have hs : Summable (fun m : ℤ => if m = 0 then 0 else
      Real.exp (-a * (m : ℝ) ^ 2 * M ^ 2)) :=
    (hG.mul_right c).of_nonneg_of_le (fun m => by split_ifs <;> positivity) hbound
  calc
    _ ≤ ∑' m : ℤ, G m * c := hs.tsum_le_tsum hbound (hG.mul_right c)
    _ = (∑' m, G m) * c := tsum_mul_right
    _ ≤ _ := by dsimp only [c]; nlinarith [hc]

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

private def massGaussD (k : ℕ) (t w : ℝ) : ℝ :=
  if 0 < t then Real.exp (-t) * iteratedDeriv k (gaussKer t) w else 0

private theorem massGaussD_nonpos (k : ℕ) (t w : ℝ) (ht : t ≤ 0) :
    massGaussD k t w = 0 := ite_eq_right (not_lt.mpr ht)

private theorem massGaussD_bound (k r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t w : ℝ, 0 < T → t ≤ T → 1 ≤ |w| →
      |massGaussD k t w| ≤ C * (max t 0) ^ r * Real.exp (-(w ^ 2) / (16 * T)) := by
  obtain ⟨C, hC, hbound⟩ := gaussDeriv_away_power_bound k r
  refine ⟨C, hC, ?_⟩
  intro T t w hT htT hw
  by_cases ht : 0 < t
  · rw [massGaussD, ite_eq_left ht, abs_mul, abs_of_pos (Real.exp_pos _), max_eq_left ht.le]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
      (hbound T t w ht htT hw) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [massGaussD_nonpos k t w (le_of_not_gt ht)]
    simp only [abs_zero]
    positivity

private theorem massGaussD_quadratic (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t w : ℝ, 1 ≤ |w| → |massGaussD k t w| ≤ C * t ^ 2 := by
  obtain ⟨C, hC, hb⟩ := massGaussD_bound k 2
  refine ⟨C, hC, ?_⟩
  intro t w hw
  by_cases ht : 0 < t
  · have hh := hb t t w ht le_rfl hw
    rw [max_eq_left ht.le] at hh
    exact hh.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  · rw [massGaussD_nonpos k t w (le_of_not_gt ht)]
    simp only [abs_zero]
    positivity

private theorem hasFDerivAt_massGaussD_zero (k : ℕ) (w : ℝ) (hw : 1 < |w|) :
    HasFDerivAt (𝕜 := ℝ) (fun q : ℝ × ℝ => massGaussD k q.1 q.2) 0 (0, w) := by
  obtain ⟨C, hC, hb⟩ := massGaussD_quadratic k
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbig : (fun h : ℝ × ℝ => massGaussD k ((0, w) + h).1 ((0, w) + h).2 -
      massGaussD k 0 w - (0 : (ℝ × ℝ) →L[ℝ] ℝ) h) =O[𝓝 0]
        (fun h : ℝ × ℝ => ‖h‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound C
    have hw' : ∀ᶠ h : ℝ × ℝ in 𝓝 0, 1 < |w + h.2| := by
      have hc : Continuous (fun h : ℝ × ℝ => |w + h.2|) := by fun_prop
      have h0 : 1 < (fun h : ℝ × ℝ => |w + h.2|) 0 := by
        change 1 < |w + 0|
        simpa only [add_zero] using hw
      exact (hc.tendsto (0 : ℝ × ℝ)).eventually (eventually_gt_nhds h0)
    filter_upwards [hw'] with h hh
    simp only [Prod.fst_add, Prod.snd_add, zero_add, massGaussD_nonpos k 0 w le_rfl,
      zero_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)]
    exact (hb h.1 (w + h.2) hh.le).trans
      (mul_le_mul_of_nonneg_left (by
        have hfst : |h.1| ≤ ‖h‖ := by
          simpa only [Real.norm_eq_abs] using norm_fst_le h
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg h.1) (norm_nonneg h)).2 hfst) hC.le)
  exact hbig.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (by norm_num : 1 < 2))

private theorem hasFDerivAt_massGaussD (k : ℕ) (p : ℝ × ℝ) (hw : 1 < |p.2|) :
    HasFDerivAt (fun q : ℝ × ℝ => massGaussD k q.1 q.2)
      ((massGaussD (k + 2) p.1 p.2 - massGaussD k p.1 p.2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        massGaussD (k + 1) p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rcases lt_trichotomy p.1 0 with ht | ht | ht
  · have he : (fun q : ℝ × ℝ => massGaussD k q.1 q.2) =ᶠ[𝓝 p] 0 := by
      filter_upwards [(continuous_fst.tendsto p).eventually (eventually_lt_nhds ht)] with q hq
      exact massGaussD_nonpos k q.1 q.2 hq.le
    have hd : HasFDerivAt (𝕜 := ℝ) (fun q : ℝ × ℝ => massGaussD k q.1 q.2) 0 p :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).congr_of_eventuallyEq he
    simpa only [massGaussD_nonpos _ _ _ ht.le, sub_self, zero_smul, add_zero] using hd
  · rcases p with ⟨t, w⟩
    dsimp only at ht hw ⊢
    subst t
    simpa only [massGaussD_nonpos _ 0 _ le_rfl, sub_self, zero_smul, add_zero] using
      hasFDerivAt_massGaussD_zero k w hw
  · have he : (fun q : ℝ × ℝ => massGaussD k q.1 q.2) =ᶠ[𝓝 p]
        (fun q => Real.exp (-q.1) * iteratedDeriv k (gaussKer q.1) q.2) := by
      filter_upwards [(continuous_fst.tendsto p).eventually (eventually_gt_nhds ht)] with q hq
      exact ite_eq_left hq
    have hd := hasFDerivAt_damped_gaussDeriv k 0 0 p ht
    have he' : (fun q : ℝ × ℝ => massGaussD k q.1 q.2) =ᶠ[𝓝 p]
        (fun q => Real.exp (-q.1) * iteratedDeriv k (gaussKer q.1) (q.2 + 0 * (0 : ℤ))) := by
      simpa only [Int.cast_zero, mul_zero, add_zero] using he
    convert hd.congr_of_eventuallyEq he' using 1
    simp only [massGaussD, ite_eq_left ht, Int.cast_zero, mul_zero, add_zero, mul_sub]

private theorem image_distance_margin (M x y : ℝ) (hM : 10 ≤ M)
    (hx : |x| ≤ Real.pi * M / 2 + 1) (hy : |y| ≤ Real.pi * M)
    (m : ℤ) (hm : m ≠ 0) :
    |(m : ℝ)| * M / 2 ≤ |x - y + 2 * Real.pi * m * M| := by
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hz : |x - y| ≤ 3 * Real.pi * M / 2 + 1 :=
    (abs_sub_le_sum x y).trans (by linarith)
  have hr : |2 * Real.pi * (m : ℝ) * M| ≤
      |x - y + 2 * Real.pi * m * M| + |x - y| := by
    calc
      _ = |(x - y + 2 * Real.pi * m * M) - (x - y)| := by congr 1; ring
      _ ≤ _ := abs_sub_le_sum _ _
  have hM0 : 0 ≤ M := by linarith
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_pos Real.pi_pos, abs_of_nonneg hM0] at hr
  have hA : M ≤ |(m : ℝ)| * M := by nlinarith
  have hprod := mul_nonneg (show 0 ≤ 2 * Real.pi - 1 / 2 by linarith [Real.pi_gt_three])
    (sub_nonneg.mpr hA)
  have hpiM := mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hM0
  nlinarith

private def imageTerm (M y : ℝ) (k : ℕ) (m : ℤ) (q : ℝ × ℝ) : ℝ :=
  if m = 0 then 0 else massGaussD k q.1 (q.2 + (-y + 2 * Real.pi * m * M))

private theorem imageTerm_bound (M y T : ℝ) (hM : 10 ≤ M) (hy : |y| ≤ Real.pi * M)
    (hT : 0 < T) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℤ, ∀ q : ℝ × ℝ, q.1 ≤ T →
      |q.2| ≤ Real.pi * M / 2 + 1 →
      ‖imageTerm M y k m q‖ ≤ C * Real.exp (-(M ^ 2 / (64 * T)) * (m : ℝ) ^ 2) := by
  obtain ⟨C, hC, hb⟩ := massGaussD_bound k 0
  refine ⟨C, hC, ?_⟩
  intro m q ht hx
  by_cases hm : m = 0
  · simp only [imageTerm, hm, ite_true, norm_zero]
    positivity
  · have hd : |(m : ℝ)| * M / 2 ≤ |q.2 + (-y + 2 * Real.pi * m * M)| := by
      convert image_distance_margin M q.2 y hM hx hy m hm using 1; congr 1; ring
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have hA : 5 ≤ |(m : ℝ)| * M / 2 := by nlinarith
    have hw : 1 ≤ |q.2 + (-y + 2 * Real.pi * m * M)| := by linarith
    have hh := hb T q.1 (q.2 + (-y + 2 * Real.pi * m * M)) hT ht hw
    simp only [pow_zero, mul_one] at hh
    rw [imageTerm, ite_eq_right hm, Real.norm_eq_abs]
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have hs : (|(m : ℝ)| * M / 2) ^ 2 ≤ (q.2 + (-y + 2 * Real.pi * m * M)) ^ 2 := by
      simpa only [sq_abs] using
        (sq_le_sq₀ (by linarith : 0 ≤ |(m : ℝ)| * M / 2) (abs_nonneg _)).2 hd
    rw [show -(M ^ 2 / (64 * T)) * (m : ℝ) ^ 2 =
      -((|(m : ℝ)| * M / 2) ^ 2 / (16 * T)) by rw [div_pow, mul_pow, sq_abs]; ring]
    rw [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right hs (by positivity))

private theorem hasFDerivAt_imageTerm (M y : ℝ) (hM : 10 ≤ M)
    (hy : |y| ≤ Real.pi * M) (k : ℕ) (m : ℤ) (q : ℝ × ℝ)
    (hx : |q.2| ≤ Real.pi * M / 2 + 1) :
    HasFDerivAt (imageTerm M y k m)
      ((imageTerm M y (k + 2) m q - imageTerm M y k m q) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        imageTerm M y (k + 1) m q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  by_cases hm : m = 0
  · simp only [imageTerm, hm, ite_true, sub_self, zero_smul, add_zero]
    exact hasFDerivAt_const (𝕜 := ℝ) 0 q
  · have hd : |(m : ℝ)| * M / 2 ≤ |q.2 + (-y + 2 * Real.pi * m * M)| := by
      convert image_distance_margin M q.2 y hM hx hy m hm using 1; congr 1; ring
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have hw : 1 < |q.2 + (-y + 2 * Real.pi * m * M)| := by nlinarith
    have hh := (hasFDerivAt_massGaussD k (q + (0, -y + 2 * Real.pi * m * M))
      (by simpa only [Prod.snd_add] using hw)).comp q
        ((hasFDerivAt_id q).add_const (0, -y + 2 * Real.pi * m * M))
    simpa only [imageTerm, ite_eq_right hm, Prod.fst_add, add_zero,
      Prod.snd_add, ContinuousLinearMap.comp_id, Function.comp_def, id_eq, show imageTerm M y k m =
        (fun q => massGaussD k q.1 (q.2 + (-y + 2 * Real.pi * m * M))) from
          funext (fun _ => ite_eq_right hm)] using hh

private theorem derivative_series_of_family (s : Set (ℝ × ℝ))
    (hs : IsOpen s) (hsc : IsPreconnected s)
    (f : ℕ → ℤ → ℝ × ℝ → ℝ) (u : ℕ → ℤ → ℝ)
    (hu : ∀ k, Summable (u k))
    (hb : ∀ k m q, q ∈ s → ‖f k m q‖ ≤ u k m)
    (hd : ∀ k m q, q ∈ s → HasFDerivAt (f k m)
      ((f (k + 2) m q - f k m q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        f (k + 1) m q • ContinuousLinearMap.snd ℝ ℝ ℝ) q) :
    ∀ k q, q ∈ s → HasFDerivAt (fun q => ∑' m, f k m q)
      (((∑' m, f (k + 2) m q) - ∑' m, f k m q) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∑' m, f (k + 1) m q) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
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
  exact hder

private theorem hasFDerivAt_imageSum (M y T : ℝ) (hM : 10 ≤ M)
    (hy : |y| ≤ Real.pi * M) (hT : 0 < T) (k : ℕ) :
    ∀ q : ℝ × ℝ, q.1 < T → |q.2| < Real.pi * M / 2 + 1 →
      HasFDerivAt (fun q => ∑' m : ℤ, imageTerm M y k m q)
        (((∑' m, imageTerm M y (k + 2) m q) - ∑' m, imageTerm M y k m q) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
          (∑' m, imageTerm M y (k + 1) m q) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  let s := Set.Iio T ×ˢ Set.Ioo (-(Real.pi * M / 2 + 1)) (Real.pi * M / 2 + 1)
  have hs : IsOpen s := isOpen_Iio.prod isOpen_Ioo
  have hsc : IsPreconnected s := isPreconnected_Iio.prod isPreconnected_Ioo
  choose C hC hb using fun j => imageTerm_bound M y T hM hy hT j
  let u (j : ℕ) (m : ℤ) := C j * Real.exp (-(M ^ 2 / (64 * T)) * (m : ℝ) ^ 2)
  have hu (j : ℕ) : Summable (u j) :=
    (summable_gaussian_images (M ^ 2 / (64 * T)) (by positivity)).mul_left (C j)
  have hx (q : ℝ × ℝ) (hq : q ∈ s) : |q.2| ≤ Real.pi * M / 2 + 1 :=
    (abs_lt.mpr hq.2).le
  intro q ht hxq
  exact derivative_series_of_family s hs hsc (imageTerm M y) u hu
    (fun j m q hq => hb j m q hq.1.le (hx q hq))
    (fun j m q hq => hasFDerivAt_imageTerm M y hM hy j m q (hx q hq)) k q
      ⟨ht, abs_lt.mp hxq⟩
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
  have hsum := (summable_gaussian_images (a / 2 * P ^ 2) (by positivity)).mul_left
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

private theorem massGaussD_zero_eq_qKer (t w : ℝ) : massGaussD 0 t w = qKer t w := by
  by_cases ht : 0 < t
  · simp only [massGaussD, ite_eq_left ht, iteratedDeriv_zero, qKer]
  · simp only [massGaussD, ite_eq_right ht, qKer, gaussKer, mul_zero]

private theorem perHeat_eq_images (M t x y : ℝ) (hM : 0 < M) (ht : 0 < t) :
    perHeat M t x y = massGaussD 0 t (x - y) + ∑' m : ℤ, imageTerm M y 0 m (t, x) := by
  have hh := (summable_qKer_shift M t (x - y) hM ht).tsum_eq_add_tsum_ite 0
  rw [perHeat, hh]
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, massGaussD_zero_eq_qKer]
  congr 1
  apply tsum_congr
  intro m
  dsimp only [imageTerm]
  split_ifs
  · rfl
  · rw [massGaussD_zero_eq_qKer]
    congr 1
    ring

private def xiProfile (K L : ℝ) (k : ℕ) (q : ℝ × ℝ) (y : ℝ) : ℝ :=
  (if y ∈ Set.Ico (-(Real.pi * K)) (Real.pi * K) ∧
      y ∉ Set.Ico (-(Real.pi * L)) (Real.pi * L) then massGaussD k q.1 (q.2 - y) else 0) +
    (if y ∈ Set.Ico (-(Real.pi * K)) (Real.pi * K) then
      ∑' m : ℤ, imageTerm K y k m q else 0) -
    (if y ∈ Set.Ico (-(Real.pi * L)) (Real.pi * L) then
      ∑' m : ℤ, imageTerm L y k m q else 0)

private theorem xiProfile_nonpos (K L : ℝ) (k : ℕ) (t x y : ℝ) (ht : t ≤ 0) :
    xiProfile K L k (t, x) y = 0 := by
  have hi (M : ℝ) (m : ℤ) : imageTerm M y k m (t, x) = 0 := by
    simp only [imageTerm, massGaussD_nonpos k t _ ht, ite_self]
  simp only [xiProfile, massGaussD_nonpos k t _ ht, hi, tsum_zero, ite_self, add_zero, sub_self]

private theorem xiKer_eq_xiProfile (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (t x y : ℝ) : xiKer K L t x y = xiProfile K L 0 (t, x) y := by
  have hL0 : 0 < L := by linarith
  have hK0 := hL0.trans_le hLK
  by_cases ht : 0 < t
  · have hs : Set.Ico (-(Real.pi * L)) (Real.pi * L) ⊆
        Set.Ico (-(Real.pi * K)) (Real.pi * K) := by
      apply Set.Ico_subset_Ico <;> nlinarith [Real.pi_pos]
    rw [xiKer, ite_eq_left ht]
    by_cases hyK : y ∈ Set.Ico (-(Real.pi * K)) (Real.pi * K) <;>
      by_cases hyL : y ∈ Set.Ico (-(Real.pi * L)) (Real.pi * L)
    · simp only [Set.indicator_of_mem hyK, Set.indicator_of_mem hyL,
        xiProfile, hyK, hyL, not_true_eq_false, and_false, ite_true, ite_false, zero_add]
      rw [perHeat_eq_images K t x y hK0 ht, perHeat_eq_images L t x y hL0 ht]
      ring
    · simp only [Set.indicator_of_mem hyK, Set.indicator_of_notMem hyL,
        xiProfile, hyK, hyL, not_false_eq_true, and_self, ite_true, ite_false, sub_zero]
      exact perHeat_eq_images K t x y hK0 ht
    · exact False.elim (hyK (hs hyL))
    · simp only [Set.indicator_of_notMem hyK, Set.indicator_of_notMem hyL,
        xiProfile, hyK, hyL, false_and, ite_false, sub_self, add_zero]
  · rw [xiKer, ite_eq_right ht, xiProfile_nonpos K L 0 t x y (le_of_not_gt ht)]

private theorem hasFDerivAt_massGaussD_translate (k : ℕ) (c : ℝ) (q : ℝ × ℝ)
    (hw : 1 < |q.2 + c|) :
    HasFDerivAt (fun p : ℝ × ℝ => massGaussD k p.1 (p.2 + c))
      ((massGaussD (k + 2) q.1 (q.2 + c) - massGaussD k q.1 (q.2 + c)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        massGaussD (k + 1) q.1 (q.2 + c) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have hh := (hasFDerivAt_massGaussD k (q + (0, c)) hw).comp q
    ((hasFDerivAt_id q).add_const (0, c))
  simpa only [Prod.fst_add, Prod.snd_add, add_zero, ContinuousLinearMap.comp_id,
    Function.comp_def, id_eq] using hh

private theorem hasFDerivAt_xiProfile (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (k : ℕ) (q : ℝ × ℝ) (y : ℝ) (hx : |q.2| < Real.pi * L / 2 + 1) :
    HasFDerivAt (fun p => xiProfile K L k p y)
      ((xiProfile K L (k + 2) q y - xiProfile K L k q y) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        xiProfile K L (k + 1) q y • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  let T := |q.1| + 1
  have hT : 0 < T := by dsimp only [T]; positivity
  have ht : q.1 < T := by dsimp only [T]; linarith [le_abs_self q.1]
  have hK : 10 ≤ K := hL.trans hLK
  have hxK : |q.2| < Real.pi * K / 2 + 1 := by nlinarith [Real.pi_pos]
  have hs : Set.Ico (-(Real.pi * L)) (Real.pi * L) ⊆
      Set.Ico (-(Real.pi * K)) (Real.pi * K) := by
    apply Set.Ico_subset_Ico <;> nlinarith [Real.pi_pos]
  have hzero : HasFDerivAt (𝕜 := ℝ) (fun _ : ℝ × ℝ => (0 : ℝ)) 0 q :=
    hasFDerivAt_const 0 q
  by_cases hyK : y ∈ Set.Ico (-(Real.pi * K)) (Real.pi * K) <;>
    by_cases hyL : y ∈ Set.Ico (-(Real.pi * L)) (Real.pi * L)
  · have hdK := hasFDerivAt_imageSum K y T hK
      (abs_le.mpr ⟨hyK.1, hyK.2.le⟩) hT k q ht hxK
    have hdL := hasFDerivAt_imageSum L y T hL
      (abs_le.mpr ⟨hyL.1, hyL.2.le⟩) hT k q ht hx
    simp only [xiProfile, hyK, hyL, not_true_eq_false, and_false, ite_true, ite_false,
      zero_add]
    apply (hdK.sub hdL).congr_fderiv
    module
  · have hy : Real.pi * L ≤ |y| := by
      by_cases hh : y < -(Real.pi * L)
      · linarith [neg_le_abs y]
      · have hh' : Real.pi * L ≤ y := le_of_not_gt (fun h => hyL ⟨le_of_not_gt hh, h⟩)
        exact hh'.trans (le_abs_self y)
    have hr : |y| ≤ |q.2 - y| + |q.2| := by
      calc
        _ = |q.2 - (q.2 - y)| := by congr 1; ring
        _ ≤ _ := by simpa only [abs_sub_comm, add_comm] using abs_sub_le_sum q.2 (q.2 - y)
    have hpiL := mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (show 0 ≤ L by linarith)
    have hw : 1 < |q.2 + -y| := by rw [← sub_eq_add_neg]; nlinarith
    have hd0 := hasFDerivAt_massGaussD_translate k (-y) q hw
    have hdK := hasFDerivAt_imageSum K y T hK
      (abs_le.mpr ⟨hyK.1, hyK.2.le⟩) hT k q ht hxK
    simp only [xiProfile, hyK, hyL, not_false_eq_true, and_self, ite_true, ite_false, sub_zero]
    have hd := hd0.add hdK
    simp only [← sub_eq_add_neg] at hd
    apply hd.congr_fderiv
    module
  · exact False.elim (hyK (hs hyL))
  · simpa only [xiProfile, hyK, hyL, false_and, ite_false, add_zero, sub_self,
      zero_smul] using hzero

private theorem hasDerivAt_xiProfile_time (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (k : ℕ) (t x y : ℝ) (hx : |x| < Real.pi * L / 2 + 1) :
    HasDerivAt (fun u => xiProfile K L k (u, x) y)
      (xiProfile K L (k + 2) (t, x) y - xiProfile K L k (t, x) y) t := by
  have hh := (hasFDerivAt_xiProfile K L hL hLK k (t, x) y hx).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  simpa only [Function.comp_def, id_eq, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', mul_one, mul_zero,
    add_zero] using hh

private theorem hasDerivAt_xiProfile_space (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (k : ℕ) (t x y : ℝ) (hx : |x| < Real.pi * L / 2 + 1) :
    HasDerivAt (fun u => xiProfile K L k (t, u) y) (xiProfile K L (k + 1) (t, x) y) x := by
  have hh := (hasFDerivAt_xiProfile K L hL hLK k (t, x) y hx).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  simpa only [Function.comp_def, id_eq, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', mul_one, mul_zero,
    zero_add] using hh

private theorem xiD_eq_profiles (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (t x y : ℝ) (hx : |x| < Real.pi * L / 2 + 1) :
    xiD K L 0 0 t x y = xiProfile K L 0 (t, x) y ∧
    xiD K L 1 0 t x y = xiProfile K L 2 (t, x) y - xiProfile K L 0 (t, x) y ∧
    xiD K L 0 1 t x y = xiProfile K L 1 (t, x) y ∧
    xiD K L 1 1 t x y = xiProfile K L 3 (t, x) y - xiProfile K L 1 (t, x) y := by
  have heq (u v : ℝ) := xiKer_eq_xiProfile K L hL hLK u v y
  have ht (v : ℝ) (hv : |v| < Real.pi * L / 2 + 1) :
      deriv (fun u => xiKer K L u v y) t =
        xiProfile K L 2 (t, v) y - xiProfile K L 0 (t, v) y := by
    have he : (fun u => xiKer K L u v y) = (fun u => xiProfile K L 0 (u, v) y) :=
      funext fun u => heq u v
    rw [he]
    exact (hasDerivAt_xiProfile_time K L hL hLK 0 t v y hv).deriv
  refine ⟨heq t x, ht x hx, ?_, ?_⟩
  · change deriv (fun v => xiKer K L t v y) x = _
    have he : (fun v => xiKer K L t v y) = (fun v => xiProfile K L 0 (t, v) y) :=
      funext fun v => heq t v
    rw [he]
    exact (hasDerivAt_xiProfile_space K L hL hLK 0 t x y hx).deriv
  · change deriv (fun v => deriv (fun u => xiKer K L u v y) t) x = _
    have he : (fun v => deriv (fun u => xiKer K L u v y) t) =ᶠ[𝓝 x]
        (fun v => xiProfile K L 2 (t, v) y - xiProfile K L 0 (t, v) y) := by
      filter_upwards [(continuous_abs.tendsto x).eventually (eventually_lt_nhds hx)] with v hv
      exact ht v hv
    rw [he.deriv_eq]
    exact ((hasDerivAt_xiProfile_space K L hL hLK 2 t x y hx).sub
      (hasDerivAt_xiProfile_space K L hL hLK 0 t x y hx)).deriv

private theorem xiD_nonpos (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (t x y : ℝ) (ht : t ≤ 0)
    (hx : |x| < Real.pi * L / 2 + 1) : xiD K L a b t x y = 0 := by
  have hh := xiD_eq_profiles K L hL hLK t x y hx
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · rw [hh.1, xiProfile_nonpos K L 0 t x y ht]
  · rw [hh.2.2.1, xiProfile_nonpos K L 1 t x y ht]
  · rw [hh.2.1, xiProfile_nonpos K L 2 t x y ht, xiProfile_nonpos K L 0 t x y ht, sub_self]
  · rw [hh.2.2.2, xiProfile_nonpos K L 3 t x y ht, xiProfile_nonpos K L 1 t x y ht, sub_self]

private theorem kappaD_fixed_domain (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (t x : ℝ)
    (hx : |x| ≤ Real.pi * L / 2) :
    kappaD K L a b t x = fun z => if 0 < z.1 then xiD K L a b (t - z.1) x z.2 else 0 := by
  funext z
  by_cases hr : 0 < z.1 <;> by_cases hrt : z.1 < t
  · simp only [kappaD, hr, hrt, and_self, ite_true]
  · rw [kappaD, ite_eq_right (fun h => hrt h.2), ite_eq_left hr]
    exact (xiD_nonpos K L hL hLK a b ha hb (t - z.1) x z.2
      (sub_nonpos.mpr (le_of_not_gt hrt)) (by linarith)).symm
  · simp only [kappaD, hr, false_and, ite_false]
  · simp only [kappaD, hr, false_and, ite_false]

private theorem imageTerm_bound_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M y T : ℝ, 10 ≤ M → |y| ≤ Real.pi * M → 0 < T →
      ∀ m : ℤ, ∀ q : ℝ × ℝ, q.1 ≤ T →
      |q.2| ≤ Real.pi * M / 2 + 1 →
      ‖imageTerm M y k m q‖ ≤ C * Real.exp (-(M ^ 2 / (64 * T)) * (m : ℝ) ^ 2) := by
  obtain ⟨C, hC, hb⟩ := massGaussD_bound k 0
  refine ⟨C, hC, ?_⟩
  intro M y T hM hy hT m q ht hx
  by_cases hm : m = 0
  · simp only [imageTerm, hm, ite_true, norm_zero]
    positivity
  · have hd : |(m : ℝ)| * M / 2 ≤ |q.2 + (-y + 2 * Real.pi * m * M)| := by
      convert image_distance_margin M q.2 y hM hx hy m hm using 1; congr 1; ring
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have hA : 5 ≤ |(m : ℝ)| * M / 2 := by nlinarith
    have hw : 1 ≤ |q.2 + (-y + 2 * Real.pi * m * M)| := by linarith
    have hh := hb T q.1 (q.2 + (-y + 2 * Real.pi * m * M)) hT ht hw
    simp only [pow_zero, mul_one] at hh
    rw [imageTerm, ite_eq_right hm, Real.norm_eq_abs]
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have hs : (|(m : ℝ)| * M / 2) ^ 2 ≤ (q.2 + (-y + 2 * Real.pi * m * M)) ^ 2 := by
      simpa only [sq_abs] using
        (sq_le_sq₀ (by linarith : 0 ≤ |(m : ℝ)| * M / 2) (abs_nonneg _)).2 hd
    rw [show -(M ^ 2 / (64 * T)) * (m : ℝ) ^ 2 =
      -((|(m : ℝ)| * M / 2) ^ 2 / (16 * T)) by rw [div_pow, mul_pow, sq_abs]; ring]
    rw [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right hs (by positivity))

private theorem measurable_massGaussD (k : ℕ) :
    Measurable (fun q : ℝ × ℝ => massGaussD k q.1 q.2) := by
  let F (q : ℝ × ℝ) := Real.exp (-q.1) *
    ((4 * Real.pi * q.1) ^ (-(1 / 2 : ℝ)) *
      (((2 * q.1) ^ (-(1 / 2 : ℝ))) ^ k *
        ((-1 : ℝ) ^ k * Polynomial.aeval ((2 * q.1) ^ (-(1 / 2 : ℝ)) * q.2)
          (Polynomial.hermite k) *
            Real.exp (-(((2 * q.1) ^ (-(1 / 2 : ℝ)) * q.2) ^ 2 / 2)))))
  have hF : Measurable F := by dsimp only [F]; fun_prop
  have heq : (fun q : ℝ × ℝ => massGaussD k q.1 q.2) =
      fun q => if 0 < q.1 then F q else 0 := by
    funext q
    by_cases ht : 0 < q.1
    · rw [massGaussD, ite_eq_left ht, ite_eq_left ht,
        iteratedDeriv_gaussKer_formula k q.1 ht]
    · simp only [massGaussD, ite_eq_right ht]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) hF measurable_const

private theorem measurable_xiProfile (K L : ℝ) (k : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × ℝ => xiProfile K L k p.1 p.2) := by
  have hm (M : ℝ) (m : ℤ) : Measurable (fun p : (ℝ × ℝ) × ℝ => imageTerm M p.2 k m p.1) := by
    by_cases h : m = 0
    · simp only [imageTerm, ite_eq_left h]
      exact measurable_const
    · simp only [imageTerm, ite_eq_right h]
      exact (measurable_massGaussD k).comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.add (measurable_snd.neg.add measurable_const)))
  have hK : MeasurableSet {p : (ℝ × ℝ) × ℝ |
      p.2 ∈ Set.Ico (-(Real.pi * K)) (Real.pi * K)} := measurable_snd measurableSet_Ico
  have hL : MeasurableSet {p : (ℝ × ℝ) × ℝ |
      p.2 ∈ Set.Ico (-(Real.pi * L)) (Real.pi * L)} := measurable_snd measurableSet_Ico
  have h0 := (measurable_massGaussD k).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))
  exact ((Measurable.ite (hK.inter hL.compl) h0 measurable_const).add
    (Measurable.ite hK (Measurable.tsum (hm K)) measurable_const)).sub
      (Measurable.ite hL (Measurable.tsum (hm L)) measurable_const)

private theorem measurable_kappaD (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (t x : ℝ) (hx : |x| ≤ Real.pi * L / 2) :
    Measurable (kappaD K L a b t x) := by
  have hx' : |x| < Real.pi * L / 2 + 1 := by linarith
  have hm (k : ℕ) : Measurable (fun z : ℝ × ℝ => xiProfile K L k (t - z.1, x) z.2) :=
    (measurable_xiProfile K L k).comp
      (((measurable_const.sub measurable_fst).prodMk measurable_const).prodMk measurable_snd)
  have hi : Measurable (fun z : ℝ × ℝ => xiD K L a b (t - z.1) x z.2) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · convert hm 0 using 1
      funext z
      exact (xiD_eq_profiles K L hL hLK (t - z.1) x z.2 hx').1
    · convert hm 1 using 1
      funext z
      exact (xiD_eq_profiles K L hL hLK (t - z.1) x z.2 hx').2.2.1
    · convert (hm 2).sub (hm 0) using 1
      funext z
      exact (xiD_eq_profiles K L hL hLK (t - z.1) x z.2 hx').2.1
    · convert (hm 3).sub (hm 1) using 1
      funext z
      exact (xiD_eq_profiles K L hL hLK (t - z.1) x z.2 hx').2.2.2
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)) hi measurable_const

private theorem xiProfile_bound (K L T : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (hT : 0 < T) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t x y : ℝ, t ≤ T → |x| ≤ Real.pi * L / 2 + 1 →
      |xiProfile K L k (t, x) y| ≤ B := by
  obtain ⟨C₀, hC₀, hb₀⟩ := massGaussD_bound k 0
  obtain ⟨C, hC, hb⟩ := imageTerm_bound_uniform k
  let S (M : ℝ) := ∑' m : ℤ, Real.exp (-(M ^ 2 / (64 * T)) * (m : ℝ) ^ 2)
  have hS (M : ℝ) : 0 ≤ S M := tsum_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨C₀ + C * S K + C * S L + 1, by positivity, ?_⟩
  intro t x y ht hx
  have hK : 10 ≤ K := hL.trans hLK
  have hxK : |x| ≤ Real.pi * K / 2 + 1 := by nlinarith [Real.pi_pos]
  have himg (M : ℝ) (hM : 10 ≤ M) (hxm : |x| ≤ Real.pi * M / 2 + 1)
      (hy : y ∈ Set.Ico (-(Real.pi * M)) (Real.pi * M)) :
      |∑' m : ℤ, imageTerm M y k m (t, x)| ≤ C * S M := by
    have hsum := (summable_gaussian_images (M ^ 2 / (64 * T)) (by positivity)).mul_left C
    have hbound (m : ℤ) := hb M y T hM (abs_le.mpr ⟨hy.1, hy.2.le⟩) hT m (t, x) ht hxm
    have hm : Summable (fun m : ℤ => imageTerm M y k m (t, x)) :=
      Summable.of_norm_bounded hsum hbound
    calc
      _ ≤ ∑' m : ℤ, ‖imageTerm M y k m (t, x)‖ := norm_tsum_le_tsum_norm hm.norm
      _ ≤ ∑' m : ℤ, C * Real.exp (-(M ^ 2 / (64 * T)) * (m : ℝ) ^ 2) :=
        hm.norm.tsum_le_tsum hbound hsum
      _ = _ := tsum_mul_left
  have hc : |if y ∈ Set.Ico (-(Real.pi * K)) (Real.pi * K) ∧
      y ∉ Set.Ico (-(Real.pi * L)) (Real.pi * L) then massGaussD k t (x - y) else 0| ≤ C₀ := by
    split_ifs with hy
    · have hyL : Real.pi * L ≤ |y| := by
        by_cases hh : y < -(Real.pi * L)
        · linarith [neg_le_abs y]
        · exact (le_of_not_gt (fun h => hy.2 ⟨le_of_not_gt hh, h⟩)).trans (le_abs_self y)
      have hr : |y| ≤ |x - y| + |x| := by
        calc
          _ = |x - (x - y)| := by congr 1; ring
          _ ≤ _ := by simpa only [abs_sub_comm, add_comm] using abs_sub_le_sum x (x - y)
      have hpiL := mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (show 0 ≤ L by linarith)
      have hw : 1 ≤ |x - y| := by nlinarith
      have hh := hb₀ T t (x - y) hT ht hw
      simp only [pow_zero, mul_one] at hh
      exact hh.trans (mul_le_of_le_one_right hC₀.le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
    · simpa only [abs_zero] using hC₀.le
  have hIK : |if y ∈ Set.Ico (-(Real.pi * K)) (Real.pi * K) then
      ∑' m : ℤ, imageTerm K y k m (t, x) else 0| ≤ C * S K := by
    split_ifs with hy
    · exact himg K hK hxK hy
    · simpa only [abs_zero] using mul_nonneg hC.le (hS K)
  have hIL : |if y ∈ Set.Ico (-(Real.pi * L)) (Real.pi * L) then
      ∑' m : ℤ, imageTerm L y k m (t, x) else 0| ≤ C * S L := by
    split_ifs with hy
    · exact himg L hL hx hy
    · simpa only [abs_zero] using mul_nonneg hC.le (hS L)
  let A := if y ∈ Set.Ico (-(Real.pi * K)) (Real.pi * K) ∧
    y ∉ Set.Ico (-(Real.pi * L)) (Real.pi * L) then massGaussD k t (x - y) else 0
  let B := if y ∈ Set.Ico (-(Real.pi * K)) (Real.pi * K) then
    ∑' m : ℤ, imageTerm K y k m (t, x) else 0
  let D := if y ∈ Set.Ico (-(Real.pi * L)) (Real.pi * L) then
    ∑' m : ℤ, imageTerm L y k m (t, x) else 0
  change |A + B - D| ≤ _
  have htri : |A + B - D| ≤ |A| + |B| + |D| :=
    (abs_sub_le_sum (A + B) D).trans (add_le_add (abs_add_le A B) le_rfl)
  change |A| ≤ C₀ at hc
  change |B| ≤ C * S K at hIK
  change |D| ≤ C * S L at hIL
  exact htri.trans (by linarith)

private theorem xiD_bound (K L T : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K) (hT : 0 < T)
    (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ t x y : ℝ, t ≤ T → |x| ≤ Real.pi * L / 2 →
      |xiD K L a b t x y| ≤ B := by
  obtain ⟨B₀, hB₀, hb₀⟩ := xiProfile_bound K L T hL hLK hT 0
  obtain ⟨B₁, hB₁, hb₁⟩ := xiProfile_bound K L T hL hLK hT 1
  obtain ⟨B₂, hB₂, hb₂⟩ := xiProfile_bound K L T hL hLK hT 2
  obtain ⟨B₃, hB₃, hb₃⟩ := xiProfile_bound K L T hL hLK hT 3
  refine ⟨B₀ + B₁ + B₂ + B₃, by positivity, ?_⟩
  intro t x y ht hx
  have he := xiD_eq_profiles K L hL hLK t x y (by linarith)
  have hx' : |x| ≤ Real.pi * L / 2 + 1 := by linarith
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · rw [he.1]
    linarith [hb₀ t x y ht hx']
  · rw [he.2.2.1]
    linarith [hb₁ t x y ht hx']
  · rw [he.2.1]
    exact (abs_sub_le_sum _ _).trans (by linarith [hb₂ t x y ht hx', hb₀ t x y ht hx'])
  · rw [he.2.2.2]
    exact (abs_sub_le_sum _ _).trans (by linarith [hb₃ t x y ht hx', hb₁ t x y ht hx'])

private theorem xiD_outside (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (t x y : ℝ) (hx : |x| ≤ Real.pi * L / 2)
    (hy : y ∉ Set.Ico (-(Real.pi * K)) (Real.pi * K)) : xiD K L a b t x y = 0 := by
  have hs : Set.Ico (-(Real.pi * L)) (Real.pi * L) ⊆
      Set.Ico (-(Real.pi * K)) (Real.pi * K) := by
    apply Set.Ico_subset_Ico <;> nlinarith [Real.pi_pos]
  have hyL : y ∉ Set.Ico (-(Real.pi * L)) (Real.pi * L) := fun h => hy (hs h)
  have hp (k : ℕ) : xiProfile K L k (t, x) y = 0 := by
    simp only [xiProfile, hy, hyL, false_and, ite_false, add_zero, sub_self]
  have he := xiD_eq_profiles K L hL hLK t x y (by linarith)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · rw [he.1, hp]
  · rw [he.2.2.1, hp]
  · rw [he.2.1, hp, hp, sub_self]
  · rw [he.2.2.2, hp, hp, sub_self]

theorem memLp_kappaD (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K) (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (t x : ℝ) (hx : |x| ≤ Real.pi * L / 2) : MemLp (kappaD K L a b t x) 2 stMeasure := by
  let S := Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * K)) (Real.pi * K)
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ico
  have hfin : stMeasure S < ∞ := by
    have hsub : S ⊆ Set.Icc 0 t ×ˢ Set.Icc (-(Real.pi * K)) (Real.pi * K) :=
      Set.prod_mono Set.Ioo_subset_Icc_self Set.Ico_subset_Icc_self
    exact (Measure.restrict_apply_le _ _).trans_lt
      ((measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
  let _ : IsFiniteMeasure (stMeasure.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hfin⟩
  have hm := measurable_kappaD K L hL hLK a b ha hb t x hx
  have heq : S.indicator (kappaD K L a b t x) = kappaD K L a b t x := by
    apply Set.indicator_eq_self.mpr
    intro z hz
    by_cases hr : 0 < z.1 ∧ z.1 < t
    · refine ⟨hr, ?_⟩
      by_contra hy
      exact hz (by rw [kappaD, ite_eq_left hr,
        xiD_outside K L hL hLK a b ha hb (t - z.1) x z.2 hx hy])
    · exact False.elim (hz (ite_eq_right hr))
  obtain ⟨B, hB, hbnd⟩ := xiD_bound K L (|t| + 1) hL hLK (by positivity) a b ha hb
  have hbound (z : ℝ × ℝ) : ‖kappaD K L a b t x z‖ ≤ B := by
    by_cases hr : 0 < z.1 ∧ z.1 < t
    · rw [kappaD, ite_eq_left hr, Real.norm_eq_abs]
      exact hbnd (t - z.1) x z.2 (by linarith [le_abs_self t]) hx
    · rw [kappaD, ite_eq_right hr, norm_zero]
      exact hB.le
  rw [← heq]
  exact (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr
    (MemLp.of_bound hm.aestronglyMeasurable B (Eventually.of_forall hbound))

private theorem norm_L2_le_of_bound {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (S : Set A) (hS : MeasurableSet S) (hμ : μ S < ∞) (C : ℝ) (hC : 0 ≤ C)
    (F : Lp ℝ 2 μ) (hb : ∀ᵐ z ∂μ, |F z| ≤ S.indicator (fun _ => C) z) :
    ‖F‖ ≤ Real.sqrt (μ.real S) * C := by
  have heq : ‖F‖ ^ 2 = ∫ z, F z ^ 2 ∂μ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def]
    simp only [RCLike.re_to_real, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hi : Integrable (S.indicator (fun _ : A => C ^ 2)) μ :=
    (integrableOn_const hμ.ne).integrable_indicator hS
  have hsq : ‖F‖ ^ 2 ≤ μ.real S * C ^ 2 := by
    rw [heq, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hS]
    apply integral_mono_ae (Lp.memLp F).integrable_sq hi
    filter_upwards [hb] with z hz
    by_cases hs : z ∈ S
    · rw [Set.indicator_of_mem hs] at hz ⊢
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (F z)) hC).2 hz
    · rw [Set.indicator_of_notMem hs] at hz ⊢
      have hh : F z = 0 := abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
      rw [hh, zero_pow (by norm_num : 2 ≠ 0)]
  have hp : (Real.sqrt (μ.real S) * C) ^ 2 = μ.real S * C ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ μ.real S from measureReal_nonneg)]
  have hn : 0 ≤ Real.sqrt (μ.real S) * C := mul_nonneg (Real.sqrt_nonneg _) hC
  nlinarith [norm_nonneg F]

private theorem integral_gaussian_tail_bound (a R : ℝ) (ha : 0 < a) (hR : 0 ≤ R) :
    (∫ w in {w : ℝ | R ≤ |w|}, Real.exp (-a * w ^ 2)) ≤
      Real.exp (-(a / 2) * R ^ 2) * Real.sqrt (Real.pi / (a / 2)) := by
  let S : Set ℝ := {w | R ≤ |w|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hi := integrable_exp_neg_mul_sq ha
  have hi' := (integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul
    (Real.exp (-(a / 2) * R ^ 2))
  have hb (w : ℝ) : S.indicator (fun w => Real.exp (-a * w ^ 2)) w ≤
      Real.exp (-(a / 2) * R ^ 2) * Real.exp (-(a / 2) * w ^ 2) := by
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hs : R ^ 2 ≤ w ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ hR (abs_nonneg w)).2 hw
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hs)]
    · rw [Set.indicator_of_notMem hw]
      positivity
  have hh := integral_mono (hi.indicator hS) hi' hb
  rw [integral_indicator hS, integral_const_mul, integral_gaussian] at hh
  exact hh

private theorem image_sum_uniform_decay (T : ℝ) (hT : 0 < T) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M y t x : ℝ, 10 ≤ M → |y| ≤ Real.pi * M →
      t ≤ T → |x| ≤ Real.pi * M / 2 + 1 →
      |∑' m : ℤ, imageTerm M y k m (t, x)| ≤ C * Real.exp (-(M ^ 2) / (128 * T)) := by
  obtain ⟨C₀, hC₀, hb⟩ := imageTerm_bound_uniform k
  let a := 1 / (64 * T)
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨B, hB, hsum⟩ := gaussian_image_sum_bound a ha
  refine ⟨C₀ * B, mul_pos hC₀ hB, ?_⟩
  intro M y t x hM hy ht hx
  let G (m : ℤ) := if m = 0 then 0 else Real.exp (-a * (m : ℝ) ^ 2 * M ^ 2)
  have hfull : Summable (fun m : ℤ => Real.exp (-a * (m : ℝ) ^ 2 * M ^ 2)) := by
    convert summable_gaussian_images (a * M ^ 2) (by positivity) using 1
    funext m
    congr 1
    ring
  have hG : Summable G := hfull.of_nonneg_of_le
    (fun m => by dsimp only [G]; split_ifs <;> positivity)
    (fun m => by
      dsimp only [G]
      split_ifs
      · positivity
      · exact le_rfl)
  have hbound (m : ℤ) : ‖imageTerm M y k m (t, x)‖ ≤ C₀ * G m := by
    by_cases hm : m = 0
    · simp only [imageTerm, hm, ite_true, norm_zero, G, mul_zero, le_refl]
    · have hh := hb M y T hM hy hT m (t, x) ht hx
      have he : -(M ^ 2 / (64 * T)) * (m : ℝ) ^ 2 = -a * (m : ℝ) ^ 2 * M ^ 2 := by
        dsimp only [a]
        ring
      simpa only [G, ite_eq_right hm, he] using hh
  have hI : Summable (fun m : ℤ => imageTerm M y k m (t, x)) :=
    Summable.of_norm_bounded (hG.mul_left C₀) hbound
  calc
    _ ≤ ∑' m : ℤ, ‖imageTerm M y k m (t, x)‖ := norm_tsum_le_tsum_norm hI.norm
    _ ≤ ∑' m : ℤ, C₀ * G m := hI.norm.tsum_le_tsum hbound (hG.mul_left C₀)
    _ = C₀ * ∑' m : ℤ, G m := tsum_mul_left
    _ ≤ C₀ * (B * Real.exp (-a * M ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (hsum M hM) hC₀.le
    _ = _ := by
      dsimp only [a]
      rw [show -(1 / (64 * T)) * M ^ 2 / 2 = -(M ^ 2) / (128 * T) by ring]
      ring

private def interiorMajorant (K L T x y : ℝ) : ℝ :=
  {w : ℝ | L / 2 ≤ |w|}.indicator (fun w => Real.exp (-(w ^ 2) / (8 * T))) (x - y) +
    (Set.Ico (-(Real.pi * K)) (Real.pi * K)).indicator
      (fun _ => Real.exp (-(K ^ 2) / (64 * T))) y +
    (Set.Ico (-(Real.pi * L)) (Real.pi * L)).indicator
      (fun _ => Real.exp (-(L ^ 2) / (64 * T))) y

private theorem interiorMajorant_nonneg (K L T x y : ℝ) :
    0 ≤ interiorMajorant K L T x y := by
  apply add_nonneg (add_nonneg ?_ ?_) ?_ <;>
    exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

private theorem integrable_exp_indicator (M T : ℝ) :
    Integrable ((Set.Ico (-(Real.pi * M)) (Real.pi * M)).indicator
      (fun _ => Real.exp (-(M ^ 2) / (64 * T)))) := by
  have hfin : volume (Set.Ico (-(Real.pi * M)) (Real.pi * M)) < ∞ :=
    (measure_mono Set.Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  exact (integrableOn_const hfin.ne).integrable_indicator measurableSet_Ico

private theorem integrable_interiorMajorant (K L T x : ℝ) (hT : 0 < T) :
    Integrable (interiorMajorant K L T x) := by
  have hS : MeasurableSet {w : ℝ | L / 2 ≤ |w|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hc : Integrable (fun y => {w : ℝ | L / 2 ≤ |w|}.indicator
      (fun w => Real.exp (-(w ^ 2) / (8 * T))) (x - y)) := by
    have hgauss : Integrable (fun w : ℝ => Real.exp (-(w ^ 2) / (8 * T))) := by
      convert integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * T)) using 1
      funext w
      congr 1
      ring
    exact (hgauss.indicator hS).comp_sub_left x
  have hK : Integrable ((Set.Ico (-(Real.pi * K)) (Real.pi * K)).indicator
      (fun _ => Real.exp (-(K ^ 2) / (64 * T)))) :=
    integrable_exp_indicator _ _
  have hL : Integrable ((Set.Ico (-(Real.pi * L)) (Real.pi * L)).indicator
      (fun _ => Real.exp (-(L ^ 2) / (64 * T)))) :=
    integrable_exp_indicator _ _
  exact (hc.add hK).add hL

private theorem linear_gaussian_uniform (T K L : ℝ) (hT : 0 < T)
    (hL : 0 ≤ L) (hLK : L ≤ K) :
    K * Real.exp (-(K ^ 2) / (64 * T)) ≤
      Real.exp (32 * T) * Real.exp (-(L ^ 2) / (128 * T)) := by
  have hK : 0 ≤ K := hL.trans hLK
  have hk : K - K ^ 2 / (128 * T) ≤ 32 * T := by
    have hh : K - 32 * T ≤ K ^ 2 / (128 * T) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (K - 64 * T)])
    linarith
  have hsq : L ^ 2 ≤ K ^ 2 := (sq_le_sq₀ hL hK).mpr hLK
  have he : Real.exp (-(K ^ 2) / (128 * T)) ≤ Real.exp (-(L ^ 2) / (128 * T)) :=
    Real.exp_le_exp.mpr (by
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity)))
  calc
    _ = (K * Real.exp (-(K ^ 2) / (128 * T))) *
        Real.exp (-(K ^ 2) / (128 * T)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      congr 1
      ring
    _ ≤ Real.exp (32 * T) * Real.exp (-(L ^ 2) / (128 * T)) := by
      apply mul_le_mul _ he (Real.exp_pos _).le (Real.exp_pos _).le
      calc
        _ ≤ Real.exp K * Real.exp (-(K ^ 2) / (128 * T)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp K]) (Real.exp_pos _).le
        _ = Real.exp (K - K ^ 2 / (128 * T)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr hk

private theorem integral_interiorMajorant_le (T : ℝ) (hT : 0 < T) :
    ∃ B : ℝ, 0 < B ∧ ∀ K L x : ℝ, 10 ≤ L → L ≤ K →
      (∫ y, interiorMajorant K L T x y) ≤ B * (1 + L) * Real.exp (-(L ^ 2) / (128 * T)) := by
  let H := Real.sqrt (Real.pi / ((1 / (8 * T)) / 2))
  let B := H + 4 * Real.pi * Real.exp (32 * T) + 1
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro K L x hL hLK
  have hL0 : 0 ≤ L := by linarith
  have hK0 : 0 ≤ K := hL0.trans hLK
  let E := Real.exp (-(L ^ 2) / (128 * T))
  have hE : 0 < E := Real.exp_pos _
  have htail : (∫ y, {w : ℝ | L / 2 ≤ |w|}.indicator
      (fun w => Real.exp (-(w ^ 2) / (8 * T))) (x - y)) ≤ H * E := by
    rw [integral_sub_left_eq_self _ volume x,
      integral_indicator (measurableSet_le measurable_const continuous_abs.measurable)]
    have hh := integral_gaussian_tail_bound (1 / (8 * T)) (L / 2) (by positivity) (by positivity)
    have he : -(1 / (8 * T) / 2) * (L / 2) ^ 2 = -(L ^ 2) / (64 * T) := by ring
    have he' : Real.exp (-(L ^ 2) / (64 * T)) ≤ E := Real.exp_le_exp.mpr (by
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg L) (by positivity)
        (by linarith : 64 * T ≤ 128 * T)))
    have hf : (fun w : ℝ => Real.exp (-(1 / (8 * T)) * w ^ 2)) =
        (fun w : ℝ => Real.exp (-(w ^ 2) / (8 * T))) := by
      funext w
      congr 1
      ring
    rw [hf, he] at hh
    exact hh.trans (by
      change Real.exp (-(L ^ 2) / (64 * T)) * H ≤ H * E
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right he' hH)
  have hconst (M : ℝ) (hM : 0 ≤ M) :
      (∫ y, (Set.Ico (-(Real.pi * M)) (Real.pi * M)).indicator
        (fun _ => Real.exp (-(M ^ 2) / (64 * T))) y) =
        2 * Real.pi * M * Real.exp (-(M ^ 2) / (64 * T)) := by
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul]
    congr 1
    rw [Real.volume_real_Ico]
    rw [max_eq_left (by nlinarith [Real.pi_pos] : 0 ≤ Real.pi * M - -(Real.pi * M))]
    ring
  have hIK := linear_gaussian_uniform T K L hT hL0 hLK
  have hIL := linear_gaussian_uniform T L L hT hL0 le_rfl
  have hi := integrable_interiorMajorant K L T x hT
  have hmeq : (∫ y, interiorMajorant K L T x y) =
      (∫ y, {w : ℝ | L / 2 ≤ |w|}.indicator
        (fun w => Real.exp (-(w ^ 2) / (8 * T))) (x - y)) +
      2 * Real.pi * K * Real.exp (-(K ^ 2) / (64 * T)) +
      2 * Real.pi * L * Real.exp (-(L ^ 2) / (64 * T)) := by
    have hKI := integrable_exp_indicator K T
    have hLI := integrable_exp_indicator L T
    have hc : Integrable (fun y => {w : ℝ | L / 2 ≤ |w|}.indicator
        (fun w => Real.exp (-(w ^ 2) / (8 * T))) (x - y)) := by
      apply (hi.sub (hKI.add hLI)).congr
      apply Eventually.of_forall
      intro y
      dsimp only [interiorMajorant, Pi.sub_apply, Pi.add_apply]
      ring
    change (∫ y, _ + _ + _) = _
    have he₁ := integral_add (hc.add hKI) hLI
    have he₂ := integral_add hc hKI
    simp only [Pi.add_def] at he₁ he₂
    rw [he₁, he₂, hconst K hK0, hconst L hL0]
  have hbase : (∫ y, interiorMajorant K L T x y) ≤ B * E := by
    rw [hmeq]
    have hIK' := mul_le_mul_of_nonneg_left hIK (show 0 ≤ 2 * Real.pi by positivity)
    have hIL' := mul_le_mul_of_nonneg_left hIL (show 0 ≤ 2 * Real.pi by positivity)
    dsimp only [B, E] at htail ⊢
    nlinarith
  calc
    _ ≤ B * E := hbase
    _ ≤ B * (1 + L) * E := by
      apply mul_le_mul_of_nonneg_right _ hE.le
      nlinarith

private theorem xiProfile_sq_majorant (T : ℝ) (hT : 0 < T) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ K L t x y : ℝ, 10 ≤ L → L ≤ K → t ≤ T →
      |x| ≤ Real.pi * L / 2 → xiProfile K L k (t, x) y ^ 2 ≤
        A * interiorMajorant K L T x y := by
  obtain ⟨C, hC, hb⟩ := massGaussD_bound k 0
  obtain ⟨D, hD, hd⟩ := image_sum_uniform_decay T hT k
  refine ⟨3 * (C ^ 2 + D ^ 2 + 1), by positivity, ?_⟩
  intro K L t x y hL hLK ht hx
  have hL0 : 0 ≤ L := by linarith
  have hK : 10 ≤ K := hL.trans hLK
  have hxL : |x| ≤ Real.pi * L / 2 + 1 := by linarith
  have hxK : |x| ≤ Real.pi * K / 2 + 1 := by nlinarith [Real.pi_pos]
  let U := if y ∈ Set.Ico (-(Real.pi * K)) (Real.pi * K) ∧
    y ∉ Set.Ico (-(Real.pi * L)) (Real.pi * L) then massGaussD k t (x - y) else 0
  let V := if y ∈ Set.Ico (-(Real.pi * K)) (Real.pi * K) then
    ∑' m : ℤ, imageTerm K y k m (t, x) else 0
  let W := if y ∈ Set.Ico (-(Real.pi * L)) (Real.pi * L) then
    ∑' m : ℤ, imageTerm L y k m (t, x) else 0
  let g₀ := {w : ℝ | L / 2 ≤ |w|}.indicator
    (fun w => Real.exp (-(w ^ 2) / (8 * T))) (x - y)
  let gK := (Set.Ico (-(Real.pi * K)) (Real.pi * K)).indicator
    (fun _ => Real.exp (-(K ^ 2) / (64 * T))) y
  let gL := (Set.Ico (-(Real.pi * L)) (Real.pi * L)).indicator
    (fun _ => Real.exp (-(L ^ 2) / (64 * T))) y
  have hg₀ : 0 ≤ g₀ := Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have hgK : 0 ≤ gK := Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have hgL : 0 ≤ gL := Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have hU : U ^ 2 ≤ C ^ 2 * g₀ := by
    dsimp only [U]
    split_ifs with hy
    · have hyL : Real.pi * L ≤ |y| := by
        by_cases hh : y < -(Real.pi * L)
        · linarith [neg_le_abs y]
        · exact (le_of_not_gt (fun h => hy.2 ⟨le_of_not_gt hh, h⟩)).trans (le_abs_self y)
      have hr := exterior_distance L x y hx hyL
      have hpiL := mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hL0
      have hw : 1 ≤ |x - y| := by nlinarith
      have hw' : L / 2 ≤ |x - y| := by nlinarith
      have hh := hb T t (x - y) hT ht hw
      simp only [pow_zero, mul_one] at hh
      have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hh
      simp only [sq_abs, mul_pow] at hs
      have he : Real.exp (-(x - y) ^ 2 / (16 * T)) ^ 2 =
          Real.exp (-(x - y) ^ 2 / (8 * T)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [he] at hs
      dsimp only [g₀]
      rw [Set.indicator_of_mem hw']
      exact hs
    · simpa only [zero_pow (by norm_num : 2 ≠ 0)] using mul_nonneg (sq_nonneg C) hg₀
  have himg (M : ℝ) (hM : 10 ≤ M) (hxm : |x| ≤ Real.pi * M / 2 + 1) :
      (if y ∈ Set.Ico (-(Real.pi * M)) (Real.pi * M) then
        ∑' m : ℤ, imageTerm M y k m (t, x) else 0) ^ 2 ≤
        D ^ 2 * (Set.Ico (-(Real.pi * M)) (Real.pi * M)).indicator
          (fun _ => Real.exp (-(M ^ 2) / (64 * T))) y := by
    by_cases hy : y ∈ Set.Ico (-(Real.pi * M)) (Real.pi * M)
    · rw [ite_eq_left hy, Set.indicator_of_mem hy]
      have hh := hd M y t x hM (abs_le.mpr ⟨hy.1, hy.2.le⟩) ht hxm
      have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hh
      simp only [sq_abs, mul_pow] at hs
      have he : Real.exp (-(M ^ 2) / (128 * T)) ^ 2 = Real.exp (-(M ^ 2) / (64 * T)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rwa [he] at hs
    · rw [ite_eq_right hy, Set.indicator_of_notMem hy, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
  have hV : V ^ 2 ≤ D ^ 2 * gK := himg K hK hxK
  have hW : W ^ 2 ≤ D ^ 2 * gL := himg L hL hxL
  change (U + V - W) ^ 2 ≤ 3 * (C ^ 2 + D ^ 2 + 1) * (g₀ + gK + gL)
  nlinarith [sq_nonneg (U - V), sq_nonneg (U + W), sq_nonneg (V + W),
    mul_nonneg (sq_nonneg D) hg₀, mul_nonneg (sq_nonneg C) hgK,
    mul_nonneg (sq_nonneg C) hgL]

private theorem xiD_sq_majorant (T : ℝ) (hT : 0 < T) :
    ∃ A : ℝ, 0 < A ∧ ∀ K L : ℝ, 10 ≤ L → L ≤ K → ∀ a b : ℕ,
      a ≤ 1 → b ≤ 1 → ∀ t x y : ℝ, t ≤ T → |x| ≤ Real.pi * L / 2 →
      xiD K L a b t x y ^ 2 ≤ A * interiorMajorant K L T x y := by
  obtain ⟨A₀, hA₀, hb₀⟩ := xiProfile_sq_majorant T hT 0
  obtain ⟨A₁, hA₁, hb₁⟩ := xiProfile_sq_majorant T hT 1
  obtain ⟨A₂, hA₂, hb₂⟩ := xiProfile_sq_majorant T hT 2
  obtain ⟨A₃, hA₃, hb₃⟩ := xiProfile_sq_majorant T hT 3
  refine ⟨4 * (A₀ + A₁ + A₂ + A₃), by positivity, ?_⟩
  intro K L hL hLK a b ha hb t x y ht hx
  have he := xiD_eq_profiles K L hL hLK t x y (by linarith)
  have h₀ := hb₀ K L t x y hL hLK ht hx
  have h₁ := hb₁ K L t x y hL hLK ht hx
  have h₂ := hb₂ K L t x y hL hLK ht hx
  have h₃ := hb₃ K L t x y hL hLK ht hx
  have hg := interiorMajorant_nonneg K L T x y
  have p₀ := mul_nonneg hA₀.le hg
  have p₁ := mul_nonneg hA₁.le hg
  have p₂ := mul_nonneg hA₂.le hg
  have p₃ := mul_nonneg hA₃.le hg
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · rw [he.1]
    nlinarith
  · rw [he.2.2.1]
    nlinarith
  · rw [he.2.1]
    nlinarith [sq_nonneg (xiProfile K L 2 (t, x) y + xiProfile K L 0 (t, x) y)]
  · rw [he.2.2.2]
    nlinarith [sq_nonneg (xiProfile K L 3 (t, x) y + xiProfile K L 1 (t, x) y)]

/-- Lemma S6.8(d) (the Gaussian tail of the heat kernel, in the form used;
uniform in `K ≥ L ≥ 10`). -/
theorem integral_kappaD_sq_le (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ K L : ℝ, 10 ≤ L → L ≤ K → ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → ∀ t x : ℝ,
      t ∈ Set.Icc 0 T → |x| ≤ Real.pi * L / 2 →
        ∫ z, kappaD K L a b t x z ^ 2 ∂stMeasure ≤ C * (1 + L) * Real.exp (-L ^ 2 / C) := by
  obtain ⟨A, hA, hmajorant⟩ := xiD_sq_majorant T hT
  obtain ⟨B, hB, hG⟩ := integral_interiorMajorant_le T hT
  let D := T * A * B
  let C := 128 * T + D + 1
  have hD : 0 < D := mul_pos (mul_pos hT hA) hB
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K L hL hLK a b ha hb t x ht hx
  let G := interiorMajorant K L T x
  let F (r : ℝ) := (Set.Ioo 0 t).indicator (fun _ => A) r
  let H (z : ℝ × ℝ) := F z.1 * G z.2
  have htime : Integrable F := by
    have hfin : volume (Set.Ioo (0 : ℝ) t) < ∞ :=
      (measure_mono Set.Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
    exact (integrableOn_const hfin.ne).integrable_indicator measurableSet_Ioo
  have hGI : Integrable G := integrable_interiorMajorant K L T x hT
  have hHI : Integrable H stMeasure := (htime.mul_prod hGI).mono_measure Measure.restrict_le_self
  have hpoint (z : ℝ × ℝ) : kappaD K L a b t x z ^ 2 ≤ H z := by
    by_cases hr : 0 < z.1 ∧ z.1 < t
    · dsimp only [H, F, G]
      rw [Set.indicator_of_mem hr, kappaD, ite_eq_left hr]
      exact hmajorant K L hL hLK a b ha hb (t - z.1) x z.2 (by linarith [ht.2]) hx
    · simp only [kappaD, ite_eq_right hr, H, F,
        Set.indicator_of_notMem (show z.1 ∉ Set.Ioo (0 : ℝ) t from hr),
        zero_mul, zero_pow (by norm_num : 2 ≠ 0), le_refl]
  have hFint : (∫ r, F r) = t * A := by
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
  have hint : (∫ z, H z ∂stMeasure) = t * A * ∫ y, G y := by
    rw [stMeasure, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · change (∫ z, F z.1 * G z.2 ∂(volume.prod volume)) = _
      rw [integral_prod_mul, hFint]
    · intro z hz
      have hr : z.1 ∉ Set.Ioo (0 : ℝ) t := fun h => hz ⟨h.1, Set.mem_univ _⟩
      simp only [H, F, Set.indicator_of_notMem hr, zero_mul]
  have hbase : (∫ z, kappaD K L a b t x z ^ 2 ∂stMeasure) ≤
      D * (1 + L) * Real.exp (-(L ^ 2) / (128 * T)) := by
    have hi := (memLp_kappaD K L hL hLK a b ha hb t x hx).integrable_sq
    calc
      _ ≤ ∫ z, H z ∂stMeasure := integral_mono hi hHI hpoint
      _ = t * A * ∫ y, G y := hint
      _ ≤ t * A * (B * (1 + L) * Real.exp (-(L ^ 2) / (128 * T))) :=
        mul_le_mul_of_nonneg_left (hG K L x hL hLK) (mul_nonneg ht.1 hA.le)
      _ ≤ T * A * (B * (1 + L) * Real.exp (-(L ^ 2) / (128 * T))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hA.le) (by positivity)
      _ = _ := by dsimp only [D]; ring
  have hDC : D ≤ C := by dsimp only [C]; linarith
  have hTC : 128 * T ≤ C := by dsimp only [C]; linarith
  have hexp : Real.exp (-(L ^ 2) / (128 * T)) ≤ Real.exp (-(L ^ 2) / C) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hTC)
  exact hbase.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hDC (by linarith : 0 ≤ 1 + L)) hexp
    (Real.exp_pos _).le (by positivity))

private def mixedProfile (K L : ℝ) : ℕ → ℕ → (ℝ × ℝ) → ℝ → ℝ
  | 0, b, q, y => xiProfile K L b q y
  | a + 1, b, q, y => mixedProfile K L a (b + 2) q y - mixedProfile K L a b q y

private theorem mixedProfile_time (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (a b : ℕ) (t x y : ℝ) (hx : |x| < Real.pi * L / 2 + 1) :
    HasDerivAt (fun u => mixedProfile K L a b (u, x) y)
      (mixedProfile K L (a + 1) b (t, x) y) t := by
  induction a generalizing b with
  | zero => exact hasDerivAt_xiProfile_time K L hL hLK b t x y hx
  | succ a ih => exact (ih (b + 2)).sub (ih b)

private theorem mixedProfile_space (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (a b : ℕ) (t x y : ℝ) (hx : |x| < Real.pi * L / 2 + 1) :
    HasDerivAt (fun u => mixedProfile K L a b (t, u) y)
      (mixedProfile K L a (b + 1) (t, x) y) x := by
  induction a generalizing b with
  | zero => exact hasDerivAt_xiProfile_space K L hL hLK b t x y hx
  | succ a ih =>
    simpa only [mixedProfile, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Pi.sub_def] using
      (ih (b + 2)).sub (ih b)

private theorem mixedProfile_nonpos (K L : ℝ) (a b : ℕ) (t x y : ℝ) (ht : t ≤ 0) :
    mixedProfile K L a b (t, x) y = 0 := by
  induction a generalizing b with
  | zero => exact xiProfile_nonpos K L b t x y ht
  | succ a ih => simp only [mixedProfile, ih, sub_self]

private theorem measurable_mixedProfile (K L : ℝ) (a b : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × ℝ => mixedProfile K L a b p.1 p.2) := by
  induction a generalizing b with
  | zero => exact measurable_xiProfile K L b
  | succ a ih => exact (ih (b + 2)).sub (ih b)

private theorem mixedProfile_bound (K L T : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (hT : 0 < T) (a b : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t x y : ℝ, t ≤ T → |x| ≤ Real.pi * L / 2 + 1 →
      |mixedProfile K L a b (t, x) y| ≤ B := by
  induction a generalizing b with
  | zero => exact xiProfile_bound K L T hL hLK hT b
  | succ a ih =>
    obtain ⟨B₁, hB₁, hb₁⟩ := ih (b + 2)
    obtain ⟨B₂, hB₂, hb₂⟩ := ih b
    refine ⟨B₁ + B₂, add_pos hB₁ hB₂, ?_⟩
    intro t x y ht hx
    exact (abs_sub_le_sum _ _).trans (add_le_add (hb₁ t x y ht hx) (hb₂ t x y ht hx))

private theorem mixedProfile_outside (K L : ℝ) (_hL : 10 ≤ L) (hLK : L ≤ K)
    (a b : ℕ) (t x y : ℝ) (hy : y ∉ Set.Ico (-(Real.pi * K)) (Real.pi * K)) :
    mixedProfile K L a b (t, x) y = 0 := by
  have hs : Set.Ico (-(Real.pi * L)) (Real.pi * L) ⊆
      Set.Ico (-(Real.pi * K)) (Real.pi * K) := by
    apply Set.Ico_subset_Ico <;> nlinarith [Real.pi_pos]
  have hyL : y ∉ Set.Ico (-(Real.pi * L)) (Real.pi * L) := fun h => hy (hs h)
  induction a generalizing b with
  | zero => simp only [mixedProfile, xiProfile, hy, hyL, false_and, ite_false, add_zero, sub_self]
  | succ a ih => simp only [mixedProfile, ih, sub_self]

private def mixedKernel (K L : ℝ) (a b : ℕ) (q z : ℝ × ℝ) : ℝ :=
  if 0 < z.1 then mixedProfile K L a b (q.1 - z.1, q.2) z.2 else 0

private theorem mixedKernel_eq_kappaD (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (t x : ℝ) (hx : |x| ≤ Real.pi * L / 2) :
    mixedKernel K L a b (t, x) = kappaD K L a b t x := by
  rw [kappaD_fixed_domain K L hL hLK a b ha hb t x hx]
  funext z
  by_cases hr : 0 < z.1
  · rw [mixedKernel, ite_eq_left hr, ite_eq_left hr]
    have hh := xiD_eq_profiles K L hL hLK (t - z.1) x z.2 (by linarith)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · exact hh.1.symm
    · exact hh.2.2.1.symm
    · exact hh.2.1.symm
    · exact hh.2.2.2.symm
  · simp only [mixedKernel, ite_eq_right hr]

private theorem measurable_mixedKernel (K L : ℝ) (a b : ℕ) (q : ℝ × ℝ) :
    Measurable (mixedKernel K L a b q) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((measurable_mixedProfile K L a b).comp
      (((measurable_const.sub measurable_fst).prodMk measurable_const).prodMk measurable_snd))
    measurable_const

private theorem mixedKernel_bound_support (K L T : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (hT : 0 < T) (a b : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ q z : ℝ × ℝ, q.1 ≤ T → |q.2| ≤ Real.pi * L / 2 + 1 →
      |mixedKernel K L a b q z| ≤
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Ico (-(Real.pi * K)) (Real.pi * K)).indicator (fun _ => B) z := by
  obtain ⟨B, hB, hb⟩ := mixedProfile_bound K L T hL hLK hT a b
  refine ⟨B, hB, ?_⟩
  intro q z ht hx
  by_cases hz : z ∈ Set.Ioo (0 : ℝ) T ×ˢ Set.Ico (-(Real.pi * K)) (Real.pi * K)
  · rw [Set.indicator_of_mem hz]
    by_cases hr : 0 < z.1
    · rw [mixedKernel, ite_eq_left hr]
      exact hb (q.1 - z.1) q.2 z.2 (by linarith) hx
    · rw [mixedKernel, ite_eq_right hr, abs_zero]
      exact hB.le
  · rw [Set.indicator_of_notMem hz]
    have he : mixedKernel K L a b q z = 0 := by
      by_cases hr : 0 < z.1
      · rw [mixedKernel, ite_eq_left hr]
        by_cases hy : z.2 ∈ Set.Ico (-(Real.pi * K)) (Real.pi * K)
        · have ht' : T ≤ z.1 := le_of_not_gt (fun h => hz ⟨⟨hr, h⟩, hy⟩)
          exact mixedProfile_nonpos K L a b (q.1 - z.1) q.2 z.2 (by linarith)
        · exact mixedProfile_outside K L hL hLK a b _ _ _ hy
      · exact ite_eq_right hr
    rw [he, abs_zero]

private theorem memLp_mixedKernel (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (a b : ℕ) (q : ℝ × ℝ) (hx : |q.2| ≤ Real.pi * L / 2 + 1) :
    MemLp (mixedKernel K L a b q) 2 stMeasure := by
  let T := |q.1| + 1
  let S := Set.Ioo (0 : ℝ) T ×ˢ Set.Ico (-(Real.pi * K)) (Real.pi * K)
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ico
  have ht : q.1 ≤ T := by dsimp only [T]; linarith [le_abs_self q.1]
  obtain ⟨B, hB, hb⟩ := mixedKernel_bound_support K L T hL hLK (by positivity) a b
  have hfin : stMeasure S < ∞ :=
    (Measure.restrict_apply_le _ _).trans_lt
      ((measure_mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ico_subset_Icc_self)).trans_lt
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
  let _ : IsFiniteMeasure (stMeasure.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hfin⟩
  have heq : S.indicator (mixedKernel K L a b q) = mixedKernel K L a b q := by
    apply Set.indicator_eq_self.mpr
    intro z hz
    by_contra hs
    have hh := hb q z ht hx
    rw [Set.indicator_of_notMem hs] at hh
    exact hz (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
  rw [← heq]
  apply (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr
  apply MemLp.of_bound (measurable_mixedKernel K L a b q).aestronglyMeasurable B
  apply Eventually.of_forall
  intro z
  apply (hb q z ht hx).trans
  by_cases hs : z ∈ Set.Ioo (0 : ℝ) T ×ˢ Set.Ico (-(Real.pi * K)) (Real.pi * K)
  · rw [Set.indicator_of_mem hs]
  · rw [Set.indicator_of_notMem hs]
    exact hB.le

private theorem scalar_taylor_bound (l r : ℝ) (f g h : ℝ → ℝ)
    (hf : ∀ u ∈ Set.Icc l r, HasDerivWithinAt f (g u) (Set.Icc l r) u)
    (hg : ∀ u ∈ Set.Icc l r, HasDerivWithinAt g (h u) (Set.Icc l r) u)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ u ∈ Set.Icc l r, |h u| ≤ C)
    (x y : ℝ) (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc l r) :
    |f y - f x - (y - x) * g x| ≤ C * |y - x| ^ 2 := by
  let s := Set.uIcc x y
  have hsub : s ⊆ Set.Icc l r := Set.uIcc_subset_Icc hx hy
  have hx' : x ∈ s := Set.left_mem_uIcc
  have hy' : y ∈ s := Set.right_mem_uIcc
  have hd (u : ℝ) (hu : u ∈ s) : |u - x| ≤ |y - x| := by
    dsimp only [s] at hu
    rcases le_total x y with hh | hh
    · rw [Set.uIcc_of_le hh] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr hh)]
      linarith [hu.2]
    · rw [Set.uIcc_of_ge hh] at hu
      rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr hh)]
      linarith [hu.1]
  have hgdiff (u : ℝ) (hu : u ∈ s) : |g u - g x| ≤ C * |y - x| := by
    have hh := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hg v (hsub hv)).mono hsub)
      (fun v hv => hb v (hsub hv)) hx' hu
    exact hh.trans (mul_le_mul_of_nonneg_left (hd u hu) hC)
  have hder (u : ℝ) (hu : u ∈ s) :
      HasDerivWithinAt (fun v => f v - f x - (v - x) * g x) (g u - g x) s u := by
    simpa only [one_mul, Pi.sub_def, id_eq] using
      ((hf u (hsub hu)).mono hsub).sub_const (f x) |>.sub
      (((hasDerivAt_id u).sub_const x).mul_const (g x)).hasDerivWithinAt
  have hh := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le hder hgdiff hx' hy'
  simpa only [sub_self, zero_mul, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq] using hh

private theorem L2_deriv_of_remainder {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (S : Set Z) (hS : MeasurableSet S) (hμ : μ S < ∞) (l r x : ℝ)
    (hx : x ∈ Set.Icc l r) (F : ℝ → Lp ℝ 2 μ) (G : Lp ℝ 2 μ)
    (f : ℝ → Z → ℝ) (g : Z → ℝ)
    (hf : ∀ u ∈ Set.Icc l r, (F u : Z → ℝ) =ᵐ[μ] f u)
    (hg : (G : Z → ℝ) =ᵐ[μ] g) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ u ∈ Set.Icc l r, ∀ z, |f u z - f x z - (u - x) * g z| ≤
      S.indicator (fun _ => C * |u - x| ^ 2) z) :
    HasDerivWithinAt F G (Set.Icc l r) x := by
  apply HasDerivWithinAt.of_isLittleO
  have hbig : (fun u => F u - F x - (u - x) • G) =O[𝓝[Set.Icc l r] x]
      (fun u => ‖u - x‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound (Real.sqrt (μ.real S) * C)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hpoint : ∀ᵐ z ∂μ, |(F u - F x - (u - x) • G) z| ≤
        S.indicator (fun _ => C * |u - x| ^ 2) z := by
      filter_upwards [Lp.coeFn_sub (F u - F x) ((u - x) • G), Lp.coeFn_sub (F u) (F x),
        Lp.coeFn_smul (u - x) G, hf u hu, hf x hx, hg] with z h₁ h₂ h₃ h₄ h₅ h₆
      simpa only [h₁, h₂, h₃, h₄, h₅, h₆, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hb u hu z
    have hn := norm_L2_le_of_bound μ S hS hμ (C * |u - x| ^ 2) (by positivity)
      (F u - F x - (u - x) • G) hpoint
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg |u - x|), mul_assoc] using hn
  exact hbig.trans_isLittleO ((Asymptotics.isLittleO_pow_sub_sub x (by norm_num : 1 < 2)).mono
    nhdsWithin_le_nhds)

private def mixedLp (K L : ℝ) (a b : ℕ) (q : ℝ × ℝ) : Lp ℝ 2 stMeasure := by
  classical
  exact if h : MemLp (mixedKernel K L a b q) 2 stMeasure then h.toLp _ else 0

private theorem mixedLp_ae (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (a b : ℕ) (q : ℝ × ℝ) (hx : |q.2| ≤ Real.pi * L / 2 + 1) :
    (mixedLp K L a b q : ℝ × ℝ → ℝ) =ᵐ[stMeasure] mixedKernel K L a b q := by
  rw [mixedLp, dite_eq_left (memLp_mixedKernel K L hL hLK a b q hx)]
  exact MemLp.coeFn_toLp _

private theorem mixedKernel_time (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (a b : ℕ) (t x : ℝ) (hx : |x| < Real.pi * L / 2 + 1) (z : ℝ × ℝ) :
    HasDerivAt (fun u => mixedKernel K L a b (u, x) z)
      (mixedKernel K L (a + 1) b (t, x) z) t := by
  by_cases hr : 0 < z.1
  · have hh := (mixedProfile_time K L hL hLK a b (t - z.1) x z.2 hx).comp t
      ((hasDerivAt_id t).sub_const z.1)
    simpa only [mixedKernel, ite_eq_left hr, Function.comp_def, id_eq, mul_one] using hh
  · simpa only [mixedKernel, ite_eq_right hr] using hasDerivAt_const t (0 : ℝ)

private theorem mixedKernel_space (K L : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (a b : ℕ) (t x : ℝ) (hx : |x| < Real.pi * L / 2 + 1) (z : ℝ × ℝ) :
    HasDerivAt (fun u => mixedKernel K L a b (t, u) z)
      (mixedKernel K L a (b + 1) (t, x) z) x := by
  by_cases hr : 0 < z.1
  · simpa only [mixedKernel, ite_eq_left hr] using
      mixedProfile_space K L hL hLK a b (t - z.1) x z.2 hx
  · simpa only [mixedKernel, ite_eq_right hr] using hasDerivAt_const x (0 : ℝ)

private theorem finite_kernel_box (K U : ℝ) :
    stMeasure (Set.Ioo (0 : ℝ) U ×ˢ Set.Ico (-(Real.pi * K)) (Real.pi * K)) < ∞ :=
  (Measure.restrict_apply_le _ _).trans_lt
    ((measure_mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ico_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top)

private theorem mixedLp_time (K L T : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K) (hT : 0 < T)
    (a b : ℕ) (t x : ℝ) (ht : t ∈ Set.Icc 0 T) (hx : |x| ≤ Real.pi * L / 2) :
    HasDerivWithinAt (fun u => mixedLp K L a b (u, x))
      (mixedLp K L (a + 1) b (t, x)) (Set.Icc 0 T) t := by
  let S := Set.Ioo (0 : ℝ) (T + 1) ×ˢ Set.Ico (-(Real.pi * K)) (Real.pi * K)
  obtain ⟨B, hB, hb⟩ := mixedKernel_bound_support K L (T + 1) hL hLK (by positivity) (a + 2) b
  apply L2_deriv_of_remainder stMeasure S (measurableSet_Ioo.prod measurableSet_Ico)
    (finite_kernel_box K (T + 1)) 0 T t ht
    (fun u => mixedLp K L a b (u, x)) (mixedLp K L (a + 1) b (t, x))
    (fun u z => mixedKernel K L a b (u, x) z) (mixedKernel K L (a + 1) b (t, x))
    (fun u _ => mixedLp_ae K L hL hLK a b (u, x) (by linarith))
    (mixedLp_ae K L hL hLK (a + 1) b (t, x) (by linarith)) B hB.le
  intro u hu z
  have hd (v : ℝ) (_hv : v ∈ Set.Icc 0 T) :=
    (mixedKernel_time K L hL hLK a b v x (by linarith) z).hasDerivWithinAt (s := Set.Icc 0 T)
  have hd' (v : ℝ) (_hv : v ∈ Set.Icc 0 T) :=
    (mixedKernel_time K L hL hLK (a + 1) b v x (by linarith) z).hasDerivWithinAt (s := Set.Icc 0 T)
  have hh := scalar_taylor_bound 0 T _ _ _ hd hd'
    (S.indicator (fun _ => B) z) (Set.indicator_nonneg (fun _ _ => hB.le) z)
    (fun v hv => by
      simpa only [Nat.add_assoc, show 1 + 1 = 2 from rfl] using
        hb (v, x) z (by linarith [hv.2]) (by linarith)) t u ht hu
  by_cases hz : z ∈ S
  · simpa only [Set.indicator_of_mem hz] using hh
  · simpa only [Set.indicator_of_notMem hz, zero_mul] using hh

private theorem mixedLp_space (K L T : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K) (hT : 0 < T)
    (a b : ℕ) (t x : ℝ) (ht : t ∈ Set.Icc 0 T) (hx : |x| ≤ Real.pi * L / 2) :
    HasDerivWithinAt (fun u => mixedLp K L a b (t, u))
      (mixedLp K L a (b + 1) (t, x))
      (Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2)) x := by
  let l := -(Real.pi * L / 2)
  let r := Real.pi * L / 2
  have hxi : x ∈ Set.Icc l r := abs_le.mp hx
  have habs (v : ℝ) (hv : v ∈ Set.Icc l r) : |v| ≤ Real.pi * L / 2 := abs_le.mpr hv
  let S := Set.Ioo (0 : ℝ) (T + 1) ×ˢ Set.Ico (-(Real.pi * K)) (Real.pi * K)
  obtain ⟨B, hB, hb⟩ := mixedKernel_bound_support K L (T + 1) hL hLK (by positivity) a (b + 2)
  apply L2_deriv_of_remainder stMeasure S (measurableSet_Ioo.prod measurableSet_Ico)
    (finite_kernel_box K (T + 1)) l r x hxi
    (fun u => mixedLp K L a b (t, u)) (mixedLp K L a (b + 1) (t, x))
    (fun u z => mixedKernel K L a b (t, u) z) (mixedKernel K L a (b + 1) (t, x))
    (fun u hu => mixedLp_ae K L hL hLK a b (t, u) (by linarith [habs u hu]))
    (mixedLp_ae K L hL hLK a (b + 1) (t, x) (by linarith)) B hB.le
  intro u hu z
  have hd (v : ℝ) (hv : v ∈ Set.Icc l r) :=
    (mixedKernel_space K L hL hLK a b t v
      (by linarith [habs v hv]) z).hasDerivWithinAt (s := Set.Icc l r)
  have hd' (v : ℝ) (hv : v ∈ Set.Icc l r) :=
    (mixedKernel_space K L hL hLK a (b + 1) t v
      (by linarith [habs v hv]) z).hasDerivWithinAt (s := Set.Icc l r)
  have hh := scalar_taylor_bound l r _ _ _ hd hd'
    (S.indicator (fun _ => B) z) (Set.indicator_nonneg (fun _ _ => hB.le) z)
    (fun v hv => by
      simpa only [Nat.add_assoc, show 1 + 1 = 2 from rfl] using
        hb (t, v) z (by linarith [ht.2]) (by linarith [habs v hv])) x u hxi hu
  by_cases hz : z ∈ S
  · simpa only [Set.indicator_of_mem hz] using hh
  · simpa only [Set.indicator_of_notMem hz, zero_mul] using hh

private theorem mixedLp_norm_bound (K L T : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (hT : 0 < T) (a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Set.Icc 0 T ×ˢ
      Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2), ‖mixedLp K L a b q‖ ≤ C := by
  let S := Set.Ioo (0 : ℝ) (T + 1) ×ˢ Set.Ico (-(Real.pi * K)) (Real.pi * K)
  obtain ⟨B, hB, hb⟩ := mixedKernel_bound_support K L (T + 1) hL hLK (by positivity) a b
  refine ⟨Real.sqrt (stMeasure.real S) * B, by positivity, ?_⟩
  intro q hq
  have hx : |q.2| ≤ Real.pi * L / 2 + 1 := by have hh := abs_le.mpr hq.2; linarith
  apply norm_L2_le_of_bound stMeasure S (measurableSet_Ioo.prod measurableSet_Ico)
    (finite_kernel_box K (T + 1)) B hB.le
  filter_upwards [mixedLp_ae K L hL hLK a b q hx] with z hz
  rw [hz]
  exact hb q z (by linarith [hq.1.2]) hx

private theorem mixedLp_lipschitz (K L T : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K)
    (hT : 0 < T) (a b : ℕ) :
    ∃ C : ℝ≥0, LipschitzOnWith C (mixedLp K L a b)
      (Set.Icc 0 T ×ˢ Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2)) := by
  obtain ⟨Cₜ, hCₜ, hbₜ⟩ := mixedLp_norm_bound K L T hL hLK hT (a + 1) b
  obtain ⟨Cₓ, hCₓ, hbₓ⟩ := mixedLp_norm_bound K L T hL hLK hT a (b + 1)
  refine ⟨Real.toNNReal (Cₜ + Cₓ), ?_⟩
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro p hp q hq
  rw [Real.coe_toNNReal _ (add_nonneg hCₜ hCₓ)]
  have hxt : |p.2| ≤ Real.pi * L / 2 := abs_le.mpr hp.2
  have hxs : |q.2| ≤ Real.pi * L / 2 := abs_le.mpr hq.2
  have htbound : ‖mixedLp K L a b p - mixedLp K L a b (q.1, p.2)‖ ≤ Cₜ * |p.1 - q.1| := by
    have hh := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => mixedLp_time K L T hL hLK hT a b u p.2 hu hxt)
      (fun u hu => hbₜ (u, p.2) ⟨hu, hp.2⟩) hq.1 hp.1
    exact hh
  have hxbound : ‖mixedLp K L a b (q.1, p.2) - mixedLp K L a b q‖ ≤ Cₓ * |p.2 - q.2| := by
    have hh := (convex_Icc (-(Real.pi * L / 2)) (Real.pi * L / 2))
      |>.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => mixedLp_space K L T hL hLK hT a b q.1 u hq.1 (abs_le.mpr hu))
      (fun u hu => hbₓ (q.1, u) ⟨hq.1, hu⟩) hq.2 hp.2
    exact hh
  have hnₜ : |p.1 - q.1| ≤ ‖p - q‖ := by
    simpa only [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (p - q)
  have hnₓ : |p.2 - q.2| ≤ ‖p - q‖ := by
    simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (p - q)
  calc
    _ ≤ ‖mixedLp K L a b p - mixedLp K L a b (q.1, p.2)‖ +
        ‖mixedLp K L a b (q.1, p.2) - mixedLp K L a b q‖ := by
      simpa only [dist_eq_norm] using
        dist_triangle (mixedLp K L a b p) (mixedLp K L a b (q.1, p.2)) (mixedLp K L a b q)
    _ ≤ Cₜ * |p.1 - q.1| + Cₓ * |p.2 - q.2| := add_le_add htbound hxbound
    _ ≤ (Cₜ + Cₓ) * ‖p - q‖ := by
      nlinarith [mul_nonneg hCₜ (sub_nonneg.mpr hnₜ),
        mul_nonneg hCₓ (sub_nonneg.mpr hnₓ)]

/-- Lemma S6.8(a),(b): on `Q_L = [0, T] × [-πL/2, πL/2]`, `κ` satisfies the hypotheses of
Lemma S3.10, with derivatives the differentiated kernels. -/
theorem kappaD_hyps (K L T : ℝ) (hL : 10 ≤ L) (hLK : L ≤ K) (hT : 0 < T) :
    let κ : ℕ → ℕ → ℝ × ℝ → Lp ℝ 2 stMeasure := fun a b q ↦
      @dite _ (MemLp (kappaD K L a b q.1 q.2) 2 stMeasure) (Classical.propDecidable _)
        (fun h ↦ h.toLp _) (fun _ ↦ 0)
    (∀ q ∈ Set.Icc 0 T ×ˢ Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2),
      HasDerivWithinAt (fun t ↦ κ 0 0 (t, q.2)) (κ 1 0 q) (Set.Icc 0 T) q.1 ∧
      HasDerivWithinAt (fun x ↦ κ 0 0 (q.1, x)) (κ 0 1 q)
        (Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2)) q.2 ∧
      HasDerivWithinAt (fun x ↦ κ 1 0 (q.1, x)) (κ 1 1 q)
        (Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2)) q.2) ∧
    ∃ C : ℝ≥0, ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → LipschitzOnWith C (κ a b)
      (Set.Icc 0 T ×ˢ Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2)) := by
  classical
  let κ : ℕ → ℕ → ℝ × ℝ → Lp ℝ 2 stMeasure := fun a b q =>
    if h : MemLp (kappaD K L a b q.1 q.2) 2 stMeasure then h.toLp _ else 0
  change (∀ q ∈ Set.Icc 0 T ×ˢ Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2),
    HasDerivWithinAt (fun t => κ 0 0 (t, q.2)) (κ 1 0 q) (Set.Icc 0 T) q.1 ∧
    HasDerivWithinAt (fun x => κ 0 0 (q.1, x)) (κ 0 1 q)
      (Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2)) q.2 ∧
    HasDerivWithinAt (fun x => κ 1 0 (q.1, x)) (κ 1 1 q)
      (Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2)) q.2) ∧
    ∃ C : ℝ≥0, ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → LipschitzOnWith C (κ a b)
      (Set.Icc 0 T ×ˢ Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2))
  have heq (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (q : ℝ × ℝ)
      (hx : |q.2| ≤ Real.pi * L / 2) : κ a b q = mixedLp K L a b q := by
    rcases q with ⟨t, x⟩
    dsimp only [κ, mixedLp]
    rw [mixedKernel_eq_kappaD K L hL hLK a b ha hb t x hx]
  constructor
  · intro q hq
    have hx : |q.2| ≤ Real.pi * L / 2 := abs_le.mpr hq.2
    refine ⟨?_, ?_, ?_⟩
    · rw [heq 1 0 le_rfl (by norm_num) q hx]
      exact (mixedLp_time K L T hL hLK hT 0 0 q.1 q.2 hq.1 hx).congr_of_mem
        (fun u _ => heq 0 0 (by norm_num) (by norm_num) (u, q.2) hx) hq.1
    · rw [heq 0 1 (by norm_num) le_rfl q hx]
      exact (mixedLp_space K L T hL hLK hT 0 0 q.1 q.2 hq.1 hx).congr_of_mem
        (fun u hu => heq 0 0 (by norm_num) (by norm_num) (q.1, u) (abs_le.mpr hu)) hq.2
    · rw [heq 1 1 le_rfl le_rfl q hx]
      exact (mixedLp_space K L T hL hLK hT 1 0 q.1 q.2 hq.1 hx).congr_of_mem
        (fun u hu => heq 1 0 le_rfl (by norm_num) (q.1, u) (abs_le.mpr hu)) hq.2
  · obtain ⟨C₀₀, h₀₀⟩ := mixedLp_lipschitz K L T hL hLK hT 0 0
    obtain ⟨C₀₁, h₀₁⟩ := mixedLp_lipschitz K L T hL hLK hT 0 1
    obtain ⟨C₁₀, h₁₀⟩ := mixedLp_lipschitz K L T hL hLK hT 1 0
    obtain ⟨C₁₁, h₁₁⟩ := mixedLp_lipschitz K L T hL hLK hT 1 1
    let C := max (max C₀₀ C₀₁) (max C₁₀ C₁₁)
    have htransfer (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (D : ℝ≥0)
        (h : LipschitzOnWith D (mixedLp K L a b)
          (Set.Icc 0 T ×ˢ Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2))) :
        LipschitzOnWith D (κ a b)
          (Set.Icc 0 T ×ˢ Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2)) := by
      intro p hp q hq
      rw [heq a b ha hb p (abs_le.mpr hp.2), heq a b ha hb q (abs_le.mpr hq.2)]
      exact h hp hq
    refine ⟨C, ?_⟩
    intro a b ha hb
    apply htransfer a b ha hb
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · exact h₀₀.weaken ((le_max_left C₀₀ C₀₁).trans (le_max_left _ _))
    · exact h₀₁.weaken ((le_max_right C₀₀ C₀₁).trans (le_max_left _ _))
    · exact h₁₀.weaken ((le_max_left C₁₀ C₁₁).trans (le_max_right _ _))
    · exact h₁₁.weaken ((le_max_right C₁₀ C₁₁).trans (le_max_right _ _))

private theorem norm_le_sobolev_L1 (a b : ℝ) (hab : 1 ≤ b - a) (f f' : ℝ → ℂ)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hf' : ContinuousOn f' (Set.Icc a b)) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    ‖f x‖ ≤ (∫ y in a..b, ‖f y‖) + ∫ y in a..b, ‖f' y‖ := by
  have hab' : a < b := by linarith
  have hc : ContinuousOn f (Set.Icc a b) := fun y hy => (hf y hy).continuousWithinAt
  have hi : IntervalIntegrable (fun y => ‖f y‖) volume a b :=
    hc.norm.intervalIntegrable_of_Icc hab'.le
  have hi' : IntervalIntegrable (fun y => ‖f' y‖) volume a b :=
    hf'.norm.intervalIntegrable_of_Icc hab'.le
  have hp (y : ℝ) (hy : y ∈ Set.Icc a b) :
      ‖f x‖ ≤ ‖f y‖ + ∫ z in a..b, ‖f' z‖ := by
    have hh : ‖f x‖ ≤ ‖f x - f y‖ + ‖f y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f x - f y) (f y)
    linarith [sobolev_norm_sub_le a b hab' f f' hf hf' x y hx hy]
  have hh := intervalIntegral.integral_mono_on hab'.le intervalIntegrable_const
    (hi.add intervalIntegrable_const) hp
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const] at hh
  simp only [smul_eq_mul] at hh
  have hn := intervalIntegral.integral_nonneg (μ := volume) hab'.le (fun y _ => norm_nonneg (f y))
  have hp' := mul_nonneg (sub_nonneg.mpr hab) hn
  nlinarith

private theorem rectangle_sobolev_L1 (l r : ℝ) (hlr : 1 ≤ r - l)
    (F₀ F₁ F₂ F₃ : ℝ × ℝ → ℂ) (hc₀ : Continuous F₀) (hc₁ : Continuous F₁)
    (hc₂ : Continuous F₂) (hc₃ : Continuous F₃)
    (hd : ∀ q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r,
      HasDerivWithinAt (fun t => F₀ (t, q.2)) (F₁ q) (Set.Icc 0 4) q.1 ∧
      HasDerivWithinAt (fun x => F₀ (q.1, x)) (F₂ q) (Set.Icc l r) q.2 ∧
      HasDerivWithinAt (fun x => F₁ (q.1, x)) (F₃ q) (Set.Icc l r) q.2)
    (q : ℝ × ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r) :
    ‖F₀ q‖ ≤ (∫ t in (0 : ℝ)..4, ∫ x in l..r, ‖F₀ (t, x)‖) +
      (∫ t in (0 : ℝ)..4, ∫ x in l..r, ‖F₁ (t, x)‖) +
      (∫ t in (0 : ℝ)..4, ∫ x in l..r, ‖F₂ (t, x)‖) +
      (∫ t in (0 : ℝ)..4, ∫ x in l..r, ‖F₃ (t, x)‖) := by
  have htime := norm_le_sobolev_L1 0 4 (by norm_num) (fun t => F₀ (t, q.2))
    (fun t => F₁ (t, q.2)) (fun t ht => (hd (t, q.2) ⟨ht, hq.2⟩).1)
    ((hc₁.comp (by fun_prop)).continuousOn) q.1 hq.1
  have hs₀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 4) :=
    norm_le_sobolev_L1 l r hlr (fun x => F₀ (t, x)) (fun x => F₂ (t, x))
      (fun x hx => (hd (t, x) ⟨ht, hx⟩).2.1) ((hc₂.comp (by fun_prop)).continuousOn) q.2 hq.2
  have hs₁ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 4) :=
    norm_le_sobolev_L1 l r hlr (fun x => F₁ (t, x)) (fun x => F₃ (t, x))
      (fun x hx => (hd (t, x) ⟨ht, hx⟩).2.2) ((hc₃.comp (by fun_prop)).continuousOn) q.2 hq.2
  have hi (F : ℝ × ℝ → ℂ) (hc : Continuous F) :
      IntervalIntegrable (fun t => ∫ x in l..r, ‖F (t, x)‖) volume 0 4 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hc.norm l r).intervalIntegrable _ _
  have h₀ := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 4)
    ((hc₀.comp (by fun_prop)).norm.intervalIntegrable 0 4)
    ((hi F₀ hc₀).add (hi F₂ hc₂)) hs₀
  have h₁ := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 4)
    ((hc₁.comp (by fun_prop)).norm.intervalIntegrable 0 4)
    ((hi F₁ hc₁).add (hi F₃ hc₃)) hs₁
  rw [intervalIntegral.integral_add (hi F₀ hc₀) (hi F₂ hc₂)] at h₀
  rw [intervalIntegral.integral_add (hi F₁ hc₁) (hi F₃ hc₃)] at h₁
  simp only [Function.comp_def, Prod.mk.eta] at h₀ h₁ htime
  linarith

private theorem ofReal_rectangle_norm (l r : ℝ) (hlr : l ≤ r)
    (F : ℝ × ℝ → ℂ) (hc : Continuous F) :
    ENNReal.ofReal (∫ t in (0 : ℝ)..4, ∫ x in l..r, ‖F (t, x)‖) =
      ∫⁻ q, ‖F q‖ₑ ∂(volume.restrict (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r)) := by
  have hinner (t : ℝ) : ENNReal.ofReal (∫ x in l..r, ‖F (t, x)‖) =
      ∫⁻ x, ‖F (t, x)‖ₑ ∂(volume.restrict (Set.Icc l r)) := by
    rw [intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc]
    exact ofReal_integral_norm_eq_lintegral_enorm
      ((hc.comp (by fun_prop)).integrableOn_Icc)
  have hi : IntegrableOn (fun t => ∫ x in l..r, ‖F (t, x)‖) (Set.Icc (0 : ℝ) 4) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hc.norm l r).integrableOn_Icc
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun t =>
        intervalIntegral.integral_nonneg hlr (fun x _ => norm_nonneg _))]
  simp_rw [hinner]
  change _ = ∫⁻ q, ‖F q‖ₑ ∂((volume.prod volume).restrict
    (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r))
  rw [← Measure.prod_restrict]
  exact lintegral_lintegral hc.measurable.enorm.aemeasurable

private theorem stochastic_rectangle_sobolev {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (l r : ℝ) (hlr : 1 ≤ r - l)
    (Y : Fin 4 → Ω → ℝ × ℝ → ℂ)
    (hc : ∀ k ω, Continuous (Y k ω)) (hm : ∀ k q, Measurable (fun ω => Y k ω q))
    (hd : ∀ᵐ ω ∂P, ∀ q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r,
      HasDerivWithinAt (fun t => Y 0 ω (t, q.2)) (Y 1 ω q) (Set.Icc 0 4) q.1 ∧
      HasDerivWithinAt (fun x => Y 0 ω (q.1, x)) (Y 2 ω q) (Set.Icc l r) q.2 ∧
      HasDerivWithinAt (fun x => Y 1 ω (q.1, x)) (Y 3 ω q) (Set.Icc l r) q.2)
    (m : ℝ) (hm0 : 0 ≤ m)
    (hb : ∀ k q, q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r →
      (∫⁻ ω, ‖Y k ω q‖ₑ ∂P) ≤ ENNReal.ofReal m) :
    (∫⁻ ω, ⨆ q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r, ‖Y 0 ω q‖ₑ ∂P) ≤
      ENNReal.ofReal (16 * (r - l) * m) := by
  let Q := Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r
  let ν := volume.restrict Q
  have hQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  let J (k : Fin 4) (ω : Ω) := ∫⁻ q, ‖Y k ω q‖ₑ ∂ν
  have hj (k : Fin 4) : Measurable (fun p : (ℝ × ℝ) × Ω => ‖Y k p.2 p.1‖ₑ) :=
    (measurable_uncurry_of_continuous_of_measurable (hc k) (hm k)).enorm
  have hJ (k : Fin 4) : Measurable (J k) := (hj k).lintegral_prod_left'
  have hsup : ∀ᵐ ω ∂P, (⨆ q ∈ Q, ‖Y 0 ω q‖ₑ) ≤ ∑ k : Fin 4, J k ω := by
    filter_upwards [hd] with ω hω
    apply iSup_le
    intro q
    apply iSup_le
    intro hq
    have hh := rectangle_sobolev_L1 l r hlr (Y 0 ω) (Y 1 ω) (Y 2 ω) (Y 3 ω)
      (hc 0 ω) (hc 1 ω) (hc 2 ω) (hc 3 ω) hω q hq
    let I (k : Fin 4) := ∫ t in (0 : ℝ)..4, ∫ x in l..r, ‖Y k ω (t, x)‖
    have hI (k : Fin 4) : 0 ≤ I k := intervalIntegral.integral_nonneg (by norm_num)
      (fun t _ => intervalIntegral.integral_nonneg (by linarith) (fun x _ => norm_nonneg _))
    have hreal : ‖Y 0 ω q‖ ≤ ∑ k : Fin 4, I k := by
      simpa only [Fin.sum_univ_four] using hh
    rw [← ofReal_norm]
    apply (ENNReal.ofReal_le_ofReal hreal).trans_eq
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hI k)]
    apply Finset.sum_congr rfl
    intro k _
    exact ofReal_rectangle_norm l r (by linarith) (Y k ω) (hc k ω)
  have hmean (k : Fin 4) : (∫⁻ ω, J k ω ∂P) ≤ ν Set.univ * ENNReal.ofReal m := by
    rw [show (∫⁻ ω, J k ω ∂P) = ∫⁻ q, ∫⁻ ω, ‖Y k ω q‖ₑ ∂P ∂ν from
      lintegral_lintegral_swap ((hj k).comp measurable_swap).aemeasurable]
    calc
      _ ≤ ∫⁻ _q, ENNReal.ofReal m ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hQ] with q hq
        exact hb k q hq
      _ = _ := by rw [lintegral_const, mul_comm]
  have hv : ν Set.univ = ENNReal.ofReal (4 * (r - l)) := by
    rw [Measure.restrict_apply_univ]
    change (volume.prod volume) (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r) = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  calc
    _ ≤ ∫⁻ ω, ∑ k : Fin 4, J k ω ∂P := lintegral_mono_ae hsup
    _ = ∑ k : Fin 4, ∫⁻ ω, J k ω ∂P := lintegral_finsetSum Finset.univ (fun k _ => hJ k)
    _ ≤ ∑ _k : Fin 4, ν Set.univ * ENNReal.ofReal m := Finset.sum_le_sum (fun k _ => hmean k)
    _ = _ := by
      rw [hv, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (r - l))]
      simp only [Fin.sum_univ_four]
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 4 * (r - l) * m) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

private theorem integral_norm_sq_rnoise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (h : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) :
    (∫ ω, ‖rnoise W h ω‖ ^ 2 ∂P) = 2 * ∫ z, h z ^ 2 ∂stMeasure := by
  have hc := (hW.integral_rnoise_mul h h hh hh).1
  have he : (fun ω => rnoise W h ω * starRingEnd ℂ (rnoise W h ω)) =
      fun ω => ((‖rnoise W h ω‖ ^ 2 : ℝ) : ℂ) := by
    funext ω
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' (rnoise W h ω)
  rw [he, integral_complex_ofReal] at hc
  simp only [← sq] at hc
  exact_mod_cast hc

private theorem noise_first_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (h : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) (Y : Ω → ℂ)
    (hY : Y =ᵐ[P] fun ω => (Real.sqrt 2 : ℂ) * rnoise W h ω)
    (H ε : ℝ) (_hH : 0 ≤ H) (hε : 0 < ε)
    (hb : (∫ z, h z ^ 2 ∂stMeasure) ≤ H) :
    (∫⁻ ω, ‖Y ω‖ₑ ∂P) ≤ ENNReal.ofReal (4 * H / ε + ε) := by
  let _ := hW.isProbabilityMeasure
  have hn : MemLp (rnoise W h) 2 P := by
    apply memLp_re_im_iff.mp
    exact ⟨(hW.isGaussianProcess.hasGaussianLaw_eval (false, ⟨h, hh⟩)).memLp (by norm_num),
      (hW.isGaussianProcess.hasGaussianLaw_eval (true, ⟨h, hh⟩)).memLp (by norm_num)⟩
  have hm : MemLp Y 2 P := (memLp_congr_ae hY).mpr (hn.const_mul (Real.sqrt 2 : ℂ))
  have hI : Integrable Y P := hm.integrable (by norm_num)
  have he : (∫ ω, ‖Y ω‖ ^ 2 ∂P) = 4 * ∫ z, h z ^ 2 ∂stMeasure := by
    calc
      _ = ∫ ω, 2 * ‖rnoise W h ω‖ ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [hY] with ω hω
        rw [hω, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ = _ := by rw [integral_const_mul, integral_norm_sq_rnoise hW h hh]; ring
  have hquad := hm.integrable_norm_pow (p := 2) (by norm_num)
  have hp (ω : Ω) : ‖Y ω‖ ≤ ‖Y ω‖ ^ 2 / ε + ε := by
    have heq : ‖Y ω‖ ^ 2 / ε + ε = (‖Y ω‖ ^ 2 + ε ^ 2) / ε := by
      field_simp
    rw [heq]
    apply (le_div_iff₀ hε).mpr
    nlinarith [sq_nonneg (‖Y ω‖ - ε), mul_nonneg (norm_nonneg (Y ω)) hε.le]
  have hmean := integral_mono hI.norm ((hquad.div_const ε).add (integrable_const ε)) hp
  have hadd := integral_add (hquad.div_const ε) (integrable_const ε)
  simp only [Pi.add_def] at hmean hadd
  rw [hadd, integral_div, integral_const, probReal_univ, one_smul, he] at hmean
  rw [← ofReal_integral_norm_eq_lintegral_enorm hI]
  exact ENNReal.ofReal_le_ofReal (hmean.trans (by gcongr))

private theorem rnoise_congr {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (h g : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure)
    (he : h =ᵐ[stMeasure] g) : rnoise W h =ᵐ[P] rnoise W g := by
  filter_upwards [hW.congr_ae false h g hh hg he, hW.congr_ae true h g hh hg he] with ω h₀ h₁
  apply Complex.ext <;> assumption

private theorem ae_equal_on_box {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (l r : ℝ) (Y Z : Ω → ℝ × ℝ → ℂ)
    (hcY : ∀ ω, ContinuousOn (Y ω) (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r))
    (hcZ : ∀ ω, ContinuousOn (Z ω) (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r))
    (he : ∀ q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r, (fun ω => Y ω q) =ᵐ[P] fun ω => Z ω q) :
    ∀ᵐ ω ∂P, Set.EqOn (Y ω) (Z ω) (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D, hDQ, hD, hQD⟩ := hcomp.exists_countable_dense_subset
  have h := (ae_ball_iff hD).mpr (fun q hq => he q (hDQ hq))
  filter_upwards [h] with ω hω
  exact Set.EqOn.of_subset_closure hω (hcY ω) (hcZ ω) hDQ hQD

private def boxClamp (l r : ℝ) (hlr : l ≤ r) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((Set.projIcc (0 : ℝ) 4 (by norm_num) q.1 : ℝ), (Set.projIcc l r hlr q.2 : ℝ))

private theorem boxClamp_mem (l r : ℝ) (hlr : l ≤ r) (q : ℝ × ℝ) :
    boxClamp l r hlr q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r :=
  ⟨(Set.projIcc (0 : ℝ) 4 (by norm_num) q.1).2, (Set.projIcc l r hlr q.2).2⟩

private theorem boxClamp_eq (l r : ℝ) (hlr : l ≤ r) (q : ℝ × ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r) : boxClamp l r hlr q = q := by
  simp only [boxClamp, Set.projIcc_of_mem _ hq.1, Set.projIcc_of_mem _ hq.2, Prod.mk.eta]

private theorem continuous_boxClamp (l r : ℝ) (hlr : l ≤ r) : Continuous (boxClamp l r hlr) :=
  (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))

private theorem stochastic_rectangle_sobolev_on {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (l r : ℝ) (hlr : 1 ≤ r - l)
    (Y : Fin 4 → Ω → ℝ × ℝ → ℂ)
    (hc : ∀ k ω, ContinuousOn (Y k ω) (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r))
    (hm : ∀ k q, Measurable (fun ω => Y k ω q))
    (hd : ∀ᵐ ω ∂P, ∀ q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r,
      HasDerivWithinAt (fun t => Y 0 ω (t, q.2)) (Y 1 ω q) (Set.Icc 0 4) q.1 ∧
      HasDerivWithinAt (fun x => Y 0 ω (q.1, x)) (Y 2 ω q) (Set.Icc l r) q.2 ∧
      HasDerivWithinAt (fun x => Y 1 ω (q.1, x)) (Y 3 ω q) (Set.Icc l r) q.2)
    (m : ℝ) (hm0 : 0 ≤ m)
    (hb : ∀ k q, q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r →
      (∫⁻ ω, ‖Y k ω q‖ₑ ∂P) ≤ ENNReal.ofReal m) :
    (∫⁻ ω, ⨆ q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r, ‖Y 0 ω q‖ₑ ∂P) ≤
      ENNReal.ofReal (16 * (r - l) * m) := by
  have hlr' : l ≤ r := by linarith
  let Z (k : Fin 4) (ω : Ω) (q : ℝ × ℝ) := Y k ω (boxClamp l r hlr' q)
  have he (k : Fin 4) (ω : Ω) (q : ℝ × ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r) :
      Z k ω q = Y k ω q := by dsimp only [Z]; rw [boxClamp_eq l r hlr' q hq]
  have hcont (k : Fin 4) (ω : Ω) : Continuous (Z k ω) :=
    (hc k ω).comp_continuous (continuous_boxClamp l r hlr') (boxClamp_mem l r hlr')
  have hmeas (k : Fin 4) (q : ℝ × ℝ) : Measurable (fun ω => Z k ω q) := hm k _
  have hder : ∀ᵐ ω ∂P, ∀ q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r,
      HasDerivWithinAt (fun t => Z 0 ω (t, q.2)) (Z 1 ω q) (Set.Icc 0 4) q.1 ∧
      HasDerivWithinAt (fun x => Z 0 ω (q.1, x)) (Z 2 ω q) (Set.Icc l r) q.2 ∧
      HasDerivWithinAt (fun x => Z 1 ω (q.1, x)) (Z 3 ω q) (Set.Icc l r) q.2 := by
    filter_upwards [hd] with ω hω
    intro q hq
    rw [he 1 ω q hq, he 2 ω q hq, he 3 ω q hq]
    exact ⟨(hω q hq).1.congr_of_mem (fun t ht => he 0 ω (t, q.2) ⟨ht, hq.2⟩) hq.1,
      (hω q hq).2.1.congr_of_mem (fun x hx => he 0 ω (q.1, x) ⟨hq.1, hx⟩) hq.2,
      (hω q hq).2.2.congr_of_mem (fun x hx => he 1 ω (q.1, x) ⟨hq.1, hx⟩) hq.2⟩
  have hh := stochastic_rectangle_sobolev P l r hlr Z hcont hmeas hder m hm0
    (fun k q hq => by simpa only [he k _ q hq] using hb k q hq)
  convert hh using 1
  apply lintegral_congr
  intro ω
  apply iSup_congr
  intro q
  apply iSup_congr
  intro hq
  rw [he 0 ω q hq]

/-- The interior noise decay in the proof of Lemma 3.14 (tex L1162–1171), uniformly in
`K ≥ L ≥ 10`, with universal constants. -/
theorem interior_noise_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ), IsIsonormalPair P W → ∀ K L : ℝ, 10 ≤ L → L ≤ K →
      ∫⁻ ω, ⨆ q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc (-(Real.pi * L / 2)) (Real.pi * L / 2),
          ‖linearObject K W ω q - linearObject L W ω q‖ₑ ∂P ≤
        ENNReal.ofReal (C * (1 + L) ^ C * Real.exp (-c * L ^ 2)) := by
  classical
  obtain ⟨A, hA, hbound⟩ := integral_kappaD_sq_le 4 (by norm_num)
  let C := 16 * Real.pi * (4 * A + 1) + 3
  let c := (2 * A)⁻¹
  have hC : 0 < C := by dsimp only [C]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨C, c, hC, hc, ?_⟩
  intro Ω _ P W hW K L hL hLK
  let _ := hW.isProbabilityMeasure
  let l := -(Real.pi * L / 2)
  let r := Real.pi * L / 2
  have hLpos : 0 < L := by linarith
  have hKpos : 0 < K := lt_of_lt_of_le hLpos hLK
  have hlr : 1 ≤ r - l := by
    dsimp only [r, l]
    nlinarith [Real.pi_gt_three]
  let κ : ℕ → ℕ → ℝ × ℝ → Lp ℝ 2 stMeasure := fun a b q =>
    if h : MemLp (kappaD K L a b q.1 q.2) 2 stMeasure then h.toLp _ else 0
  have hp := kappaD_hyps K L 4 hL hLK (by norm_num)
  obtain ⟨N, hN⟩ := hp.2
  obtain ⟨Y₀, Y₁, Y₂, Y₃, hm, hcont, hnoise, hder⟩ :=
    hW.exists_differentiable_version 0 4 l r (by norm_num) (by linarith)
      (κ 0 0) (κ 1 0) (κ 0 1) (κ 1 1)
      (fun q hq => (hp.1 q hq).1) (fun q hq => (hp.1 q hq).2.1)
      (fun q hq => (hp.1 q hq).2.2)
      ⟨N, hN 0 0 (by norm_num) (by norm_num), hN 1 0 (by norm_num) (by norm_num),
        hN 0 1 (by norm_num) (by norm_num), hN 1 1 (by norm_num) (by norm_num)⟩
  let Y : Fin 4 → Ω → ℝ × ℝ → ℂ := ![Y₀, Y₁, Y₂, Y₃]
  have hYm (k : Fin 4) (q : ℝ × ℝ) : Measurable (fun ω => Y k ω q) := by
    fin_cases k
    · exact (hm q).1
    · exact (hm q).2.1
    · exact (hm q).2.2.1
    · exact (hm q).2.2.2
  have hYc (k : Fin 4) (ω : Ω) : ContinuousOn (Y k ω)
      (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r) := by
    fin_cases k
    · exact (hcont ω).1
    · exact (hcont ω).2.1
    · exact (hcont ω).2.2.1
    · exact (hcont ω).2.2.2
  have hrep (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (q : ℝ × ℝ)
      (hq : q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r) :
      (κ a b q : ℝ × ℝ → ℝ) =ᵐ[stMeasure] kappaD K L a b q.1 q.2 := by
    have hh := memLp_kappaD K L hL hLK a b ha hb q.1 q.2 (abs_le.mpr hq.2)
    dsimp only [κ]
    rw [dite_eq_left hh]
    exact hh.coeFn_toLp
  let ε := Real.exp (-L ^ 2 / (2 * A))
  let H := A * (1 + L) * Real.exp (-L ^ 2 / A)
  let m := (4 * A * (1 + L) + 1) * ε
  have hε : 0 < ε := Real.exp_pos _
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hm0 : 0 ≤ m := by dsimp only [m]; positivity
  have hεsq : Real.exp (-L ^ 2 / A) = ε ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hscale : 4 * H / ε + ε = m := by
    dsimp only [H, m]
    rw [hεsq]
    field_simp
  have hmoment (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (F : Ω → ℂ)
      (q : ℝ × ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r)
      (hF : F =ᵐ[P] fun ω => (Real.sqrt 2 : ℂ) * rnoise W (κ a b q) ω) :
      (∫⁻ ω, ‖F ω‖ₑ ∂P) ≤ ENNReal.ofReal m := by
    have hi : (∫ z, (κ a b q : ℝ × ℝ → ℝ) z ^ 2 ∂stMeasure) ≤ H := by
      calc
        _ = ∫ z, kappaD K L a b q.1 q.2 z ^ 2 ∂stMeasure := by
          apply integral_congr_ae
          filter_upwards [hrep a b ha hb q hq] with z hz
          rw [hz]
        _ ≤ H := hbound K L hL hLK a b ha hb q.1 q.2 hq.1 (abs_le.mpr hq.2)
    simpa only [hscale] using
      noise_first_moment hW _ (Lp.memLp _) F hF H ε hH hε hi
  have hmean (k : Fin 4) (q : ℝ × ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r) :
      (∫⁻ ω, ‖Y k ω q‖ₑ ∂P) ≤ ENNReal.ofReal m := by
    fin_cases k
    · exact hmoment 0 0 (by norm_num) (by norm_num) _ q hq (hnoise q hq).1
    · exact hmoment 1 0 (by norm_num) (by norm_num) _ q hq (hnoise q hq).2.1
    · exact hmoment 0 1 (by norm_num) (by norm_num) _ q hq (hnoise q hq).2.2.1
    · exact hmoment 1 1 (by norm_num) (by norm_num) _ q hq (hnoise q hq).2.2.2
  have hsup := stochastic_rectangle_sobolev_on P l r hlr Y hYc hYm hder m hm0 hmean
  have heq : ∀ᵐ ω ∂P, Set.EqOn (Y₀ ω)
      (fun q => linearObject K W ω q - linearObject L W ω q)
      (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r) := by
    apply ae_equal_on_box P l r Y₀ _ (fun ω => (hcont ω).1)
      (fun ω => ((linearObject K W ω).continuous.sub
        (linearObject L W ω).continuous).continuousOn)
    intro q hq
    have hκ := memLp_kappaD K L hL hLK 0 0 (by norm_num) (by norm_num)
      q.1 q.2 (abs_le.mpr hq.2)
    have hr := rnoise_congr hW _ _ (Lp.memLp (κ 0 0 q)) hκ
      (hrep 0 0 (by norm_num) (by norm_num) q hq)
    have hs := hW.linearObject_sub_ae_eq K L hKpos hLpos q
    have hz := kappaD_zero_zero K L q.1 q.2 hKpos hLpos
    rw [max_eq_left hq.1.1] at hs
    filter_upwards [(hnoise q hq).1, hr, hs] with ω h₀ h₁ h₂
    rw [h₀, h₁, hz]
    exact h₂.symm
  have hsame : (∫⁻ ω, ⨆ q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r,
      ‖linearObject K W ω q - linearObject L W ω q‖ₑ ∂P) =
      ∫⁻ ω, ⨆ q ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc l r, ‖Y₀ ω q‖ₑ ∂P := by
    apply lintegral_congr_ae
    filter_upwards [heq] with ω hω
    apply iSup_congr
    intro q
    apply iSup_congr
    intro hq
    rw [hω hq]
  rw [hsame]
  apply hsup.trans
  apply ENNReal.ofReal_le_ofReal
  have hC2 : (2 : ℝ) ≤ C := by
    have : 0 < 16 * Real.pi * (4 * A + 1) := by positivity
    dsimp only [C]
    linarith
  have hpow : (1 + L) ^ (2 : ℝ) ≤ (1 + L) ^ C :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hC2
  rw [Real.rpow_two] at hpow
  have hpoly : 16 * (r - l) * (4 * A * (1 + L) + 1) ≤ C * (1 + L) ^ C := by
    have h₁ : 4 * A * (1 + L) + 1 ≤ (4 * A + 1) * (1 + L) := by nlinarith
    have h₂ : 16 * (r - l) * (4 * A * (1 + L) + 1) ≤
        (16 * Real.pi * (4 * A + 1)) * (1 + L) ^ 2 := by
      have hfac : 0 ≤ 16 * (r - l) := by positivity
      calc
        _ ≤ 16 * (r - l) * ((4 * A + 1) * (1 + L)) :=
          mul_le_mul_of_nonneg_left h₁ hfac
        _ = (16 * Real.pi * (4 * A + 1)) * (L * (1 + L)) := by
          dsimp only [r, l]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
    apply h₂.trans
    calc
      _ ≤ C * (1 + L) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        dsimp only [C]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hC.le
  have hexp : ε = Real.exp (-c * L ^ 2) := by
    dsimp only [ε, c]
    congr 1
    ring
  dsimp only [m]
  rw [← mul_assoc, hexp]
  exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le

end InfiniteVolume.Stochastic
