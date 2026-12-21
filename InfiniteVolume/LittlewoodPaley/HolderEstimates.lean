module

public import InfiniteVolume.LittlewoodPaley.Reproducing
public import InfiniteVolume.LittlewoodPaley.HolderNorm

import Mathlib.Topology.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Hölder bounds for Littlewood–Paley projections

The deterministic estimates in `prelim:lem-Hoelder-LWP` and the frequency-decay bridge
used by the good-event estimates.
-/

public section

open MeasureTheory
open Filter
open scoped ENNReal Topology

namespace InfiniteVolume

private theorem holderNorm_sum_le (α : ℝ) (I : Set ℝ) (s : Finset ℕ)
    (F : ℕ → ℝ → ℂ) :
    holderNorm α I (fun x ↦ ∑ i ∈ s, F i x) ≤ ∑ i ∈ s, holderNorm α I (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [holderNorm]
  | @insert a s ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a s, F i x) =
          F a + (fun x ↦ ∑ i ∈ s, F i x) := by
        funext x
        simp [Finset.sum_insert, ha]
      rw [hsum, Finset.sum_insert ha]
      exact (holderNorm_add_le α I _ _).trans (add_le_add le_rfl ih)

private lemma lowFreq_step (k : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    lowFreq (k + 1) f x = lowFreq k f x + lpBlock k f x := by
  simp only [lowFreq, Finset.sum_range_succ]

private lemma lowFreq_add_tail (j n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    lowFreq (j + n) f x = lowFreq j f x +
      ∑ i ∈ Finset.range n, lpBlock (j + i) f x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.add_succ, lowFreq_step, ih, Finset.sum_range_succ]
      ring

private lemma tendsto_pow_shifted (j : ℕ) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (j + n)) atTop atTop := by
  apply Filter.tendsto_atTop_mono (f := fun n : ℕ => (2 : ℝ) ^ n)
    (g := fun n => (2 : ℝ) ^ (j + n))
  · intro n
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left n j)
  · exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private lemma integrable_lpKernelD (k : ℕ) (N : ℝ) (hN : 0 < N) :
    Integrable (lpKernelD k N) volume := by
  change Integrable (fun x : ℝ => (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * x)) volume
  exact ((lpKernelDeriv k).integrable.comp_mul_left' hN.ne').const_mul ((N : ℂ) ^ (k + 1))

private theorem lpKernelD_lintegral_norm_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N →
      ∫⁻ x : ℝ, ‖lpKernelD k N x‖ₑ ≤ ENNReal.ofReal (C * N ^ k) := by
  let g : ℝ → ℝ := fun x ↦ ‖lpKernelDeriv k x‖
  have hg : Integrable g volume := (lpKernelDeriv k).integrable.norm
  let A : ℝ := ∫ x : ℝ, g x
  have hA : 0 ≤ A := by
    dsimp [A, g]
    exact integral_nonneg (fun x ↦ norm_nonneg _)
  let C : ℝ := A + 1
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro N hN
  have hNpos : 0 < N := by linarith
  have hkernelInt := integrable_lpKernelD k N hNpos
  have hscale : ∫ x : ℝ, ‖lpKernelD k N x‖ = N ^ k * A := by
    have hpoint (x : ℝ) : ‖lpKernelD k N x‖ = N ^ (k + 1) * g (N * x) := by
      rw [lpKernelD, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hNpos]
    calc
      ∫ x : ℝ, ‖lpKernelD k N x‖ = ∫ x : ℝ, N ^ (k + 1) * g (N * x) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
      _ = N ^ (k + 1) * ∫ x : ℝ, g (N * x) := by rw [← integral_const_mul]
      _ = N ^ (k + 1) * (N⁻¹ * A) := by
        rw [Measure.integral_comp_mul_left g N]
        simp [A, abs_of_pos hNpos]
      _ = N ^ k * A := by
        have hpow : N ^ (k + 1) = N ^ k * N := by rw [pow_succ]
        rw [hpow]
        field_simp [hNpos.ne']
  rw [← ofReal_integral_norm_eq_lintegral_enorm hkernelInt, hscale]
  exact ENNReal.ofReal_le_ofReal (by
    dsimp [C]
    have hNk : 0 ≤ N ^ k := by positivity
    nlinarith [mul_nonneg hNk hA])

private theorem lpKernelD_cell_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ, ∀ m : ℤ,
      (∫⁻ y in Set.Ico (m : ℝ) (m + 1), ‖lpKernelD k N (x - y)‖ₑ) ≤
        ENNReal.ofReal (C * N ^ k * (1 + |x - m|) ^ (-2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hL1⟩ := lpKernelD_lintegral_norm_bound k
  obtain ⟨K, hK, hdecay⟩ := lpKernelD_norm_le k (k + 4)
  let C : ℝ := 9 * C₀ + 9 * K + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro N hN x m
  let d : ℝ := |x - m|
  let q : ℝ := 1 + N * |x - (m : ℝ)| / 2
  let w : ℝ := (1 + d) ^ (-2 : ℝ)
  have hNpos : 0 < N := by linarith
  have hKbound (y : ℝ) :
      ‖lpKernelD k N (x - y)‖ ≤ K * N ^ (k + 1) /
        (1 + N * |x - y|) ^ (k + 4) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv] using
      hdecay N hNpos (x - y)
  have hcellmem (y : ℝ) (hy : y ∈ Set.Ico (m : ℝ) (m + 1)) :
      |y - (m : ℝ)| ≤ 1 := by
    rcases hy with ⟨hlo, hhi⟩
    rw [abs_le]
    constructor <;> norm_num at * <;> linarith
  have hbase (y : ℝ) (hy : y ∈ Set.Ico (m : ℝ) (m + 1)) :
      1 + |x - (m : ℝ)| ≤ 2 * (1 + N * |x - y|) := by
    have htriangle : d ≤ |x - y| + 1 := by
      dsimp [d]
      calc
        |x - (m : ℝ)| = |(x - y) + (y - (m : ℝ))| := by congr 1; ring
        _ ≤ |x - y| + |y - (m : ℝ)| := abs_add_le _ _
        _ ≤ |x - y| + 1 := add_le_add le_rfl (hcellmem y hy)
    have hqnonneg : 0 ≤ |x - y| := abs_nonneg _
    have hqbound : |x - y| ≤ N * |x - y| := by
      calc
        |x - y| = 1 * |x - y| := by ring
        _ ≤ N * |x - y| := mul_le_mul_of_nonneg_right hN hqnonneg
    dsimp [d] at htriangle ⊢
    nlinarith [htriangle, hqbound]
  have hfarfactor : ∀ y ∈ Set.Ico (m : ℝ) (m + 1), 2 ≤ d →
      N ^ (k + 1) / (1 + N * |x - y|) ^ (k + 4) ≤ 9 * N ^ k * w := by
    intro y hy hd
    have hdist : d / 2 ≤ |x - y| := by
      have htriangle : d ≤ |x - y| + 1 := by
        dsimp [d]
        calc
          |x - (m : ℝ)| = |(x - y) + (y - (m : ℝ))| := by congr 1; ring
          _ ≤ |x - y| + |y - (m : ℝ)| := abs_add_le _ _
          _ ≤ |x - y| + 1 := add_le_add le_rfl (hcellmem y hy)
      have hybound := hcellmem y hy
      nlinarith [hd]
    have hq : 1 + N * |x - y| ≥ q := by
      dsimp [q]
      have hmul := mul_le_mul_of_nonneg_left hdist hNpos.le
      nlinarith [hmul]
    have hqone : 1 ≤ 1 + N * |x - y| := by
      exact le_add_of_nonneg_right (mul_nonneg hNpos.le (abs_nonneg (x - y)))
    have hqN : N ≤ 1 + N * |x - y| := by
      have hqdist : 1 ≤ |x - y| := by linarith
      nlinarith [mul_nonneg hNpos.le (sub_nonneg.mpr hqdist)]
    have hquad : N * (1 + d) ^ 2 ≤ 9 * q ^ 2 := by
      have hratio : (1 + d) / 3 ≤ d / 2 := by nlinarith [hd]
      have hratioN := mul_le_mul_of_nonneg_left hratio hNpos.le
      have hlarge : N * (1 + d) / 3 ≤ q := by
        dsimp [q]
        nlinarith [hratioN]
      have hsq : (N * (1 + d) / 3) ^ 2 ≤ q ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hlarge 2
      have hNpow : N ≤ N ^ 2 := by nlinarith [hN]
      have hmul := mul_le_mul_of_nonneg_right hNpow (sq_nonneg (1 + d))
      nlinarith [hsq, hmul]
    have hden : 0 < 1 + N * |x - y| := by positivity
    have hdenq : q ≤ 1 + N * |x - y| := hq
    have hqpos : 0 ≤ q := by dsimp [q]; positivity
    have hquadsq : q ^ 2 ≤ (1 + N * |x - y|) ^ 2 :=
      pow_le_pow_left₀ hqpos hdenq 2
    have hpow : (1 + N * |x - y|) ^ 2 ≤
        (1 + N * |x - y|) ^ (k + 4) := by
      have hmore : 1 ≤ (1 + N * |x - y|) ^ (k + 2) := by
        exact one_le_pow₀ hqone
      rw [show k + 4 = (k + 2) + 2 by omega, pow_add]
      have hmul := mul_le_mul_of_nonneg_right hmore
        (sq_nonneg (1 + N * |x - y|))
      simpa using hmul
    have hcombined : N * (1 + d) ^ 2 ≤
        9 * (1 + N * |x - y|) ^ (k + 4) := by
      calc
        N * (1 + d) ^ 2 ≤ 9 * q ^ 2 := hquad
        _ ≤ 9 * (1 + N * |x - y|) ^ 2 := by gcongr
        _ ≤ 9 * (1 + N * |x - y|) ^ (k + 4) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    have hw : w = ((1 + d) ^ 2)⁻¹ := by
      dsimp [w]
      rw [Real.rpow_neg (by positivity : 0 ≤ 1 + d)]
      rw [← Real.rpow_natCast (1 + d) 2]
      rfl
    rw [hw]
    have hdenpow : 0 < (1 + N * |x - y|) ^ (k + 4) := by positivity
    have hdiv : N / (1 + N * |x - y|) ^ (k + 4) ≤ 9 * ((1 + d) ^ 2)⁻¹ := by
      apply (div_le_iff₀ hdenpow).2
      have hdiv' : N ≤ 9 * (1 + N * |x - y|) ^ (k + 4) / (1 + d) ^ 2 := by
        apply (le_div_iff₀ (by positivity : 0 < (1 + d) ^ 2)).2
        exact hcombined
      calc
        N ≤ 9 * (1 + N * |x - y|) ^ (k + 4) / (1 + d) ^ 2 := hdiv'
        _ = 9 * ((1 + d) ^ 2)⁻¹ * (1 + N * |x - y|) ^ (k + 4) := by ring
    have hpowN : N ^ (k + 1) = N ^ k * N := by rw [pow_succ]
    rw [hpowN]
    calc
      N ^ k * N / (1 + N * |x - y|) ^ (k + 4) =
          N ^ k * (N / (1 + N * |x - y|) ^ (k + 4)) := by ring
      _ ≤ N ^ k * (9 * ((1 + d) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 9 * N ^ k * ((1 + d) ^ 2)⁻¹ := by ring
  by_cases hd : d ≤ 2
  · have hweight : (1 : ℝ) / 9 ≤ w := by
      have hden : (1 + d) ^ 2 ≤ 9 := by
        have hdnonneg : 0 ≤ d := by positivity
        nlinarith [hd, hdnonneg]
      have hw : w = ((1 + d) ^ 2)⁻¹ := by
        dsimp [w]
        rw [Real.rpow_neg (by positivity : 0 ≤ 1 + d)]
        rw [← Real.rpow_natCast (1 + d) 2]
        rfl
      rw [hw]
      simpa only [one_div] using
        (one_div_le_one_div_of_le (by positivity : 0 < (1 + d) ^ 2) hden)
    have hcoef : C₀ ≤ C * w := by
      dsimp [C]
      calc
        C₀ = 9 * C₀ * (1 / 9) := by ring
        _ ≤ 9 * C₀ * w := mul_le_mul_of_nonneg_left hweight (by positivity)
        _ ≤ (9 * C₀ + 9 * K + 1) * w := by
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc
      (∫⁻ y in Set.Ico (m : ℝ) (m + 1), ‖lpKernelD k N (x - y)‖ₑ) ≤
          ∫⁻ y : ℝ, ‖lpKernelD k N (x - y)‖ₑ :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ y : ℝ, ‖lpKernelD k N y‖ₑ := by
        have hcont : Continuous (fun y : ℝ => ‖lpKernelD k N y‖ₑ) := by
          have hkernel : Continuous (lpKernelD k N) := by
            change Continuous (fun z : ℝ => (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * z))
            fun_prop
          exact continuous_enorm.comp hkernel
        exact (volume.measurePreserving_sub_left x).lintegral_comp hcont.measurable
      _ ≤ ENNReal.ofReal (C₀ * N ^ k) := hL1 N hN
      _ ≤ ENNReal.ofReal (C * N ^ k * w) := by
        apply ENNReal.ofReal_le_ofReal
        have hpow : 0 ≤ N ^ k := by positivity
        calc
          C₀ * N ^ k = N ^ k * C₀ := by ring
          _ ≤ N ^ k * (C * w) := mul_le_mul_of_nonneg_left hcoef hpow
          _ = C * N ^ k * w := by ring
  · have hpoint (y : ℝ) (hy : y ∈ Set.Ico (m : ℝ) (m + 1)) :
        ‖lpKernelD k N (x - y)‖ₑ ≤ ENNReal.ofReal (9 * K * N ^ k * w) := by
      have hreal := hfarfactor y hy (le_of_not_ge hd)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by
        have hkb := hKbound y
        calc
          ‖lpKernelD k N (x - y)‖ ≤
              K * (N ^ (k + 1) / (1 + N * |x - y|) ^ (k + 4)) := by
            calc
              _ ≤ K * N ^ (k + 1) / (1 + N * |x - y|) ^ (k + 4) := hkb
              _ = K * (N ^ (k + 1) / (1 + N * |x - y|) ^ (k + 4)) := by ring
          _ ≤ K * (9 * N ^ k * w) :=
            mul_le_mul_of_nonneg_left hreal hK.le
          _ = 9 * K * N ^ k * w := by ring)
    have hvol : volume (Set.Ico (m : ℝ) (m + 1)) = 1 := by
      rw [Real.volume_Ico]
      simp
    calc
      (∫⁻ y in Set.Ico (m : ℝ) (m + 1), ‖lpKernelD k N (x - y)‖ₑ) ≤
          ∫⁻ y in Set.Ico (m : ℝ) (m + 1), ENNReal.ofReal (9 * K * N ^ k * w) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
        exact hpoint y hy
      _ = ENNReal.ofReal (9 * K * N ^ k * w) := by simp [hvol]
      _ ≤ ENNReal.ofReal (C * N ^ k * w) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [C]
        have hnonneg : 0 ≤ N ^ k * w := by positivity
        nlinarith [mul_nonneg hnonneg (by norm_num : (0 : ℝ) ≤ 1)]

private theorem lpKernelD_tail_bound (k : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ N R x y : ℝ, 1 ≤ N → 10 ≤ R →
      x ∈ Set.Icc (-R) R → y ∉ Set.Icc (-2 * R) (2 * R) →
      ‖lpKernelD k N (x - y)‖ ≤ C * (R * N) ^ (-D) * jp y ^ (-D) := by
  let A : ℕ := ⌈2 * D + (k + 1 : ℕ)⌉₊
  have hA : 2 * D + (k + 1 : ℕ) ≤ (A : ℝ) := Nat.le_ceil _
  obtain ⟨K, hK, hkernel⟩ := lpKernelD_norm_le k A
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
    nlinarith [mul_nonneg hNpos.le (show 0 ≤ |x - y| - 1 by linarith)]
  have hRNt : R * N ≤ t := by
    dsimp [t]
    nlinarith [mul_le_mul_of_nonneg_left hdistR hNpos.le]
  have hjpt : jp y ≤ 3 * t := by
    have hd : |x - y| ≤ N * |x - y| := le_mul_of_one_le_left (abs_nonneg _) hN
    dsimp [t]
    linarith
  have hprod : (R * N) ^ D * jp y ^ D * N ^ (k + 1) ≤ 3 ^ D * t ^ A := by
    calc
      (R * N) ^ D * jp y ^ D * N ^ (k + 1) ≤
          t ^ D * (3 * t) ^ D * t ^ (k + 1) := by gcongr
      _ = 3 ^ D * t ^ (2 * D + (k + 1 : ℕ)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) htpos.le,
          Real.rpow_add htpos, show 2 * D = D + D by ring,
          Real.rpow_add htpos, Real.rpow_natCast]
        ring
      _ ≤ 3 ^ D * t ^ A := by
        rw [← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hA)
          (by positivity)
  have hscale : N ^ (k + 1) / t ^ A ≤
      3 ^ D * (R * N) ^ (-D) * jp y ^ (-D) := by
    rw [Real.rpow_neg (mul_pos hRpos hNpos).le, Real.rpow_neg hjppos.le]
    apply (div_le_iff₀ (pow_pos htpos A)).mpr
    have hp : 0 < (R * N) ^ D * jp y ^ D := by positivity
    apply (mul_le_mul_iff_right₀ hp).mp
    field_simp
    nlinarith only [hprod]
  calc
    ‖lpKernelD k N (x - y)‖ ≤ K * N ^ (k + 1) / t ^ A := hkernel N hNpos (x - y)
    _ ≤ K * (3 ^ D * (R * N) ^ (-D) * jp y ^ (-D)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hscale hK.le
    _ = K * 3 ^ D * (R * N) ^ (-D) * jp y ^ (-D) := by ring

private theorem lintegral_lowPassD_local_bound (k : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ N : ℝ, 1 ≤ N →
      ∀ f : ℝ → ℂ, ∀ H W : ℝ, 0 ≤ H → 0 ≤ W →
      (∀ y ∈ Set.Icc (-2 * R) (2 * R), ‖f y‖ ≤ H) →
      weightedL1 D f ≤ ENNReal.ofReal W → ∀ x ∈ Set.Icc (-R) R,
      (∫⁻ y : ℝ, ‖lpKernelD k N (x - y) * f y‖ₑ) ≤
        ENNReal.ofReal (C * N ^ k * H + C * (R * N) ^ (-D) * W) := by
  obtain ⟨B, hB, hL1⟩ := lpKernelD_lintegral_norm_bound k
  obtain ⟨K, hK, htail⟩ := lpKernelD_tail_bound k D hD
  refine ⟨B + K, add_pos hB hK, ?_⟩
  intro R hR N hN f H W hH hW hlocal hweight x hx
  let I := Set.Icc (-2 * R) (2 * R)
  have hI : MeasurableSet I := measurableSet_Icc
  have hnear : (∫⁻ y in I, ‖lpKernelD k N (x - y) * f y‖ₑ) ≤
      ENNReal.ofReal (B * N ^ k * H) := by
    calc
      (∫⁻ y in I, ‖lpKernelD k N (x - y) * f y‖ₑ) ≤
          ∫⁻ y in I, ENNReal.ofReal H * ‖lpKernelD k N (x - y)‖ₑ := by
        apply setLIntegral_mono' hI
        intro y hy
        rw [enorm_mul, mul_comm, ← ofReal_norm (f y)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hlocal y hy)) _
      _ = ENNReal.ofReal H * ∫⁻ y in I, ‖lpKernelD k N (x - y)‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal H * ∫⁻ y : ℝ, ‖lpKernelD k N (x - y)‖ₑ := by
        exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _
      _ = ENNReal.ofReal H * ∫⁻ y : ℝ, ‖lpKernelD k N y‖ₑ := by
        have hcont : Continuous (fun y : ℝ ↦ ‖lpKernelD k N y‖ₑ) := by
          have hk : Continuous (lpKernelD k N) := by
            change Continuous (fun z : ℝ ↦ (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * z))
            fun_prop
          exact continuous_enorm.comp hk
        rw [(volume.measurePreserving_sub_left x).lintegral_comp hcont.measurable]
      _ ≤ ENNReal.ofReal H * ENNReal.ofReal (B * N ^ k) :=
        mul_le_mul_right (hL1 N hN) _
      _ = ENNReal.ofReal (B * N ^ k * H) := by
        rw [← ENNReal.ofReal_mul hH]
        congr 1
        ring
  have hfar : (∫⁻ y in Iᶜ, ‖lpKernelD k N (x - y) * f y‖ₑ) ≤
      ENNReal.ofReal (K * (R * N) ^ (-D) * W) := by
    calc
      (∫⁻ y in Iᶜ, ‖lpKernelD k N (x - y) * f y‖ₑ) ≤
          ∫⁻ y in Iᶜ, ENNReal.ofReal (K * (R * N) ^ (-D)) *
            (ENNReal.ofReal (jp y ^ (-D)) * ‖f y‖ₑ) := by
        apply setLIntegral_mono' hI.compl
        intro y hy
        rw [enorm_mul, ← ofReal_norm, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ K * (R * N) ^ (-D))]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (htail N R x y hN hR hx hy)) _
      _ = ENNReal.ofReal (K * (R * N) ^ (-D)) *
          ∫⁻ y in Iᶜ, ENNReal.ofReal (jp y ^ (-D)) * ‖f y‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (K * (R * N) ^ (-D)) * weightedL1 D f := by
        exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _
      _ ≤ ENNReal.ofReal (K * (R * N) ^ (-D)) * ENNReal.ofReal W :=
        mul_le_mul_right hweight _
      _ = ENNReal.ofReal (K * (R * N) ^ (-D) * W) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K * (R * N) ^ (-D))]
  have hbound : (∫⁻ y : ℝ, ‖lpKernelD k N (x - y) * f y‖ₑ) ≤
      ENNReal.ofReal (B * N ^ k * H + K * (R * N) ^ (-D) * W) := by
    calc
      (∫⁻ y : ℝ, ‖lpKernelD k N (x - y) * f y‖ₑ) =
          (∫⁻ y in I, ‖lpKernelD k N (x - y) * f y‖ₑ) +
          ∫⁻ y in Iᶜ, ‖lpKernelD k N (x - y) * f y‖ₑ :=
        (lintegral_add_compl _ hI).symm
      _ ≤ ENNReal.ofReal (B * N ^ k * H) +
          ENNReal.ofReal (K * (R * N) ^ (-D) * W) := add_le_add hnear hfar
      _ = ENNReal.ofReal (B * N ^ k * H + K * (R * N) ^ (-D) * W) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr <;> linarith

private theorem norm_lowPassD_local_bound (k : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ N : ℝ, 1 ≤ N →
      ∀ f : ℝ → ℂ, ∀ H W : ℝ, 0 ≤ H → 0 ≤ W →
      (∀ y ∈ Set.Icc (-2 * R) (2 * R), ‖f y‖ ≤ H) →
      weightedL1 D f ≤ ENNReal.ofReal W → ∀ x ∈ Set.Icc (-R) R,
      ‖lowPassD k N f x‖ ≤ C * N ^ k * H + C * (R * N) ^ (-D) * W := by
  obtain ⟨C, hC, hbound⟩ := lintegral_lowPassD_local_bound k D hD
  refine ⟨C, hC, ?_⟩
  intro R hR N hN f H W hH hW hlocal hweight x hx
  have h := (enorm_integral_le_lintegral_enorm _).trans
    (hbound R hR N hN f H W hH hW hlocal hweight x hx)
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private theorem lpKernelD_moment_bound (k : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N →
      (∫⁻ z : ℝ, ‖lpKernelD k N z‖ₑ * ENNReal.ofReal (|z| ^ α)) ≤
        ENNReal.ofReal (C * N ^ ((k : ℝ) - α)) := by
  let g : ℝ → ℝ := fun z ↦ ‖lpKernelDeriv k z‖ * |z| ^ α
  have hpow (z : ℝ) : |z| ^ α ≤ 1 + |z| := by
    by_cases hz : |z| ≤ 1
    · exact (Real.rpow_le_one (abs_nonneg _) hz hα0).trans
        (le_add_of_nonneg_right (abs_nonneg z))
    · have hz' : 1 ≤ |z| := le_of_lt (lt_of_not_ge hz)
      have h := Real.rpow_le_rpow_of_exponent_le hz' hα1
      rw [Real.rpow_one] at h
      linarith
  have hgcont : Continuous g := by
    exact (lpKernelDeriv k).continuous.norm.mul
      ((Real.continuous_rpow_const hα0).comp continuous_abs)
  have hpowint : Integrable (fun z : ℝ ↦ |z| * ‖lpKernelDeriv k z‖) volume := by
    simpa only [pow_one, Real.norm_eq_abs] using
      (lpKernelDeriv k).integrable_pow_mul volume 1
  have hg : Integrable g volume := by
    apply ((lpKernelDeriv k).integrable.norm.add hpowint).mono'
      hgcont.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [g]; positivity)]
    dsimp [g]
    nlinarith only [mul_le_mul_of_nonneg_left (hpow z) (norm_nonneg (lpKernelDeriv k z))]
  let A := ∫ z : ℝ, g z
  have hA : 0 ≤ A := integral_nonneg (fun z ↦ by dsimp [g]; positivity)
  refine ⟨A + 1, by positivity, ?_⟩
  intro N hN
  have hscale (z : ℝ) : ‖lpKernelD k N z‖ * |z| ^ α =
      N ^ ((k : ℝ) + 1 - α) * g (N * z) := by
    dsimp [g]
    rw [lpKernelD, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hN, abs_mul, abs_of_pos hN, Real.mul_rpow hN.le (abs_nonneg z),
      Real.rpow_sub hN, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by simp,
      Real.rpow_natCast]
    field_simp
  have hint : Integrable (fun z : ℝ ↦ ‖lpKernelD k N z‖ * |z| ^ α) volume := by
    have h := (hg.comp_mul_left' hN.ne').const_mul (N ^ ((k : ℝ) + 1 - α))
    exact h.congr (Filter.Eventually.of_forall fun z ↦ (hscale z).symm)
  have hintegral : (∫ z : ℝ, ‖lpKernelD k N z‖ * |z| ^ α) =
      N ^ ((k : ℝ) - α) * A := by
    calc
      (∫ z : ℝ, ‖lpKernelD k N z‖ * |z| ^ α) =
          ∫ z : ℝ, N ^ ((k : ℝ) + 1 - α) * g (N * z) :=
        integral_congr_ae (Filter.Eventually.of_forall hscale)
      _ = N ^ ((k : ℝ) + 1 - α) * (N⁻¹ * A) := by
        rw [integral_const_mul, Measure.integral_comp_mul_left]
        simp [A, abs_of_pos hN]
      _ = N ^ ((k : ℝ) - α) * A := by
        rw [show (k : ℝ) + 1 - α = ((k : ℝ) - α) + 1 by ring,
          Real.rpow_add hN, Real.rpow_one]
        field_simp
  calc
    (∫⁻ z : ℝ, ‖lpKernelD k N z‖ₑ * ENNReal.ofReal (|z| ^ α)) =
        ENNReal.ofReal (∫ z : ℝ, ‖lpKernelD k N z‖ * |z| ^ α) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun z ↦ by positivity)]
      apply lintegral_congr_ae
      filter_upwards with z
      rw [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
    _ = ENNReal.ofReal (N ^ ((k : ℝ) - α) * A) := by rw [hintegral]
    _ ≤ ENNReal.ofReal ((A + 1) * N ^ ((k : ℝ) - α)) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [Real.rpow_pos_of_pos hN ((k : ℝ) - α)]

private theorem weightedL1_mono_exponent {D E : ℝ} (hDE : D ≤ E) (f : ℝ → ℂ) :
    weightedL1 E f ≤ weightedL1 D f := by
  apply lintegral_mono
  intro x
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have hjp : 1 ≤ jp x := by
    unfold jp
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1)] <;> nlinarith [sq_nonneg x]
  exact Real.rpow_le_rpow_of_exponent_le hjp (neg_le_neg hDE)

private theorem norm_le_of_holderNorm_le (α : ℝ) (I : Set ℝ) (f : ℝ → ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hbound : holderNorm α I f ≤ ENNReal.ofReal H)
    (x : ℝ) (hx : x ∈ I) : ‖f x‖ ≤ H := by
  have hhead : (⨆ y ∈ I, ‖f y‖ₑ) ≤ holderNorm α I f := by
    unfold holderNorm
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_iSup_of_le x (le_iSup_of_le hx le_rfl)).trans (hhead.trans hbound)
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff hH).mp h

private theorem norm_sub_le_of_holderNorm_le (α : ℝ) (hα0 : 0 ≤ α) (I : Set ℝ)
    (f : ℝ → ℂ) (H : ℝ) (hH : 0 ≤ H) (hbound : holderNorm α I f ≤ ENNReal.ofReal H)
    (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) :
    ‖f x - f y‖ ≤ 2 * H * |x - y| ^ α := by
  have hxbound := norm_le_of_holderNorm_le α I f H hH hbound x hx
  have hybound := norm_le_of_holderNorm_le α I f H hH hbound y hy
  have htr : ‖f x - f y‖ ≤ 2 * H := by
    linarith [norm_sub_le (f x) (f y)]
  by_cases hα : α = 0
  · simpa only [hα, Real.rpow_zero, mul_one] using htr
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    positivity
  have hdist : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  by_cases hsmall : |x - y| ≤ 1
  · have hquot : ‖f x - f y‖ₑ / ENNReal.ofReal (|x - y| ^ α) ≤ holderNorm α I f := by
      calc
        _ ≤ ⨆ (u ∈ I) (v ∈ I) (_ : 0 < |u - v| ∧ |u - v| ≤ 1),
            ‖f u - f v‖ₑ / ENNReal.ofReal (|u - v| ^ α) :=
          le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y
            (le_iSup_of_le hy (le_iSup_of_le ⟨hdist, hsmall⟩ le_rfl))))
        _ ≤ holderNorm α I f := by
          unfold holderNorm
          rw [ite_eq_right hα]
          exact le_add_of_nonneg_left (by positivity)
    have hden : ENNReal.ofReal (|x - y| ^ α) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hdist _)
    have h := (ENNReal.div_le_iff hden ENNReal.ofReal_ne_top).mp (hquot.trans hbound)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hH] at h
    have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
    nlinarith [Real.rpow_nonneg (abs_nonneg (x - y)) α]
  · exact htr.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (le_of_lt (lt_of_not_ge hsmall)) hα0))

private theorem lowPassD_sub_mean_eq_integral (k : ℕ) (D : ℝ) (hD : 1 ≤ D)
    (R N : ℝ) (hR : 10 ≤ R) (hN : 1 ≤ N) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (H W : ℝ) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (hlocal : ∀ y ∈ Set.Icc (-2 * R) (2 * R), ‖f y‖ ≤ H)
    (hweight : weightedL1 D f ≤ ENNReal.ofReal W)
    (x : ℝ) (hx : x ∈ Set.Icc (-R) R) :
    lowPassD k N f x - (∫ z : ℝ, lpKernelD k N z) * f x =
      ∫ y : ℝ, lpKernelD k N (x - y) * (f y - f x) := by
  have hNpos : 0 < N := by linarith
  obtain ⟨C, _, hbound⟩ := lintegral_lowPassD_local_bound k D hD
  have hkcont : Continuous (fun y : ℝ ↦ lpKernelD k N (x - y)) := by
    change Continuous (fun y : ℝ ↦ (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * (x - y)))
    fun_prop
  have hprod : Integrable (fun y : ℝ ↦ lpKernelD k N (x - y) * f y) volume := by
    refine ⟨hkcont.aestronglyMeasurable.mul hf, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    exact (hbound R hR N hN f H W hH hW hlocal hweight x hx).trans_lt
      ENNReal.ofReal_lt_top
  have hconst : Integrable (fun y : ℝ ↦ lpKernelD k N (x - y) * f x) volume :=
    ((integrable_lpKernelD k N hNpos).comp_sub_left x).mul_const (f x)
  have hshift : (∫ y : ℝ, lpKernelD k N (x - y)) = ∫ z : ℝ, lpKernelD k N z := by
    simpa [Homeomorph.toMeasurableEquiv, Homeomorph.coe_subLeft] using
      (volume.measurePreserving_sub_left x).integral_comp'
        (f := (Homeomorph.subLeft x).toMeasurableEquiv) (lpKernelD k N)
  rw [show (fun y : ℝ ↦ lpKernelD k N (x - y) * (f y - f x)) =
      fun y ↦ lpKernelD k N (x - y) * f y - lpKernelD k N (x - y) * f x by
    funext y
    exact mul_sub _ _ _]
  rw [integral_sub hprod hconst, integral_mul_const, hshift]
  rfl

private theorem norm_lowPassD_sub_mean_local_bound (k : ℕ) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ N : ℝ, 1 ≤ N →
      ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume → ∀ H W : ℝ, 0 ≤ H → 0 ≤ W →
      holderNorm α (Set.Icc (-2 * R) (2 * R)) f ≤ ENNReal.ofReal H →
      weightedL1 D f ≤ ENNReal.ofReal W → ∀ x ∈ Set.Icc (-R) R,
      N ^ (α - k) * ‖lowPassD k N f x - (∫ z : ℝ, lpKernelD k N z) * f x‖ ≤
        C * H + C * (R * N) ^ (-D) * W := by
  obtain ⟨B, hB, hmoment⟩ := lpKernelD_moment_bound k α hα0 hα1
  obtain ⟨K, hK, htail⟩ := lpKernelD_tail_bound k (D + 1) (by linarith)
  let C := 2 * B + K
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro R hR N hN f hf H W hH hW hholder hweight x hx
  let I := Set.Icc (-2 * R) (2 * R)
  have hI : MeasurableSet I := measurableSet_Icc
  have hNpos : 0 < N := by linarith
  have hTpos : 0 < R * N := by positivity
  have hxI : x ∈ I := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlocal (y : ℝ) (hy : y ∈ I) : ‖f y‖ ≤ H :=
    norm_le_of_holderNorm_le α I f H hH hholder y hy
  have hweight' : weightedL1 (D + 1) f ≤ ENNReal.ofReal W :=
    (weightedL1_mono_exponent (by linarith) f).trans hweight
  let E := (R * N) ^ (-(D + 1))
  let p : ℝ → ℝ := fun y ↦ 2 * H * (‖lpKernelD k N (x - y)‖ * |x - y| ^ α)
  let q : ℝ → ℝ := fun y ↦ K * E * (jp y ^ (-(D + 1)) * ‖f y‖)
  have hp (y : ℝ) : 0 ≤ p y := by dsimp [p]; positivity
  have hq (y : ℝ) : 0 ≤ q y := by dsimp [q, E, jp]; positivity
  have hpcont : Continuous p := by
    have hk : Continuous (fun y : ℝ ↦ lpKernelD k N (x - y)) := by
      change Continuous (fun y : ℝ ↦ (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * (x - y)))
      fun_prop
    exact continuous_const.mul (hk.norm.mul
      ((Real.continuous_rpow_const hα0).comp (continuous_const.sub continuous_id).abs))
  have hpoint (y : ℝ) : ‖lpKernelD k N (x - y) * (f y - f x)‖ ≤
      p y + Iᶜ.indicator q y := by
    by_cases hy : y ∈ I
    · rw [Set.indicator_of_notMem (by simpa only [Set.mem_compl_iff, not_not] using hy),
        add_zero]
      have hd := norm_sub_le_of_holderNorm_le α hα0 I f H hH hholder y x hy hxI
      rw [abs_sub_comm y x] at hd
      dsimp [p]
      rw [norm_mul]
      nlinarith only [mul_le_mul_of_nonneg_left hd (norm_nonneg (lpKernelD k N (x - y)))]
    · rw [Set.indicator_of_mem hy]
      have hdist : 1 ≤ |x - y| := by
        by_contra h
        have hd := lt_of_not_ge h
        have hlo := neg_abs_le (x - y)
        have hhi := le_abs_self (x - y)
        exact hy ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hpow : 1 ≤ |x - y| ^ α := Real.one_le_rpow hdist hα0
      have hconstant : ‖f x‖ ≤ 2 * H * |x - y| ^ α := by
        nlinarith only [hlocal x hxI, mul_le_mul_of_nonneg_left hpow hH, hH]
      have hk := htail N R x y hN hR hx hy
      have htr := norm_sub_le (f y) (f x)
      rw [norm_mul]
      dsimp [p, q, E]
      nlinarith only [mul_le_mul_of_nonneg_left htr
          (norm_nonneg (lpKernelD k N (x - y))),
        mul_le_mul_of_nonneg_left hconstant (norm_nonneg (lpKernelD k N (x - y))),
        mul_le_mul_of_nonneg_right hk (norm_nonneg (f y))]
  have hmoment' : (∫⁻ y : ℝ, ENNReal.ofReal (p y)) ≤
      ENNReal.ofReal (2 * H * (B * N ^ ((k : ℝ) - α))) := by
    have hmeas : Measurable (fun z : ℝ ↦
        ‖lpKernelD k N z‖ₑ * ENNReal.ofReal (|z| ^ α)) := by
      have hk : Continuous (lpKernelD k N) := by
        change Continuous (fun z : ℝ ↦ (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * z))
        fun_prop
      exact (continuous_enorm.comp hk).measurable.mul
        (ENNReal.continuous_ofReal.comp
          ((Real.continuous_rpow_const hα0).comp continuous_abs)).measurable
    calc
      (∫⁻ y : ℝ, ENNReal.ofReal (p y)) = ENNReal.ofReal (2 * H) *
          ∫⁻ y : ℝ, ‖lpKernelD k N (x - y)‖ₑ * ENNReal.ofReal (|x - y| ^ α) := by
        dsimp [p]
        simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * H),
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (2 * H) *
          ∫⁻ z : ℝ, ‖lpKernelD k N z‖ₑ * ENNReal.ofReal (|z| ^ α) := by
        rw [(volume.measurePreserving_sub_left x).lintegral_comp hmeas]
      _ ≤ ENNReal.ofReal (2 * H) * ENNReal.ofReal (B * N ^ ((k : ℝ) - α)) :=
        mul_le_mul_right (hmoment N hNpos) _
      _ = ENNReal.ofReal (2 * H * (B * N ^ ((k : ℝ) - α))) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * H)]
  have hfar : (∫⁻ y : ℝ, ENNReal.ofReal (Iᶜ.indicator q y)) ≤
      ENNReal.ofReal (K * E * W) := by
    calc
      (∫⁻ y : ℝ, ENNReal.ofReal (Iᶜ.indicator q y)) =
          ∫⁻ y in Iᶜ, ENNReal.ofReal (q y) := by
        rw [← lintegral_indicator hI.compl]
        apply lintegral_congr_ae
        filter_upwards with y
        by_cases hy : y ∈ Iᶜ
        · simp only [Set.indicator_of_mem hy]
        · simp only [Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
      _ = ENNReal.ofReal (K * E) *
          ∫⁻ y in Iᶜ, ENNReal.ofReal (jp y ^ (-(D + 1))) * ‖f y‖ₑ := by
        have hqeq (y : ℝ) : ENNReal.ofReal (q y) = ENNReal.ofReal (K * E) *
            (ENNReal.ofReal (jp y ^ (-(D + 1))) * ‖f y‖ₑ) := by
          dsimp [q]
          rw [ENNReal.ofReal_mul (by dsimp [E]; positivity : 0 ≤ K * E),
            ENNReal.ofReal_mul
              (Real.rpow_nonneg (show 0 ≤ jp y by unfold jp; positivity) _), ofReal_norm]
        simp_rw [hqeq]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (K * E) * weightedL1 (D + 1) f :=
        mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _
      _ ≤ ENNReal.ofReal (K * E) * ENNReal.ofReal W := by
        exact mul_le_mul_right hweight' _
      _ = ENNReal.ofReal (K * E * W) := by
        rw [ENNReal.ofReal_mul (by dsimp [E]; positivity : 0 ≤ K * E)]
  have hnorm : ‖lowPassD k N f x - (∫ z : ℝ, lpKernelD k N z) * f x‖ₑ ≤
      ENNReal.ofReal (2 * H * (B * N ^ ((k : ℝ) - α)) + K * E * W) := by
    rw [lowPassD_sub_mean_eq_integral k D hD R N hR hN f hf H W hH hW
      hlocal hweight x hx]
    calc
      _ ≤ ∫⁻ y : ℝ, ‖lpKernelD k N (x - y) * (f y - f x)‖ₑ :=
        enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (p y) + ENNReal.ofReal (Iᶜ.indicator q y) := by
        apply lintegral_mono
        intro y
        change ‖lpKernelD k N (x - y) * (f y - f x)‖ₑ ≤
          ENNReal.ofReal (p y) + ENNReal.ofReal (Iᶜ.indicator q y)
        rw [← ofReal_norm, ← ENNReal.ofReal_add (hp y)
          (Set.indicator_nonneg (fun z _ ↦ hq z) y)]
        exact ENNReal.ofReal_le_ofReal (hpoint y)
      _ = (∫⁻ y : ℝ, ENNReal.ofReal (p y)) +
          ∫⁻ y : ℝ, ENNReal.ofReal (Iᶜ.indicator q y) :=
        lintegral_add_left (ENNReal.continuous_ofReal.comp hpcont).measurable _
      _ ≤ ENNReal.ofReal (2 * H * (B * N ^ ((k : ℝ) - α))) +
          ENNReal.ofReal (K * E * W) := add_le_add hmoment' hfar
      _ = ENNReal.ofReal (2 * H * (B * N ^ ((k : ℝ) - α)) + K * E * W) := by
        rw [ENNReal.ofReal_add (by positivity) (by dsimp [E]; positivity)]
  rw [← ofReal_norm] at hnorm
  have hn := (ENNReal.ofReal_le_ofReal_iff (by dsimp [E]; positivity)).mp hnorm
  have hscale : N ^ (α - k) * N ^ ((k : ℝ) - α) = 1 := by
    rw [← Real.rpow_add hNpos]
    rw [show α - (k : ℝ) + ((k : ℝ) - α) = 0 by ring, Real.rpow_zero]
  have hfac : N ^ (α - k) ≤ R * N := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h := Real.rpow_le_rpow_of_exponent_le hN (show α - k ≤ 1 by linarith)
    rw [Real.rpow_one] at h
    exact h.trans (by nlinarith)
  have htailfac : N ^ (α - k) * E ≤ (R * N) ^ (-D) := by
    calc
      N ^ (α - k) * E ≤ (R * N) * E :=
        mul_le_mul_of_nonneg_right hfac (by dsimp [E]; positivity)
      _ = (R * N) ^ (-D) := by
        dsimp [E]
        nth_rw 1 [← Real.rpow_one (R * N)]
        rw [← Real.rpow_add hTpos]
        congr 1
        ring
  calc
    N ^ (α - k) * ‖lowPassD k N f x - (∫ z : ℝ, lpKernelD k N z) * f x‖ ≤
        N ^ (α - k) * (2 * H * (B * N ^ ((k : ℝ) - α)) + K * E * W) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = 2 * B * H + K * W * (N ^ (α - k) * E) := by
      calc
        _ = 2 * B * H * (N ^ (α - k) * N ^ ((k : ℝ) - α)) +
            K * W * (N ^ (α - k) * E) := by ring
        _ = _ := by rw [hscale, mul_one]
    _ ≤ 2 * B * H + K * W * (R * N) ^ (-D) := by gcongr
    _ ≤ C * H + C * (R * N) ^ (-D) * W := by
      dsimp [C]
      nlinarith [mul_nonneg hK.le hH,
        mul_nonneg hB.le (mul_nonneg (Real.rpow_nonneg hTpos.le (-D)) hW)]

private theorem norm_sub_lowPass_local_bound (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ N : ℝ, 1 ≤ N →
      ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume → ∀ H W : ℝ, 0 ≤ H → 0 ≤ W →
      holderNorm α (Set.Icc (-2 * R) (2 * R)) f ≤ ENNReal.ofReal H →
      weightedL1 D f ≤ ENNReal.ofReal W → ∀ x ∈ Set.Icc (-R) R,
      N ^ α * ‖f x - lowPass N f x‖ ≤ C * H + C * (R * N) ^ (-D) * W := by
  obtain ⟨C, hC, hbound⟩ := norm_lowPassD_sub_mean_local_bound 0 α hα0 hα1 D hD
  refine ⟨C, hC, ?_⟩
  intro R hR N hN f hf H W hH hW hholder hweight x hx
  have hm : (∫ z : ℝ, lpKernelD 0 N z) = 1 := by
    simp_rw [lpKernelD_zero]
    exact integral_lpKernel N (by linarith)
  have h := hbound R hR N hN f hf H W hH hW hholder hweight x hx
  rw [hm, one_mul, lowPassD_zero, Nat.cast_zero, sub_zero, norm_sub_rev] at h
  exact h

private theorem holderNorm_le_of_bounds (α : ℝ) (I : Set ℝ) (g : ℝ → ℂ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsup : ∀ x ∈ I, ‖g x‖ ≤ A)
    (hdiff : ∀ x ∈ I, ∀ y ∈ I, 0 < |x - y| → |x - y| ≤ 1 →
      ‖g x - g y‖ ≤ B * |x - y| ^ α) :
    holderNorm α I g ≤ ENNReal.ofReal (A + B) := by
  have hhead : (⨆ x ∈ I, ‖g x‖ₑ) ≤ ENNReal.ofReal A := by
    refine iSup₂_le fun x hx ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hsup x hx)
  have hsemi : (⨆ (x ∈ I) (y ∈ I) (_ : 0 < |x - y| ∧ |x - y| ≤ 1),
      ‖g x - g y‖ₑ / ENNReal.ofReal (|x - y| ^ α)) ≤ ENNReal.ofReal B := by
    refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun hxy ↦ ?_
    apply (ENNReal.div_le_iff
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hxy.1 _))
      ENNReal.ofReal_ne_top).2
    rw [← ENNReal.ofReal_mul hB, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hdiff x hx y hy hxy.1 hxy.2)
  unfold holderNorm
  rw [ENNReal.ofReal_add hA hB]
  apply add_le_add hhead
  split_ifs
  · positivity
  · exact hsemi

/-- The local Hölder estimate for a low-pass projection. -/
theorem holderNorm_lowPass_le (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ N : ℝ, 1 ≤ N → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      holderNorm α (Set.Icc (-R) R) (lowPass N f) ≤
        ENNReal.ofReal (C * N ^ α) * holderNorm 0 (Set.Icc (-2 * R) (2 * R)) f +
          ENNReal.ofReal (C * (R * N) ^ (-D)) * weightedL1 D f := by
  obtain ⟨A, hA, hsup⟩ := norm_lowPassD_local_bound 0 (D + 1) (by linarith)
  obtain ⟨B, hB, hgrad⟩ := norm_lowPassD_local_bound 1 (D + 1) (by linarith)
  let C := 3 * A + B
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R hR N hN f hf
  have hNpos : 0 < N := by linarith
  have hTpos : 0 < R * N := by positivity
  have hcoef : ENNReal.ofReal (C * N ^ α) ≠ 0 := by positivity
  have htailcoef : ENNReal.ofReal (C * (R * N) ^ (-D)) ≠ 0 := by positivity
  by_cases hH : holderNorm 0 (Set.Icc (-2 * R) (2 * R)) f = ∞
  · rw [hH, ENNReal.mul_top hcoef]
    simp only [top_add, le_top]
  by_cases hW : weightedL1 D f = ∞
  · simp [hW, htailcoef]
  let H := (holderNorm 0 (Set.Icc (-2 * R) (2 * R)) f).toReal
  let W := (weightedL1 D f).toReal
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hHreal : ENNReal.ofReal H = holderNorm 0 (Set.Icc (-2 * R) (2 * R)) f :=
    ENNReal.ofReal_toReal hH
  have hWreal : ENNReal.ofReal W = weightedL1 D f := ENNReal.ofReal_toReal hW
  have hlocal (y : ℝ) (hy : y ∈ Set.Icc (-2 * R) (2 * R)) : ‖f y‖ ≤ H := by
    apply (ENNReal.ofReal_le_ofReal_iff hH0).mp
    rw [hHreal, ofReal_norm, holderNorm_zero_eq]
    exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)
  have hweight : weightedL1 (D + 1) f ≤ ENNReal.ofReal W := by
    rw [hWreal]
    exact weightedL1_mono_exponent (by linarith) f
  let E := (R * N) ^ (-(D + 1))
  let F := (R * N) ^ (-D)
  let X := N ^ α * H + F * W
  have hX : 0 ≤ X := by dsimp [X, F]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hNa : 1 ≤ N ^ α := Real.one_le_rpow hN hα0
  have hNaN : N ^ α ≤ N := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN hα1.le
  have hNT : N ≤ R * N := by nlinarith
  have hET : E * (R * N) = F := by
    dsimp [E, F]
    nth_rw 2 [← Real.rpow_one (R * N)]
    rw [← Real.rpow_add hTpos]
    congr 1
    ring
  have hEN : E * N ^ α ≤ F := by
    calc
      E * N ^ α ≤ E * (R * N) := mul_le_mul_of_nonneg_left (hNaN.trans hNT) hE
      _ = F := hET
  have hEF : E ≤ F := (le_mul_of_one_le_right hE hNa).trans hEN
  have hsup' (x : ℝ) (hx : x ∈ Set.Icc (-R) R) : ‖lowPass N f x‖ ≤ A * X := by
    have h := hsup R hR N hN f H W hH0 hW0 hlocal hweight x hx
    simp only [lowPassD_zero, pow_zero, mul_one] at h
    calc
      ‖lowPass N f x‖ ≤ A * H + A * E * W := h
      _ ≤ A * (N ^ α * H + F * W) := by
        nlinarith only [mul_le_mul_of_nonneg_left hEF (mul_nonneg hA.le hW0),
          mul_le_mul_of_nonneg_left hNa (mul_nonneg hA.le hH0)]
  have hderiv (t : ℝ) : HasDerivAt (lowPass N f) (lowPassD 1 N f t) t := by
    have hzero : lowPassD 0 N f = lowPass N f := funext (lowPassD_zero N f)
    rw [← hzero]
    exact hasDerivAt_lowPassD 0 N hNpos D f hf (lt_top_iff_ne_top.mpr hW) t
  have hlip (x y : ℝ) (hx : x ∈ Set.Icc (-R) R) (hy : y ∈ Set.Icc (-R) R) :
      ‖lowPass N f x - lowPass N f y‖ ≤ (B * N * H + B * E * W) * |x - y| := by
    have hbound (t : ℝ) (ht : t ∈ Set.Icc (-R) R) :
        ‖lowPassD 1 N f t‖ ≤ B * N * H + B * E * W := by
      simpa only [pow_one] using hgrad R hR N hN f H W hH0 hW0 hlocal hweight t ht
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound (convex_Icc _ _) hy hx
  have hdiff (x : ℝ) (hx : x ∈ Set.Icc (-R) R) (y : ℝ)
      (hy : y ∈ Set.Icc (-R) R) (hxy0 : 0 < |x - y|) (hxy1 : |x - y| ≤ 1) :
      ‖lowPass N f x - lowPass N f y‖ ≤ (2 * A + B) * X * |x - y| ^ α := by
    have hp : 0 ≤ |x - y| ^ α := Real.rpow_nonneg (abs_nonneg _) _
    by_cases hsmall : |x - y| ≤ N⁻¹
    · have hNh : N * |x - y| ≤ 1 := by
        simpa only [mul_inv_cancel₀ hNpos.ne'] using
          mul_le_mul_of_nonneg_left hsmall hNpos.le
      have hfac : N * |x - y| ≤ N ^ α * |x - y| ^ α := by
        have h := Real.rpow_le_rpow_of_exponent_ge (mul_pos hNpos hxy0) hNh hα1.le
        simpa only [Real.rpow_one, Real.mul_rpow hNpos.le (abs_nonneg _)] using h
      have hh : |x - y| ≤ |x - y| ^ α := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hxy0 hxy1 hα1.le
      have htail : E * |x - y| ≤ F * |x - y| ^ α := by gcongr
      calc
        ‖lowPass N f x - lowPass N f y‖ ≤
            (B * N * H + B * E * W) * |x - y| := hlip x y hx hy
        _ = B * H * (N * |x - y|) + B * W * (E * |x - y|) := by ring
        _ ≤ B * H * (N ^ α * |x - y| ^ α) + B * W * (F * |x - y| ^ α) := by
          gcongr
        _ = B * X * |x - y| ^ α := by dsimp [X]; ring
        _ ≤ (2 * A + B) * X * |x - y| ^ α := by gcongr; linarith
    · have hNh : 1 ≤ N * |x - y| := by
        have h := mul_lt_mul_of_pos_left (lt_of_not_ge hsmall) hNpos
        simpa only [mul_inv_cancel₀ hNpos.ne'] using h.le
      have hfac : 1 ≤ N ^ α * |x - y| ^ α := by
        simpa only [Real.mul_rpow hNpos.le (abs_nonneg _)] using Real.one_le_rpow hNh hα0
      have htail : E ≤ F * |x - y| ^ α := by
        calc
          E ≤ E * (N ^ α * |x - y| ^ α) := le_mul_of_one_le_right hE hfac
          _ = (E * N ^ α) * |x - y| ^ α := by ring
          _ ≤ F * |x - y| ^ α := mul_le_mul_of_nonneg_right hEN hp
      have hsx := hsup R hR N hN f H W hH0 hW0 hlocal hweight x hx
      have hsy := hsup R hR N hN f H W hH0 hW0 hlocal hweight y hy
      simp only [lowPassD_zero, pow_zero, mul_one] at hsx hsy
      calc
        ‖lowPass N f x - lowPass N f y‖ ≤ ‖lowPass N f x‖ + ‖lowPass N f y‖ :=
          norm_sub_le _ _
        _ ≤ 2 * A * H + 2 * A * E * W := by linarith only [hsx, hsy]
        _ ≤ 2 * A * H * (N ^ α * |x - y| ^ α) +
            2 * A * W * (F * |x - y| ^ α) := by
          nlinarith only [mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ 2 * A * H),
            mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * A * W)]
        _ = 2 * A * X * |x - y| ^ α := by dsimp [X]; ring
        _ ≤ (2 * A + B) * X * |x - y| ^ α := by gcongr; linarith
  have hresult := holderNorm_le_of_bounds α (Set.Icc (-R) R) (lowPass N f)
    (A * X) ((2 * A + B) * X) (by positivity) (by positivity) hsup' hdiff
  calc
    holderNorm α (Set.Icc (-R) R) (lowPass N f) ≤
        ENNReal.ofReal (A * X + (2 * A + B) * X) := hresult
    _ = ENNReal.ofReal (C * N ^ α) * holderNorm 0 (Set.Icc (-2 * R) (2 * R)) f +
          ENNReal.ofReal (C * (R * N) ^ (-D)) * weightedL1 D f := by
      rw [← hHreal, ← hWreal, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * N ^ α),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * (R * N) ^ (-D)),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [C, X, F]
      ring

/-- The dyadic block estimate obtained from kernel cancellation. -/
theorem holderNorm_lpBlock_le_holder (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ j : ℕ, ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      ENNReal.ofReal ((2 ^ j : ℝ) ^ α) * holderNorm 0 (Set.Icc (-R) R) (lpBlock j f) ≤
        ENNReal.ofReal C * holderNorm α (Set.Icc (-2 * R) (2 * R)) f +
          ENNReal.ofReal (C * (R * 2 ^ j) ^ (-D)) * weightedL1 D f := by
  obtain ⟨A, hA, hlow⟩ := holderNorm_lowPass_le 0 (by norm_num) (by norm_num) D hD
  obtain ⟨B, hB, herror⟩ := norm_sub_lowPass_local_bound α hα0 hα1.le D hD
  let q := (2 : ℝ) ^ α
  let d := (2 : ℝ) ^ D
  let C := A + B * (1 + q) + B * (1 + q * d)
  have hq : 0 < q := by dsimp [q]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCA : A ≤ C := by
    dsimp [C]
    nlinarith [mul_pos hB (by positivity : 0 < 1 + q),
      mul_pos hB (by positivity : 0 < 1 + q * d)]
  have hCnear : B * (1 + q) ≤ C := by
    dsimp [C]
    linarith [mul_pos hB (by positivity : 0 < 1 + q * d)]
  have hCtail : B * (1 + q * d) ≤ C := by
    dsimp [C]
    linarith [mul_pos hB (by positivity : 0 < 1 + q)]
  refine ⟨C, hC, ?_⟩
  intro R hR j f hf
  cases j with
  | zero =>
      have h := hlow R hR 1 (by norm_num) f hf
      simp only [Real.rpow_zero, mul_one] at h
      simp only [pow_zero, Real.one_rpow, ENNReal.ofReal_one, one_mul, mul_one]
      refine h.trans (add_le_add ?_ ?_)
      · exact mul_le_mul (ENNReal.ofReal_le_ofReal hCA)
          (holderNorm_mono_exponent (by norm_num) hα0 _ f) (by positivity) (by positivity)
      · apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hCA
          (Real.rpow_nonneg (by linarith : 0 ≤ R) (-D))
  | succ j =>
      let M : ℝ := 2 ^ j
      let L : ℝ := 2 ^ (j + 1)
      have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
      have hMpos : 0 < M := by linarith
      have hLM : L = 2 * M := by dsimp [L, M]; rw [pow_succ]; ring
      have hL : 1 ≤ L := by rw [hLM]; linarith
      have hLpos : 0 < L := by linarith
      have hcoef : ENNReal.ofReal C ≠ 0 := by positivity
      by_cases hH : holderNorm α (Set.Icc (-2 * R) (2 * R)) f = ∞
      · rw [hH, ENNReal.mul_top hcoef]
        simp only [top_add, le_top]
      have htailcoef : ENNReal.ofReal (C * (R * L) ^ (-D)) ≠ 0 := by positivity
      by_cases hW : weightedL1 D f = ∞
      · change _ ≤ ENNReal.ofReal C * _ + ENNReal.ofReal (C * (R * L) ^ (-D)) * _
        rw [hW, ENNReal.mul_top htailcoef]
        simp only [add_top, le_top]
      let H := (holderNorm α (Set.Icc (-2 * R) (2 * R)) f).toReal
      let W := (weightedL1 D f).toReal
      have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
      have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
      have hHr : ENNReal.ofReal H = holderNorm α (Set.Icc (-2 * R) (2 * R)) f :=
        ENNReal.ofReal_toReal hH
      have hWr : ENNReal.ofReal W = weightedL1 D f := ENNReal.ofReal_toReal hW
      have hscale : L ^ α = q * M ^ α := by
        rw [hLM, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hMpos.le]
      have htail : (R * M) ^ (-D) = d * (R * L) ^ (-D) := by
        rw [hLM, show R * (2 * M) = 2 * (R * M) by ring,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ R * M)]
        dsimp [d]
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp
      have hblock (x : ℝ) (hx : x ∈ Set.Icc (-R) R) :
          L ^ α * ‖lpBlock (j + 1) f x‖ ≤ C * H + C * (R * L) ^ (-D) * W := by
        have hm := herror R hR M hM f hf H W hH0 hW0 (by rw [hHr]) (by rw [hWr]) x hx
        have hl := herror R hR L hL f hf H W hH0 hW0 (by rw [hHr]) (by rw [hWr]) x hx
        have htr : ‖lpBlock (j + 1) f x‖ ≤
            ‖f x - lowPass L f x‖ + ‖f x - lowPass M f x‖ := by
          change ‖lowPass L f x - lowPass M f x‖ ≤ _
          have heq : lowPass L f x - lowPass M f x =
              (f x - lowPass M f x) - (f x - lowPass L f x) := by ring
          rw [heq]
          exact (norm_sub_le _ _).trans_eq (add_comm _ _)
        calc
          L ^ α * ‖lpBlock (j + 1) f x‖ ≤ L ^ α *
              (‖f x - lowPass L f x‖ + ‖f x - lowPass M f x‖) := by gcongr
          _ = L ^ α * ‖f x - lowPass L f x‖ +
              q * (M ^ α * ‖f x - lowPass M f x‖) := by rw [hscale]; ring
          _ ≤ (B * H + B * (R * L) ^ (-D) * W) +
              q * (B * H + B * (R * M) ^ (-D) * W) := by gcongr
          _ = B * (1 + q) * H + B * (1 + q * d) * (R * L) ^ (-D) * W := by
            rw [htail]
            ring
          _ ≤ C * H + C * (R * L) ^ (-D) * W := by gcongr
      rw [holderNorm_zero_eq, ENNReal.mul_iSup]
      refine iSup_le fun x ↦ ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun hx ↦ ?_
      change ENNReal.ofReal (L ^ α) * ‖lpBlock (j + 1) f x‖ₑ ≤ _
      rw [← hHr, ← hWr, ← ofReal_norm,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ α),
        ← ENNReal.ofReal_mul hC.le,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * (R * L) ^ (-D)),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hblock x hx)

/-- The local derivative estimate, using the zero mean of the derivative kernel. -/
theorem holderNorm_lowPassD_one_le (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ N : ℝ, 1 ≤ N → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      ENNReal.ofReal (N ^ (α - 1)) * holderNorm 0 (Set.Icc (-R) R) (lowPassD 1 N f) ≤
        ENNReal.ofReal C * holderNorm α (Set.Icc (-2 * R) (2 * R)) f +
          ENNReal.ofReal (C * (R * N) ^ (-D)) * weightedL1 D f := by
  obtain ⟨C, hC, hbound⟩ := norm_lowPassD_sub_mean_local_bound 1 α hα0 hα1.le D hD
  refine ⟨C, hC, ?_⟩
  intro R hR N hN f hf
  have hcoef : ENNReal.ofReal C ≠ 0 := by positivity
  by_cases hH : holderNorm α (Set.Icc (-2 * R) (2 * R)) f = ∞
  · rw [hH, ENNReal.mul_top hcoef]
    simp only [top_add, le_top]
  have htailcoef : ENNReal.ofReal (C * (R * N) ^ (-D)) ≠ 0 := by positivity
  by_cases hW : weightedL1 D f = ∞
  · rw [hW, ENNReal.mul_top htailcoef]
    simp only [add_top, le_top]
  let H := (holderNorm α (Set.Icc (-2 * R) (2 * R)) f).toReal
  let W := (weightedL1 D f).toReal
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hHr : ENNReal.ofReal H = holderNorm α (Set.Icc (-2 * R) (2 * R)) f :=
    ENNReal.ofReal_toReal hH
  have hWr : ENNReal.ofReal W = weightedL1 D f := ENNReal.ofReal_toReal hW
  have hm : (∫ z : ℝ, lpKernelD 1 N z) = 0 :=
    integral_lpKernelD_succ 0 N (by linarith)
  rw [holderNorm_zero_eq, ENNReal.mul_iSup]
  refine iSup_le fun x ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hx ↦ ?_
  have h := hbound R hR N hN f hf H W hH0 hW0 (by rw [hHr]) (by rw [hWr]) x hx
  simp only [hm, zero_mul, sub_zero, Nat.cast_one] at h
  rw [← hHr, ← hWr, ← ofReal_norm,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ N ^ (α - 1)),
    ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * (R * N) ^ (-D)),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

private theorem holderNorm_neg_eq (α : ℝ) (I : Set ℝ) (f : ℝ → ℂ) :
    holderNorm α I (-f) = holderNorm α I f := by
  simp only [holderNorm, Pi.neg_apply, neg_sub_neg, enorm_neg, enorm_sub_rev]

/-- The local Hölder estimate for a dyadic band. -/
theorem holderNorm_lpBlock_le (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ j : ℕ, ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      holderNorm α (Set.Icc (-R) R) (lpBlock j f) ≤
        ENNReal.ofReal (C * (2 ^ j : ℝ) ^ α) * holderNorm 0 (Set.Icc (-2 * R) (2 * R)) f +
          ENNReal.ofReal (C * (R * 2 ^ j) ^ (-D)) * weightedL1 D f := by
  obtain ⟨A, hA, hlow⟩ := holderNorm_lowPass_le α hα0 hα1 D hD
  let d := (2 : ℝ) ^ D
  let C := A * (2 + d)
  have hd : 0 < d := by dsimp [d]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCA : A ≤ C := by dsimp [C]; nlinarith
  have hCtwo : 2 * A ≤ C := by dsimp [C]; nlinarith
  have hCtail : A * (1 + d) ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, hC, ?_⟩
  intro R hR j f hf
  cases j with
  | zero =>
      have h := hlow R hR 1 (by norm_num) f hf
      simp only [Real.one_rpow, mul_one] at h
      simp only [pow_zero, Real.one_rpow, mul_one]
      refine h.trans (add_le_add ?_ ?_)
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCA) _
      · apply mul_le_mul_left
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCA
          (Real.rpow_nonneg (by linarith : 0 ≤ R) (-D)))
  | succ j =>
      let M : ℝ := 2 ^ j
      let L : ℝ := 2 ^ (j + 1)
      have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
      have hMpos : 0 < M := by linarith
      have hLM : L = 2 * M := by dsimp [L, M]; rw [pow_succ]; ring
      have hL : 1 ≤ L := by rw [hLM]; linarith
      have hML : M ≤ L := by rw [hLM]; linarith
      have hpow : M ^ α ≤ L ^ α := Real.rpow_le_rpow hMpos.le hML hα0
      have htail : (R * M) ^ (-D) = d * (R * L) ^ (-D) := by
        rw [hLM, show R * (2 * M) = 2 * (R * M) by ring,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ R * M)]
        dsimp [d]
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp
      have hfun : lpBlock (j + 1) f = lowPass L f + -(lowPass M f) := by
        funext x
        simp only [lpBlock, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg, L, M]
      have htr : holderNorm α (Set.Icc (-R) R) (lpBlock (j + 1) f) ≤
          holderNorm α (Set.Icc (-R) R) (lowPass L f) +
            holderNorm α (Set.Icc (-R) R) (lowPass M f) := by
        rw [hfun]
        exact (holderNorm_add_le α _ _ _).trans_eq
          (congrArg (_ + ·) (holderNorm_neg_eq α _ _))
      calc
        holderNorm α (Set.Icc (-R) R) (lpBlock (j + 1) f) ≤
            holderNorm α (Set.Icc (-R) R) (lowPass L f) +
              holderNorm α (Set.Icc (-R) R) (lowPass M f) := htr
        _ ≤ (ENNReal.ofReal (A * L ^ α) * holderNorm 0 (Set.Icc (-2 * R) (2 * R)) f +
              ENNReal.ofReal (A * (R * L) ^ (-D)) * weightedL1 D f) +
            (ENNReal.ofReal (A * M ^ α) * holderNorm 0 (Set.Icc (-2 * R) (2 * R)) f +
              ENNReal.ofReal (A * (R * M) ^ (-D)) * weightedL1 D f) :=
          add_le_add (hlow R hR L hL f hf) (hlow R hR M hM f hf)
        _ = (ENNReal.ofReal (A * L ^ α) + ENNReal.ofReal (A * M ^ α)) *
              holderNorm 0 (Set.Icc (-2 * R) (2 * R)) f +
            (ENNReal.ofReal (A * (R * L) ^ (-D)) +
              ENNReal.ofReal (A * (R * M) ^ (-D))) * weightedL1 D f := by ring
        _ ≤ ENNReal.ofReal (C * L ^ α) * holderNorm 0 (Set.Icc (-2 * R) (2 * R)) f +
              ENNReal.ofReal (C * (R * L) ^ (-D)) * weightedL1 D f := by
          apply add_le_add <;> apply mul_le_mul_left
          · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            nlinarith only [mul_le_mul_of_nonneg_left hpow hA.le,
              mul_le_mul_of_nonneg_right hCtwo
                (Real.rpow_nonneg (show 0 ≤ L by positivity) α)]
          · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [htail]
            nlinarith only [mul_le_mul_of_nonneg_right hCtail
              (Real.rpow_nonneg (show 0 ≤ R * L by positivity) (-D))]

theorem holderNorm_highFreq_le_tsum_holder (α : ℝ) (j : ℕ) (f : ℝ → ℂ)
    (hf : Continuous f) (hb : ∃ B, ∀ y, ‖f y‖ ≤ B) (I : Set ℝ) :
    holderNorm α I (highFreq j f) ≤
      ∑' i : ℕ, holderNorm α I (lpBlock (j + i) f) := by
  let S := ∑' i : ℕ, holderNorm α I (lpBlock (j + i) f)
  have hpoint (x : ℝ) (hx : x ∈ I) :
      Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x)
        atTop (𝓝 (highFreq j f x)) := by
    have hlowX : Tendsto (fun n : ℕ => lowPass (2 ^ (j + n)) f x) atTop (𝓝 (f x)) :=
      (tendsto_lowPass_atTop f hf hb x).comp (tendsto_pow_shifted j)
    have hpartialX (n : ℕ) :
        (∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x) =
          lowPass (2 ^ (j + n)) f x - lowFreq j f x := by
      rw [show (∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x) =
          lowFreq (j + n + 1) f x - lowFreq j f x by
        have htel := lowFreq_add_tail j (n + 1) f x
        calc
          (∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x) =
              (lowFreq j f x + ∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x) -
                lowFreq j f x := by ring
          _ = lowFreq (j + (n + 1)) f x - lowFreq j f x := by rw [← htel]
          _ = lowFreq (j + n + 1) f x - lowFreq j f x := by rw [Nat.add_assoc]]
      simpa [Nat.add_assoc] using (lowFreq_succ (j + n) f x)
    have hsub := hlowX.sub_const (lowFreq j f x)
    have heq : (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x) =ᶠ[atTop]
        fun n => lowPass (2 ^ (j + n)) f x - lowFreq j f x :=
      Filter.Eventually.of_forall hpartialX
    have h := Filter.Tendsto.congr' heq.symm hsub
    simpa [highFreq] using h
  have hterms (n : ℕ) :
      holderNorm α I (fun x ↦ ∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x) ≤ S := by
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), holderNorm α I (lpBlock (j + i) f) :=
        holderNorm_sum_le α I _ _
      _ ≤ S := by
        exact sum_le_tsum (Finset.range (n + 1))
  apply holderNorm_le_of_tendsto α I
    (fun n x ↦ ∑ i ∈ Finset.range (n + 1), lpBlock (j + i) f x)
    (highFreq j f) ?_ S ?_
  · intro x hx
    exact hpoint x hx
  · filter_upwards with n
    exact hterms n

theorem norm_lowPassD_le_tsum_window (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume → ∀ x : ℝ,
        ‖lowPassD k N f x‖ₑ ≤ ENNReal.ofReal (C * N ^ k) *
          ∑' m : ℤ, ENNReal.ofReal ((1 + |x - m|) ^ (-2 : ℝ)) *
            holderNorm 0 (Set.Icc ((m : ℝ) - 1) (m + 1)) f := by
  obtain ⟨C, hC, hcell⟩ := lpKernelD_cell_bound k
  refine ⟨C, hC, ?_⟩
  intro N hN f hf x
  let ker : ℝ → ℝ≥0∞ := fun y ↦ ‖lpKernelD k N (x - y)‖ₑ
  let H : ℤ → ℝ≥0∞ := fun m ↦ holderNorm 0 (Set.Icc ((m : ℝ) - 1) (m + 1)) f
  have hcover : (⋃ m : ℤ, Set.Ico (m : ℝ) (m + 1)) = Set.univ := by
    exact iUnion_Ico_intCast ℝ
  have hsum : (∫⁻ y : ℝ, ker y * ‖f y‖ₑ) =
      ∑' m : ℤ, ∫⁻ y in Set.Ico (m : ℝ) (m + 1), ker y * ‖f y‖ₑ := by
    calc
      (∫⁻ y : ℝ, ker y * ‖f y‖ₑ) =
          ∫⁻ y in ⋃ m : ℤ, Set.Ico (m : ℝ) (m + 1), ker y * ‖f y‖ₑ := by
        rw [hcover]
        simp
      _ = ∑' m : ℤ, ∫⁻ y in Set.Ico (m : ℝ) (m + 1), ker y * ‖f y‖ₑ :=
        lintegral_iUnion (fun _ ↦ measurableSet_Ico)
          (Set.pairwise_disjoint_Ico_intCast ℝ) _
  have hcellH (m : ℤ) :
      ∫⁻ y in Set.Ico (m : ℝ) (m + 1), ker y * ‖f y‖ₑ ≤
        ENNReal.ofReal (C * N ^ k) *
          (ENNReal.ofReal ((1 + |x - m|) ^ (-2 : ℝ)) * H m) := by
    let I := Set.Ico (m : ℝ) (m + 1)
    let J := Set.Icc ((m : ℝ) - 1) (m + 1)
    by_cases htop : H m = ∞
    · rw [htop]
      have hcoef : ENNReal.ofReal (C * N ^ k) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (mul_pos hC (by positivity))).ne'
      have hweight : ENNReal.ofReal (((1 + |x - (m : ℝ)|) ^ 2)⁻¹) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (by positivity))
      simp [hcoef, hweight]
    · have hHtop : H m ≠ ∞ := htop
      have hpoint (y : ℝ) (hy : y ∈ I) : ‖f y‖ₑ ≤ H m := by
        change ‖f y‖ₑ ≤ holderNorm 0 J f
        rw [holderNorm_zero_eq]
        rcases hy with ⟨hlo, hhi⟩
        exact le_iSup_of_le y <| le_iSup_of_le (show y ∈ J by
          constructor <;> linarith) le_rfl
      have hmajor (y : ℝ) (hy : y ∈ I) :
          ker y * ‖f y‖ₑ ≤ ker y * H m := by
        exact mul_le_mul_right (hpoint y hy) (ker y)
      calc
        (∫⁻ y in I, ker y * ‖f y‖ₑ) ≤ ∫⁻ y in I, ker y * H m := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
          exact hmajor y hy
        _ = H m * ∫⁻ y in I, ker y := by
          rw [show (fun y : ℝ ↦ ker y * H m) = fun y ↦ H m * ker y by
            funext y
            exact mul_comm _ _]
          rw [lintegral_const_mul' _ _ hHtop]
        _ ≤ H m * ENNReal.ofReal (C * N ^ k * (1 + |x - m|) ^ (-2 : ℝ)) := by
          exact mul_le_mul_right (hcell N hN x m) (H m)
        _ = ENNReal.ofReal (C * N ^ k) *
              (ENNReal.ofReal ((1 + |x - m|) ^ (-2 : ℝ)) * H m) := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C * N ^ k)]
          ring
  have hsum_le :
      (∑' m : ℤ, ∫⁻ y in Set.Ico (m : ℝ) (m + 1), ker y * ‖f y‖ₑ) ≤
        ∑' m : ℤ, ENNReal.ofReal (C * N ^ k) *
          (ENNReal.ofReal ((1 + |x - m|) ^ (-2 : ℝ)) * H m) := by
    exact tsum_le_tsum hcellH
  have hnorm : ‖lowPassD k N f x‖ₑ ≤ ∫⁻ y : ℝ, ker y * ‖f y‖ₑ := by
    rw [lowPassD]
    calc
      ‖∫ y : ℝ, lpKernelD k N (x - y) * f y‖ₑ ≤
          ∫⁻ y : ℝ, ‖lpKernelD k N (x - y) * f y‖ₑ :=
        enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y : ℝ, ker y * ‖f y‖ₑ := by
        apply lintegral_congr_ae
        filter_upwards with y
        simp [ker, enorm_mul]
  calc
    ‖lowPassD k N f x‖ₑ ≤ ∫⁻ y : ℝ, ker y * ‖f y‖ₑ := hnorm
    _ = ∑' m : ℤ, ∫⁻ y in Set.Ico (m : ℝ) (m + 1), ker y * ‖f y‖ₑ := hsum
    _ ≤ ∑' m : ℤ, ENNReal.ofReal (C * N ^ k) *
          (ENNReal.ofReal ((1 + |x - m|) ^ (-2 : ℝ)) * H m) := hsum_le
    _ = ENNReal.ofReal (C * N ^ k) *
          ∑' m : ℤ, ENNReal.ofReal ((1 + |x - m|) ^ (-2 : ℝ)) * H m := by
      rw [ENNReal.tsum_mul_left]

private lemma jp_pos (x : ℝ) : 0 < jp x := by
  unfold jp
  positivity

private lemma jp_sq (x : ℝ) : jp x ^ 2 = 1 + x ^ 2 := by
  rw [jp, Real.sq_sqrt (by positivity)]

private lemma one_le_jp (x : ℝ) : 1 ≤ jp x := by
  nlinarith [jp_sq x, (jp_pos x).le, sq_nonneg x]

private lemma abs_le_jp (x : ℝ) : |x| ≤ jp x := by
  nlinarith [jp_sq x, (jp_pos x).le, sq_abs x, abs_nonneg x]

private lemma jp_le_one_add_abs (x : ℝ) : jp x ≤ 1 + |x| := by
  nlinarith [jp_sq x, (jp_pos x).le, sq_abs x, abs_nonneg x]

private lemma one_le_log_jp (S x : ℝ) (hS : 10 ≤ S) : 1 ≤ Real.log (S + jp x) := by
  apply (Real.le_log_iff_exp_le (by linarith [jp_pos x])).2
  exact Real.exp_one_lt_three.le.trans (by linarith [jp_pos x])

private theorem log_jp_weight_le (κ : ℝ) (hκ : 0 ≤ κ) (S : ℝ) (hS : 10 ≤ S)
    (x y : ℝ) :
    Real.log (S + jp y) ^ κ ≤
      Real.log (S + jp x) ^ κ * (2 + |x - y|) ^ κ := by
  have hbase : 0 < S + jp x := by linarith [jp_pos x]
  have htwo : 0 < 2 + |x - y| := by positivity
  have htriangle : |y| ≤ |x| + |x - y| := by
    calc
      |y| = |(y - x) + x| := by congr 1; ring
      _ ≤ |y - x| + |x| := abs_add_le _ _
      _ = |x| + |x - y| := by rw [abs_sub_comm y x, add_comm]
  have harg : S + jp y ≤ (S + jp x) * (2 + |x - y|) := by
    nlinarith [jp_le_one_add_abs y, abs_le_jp x, abs_nonneg (x - y), one_le_jp x]
  have hlog : Real.log (S + jp y) ≤ Real.log (S + jp x) * (2 + |x - y|) := by
    have h := Real.log_le_log (by linarith [jp_pos y]) harg
    rw [Real.log_mul hbase.ne' htwo.ne'] at h
    have hsmall := Real.log_le_sub_one_of_pos htwo
    nlinarith [one_le_log_jp S x hS, abs_nonneg (x - y)]
  calc
    Real.log (S + jp y) ^ κ ≤ (Real.log (S + jp x) * (2 + |x - y|)) ^ κ :=
      Real.rpow_le_rpow (by linarith [one_le_log_jp S y hS]) hlog hκ
    _ = Real.log (S + jp x) ^ κ * (2 + |x - y|) ^ κ :=
      Real.mul_rpow (by linarith [one_le_log_jp S x hS]) htwo.le

private theorem lpKernelD_weighted_moment_bound (k : ℕ) (α κ : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N →
      (∫⁻ z : ℝ, ‖lpKernelD k N z‖ₑ *
        ENNReal.ofReal (|z| ^ α * (2 + |z|) ^ κ)) ≤
          ENNReal.ofReal (C * N ^ ((k : ℝ) - α)) := by
  let A : ℕ := ⌈κ⌉₊
  have hA : κ ≤ (A : ℝ) := Nat.le_ceil _
  have hpoly (z : ℝ) : |z| ^ α * (2 + |z|) ^ κ ≤
      3 ^ κ * (1 + |z| ^ (A + 1)) := by
    by_cases hz : |z| ≤ 1
    · have hp := Real.rpow_le_one (abs_nonneg z) hz hα0
      have hb : (2 + |z|) ^ κ ≤ (3 : ℝ) ^ κ :=
        Real.rpow_le_rpow (by positivity) (by linarith) hκ
      have h := mul_le_mul hp hb (by positivity) (by norm_num)
      nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) κ)
        (pow_nonneg (abs_nonneg z) (A + 1))]
    · have hz' : 1 ≤ |z| := (lt_of_not_ge hz).le
      have hp : |z| ^ α ≤ |z| := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hz' hα1
      have hb : (2 + |z|) ^ κ ≤ 3 ^ κ * |z| ^ A := by
        calc
          (2 + |z|) ^ κ ≤ (3 * |z|) ^ κ :=
            Real.rpow_le_rpow (by positivity) (by linarith) hκ
          _ = 3 ^ κ * |z| ^ κ := Real.mul_rpow (by norm_num) (abs_nonneg z)
          _ ≤ 3 ^ κ * |z| ^ A := by
            rw [← Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hz' hA) (by positivity)
      have h := mul_le_mul hp hb (by positivity) (abs_nonneg z)
      rw [pow_succ]
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) κ]
  let g : ℝ → ℝ := fun z ↦ ‖lpKernelDeriv k z‖ * (|z| ^ α * (2 + |z|) ^ κ)
  have hgcont : Continuous g := by
    exact (lpKernelDeriv k).continuous.norm.mul
      (((Real.continuous_rpow_const hα0).comp continuous_abs).mul
        ((Real.continuous_rpow_const hκ).comp (continuous_const.add continuous_abs)))
  have hpowint : Integrable (fun z : ℝ ↦ |z| ^ (A + 1) * ‖lpKernelDeriv k z‖) volume := by
    simpa only [Real.norm_eq_abs] using (lpKernelDeriv k).integrable_pow_mul volume (A + 1)
  have hg : Integrable g volume := by
    apply (((lpKernelDeriv k).integrable.norm.add hpowint).const_mul ((3 : ℝ) ^ κ)).mono'
      hgcont.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [g]; positivity)]
    dsimp [g]
    nlinarith only [mul_le_mul_of_nonneg_left (hpoly z) (norm_nonneg (lpKernelDeriv k z))]
  let J := ∫ z : ℝ, g z
  have hJ : 0 ≤ J := integral_nonneg (fun z ↦ by dsimp [g]; positivity)
  refine ⟨J + 1, by positivity, ?_⟩
  intro N hN
  have hNpos : 0 < N := by linarith
  have hscale (z : ℝ) : ‖lpKernelD k N z‖ * (|z| ^ α * (2 + |z|) ^ κ) ≤
      N ^ ((k : ℝ) + 1 - α) * g (N * z) := by
    have hz : |z| ≤ |N * z| := by
      rw [abs_mul, abs_of_pos hNpos]
      exact le_mul_of_one_le_left (abs_nonneg z) hN
    calc
      ‖lpKernelD k N z‖ * (|z| ^ α * (2 + |z|) ^ κ) ≤
          ‖lpKernelD k N z‖ * (|z| ^ α * (2 + |N * z|) ^ κ) := by gcongr
      _ = N ^ ((k : ℝ) + 1 - α) * g (N * z) := by
        dsimp [g]
        rw [lpKernelD, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hNpos, abs_mul, abs_of_pos hNpos,
          Real.mul_rpow hNpos.le (abs_nonneg z), Real.rpow_sub hNpos,
          show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by simp, Real.rpow_natCast]
        field_simp
  have hint : Integrable (fun z : ℝ ↦ N ^ ((k : ℝ) + 1 - α) * g (N * z)) volume :=
    (hg.comp_mul_left' hNpos.ne').const_mul _
  have hintegral : (∫ z : ℝ, N ^ ((k : ℝ) + 1 - α) * g (N * z)) =
      N ^ ((k : ℝ) - α) * J := by
    rw [integral_const_mul, Measure.integral_comp_mul_left]
    simp only [abs_inv, abs_of_pos hNpos, smul_eq_mul]
    rw [show (k : ℝ) + 1 - α = ((k : ℝ) - α) + 1 by ring,
      Real.rpow_add hNpos, Real.rpow_one]
    dsimp [J]
    field_simp
  calc
    (∫⁻ z : ℝ, ‖lpKernelD k N z‖ₑ *
        ENNReal.ofReal (|z| ^ α * (2 + |z|) ^ κ)) =
        ∫⁻ z : ℝ, ENNReal.ofReal (‖lpKernelD k N z‖ *
          (|z| ^ α * (2 + |z|) ^ κ)) := by
      apply lintegral_congr_ae
      filter_upwards with z
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (N ^ ((k : ℝ) + 1 - α) * g (N * z)) :=
      lintegral_mono (fun z ↦ ENNReal.ofReal_le_ofReal (hscale z))
    _ = ENNReal.ofReal (∫ z : ℝ, N ^ ((k : ℝ) + 1 - α) * g (N * z)) :=
      (ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun z ↦ by dsimp [g]; positivity)).symm
    _ = ENNReal.ofReal (N ^ ((k : ℝ) - α) * J) := by rw [hintegral]
    _ ≤ ENNReal.ofReal ((J + 1) * N ^ ((k : ℝ) - α)) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [Real.rpow_pos_of_pos hNpos ((k : ℝ) - α)]

private theorem weightedL1_log_growth_lt_top (κ : ℝ) (hκ : 0 ≤ κ)
    (S : ℝ) (hS : 10 ≤ S) (B : ℝ) (hB : 0 ≤ B) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume)
    (hbound : ∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ κ) :
    weightedL1 (κ + 2) f < ∞ := by
  have hjpcont : Continuous jp := by unfold jp; fun_prop
  have hwcont : Continuous (fun x : ℝ ↦ jp x ^ (-(κ + 2))) :=
    hjpcont.rpow_const (fun x ↦ Or.inl (jp_pos x).ne')
  have hJ : Integrable (fun x : ℝ ↦ jp x ^ (-2 : ℝ)) volume := by
    have heq (x : ℝ) : jp x ^ (-2 : ℝ) = (1 + x ^ 2)⁻¹ := by
      rw [Real.rpow_neg (jp_pos x).le, Real.rpow_ofNat, jp_sq]
    exact integrable_inv_one_add_sq.congr (Filter.Eventually.of_forall fun x ↦ (heq x).symm)
  have hpoly (x : ℝ) : ‖f x‖ ≤ B * (S + 1) ^ κ * jp x ^ κ := by
    have hlog : Real.log (S + jp x) ≤ (S + 1) * jp x := by
      have h := Real.log_le_sub_one_of_pos (show 0 < S + jp x by linarith [jp_pos x])
      nlinarith [one_le_jp x]
    have hp := Real.rpow_le_rpow (by linarith [one_le_log_jp S x hS]) hlog hκ
    rw [Real.mul_rpow (by linarith : 0 ≤ S + 1) (jp_pos x).le] at hp
    nlinarith only [hbound x, mul_le_mul_of_nonneg_left hp hB]
  have hmajor (x : ℝ) : jp x ^ (-(κ + 2)) * ‖f x‖ ≤
      (B * (S + 1) ^ κ) * jp x ^ (-2 : ℝ) := by
    have hscale : jp x ^ (-(κ + 2)) * jp x ^ κ = jp x ^ (-2 : ℝ) := by
      rw [← Real.rpow_add (jp_pos x)]
      congr 1
      ring
    calc
      jp x ^ (-(κ + 2)) * ‖f x‖ ≤
          jp x ^ (-(κ + 2)) * (B * (S + 1) ^ κ * jp x ^ κ) :=
        mul_le_mul_of_nonneg_left (hpoly x) (Real.rpow_nonneg (jp_pos x).le _)
      _ = (B * (S + 1) ^ κ) * (jp x ^ (-(κ + 2)) * jp x ^ κ) := by ring
      _ = (B * (S + 1) ^ κ) * jp x ^ (-2 : ℝ) := by rw [hscale]
  have hi : Integrable (fun x : ℝ ↦ jp x ^ (-(κ + 2)) * ‖f x‖) volume := by
    apply (hJ.const_mul (B * (S + 1) ^ κ)).mono' (hwcont.aestronglyMeasurable.mul hf.norm)
    filter_upwards with x
    change ‖jp x ^ (-(κ + 2)) * ‖f x‖‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (jp_pos x).le _) (norm_nonneg _))]
    exact hmajor x
  have heq : weightedL1 (κ + 2) f =
      ENNReal.ofReal (∫ x : ℝ, jp x ^ (-(κ + 2)) * ‖f x‖) := by
    rw [weightedL1, ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x ↦
        mul_nonneg (Real.rpow_nonneg (jp_pos x).le _) (norm_nonneg _))]
    apply lintegral_congr_ae
    filter_upwards with x
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (jp_pos x).le _), ofReal_norm]
  rw [heq]
  exact ENNReal.ofReal_lt_top

private theorem lintegral_lowPassD_log_bound (k : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ S : ℝ, 10 ≤ S →
      ∀ B : ℝ, 0 ≤ B → ∀ f : ℝ → ℂ,
      (∀ y, ‖f y‖ ≤ B * Real.log (S + jp y) ^ κ) → ∀ x : ℝ,
      (∫⁻ y : ℝ, ‖lpKernelD k N (x - y) * f y‖ₑ) ≤
        ENNReal.ofReal (C * N ^ k * B * Real.log (S + jp x) ^ κ) := by
  obtain ⟨C, hC, hmoment⟩ :=
    lpKernelD_weighted_moment_bound k 0 κ (by norm_num) (by norm_num) hκ
  refine ⟨C, hC, ?_⟩
  intro N hN S hS B hB f hbound x
  have hNpos : 0 < N := by linarith
  have hBx : 0 ≤ B * Real.log (S + jp x) ^ κ :=
    mul_nonneg hB (Real.rpow_nonneg (by linarith [one_le_log_jp S x hS]) _)
  have hweight (y : ℝ) : ‖f y‖ ≤
      (B * Real.log (S + jp x) ^ κ) * (2 + |x - y|) ^ κ := by
    nlinarith only [hbound y, mul_le_mul_of_nonneg_left (log_jp_weight_le κ hκ S hS x y) hB]
  have hmeas : Measurable (fun z : ℝ ↦
      ‖lpKernelD k N z‖ₑ * ENNReal.ofReal ((2 + |z|) ^ κ)) := by
    have hk : Continuous (lpKernelD k N) := by
      change Continuous (fun z : ℝ ↦ (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * z))
      fun_prop
    exact (continuous_enorm.comp hk).measurable.mul
      (ENNReal.continuous_ofReal.comp
        ((Real.continuous_rpow_const hκ).comp (continuous_const.add continuous_abs))).measurable
  calc
    (∫⁻ y : ℝ, ‖lpKernelD k N (x - y) * f y‖ₑ) ≤
        ∫⁻ y : ℝ, ENNReal.ofReal (B * Real.log (S + jp x) ^ κ) *
          (‖lpKernelD k N (x - y)‖ₑ * ENNReal.ofReal ((2 + |x - y|) ^ κ)) := by
      apply lintegral_mono
      intro y
      change ‖lpKernelD k N (x - y) * f y‖ₑ ≤ _
      rw [enorm_mul, ← ofReal_norm (f y)]
      have h := mul_le_mul_right (ENNReal.ofReal_le_ofReal (hweight y))
        ‖lpKernelD k N (x - y)‖ₑ
      rw [ENNReal.ofReal_mul hBx] at h
      exact h.trans_eq (by ring)
    _ = ENNReal.ofReal (B * Real.log (S + jp x) ^ κ) *
        ∫⁻ z : ℝ, ‖lpKernelD k N z‖ₑ * ENNReal.ofReal ((2 + |z|) ^ κ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        (volume.measurePreserving_sub_left x).lintegral_comp hmeas]
    _ ≤ ENNReal.ofReal (B * Real.log (S + jp x) ^ κ) * ENNReal.ofReal (C * N ^ k) := by
      apply mul_le_mul_right
      simpa only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_natCast] using hmoment N hN
    _ = ENNReal.ofReal (C * N ^ k * B * Real.log (S + jp x) ^ κ) := by
      rw [← ENNReal.ofReal_mul hBx]
      congr 1
      ring

private theorem norm_lowPassD_log_bound (k : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ S : ℝ, 10 ≤ S →
      ∀ B : ℝ, 0 ≤ B → ∀ f : ℝ → ℂ,
      (∀ y, ‖f y‖ ≤ B * Real.log (S + jp y) ^ κ) → ∀ x : ℝ,
      ‖lowPassD k N f x‖ ≤ C * N ^ k * B * Real.log (S + jp x) ^ κ := by
  obtain ⟨C, hC, hbound⟩ := lintegral_lowPassD_log_bound k κ hκ
  refine ⟨C, hC, ?_⟩
  intro N hN S hS B hB f hf x
  have h := (enorm_integral_le_lintegral_enorm _).trans (hbound N hN S hS B hB f hf x)
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have := one_le_log_jp S x hS
    positivity)).mp h

private theorem integrable_lpKernelD_mul_of_log_bound (k : ℕ) (κ : ℝ) (hκ : 0 ≤ κ)
    (N : ℝ) (hN : 1 ≤ N) (S : ℝ) (hS : 10 ≤ S) (B : ℝ) (hB : 0 ≤ B)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hbound : ∀ y, ‖f y‖ ≤ B * Real.log (S + jp y) ^ κ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ lpKernelD k N (x - y) * f y) volume := by
  obtain ⟨C, _, hlintegral⟩ := lintegral_lowPassD_log_bound k κ hκ
  have hk : Continuous (fun y : ℝ ↦ lpKernelD k N (x - y)) := by
    change Continuous (fun y : ℝ ↦ (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * (x - y)))
    fun_prop
  refine ⟨hk.aestronglyMeasurable.mul hf, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  exact (hlintegral N hN S hS B hB f hbound x).trans_lt ENNReal.ofReal_lt_top

private theorem lowPassD_sub_of_log_bound (k : ℕ) (κ : ℝ) (hκ : 0 ≤ κ)
    (N : ℝ) (hN : 1 ≤ N) (S : ℝ) (hS : 10 ≤ S)
    (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (f g : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hfb : ∀ y, ‖f y‖ ≤ Bf * Real.log (S + jp y) ^ κ)
    (hgb : ∀ y, ‖g y‖ ≤ Bg * Real.log (S + jp y) ^ κ) (x : ℝ) :
    lowPassD k N (fun y ↦ f y - g y) x = lowPassD k N f x - lowPassD k N g x := by
  have hif := integrable_lpKernelD_mul_of_log_bound k κ hκ N hN S hS Bf hBf f hf hfb x
  have hig := integrable_lpKernelD_mul_of_log_bound k κ hκ N hN S hS Bg hBg g hg hgb x
  unfold lowPassD
  rw [show (fun y : ℝ ↦ lpKernelD k N (x - y) * (f y - g y)) =
      fun y ↦ lpKernelD k N (x - y) * f y - lpKernelD k N (x - y) * g y by
    funext y
    exact mul_sub _ _ _]
  exact integral_sub hif hig

private theorem lowPassD_sub_mean_eq_integral_of_log_bound
    (k : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) (N : ℝ) (hN : 1 ≤ N)
    (S : ℝ) (hS : 10 ≤ S) (B : ℝ) (hB : 0 ≤ B) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume)
    (hbound : ∀ y, ‖f y‖ ≤ B * Real.log (S + jp y) ^ κ) (x : ℝ) :
    lowPassD k N f x - (∫ z : ℝ, lpKernelD k N z) * f x =
      ∫ y : ℝ, lpKernelD k N (x - y) * (f y - f x) := by
  have hif := integrable_lpKernelD_mul_of_log_bound k κ hκ N hN S hS B hB f hf hbound x
  have hic : Integrable (fun y : ℝ ↦ lpKernelD k N (x - y) * f x) volume :=
    ((integrable_lpKernelD k N (by linarith)).comp_sub_left x).mul_const (f x)
  have hshift : (∫ y : ℝ, lpKernelD k N (x - y)) = ∫ z : ℝ, lpKernelD k N z := by
    simpa [Homeomorph.toMeasurableEquiv, Homeomorph.coe_subLeft] using
      (volume.measurePreserving_sub_left x).integral_comp'
        (f := (Homeomorph.subLeft x).toMeasurableEquiv) (lpKernelD k N)
  rw [show (fun y : ℝ ↦ lpKernelD k N (x - y) * (f y - f x)) =
      fun y ↦ lpKernelD k N (x - y) * f y - lpKernelD k N (x - y) * f x by
    funext y
    exact mul_sub _ _ _]
  rw [integral_sub hif hic, integral_mul_const, hshift]
  rfl

private theorem norm_lowPassD_dyadic_of_highPass_decay (a κ : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 10 ≤ S → ∀ B : ℝ, 0 ≤ B →
      ∀ f : ℝ → ℂ, Continuous f →
      (∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ κ) →
      (∀ N : ℝ, 1 ≤ N → ∀ x,
        N ^ a * ‖f x - lowPass N f x‖ ≤ B * Real.log (S + jp x) ^ κ) →
      ∀ j : ℕ, ∀ x : ℝ, ‖lowPassD 1 (2 ^ j) f x‖ ≤
        C * (2 ^ j : ℝ) ^ (1 - a) * B * Real.log (S + jp x) ^ κ := by
  obtain ⟨K, hK, hop⟩ := norm_lowPassD_log_bound 1 κ hκ
  let r := (2 : ℝ) ^ (1 - a)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  let C := K + 2 * K / (r - 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCK : K ≤ C := by
    dsimp [C]
    linarith [div_nonneg (by positivity : 0 ≤ 2 * K) (by linarith : 0 ≤ r - 1)]
  have hCr : C + 2 * K ≤ C * r := by
    have hdiv : (2 * K / (r - 1)) * (r - 1) = 2 * K :=
      div_mul_cancel₀ _ (by linarith)
    have hnonneg : 0 ≤ K * (r - 1) := mul_nonneg hK.le (by linarith)
    dsimp [C]
    nlinarith only [hdiv, hnonneg]
  refine ⟨C, hC, ?_⟩
  intro S hS B hB f hf hsup hdecay
  have hfm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hw := weightedL1_log_growth_lt_top κ hκ S hS B hB f hfm hsup
  have herr (M : ℝ) (hM : 1 ≤ M) (y : ℝ) :
      ‖f y - lowPass M f y‖ ≤ (B * M ^ (-a)) * Real.log (S + jp y) ^ κ := by
    have hMpos : 0 < M := by linarith
    have hcancel : M ^ (-a) * M ^ a = 1 := by
      rw [← Real.rpow_add hMpos, neg_add_cancel, Real.rpow_zero]
    calc
      ‖f y - lowPass M f y‖ = M ^ (-a) * (M ^ a * ‖f y - lowPass M f y‖) := by
        rw [← mul_assoc, hcancel, one_mul]
      _ ≤ M ^ (-a) * (B * Real.log (S + jp y) ^ κ) :=
        mul_le_mul_of_nonneg_left (hdecay M hM y) (Real.rpow_nonneg hMpos.le _)
      _ = (B * M ^ (-a)) * Real.log (S + jp y) ^ κ := by ring
  have hlowcont (M : ℝ) (hM : 1 ≤ M) : Continuous (lowPass M f) := by
    have heq : lowPassD 0 M f = lowPass M f := funext (lowPassD_zero M f)
    rw [← heq]
    exact continuous_lowPassD 0 M (by linarith) (κ + 2) f hfm hw
  have hlow (M : ℝ) (hM : 1 ≤ M) (y : ℝ) :
      ‖lowPass M f y‖ ≤ (2 * B) * Real.log (S + jp y) ^ κ := by
    have herror : ‖f y - lowPass M f y‖ ≤ B * Real.log (S + jp y) ^ κ :=
      (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow hM ha0.le)).trans
        (hdecay M hM y)
    have htr : ‖lowPass M f y‖ ≤ ‖f y‖ + ‖f y - lowPass M f y‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (f y) (f y - lowPass M f y)
    linarith [hsup y]
  intro j
  induction j with
  | zero =>
      intro x
      have hxlog : 0 ≤ Real.log (S + jp x) ^ κ :=
        Real.rpow_nonneg (by linarith [one_le_log_jp S x hS]) _
      simp only [pow_zero, Real.one_rpow]
      calc
        ‖lowPassD 1 1 f x‖ ≤ K * B * Real.log (S + jp x) ^ κ := by
          simpa only [pow_one, mul_one] using hop 1 (by norm_num) S hS B hB f hsup x
        _ ≤ C * 1 * B * Real.log (S + jp x) ^ κ := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hB) hxlog
  | succ j ih =>
      intro x
      let M : ℝ := 2 ^ j
      let L : ℝ := 2 ^ (j + 1)
      have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
      have hMpos : 0 < M := by linarith
      have hLM : L = 2 * M := by dsimp [L, M]; rw [pow_succ]; ring
      have hL : 1 ≤ L := by rw [hLM]; linarith
      have hsub : lowPassD 1 L (fun y ↦ f y - lowPass M f y) x =
          lowPassD 1 L f x - lowPassD 1 M f x := by
        rw [lowPassD_sub_of_log_bound 1 κ hκ L hL S hS B (2 * B) hB (by positivity)
          f (lowPass M f) hfm (hlowcont M hM).aestronglyMeasurable hsup (hlow M hM) x]
        rw [lowPassD_lowPass_of_le 1 M L hMpos (by rw [hLM]; nlinarith)
          (κ + 2) f hfm hw x]
      have heq : lowPassD 1 L f x = lowPassD 1 M f x +
          lowPassD 1 L (fun y ↦ f y - lowPass M f y) x := by rw [hsub]; ring
      have herror := hop L hL S hS (B * M ^ (-a)) (by positivity)
        (fun y ↦ f y - lowPass M f y) (herr M hM) x
      simp only [pow_one] at herror
      have hMscale : M * M ^ (-a) = M ^ (1 - a) := by
        nth_rw 1 [← Real.rpow_one M]
        rw [← Real.rpow_add hMpos]
        congr 1
      have hLscale : L ^ (1 - a) = r * M ^ (1 - a) := by
        rw [hLM, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hMpos.le]
      have hxlog : 0 ≤ Real.log (S + jp x) ^ κ :=
        Real.rpow_nonneg (by linarith [one_le_log_jp S x hS]) _
      calc
        ‖lowPassD 1 L f x‖ ≤ ‖lowPassD 1 M f x‖ +
            ‖lowPassD 1 L (fun y ↦ f y - lowPass M f y) x‖ := by
          rw [heq]
          exact norm_add_le _ _
        _ ≤ C * M ^ (1 - a) * B * Real.log (S + jp x) ^ κ +
            K * L * (B * M ^ (-a)) * Real.log (S + jp x) ^ κ :=
          add_le_add (ih x) herror
        _ = (C + 2 * K) * M ^ (1 - a) * B * Real.log (S + jp x) ^ κ := by
          rw [hLM]
          calc
            _ = (C * M ^ (1 - a) + 2 * K * (M * M ^ (-a))) *
                B * Real.log (S + jp x) ^ κ := by ring
            _ = _ := by rw [hMscale]; ring
        _ ≤ (C * r) * M ^ (1 - a) * B * Real.log (S + jp x) ^ κ := by gcongr
        _ = C * L ^ (1 - a) * B * Real.log (S + jp x) ^ κ := by rw [hLscale]; ring

/-- High-pass decay with a logarithmic weight implies a local Hölder bound. -/
theorem holderNorm_le_of_highPass_decay (a κ : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 10 ≤ S → ∀ B : ℝ, 0 ≤ B → ∀ f : ℝ → ℂ,
      Continuous f →
      (∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ κ) →
      (∀ N : ℝ, 1 ≤ N → ∀ x,
        N ^ a * ‖f x - lowPass N f x‖ ≤ B * Real.log (S + jp x) ^ κ) →
      ∀ x₀ : ℝ, holderNorm a (Set.Icc (x₀ - 1) (x₀ + 1)) f ≤
        ENNReal.ofReal (C * B * Real.log (S + jp x₀) ^ κ) := by
  obtain ⟨D, hD, hgrad⟩ := norm_lowPassD_dyadic_of_highPass_decay a κ ha0 ha1 hκ
  let J := (3 : ℝ) ^ κ
  let C := (1 + 2 * (2 : ℝ) ^ a + D) * J
  have hJ : 0 < J := by dsimp [J]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro S hS B hB f hf hsup hdecay x₀
  let w := Real.log (S + jp x₀) ^ κ
  let I := Set.Icc (x₀ - 1) (x₀ + 1)
  have hw : 0 ≤ w := Real.rpow_nonneg (by linarith [one_le_log_jp S x₀ hS]) _
  have hweight (z : ℝ) (hz : z ∈ I) : Real.log (S + jp z) ^ κ ≤ J * w := by
    have hdist : |x₀ - z| ≤ 1 := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
    calc
      Real.log (S + jp z) ^ κ ≤ w * (2 + |x₀ - z|) ^ κ :=
        log_jp_weight_le κ hκ S hS x₀ z
      _ ≤ w * (3 : ℝ) ^ κ := by gcongr; linarith
      _ = J * w := by dsimp [J]; ring
  have hlocal (z : ℝ) (hz : z ∈ I) : ‖f z‖ ≤ J * B * w := by
    nlinarith only [hsup z, mul_le_mul_of_nonneg_left (hweight z hz) hB]
  have hfm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hW := weightedL1_log_growth_lt_top κ hκ S hS B hB f hfm hsup
  have hdiff (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I)
      (hxy0 : 0 < |x - y|) (hxy1 : |x - y| ≤ 1) :
      ‖f x - f y‖ ≤ ((2 * (2 : ℝ) ^ a + D) * J * B * w) * |x - y| ^ a := by
    have hinv : 1 ≤ |x - y|⁻¹ := by
      simpa only [inv_one] using (inv_le_inv₀ zero_lt_one hxy0).2 hxy1
    obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near hinv (by norm_num : (1 : ℝ) < 2)
    let N : ℝ := 2 ^ j
    have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
    have hNpos : 0 < N := by linarith
    have hNh : N * |x - y| ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hjlo hxy0.le
      simpa only [inv_mul_cancel₀ hxy0.ne'] using h
    have h2Nh : 1 < 2 * N * |x - y| := by
      have h := mul_lt_mul_of_pos_right hjhi hxy0
      simpa only [inv_mul_cancel₀ hxy0.ne', pow_succ, mul_assoc, mul_comm, N] using h
    have hNinv : N⁻¹ ≤ 2 * |x - y| := by
      apply (inv_le_iff_one_le_mul₀' hNpos).2
      nlinarith only [h2Nh]
    have herrorfac : N ^ (-a) ≤ (2 : ℝ) ^ a * |x - y| ^ a := by
      rw [Real.rpow_neg hNpos.le, ← Real.inv_rpow hNpos.le]
      have h := Real.rpow_le_rpow (inv_nonneg.mpr hNpos.le) hNinv ha0.le
      simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hxy0.le] using h
    have hgradfac : N ^ (1 - a) * |x - y| ≤ |x - y| ^ a := by
      have h := Real.rpow_le_one (mul_nonneg hNpos.le hxy0.le) hNh
        (show 0 ≤ 1 - a by linarith)
      rw [Real.mul_rpow hNpos.le hxy0.le] at h
      have hexp : |x - y| ^ (1 - a) * |x - y| ^ a = |x - y| := by
        rw [← Real.rpow_add hxy0, sub_add_cancel, Real.rpow_one]
      calc
        N ^ (1 - a) * |x - y| =
            (N ^ (1 - a) * |x - y| ^ (1 - a)) * |x - y| ^ a := by
          rw [mul_assoc, hexp]
        _ ≤ 1 * |x - y| ^ a := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hxy0.le _)
        _ = |x - y| ^ a := one_mul _
    have herr (z : ℝ) (hz : z ∈ I) :
        ‖f z - lowPass N f z‖ ≤ B * (J * w) * ((2 : ℝ) ^ a * |x - y| ^ a) := by
      have he : ‖f z - lowPass N f z‖ ≤
          (B * Real.log (S + jp z) ^ κ) / N ^ a := by
        apply (le_div_iff₀ (Real.rpow_pos_of_pos hNpos a)).2
        simpa only [mul_comm] using hdecay N hN z
      rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le] at he
      exact he.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hweight z hz) hB) herrorfac
        (Real.rpow_nonneg hNpos.le _) (by positivity))
    have hderiv (t : ℝ) : HasDerivAt (lowPass N f) (lowPassD 1 N f t) t := by
      have heq : lowPassD 0 N f = lowPass N f := funext (lowPassD_zero N f)
      rw [← heq]
      exact hasDerivAt_lowPassD 0 N hNpos (κ + 2) f hfm hW t
    have hderivbound (t : ℝ) (ht : t ∈ I) :
        ‖lowPassD 1 N f t‖ ≤ D * N ^ (1 - a) * B * (J * w) := by
      exact (hgrad S hS B hB f hf hsup hdecay j t).trans
        (mul_le_mul_of_nonneg_left (hweight t ht) (by positivity))
    have hlip : ‖lowPass N f x - lowPass N f y‖ ≤
        (D * N ^ (1 - a) * B * (J * w)) * |x - y| := by
      simpa only [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t _ ↦ (hderiv t).hasDerivWithinAt) hderivbound (convex_Icc _ _) hy hx
    have htr : ‖f x - f y‖ ≤ ‖f x - lowPass N f x‖ +
        ‖lowPass N f x - lowPass N f y‖ + ‖f y - lowPass N f y‖ := by
      have heq : f x - f y = (f x - lowPass N f x) +
          (lowPass N f x - lowPass N f y) - (f y - lowPass N f y) := by ring
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc
      ‖f x - f y‖ ≤ B * (J * w) * ((2 : ℝ) ^ a * |x - y| ^ a) +
          (D * N ^ (1 - a) * B * (J * w)) * |x - y| +
            B * (J * w) * ((2 : ℝ) ^ a * |x - y| ^ a) :=
        htr.trans (add_le_add (add_le_add (herr x hx) hlip) (herr y hy))
      _ = 2 * (2 : ℝ) ^ a * J * B * w * |x - y| ^ a +
          (D * B * J * w) * (N ^ (1 - a) * |x - y|) := by ring
      _ ≤ 2 * (2 : ℝ) ^ a * J * B * w * |x - y| ^ a +
          (D * B * J * w) * |x - y| ^ a := by gcongr
      _ = ((2 * (2 : ℝ) ^ a + D) * J * B * w) * |x - y| ^ a := by ring
  have h := holderNorm_le_of_bounds a I f (J * B * w)
    ((2 * (2 : ℝ) ^ a + D) * J * B * w) (by positivity) (by positivity) hlocal hdiff
  refine h.trans_eq ?_
  congr 1
  dsimp [C, w]
  ring

private theorem norm_lowPassD_sub_mean_of_log_holder (k : ℕ) (a κ : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 10 ≤ S → ∀ B : ℝ, 0 ≤ B →
      ∀ f : ℝ → ℂ, Continuous f →
      (∀ x₀ : ℝ, holderNorm a (Set.Icc (x₀ - 1) (x₀ + 1)) f ≤
        ENNReal.ofReal (B * Real.log (S + jp x₀) ^ κ)) →
      ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ,
      N ^ (a - k) * ‖lowPassD k N f x - (∫ z : ℝ, lpKernelD k N z) * f x‖ ≤
        C * B * Real.log (S + jp x) ^ κ := by
  obtain ⟨K, hK, hmoment⟩ := lpKernelD_weighted_moment_bound k a κ ha0.le ha1.le hκ
  refine ⟨2 * K, by positivity, ?_⟩
  intro S hS B hB f hf hholder N hN x
  have hNpos : 0 < N := by linarith
  have hweight (z : ℝ) : 0 ≤ B * Real.log (S + jp z) ^ κ :=
    mul_nonneg hB (Real.rpow_nonneg (by linarith [one_le_log_jp S z hS]) _)
  have hsup (z : ℝ) : ‖f z‖ ≤ B * Real.log (S + jp z) ^ κ :=
    norm_le_of_holderNorm_le a (Set.Icc (z - 1) (z + 1)) f _ (hweight z)
      (hholder z) z ⟨by linarith, by linarith⟩
  let w := Real.log (S + jp x) ^ κ
  have hw : 0 ≤ w := Real.rpow_nonneg (by linarith [one_le_log_jp S x hS]) _
  have hdiff (y : ℝ) : ‖f y - f x‖ ≤
      (2 * B * w) * (|x - y| ^ a * (2 + |x - y|) ^ κ) := by
    have hbr : 1 ≤ (2 + |x - y|) ^ κ := Real.one_le_rpow (by linarith [abs_nonneg (x - y)]) hκ
    by_cases hsmall : |x - y| ≤ 1
    · have hy : y ∈ Set.Icc (x - 1) (x + 1) := by
        have hab := abs_le.mp hsmall
        constructor <;> linarith [hab.1, hab.2]
      have hd := norm_sub_le_of_holderNorm_le a ha0.le (Set.Icc (x - 1) (x + 1)) f
        (B * w) (hweight x) (hholder x) y x hy ⟨by linarith, by linarith⟩
      rw [abs_sub_comm y x] at hd
      calc
        ‖f y - f x‖ ≤ 2 * (B * w) * |x - y| ^ a := hd
        _ ≤ (2 * B * w * |x - y| ^ a) * (2 + |x - y|) ^ κ := by
          simpa only [mul_assoc] using le_mul_of_one_le_right
            (by positivity : 0 ≤ 2 * (B * w) * |x - y| ^ a) hbr
        _ = (2 * B * w) * (|x - y| ^ a * (2 + |x - y|) ^ κ) := by ring
    · have hda : 1 ≤ |x - y| ^ a :=
        Real.one_le_rpow (lt_of_not_ge hsmall).le ha0.le
      have hprod : (2 + |x - y|) ^ κ ≤ |x - y| ^ a * (2 + |x - y|) ^ κ :=
        le_mul_of_one_le_left (by positivity) hda
      have hprod1 : 1 ≤ |x - y| ^ a * (2 + |x - y|) ^ κ := hbr.trans hprod
      have hwy := log_jp_weight_le κ hκ S hS x y
      have hfirst := mul_le_mul_of_nonneg_left hprod (mul_nonneg hB hw)
      have hsecond := le_mul_of_one_le_right (mul_nonneg hB hw) hprod1
      have htr := norm_sub_le (f y) (f x)
      nlinarith only [htr, hsup y, hsup x, mul_le_mul_of_nonneg_left hwy hB,
        hfirst, hsecond]
  have hmeas : Measurable (fun z : ℝ ↦ ‖lpKernelD k N z‖ₑ *
      ENNReal.ofReal (|z| ^ a * (2 + |z|) ^ κ)) := by
    have hk : Continuous (lpKernelD k N) := by
      change Continuous (fun z : ℝ ↦ (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * z))
      fun_prop
    exact (continuous_enorm.comp hk).measurable.mul
      (ENNReal.continuous_ofReal.comp
        (((Real.continuous_rpow_const ha0.le).comp continuous_abs).mul
          ((Real.continuous_rpow_const hκ).comp (continuous_const.add continuous_abs)))).measurable
  have hnorm : ‖lowPassD k N f x - (∫ z : ℝ, lpKernelD k N z) * f x‖ₑ ≤
      ENNReal.ofReal ((2 * B * w) * (K * N ^ ((k : ℝ) - a))) := by
    rw [lowPassD_sub_mean_eq_integral_of_log_bound k κ hκ N hN S hS B hB f
      hf.aestronglyMeasurable hsup x]
    calc
      _ ≤ ∫⁻ y : ℝ, ‖lpKernelD k N (x - y) * (f y - f x)‖ₑ :=
        enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (2 * B * w) * (‖lpKernelD k N (x - y)‖ₑ *
          ENNReal.ofReal (|x - y| ^ a * (2 + |x - y|) ^ κ)) := by
        apply lintegral_mono
        intro y
        change ‖lpKernelD k N (x - y) * (f y - f x)‖ₑ ≤ _
        rw [enorm_mul, ← ofReal_norm (f y - f x)]
        have h := mul_le_mul_right (ENNReal.ofReal_le_ofReal (hdiff y))
          ‖lpKernelD k N (x - y)‖ₑ
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B * w)] at h
        exact h.trans_eq (by ring)
      _ = ENNReal.ofReal (2 * B * w) *
          ∫⁻ z : ℝ, ‖lpKernelD k N z‖ₑ *
            ENNReal.ofReal (|z| ^ a * (2 + |z|) ^ κ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          (volume.measurePreserving_sub_left x).lintegral_comp hmeas]
      _ ≤ ENNReal.ofReal (2 * B * w) * ENNReal.ofReal (K * N ^ ((k : ℝ) - a)) :=
        mul_le_mul_right (hmoment N hN) _
      _ = ENNReal.ofReal ((2 * B * w) * (K * N ^ ((k : ℝ) - a))) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B * w)]
  rw [← ofReal_norm] at hnorm
  have hn := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnorm
  have hscale : N ^ (a - k) * N ^ ((k : ℝ) - a) = 1 := by
    rw [← Real.rpow_add hNpos, show a - (k : ℝ) + ((k : ℝ) - a) = 0 by ring,
      Real.rpow_zero]
  calc
    N ^ (a - k) * ‖lowPassD k N f x - (∫ z : ℝ, lpKernelD k N z) * f x‖ ≤
        N ^ (a - k) * ((2 * B * w) * (K * N ^ ((k : ℝ) - a))) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = (2 * K * B * w) * (N ^ (a - k) * N ^ ((k : ℝ) - a)) := by ring
    _ = (2 * K) * B * Real.log (S + jp x) ^ κ := by rw [hscale, mul_one]

/-- The high-pass estimate with local logarithmically weighted Hölder input. -/
theorem norm_sub_lowPass_le_of_holder (a κ : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 10 ≤ S → ∀ B : ℝ, 0 ≤ B → ∀ f : ℝ → ℂ,
      Continuous f →
      (∀ x₀ : ℝ, holderNorm a (Set.Icc (x₀ - 1) (x₀ + 1)) f ≤
        ENNReal.ofReal (B * Real.log (S + jp x₀) ^ κ)) →
      ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ,
        N ^ a * ‖f x - lowPass N f x‖ ≤ C * B * Real.log (S + jp x) ^ κ := by
  obtain ⟨C, hC, hbound⟩ := norm_lowPassD_sub_mean_of_log_holder 0 a κ ha0 ha1 hκ
  refine ⟨C, hC, ?_⟩
  intro S hS B hB f hf hholder N hN x
  have hm : (∫ z : ℝ, lpKernelD 0 N z) = 1 := by
    simp_rw [lpKernelD_zero]
    exact integral_lpKernel N (by linarith)
  have h := hbound S hS B hB f hf hholder N hN x
  rw [hm, one_mul, lowPassD_zero, Nat.cast_zero, sub_zero, norm_sub_rev] at h
  exact h

/-- The derivative estimate with local logarithmically weighted Hölder input. -/
theorem norm_lowPassD_one_le_of_holder (a κ : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 10 ≤ S → ∀ B : ℝ, 0 ≤ B → ∀ f : ℝ → ℂ,
      Continuous f →
      (∀ x₀ : ℝ, holderNorm a (Set.Icc (x₀ - 1) (x₀ + 1)) f ≤
        ENNReal.ofReal (B * Real.log (S + jp x₀) ^ κ)) →
      ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ,
        N ^ (a - 1) * ‖lowPassD 1 N f x‖ ≤ C * B * Real.log (S + jp x) ^ κ := by
  obtain ⟨C, hC, hbound⟩ := norm_lowPassD_sub_mean_of_log_holder 1 a κ ha0 ha1 hκ
  refine ⟨C, hC, ?_⟩
  intro S hS B hB f hf hholder N hN x
  have hm : (∫ z : ℝ, lpKernelD 1 N z) = 0 :=
    integral_lpKernelD_succ 0 N (by linarith)
  have h := hbound S hS B hB f hf hholder N hN x
  simpa only [hm, zero_mul, sub_zero, Nat.cast_one] using h

end InfiniteVolume

end
