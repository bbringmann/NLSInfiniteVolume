module

public import InfiniteVolume.LittlewoodPaley.Bernstein
public import InfiniteVolume.LittlewoodPaley.Norms

import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Local constancy for Littlewood--Paley blocks
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private lemma jp_le_one_add_abs (x : ℝ) : jp x ≤ 1 + |x| := by
  unfold jp
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have habs : 0 ≤ |x| := abs_nonneg x
    nlinarith [sq_abs x, habs]

private lemma one_le_two_rpow_nat (j : ℕ) : 1 ≤ (2 ^ j : ℝ) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
      have hmul := mul_le_mul ih (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (2 ^ j : ℝ))
      simpa [pow_succ] using hmul

private theorem lpKernel_sub_weighted_estimate (D : ℝ) (hD : 2 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ N : ℝ, 1 ≤ N →
      ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
        |x - y| ≤ N⁻¹ → ∀ z : ℝ,
          ‖lpKernel N (x - z) - lpKernel N (y - z)‖ ≤
            C * (R * N) ^ D * |x - y| * jp z ^ (-D) := by
  let A : ℕ := Nat.ceil D
  have hA : D ≤ (A : ℝ) := by dsimp [A]; exact Nat.le_ceil D
  obtain ⟨K, hK, hkernel⟩ := lpKernel_sub_norm_le A
  let C : ℝ := K * 2 ^ (D / 2) * 2 ^ D + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R hR N hN x hx y hy hxy z
  have hD0 : 0 ≤ D := by linarith
  have hNpos : 0 < N := by linarith
  have hxabs : |x| ≤ R := by
    rcases hx with ⟨hx₁, hx₂⟩
    rw [abs_le]
    constructor <;> linarith
  have hjpx : jp x ≤ 2 * R := by
    calc
      jp x ≤ 1 + |x| := jp_le_one_add_abs x
      _ ≤ 2 * R := by linarith
  have hju : jp (z - x) ≤ 1 + N * |x - z| := by
    calc
      jp (z - x) ≤ 1 + |z - x| := jp_le_one_add_abs _
      _ ≤ 1 + N * |x - z| := by
        rw [abs_sub_comm z x]
        nlinarith [mul_nonneg (sub_nonneg.mpr hN) (abs_nonneg (x - z))]
  have hden : 0 < 1 + N * |x - z| := by positivity
  have hju0 : 0 ≤ jp (z - x) := by unfold jp; positivity
  have hpowD : jp (z - x) ^ D ≤ (1 + N * |x - z|) ^ D :=
    Real.rpow_le_rpow hju0 hju hD0
  have hpowAreal : (1 + N * |x - z|) ^ D ≤
      (1 + N * |x - z|) ^ (A : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le
      (by nlinarith [mul_nonneg (le_of_lt hNpos) (abs_nonneg (x - z))]) hA
  have hpowA : jp (z - x) ^ D ≤ (1 + N * |x - z|) ^ A := by
    simpa only [Real.rpow_natCast] using hpowD.trans hpowAreal
  have hratio : jp (z - x) ^ D / (1 + N * |x - z|) ^ A ≤ 1 :=
    (div_le_one (by positivity)).2 hpowA
  have hpeetre := jp_rpow_le_peetre D hD0 x z
  have hsubdist : |(x - z) - (y - z)| = |x - y| := by congr 1; ring
  have hsub := hkernel N (by linarith) (x - z) (y - z) (by
    rw [hsubdist]
    exact hxy)
  have hjpz0 : 0 ≤ jp z := by unfold jp; positivity
  have hjpx0 : 0 ≤ jp x := by unfold jp; positivity
  have hweight :
      ‖lpKernel N (x - z) - lpKernel N (y - z)‖ * jp z ^ D ≤
        C * (R * N) ^ D * |x - y| := by
    calc
      ‖lpKernel N (x - z) - lpKernel N (y - z)‖ * jp z ^ D ≤
          (K * N ^ 2 * |x - y| / (1 + N * |x - z|) ^ A) *
            (2 ^ (D / 2) * jp x ^ D * jp (z - x) ^ D) :=
        mul_le_mul (by simpa [hsubdist] using hsub) hpeetre
          (Real.rpow_nonneg hjpz0 D) (by positivity)
      _ = K * N ^ 2 * |x - y| * 2 ^ (D / 2) * jp x ^ D *
            (jp (z - x) ^ D / (1 + N * |x - z|) ^ A) := by
        field_simp
      _ ≤ K * N ^ 2 * |x - y| * 2 ^ (D / 2) * jp x ^ D := by
        have hfac : 0 ≤ K * N ^ 2 * |x - y| * 2 ^ (D / 2) * jp x ^ D := by positivity
        calc
          K * N ^ 2 * |x - y| * 2 ^ (D / 2) * jp x ^ D *
              (jp (z - x) ^ D / (1 + N * |x - z|) ^ A) ≤
            K * N ^ 2 * |x - y| * 2 ^ (D / 2) * jp x ^ D * 1 :=
              mul_le_mul_of_nonneg_left hratio hfac
          _ = K * N ^ 2 * |x - y| * 2 ^ (D / 2) * jp x ^ D := by ring
      _ ≤ K * N ^ D * |x - y| * 2 ^ (D / 2) * (2 * R) ^ D := by
        gcongr
        have hNpowR : N ^ (2 : ℝ) ≤ N ^ D :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hD
        rw [← Real.rpow_natCast]
        exact hNpowR
      _ = (K * 2 ^ (D / 2) * 2 ^ D) * (R * N) ^ D * |x - y| := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        ring
      _ ≤ C * (R * N) ^ D * |x - y| := by
        dsimp [C]
        have hnonneg : 0 ≤ (R * N) ^ D * |x - y| := by positivity
        gcongr
        linarith
  have hjpz : 0 < jp z := by
    unfold jp
    positivity
  have hdiv :
      ‖lpKernel N (x - z) - lpKernel N (y - z)‖ ≤
        C * (R * N) ^ D * |x - y| / jp z ^ D := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hjpz D)).2
    simpa [mul_comm, mul_left_comm, mul_assoc] using hweight
  calc
    ‖lpKernel N (x - z) - lpKernel N (y - z)‖ ≤
        C * (R * N) ^ D * |x - y| / jp z ^ D := hdiv
    _ = C * (R * N) ^ D * |x - y| * jp z ^ (-D) := by
      rw [Real.rpow_neg hjpz.le]
      ring

private theorem lpKernel_weighted_estimate (D : ℝ) (hD : 0 ≤ D)
    (N x : ℝ) (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, ‖lpKernel N (x - z)‖ ≤ C * jp z ^ (-D) := by
  let A : ℕ := Nat.ceil D
  have hA : D ≤ (A : ℝ) := by dsimp [A]; exact Nat.le_ceil D
  obtain ⟨K, hK, hkernel⟩ := lpKernel_norm_le A
  let C : ℝ := K * N * 2 ^ (D / 2) * jp x ^ D + 1
  have hC : 0 < C := by
    have hpx0 : 0 ≤ jp x := by unfold jp; positivity
    have hpow0 : 0 ≤ jp x ^ D := Real.rpow_nonneg hpx0 D
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro z
  have hNpos : 0 < N := by linarith
  have hju : jp (z - x) ≤ 1 + N * |x - z| := by
    calc
      jp (z - x) ≤ 1 + |z - x| := jp_le_one_add_abs _
      _ ≤ 1 + N * |x - z| := by
        rw [abs_sub_comm z x]
        nlinarith [mul_nonneg (sub_nonneg.mpr hN) (abs_nonneg (x - z))]
  have hden : 0 < 1 + N * |x - z| := by positivity
  have hju0 : 0 ≤ jp (z - x) := by unfold jp; positivity
  have hpowD : jp (z - x) ^ D ≤ (1 + N * |x - z|) ^ D :=
    Real.rpow_le_rpow hju0 hju hD
  have hpowAreal : (1 + N * |x - z|) ^ D ≤
      (1 + N * |x - z|) ^ (A : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le
      (by nlinarith [mul_nonneg (le_of_lt hNpos) (abs_nonneg (x - z))]) hA
  have hpowA : jp (z - x) ^ D ≤ (1 + N * |x - z|) ^ A := by
    simpa only [Real.rpow_natCast] using hpowD.trans hpowAreal
  have hratio : jp (z - x) ^ D / (1 + N * |x - z|) ^ A ≤ 1 :=
    (div_le_one (by positivity)).2 hpowA
  have hpeetre := jp_rpow_le_peetre D hD x z
  have hjpz0 : 0 ≤ jp z := by unfold jp; positivity
  have hpx0 : 0 ≤ jp x := by unfold jp; positivity
  have hkernel' := hkernel N hNpos (x - z)
  have hweight : ‖lpKernel N (x - z)‖ * jp z ^ D ≤ K * N * 2 ^ (D / 2) * jp x ^ D := by
    calc
      ‖lpKernel N (x - z)‖ * jp z ^ D ≤
          (K * N / (1 + N * |x - z|) ^ A) *
            (2 ^ (D / 2) * jp x ^ D * jp (z - x) ^ D) :=
        mul_le_mul hkernel' hpeetre (Real.rpow_nonneg hjpz0 D) (by positivity)
      _ = K * N * 2 ^ (D / 2) * jp x ^ D *
            (jp (z - x) ^ D / (1 + N * |x - z|) ^ A) := by
        field_simp
      _ ≤ K * N * 2 ^ (D / 2) * jp x ^ D := by
        have hfac : 0 ≤ K * N * 2 ^ (D / 2) * jp x ^ D := by positivity
        calc
          K * N * 2 ^ (D / 2) * jp x ^ D *
              (jp (z - x) ^ D / (1 + N * |x - z|) ^ A) ≤
            K * N * 2 ^ (D / 2) * jp x ^ D * 1 :=
              mul_le_mul_of_nonneg_left hratio hfac
          _ = K * N * 2 ^ (D / 2) * jp x ^ D := by ring
  have hdiv : ‖lpKernel N (x - z)‖ ≤
      C / jp z ^ D := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (by unfold jp; positivity) D)).2
    calc
      ‖lpKernel N (x - z)‖ * jp z ^ D ≤ K * N * 2 ^ (D / 2) * jp x ^ D := hweight
      _ ≤ C := by dsimp [C]; linarith
  calc
    ‖lpKernel N (x - z)‖ ≤ C / jp z ^ D := hdiv
    _ = C * jp z ^ (-D) := by
      rw [Real.rpow_neg (by unfold jp; positivity)]
      ring

private theorem integrable_lpKernel_mul_weightedL1
    (D : ℝ) (hD : 0 ≤ D) (N x : ℝ) (hN : 1 ≤ N)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hw : weightedL1 D f < ∞) :
    Integrable (fun z : ℝ ↦ lpKernel N (x - z) * f z) volume := by
  obtain ⟨C, hC, hkernel⟩ := lpKernel_weighted_estimate D hD N x hN
  have hcont : Continuous (fun z : ℝ ↦ lpKernel N (x - z)) := by
    have hk : Continuous (lpKernel N) := by
      change Continuous (fun z : ℝ ↦ (N : ℂ) * lpKernelOne (N * z))
      fun_prop
    exact hk.comp (continuous_const.sub continuous_id)
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ lpKernel N (x - z) * f z) volume :=
    hcont.aestronglyMeasurable.mul hf
  have hbound : ∫⁻ z, ‖lpKernel N (x - z) * f z‖ₑ ≤
      ENNReal.ofReal C * weightedL1 D f := by
    calc
      ∫⁻ z, ‖lpKernel N (x - z) * f z‖ₑ ≤
          ∫⁻ z, ENNReal.ofReal C *
            (ENNReal.ofReal (jp z ^ (-D)) * ‖f z‖ₑ) := by
        apply lintegral_mono
        intro z
        change ‖lpKernel N (x - z) * f z‖ₑ ≤ _
        rw [enorm_mul]
        calc
          ‖lpKernel N (x - z)‖ₑ * ‖f z‖ₑ =
              ENNReal.ofReal ‖lpKernel N (x - z)‖ * ‖f z‖ₑ := by rw [← ofReal_norm]
          _ ≤ ENNReal.ofReal (C * jp z ^ (-D)) * ‖f z‖ₑ :=
            mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (hkernel z)) (by positivity)
          _ = ENNReal.ofReal C *
                (ENNReal.ofReal (jp z ^ (-D)) * ‖f z‖ₑ) := by
            rw [ENNReal.ofReal_mul hC.le]
            ring
      _ = ENNReal.ofReal C * weightedL1 D f := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, weightedL1]
  have hfinite : HasFiniteIntegral (fun z : ℝ ↦ lpKernel N (x - z) * f z) volume := by
    rw [hasFiniteIntegral_iff_enorm]
    exact lt_of_le_of_lt hbound
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top) hw)
  exact ⟨hmeas, hfinite⟩

private theorem norm_lowPass_sub_weighted (D : ℝ) (hD : 2 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ N : ℝ, 1 ≤ N →
      ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume →
        ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
          |x - y| ≤ N⁻¹ →
            ‖lowPass N f x - lowPass N f y‖ₑ ≤
              ENNReal.ofReal (C * (R * N) ^ D * |x - y|) * weightedL1 D f := by
  obtain ⟨C, hC, hkernel⟩ := lpKernel_sub_weighted_estimate D hD
  refine ⟨C, hC, ?_⟩
  intro R hR N hN f hf x hx y hy hxy
  by_cases hzero : |x - y| = 0
  · have hxy' : x = y := sub_eq_zero.mp (abs_eq_zero.mp hzero)
    subst y
    simp
  · by_cases htop : weightedL1 D f = ∞
    · have hdist : 0 < |x - y| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero)
      have hRN : 0 < R * N := mul_pos (by linarith) (by linarith)
      have hcoef : 0 < C * (R * N) ^ D * |x - y| := by
        exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos hRN D)) hdist
      have hcoef0 : ENNReal.ofReal (C * (R * N) ^ D * |x - y|) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hcoef).ne'
      rw [htop]
      simp [hcoef0]
    · have hw : weightedL1 D f < ∞ := lt_top_iff_ne_top.mpr htop
      have hix := integrable_lpKernel_mul_weightedL1 D (by linarith) N x hN f hf hw
      have hiy := integrable_lpKernel_mul_weightedL1 D (by linarith) N y hN f hf hw
      have hsplit :
          (∫ z, (lpKernel N (x - z) - lpKernel N (y - z)) * f z) =
            lowPass N f x - lowPass N f y := by
        change (∫ z, (lpKernel N (x - z) - lpKernel N (y - z)) * f z) =
          (∫ z, lpKernel N (x - z) * f z) - (∫ z, lpKernel N (y - z) * f z)
        rw [show (fun z : ℝ ↦ (lpKernel N (x - z) - lpKernel N (y - z)) * f z) =
          (fun z : ℝ ↦ lpKernel N (x - z) * f z - lpKernel N (y - z) * f z) by
            funext z
            ring]
        exact integral_sub hix hiy
      have hB : 0 < C * (R * N) ^ D * |x - y| := by
        exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos (mul_pos (by linarith) (by linarith)) D))
          (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero))
      have hmajor : ∀ z : ℝ,
          ‖(lpKernel N (x - z) - lpKernel N (y - z)) * f z‖ₑ ≤
            ENNReal.ofReal (C * (R * N) ^ D * |x - y|) *
              (ENNReal.ofReal (jp z ^ (-D)) * ‖f z‖ₑ) := by
        intro z
        rw [enorm_mul]
        calc
          ‖lpKernel N (x - z) - lpKernel N (y - z)‖ₑ * ‖f z‖ₑ =
              ENNReal.ofReal ‖lpKernel N (x - z) - lpKernel N (y - z)‖ * ‖f z‖ₑ :=
            by rw [← ofReal_norm]
          _ ≤ ENNReal.ofReal (C * (R * N) ^ D * |x - y| * jp z ^ (-D)) * ‖f z‖ₑ :=
            mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (hkernel R hR N hN x hx y hy hxy z)) (by positivity)
          _ = ENNReal.ofReal (C * (R * N) ^ D * |x - y|) *
                (ENNReal.ofReal (jp z ^ (-D)) * ‖f z‖ₑ) := by
            rw [ENNReal.ofReal_mul (by positivity)]
            ring
      calc
        ‖lowPass N f x - lowPass N f y‖ₑ =
            ‖∫ z, (lpKernel N (x - z) - lpKernel N (y - z)) * f z‖ₑ := by rw [hsplit]
        _ ≤ ∫⁻ z, ‖(lpKernel N (x - z) - lpKernel N (y - z)) * f z‖ₑ :=
          enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ z, ENNReal.ofReal (C * (R * N) ^ D * |x - y|) *
              (ENNReal.ofReal (jp z ^ (-D)) * ‖f z‖ₑ) := lintegral_mono hmajor
        _ = ENNReal.ofReal (C * (R * N) ^ D * |x - y|) * weightedL1 D f := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, weightedL1]

private theorem norm_lowPass_sub_weighted_two (D : ℝ) (hD : 2 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ N : ℝ, 1 ≤ N →
      ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume →
        ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
          |x - y| ≤ 2 * N⁻¹ →
            ‖lowPass N f x - lowPass N f y‖ₑ ≤
              ENNReal.ofReal (C * (R * N) ^ D * |x - y|) * weightedL1 D f := by
  obtain ⟨C, hC, hstep⟩ := norm_lowPass_sub_weighted D hD
  refine ⟨C, hC, ?_⟩
  intro R hR N hN f hf x hx y hy hxy
  let m : ℝ := (x + y) / 2
  have hm : m ∈ Set.Icc (-R) R := by
    rcases hx with ⟨hx₁, hx₂⟩
    rcases hy with ⟨hy₁, hy₂⟩
    dsimp [m]
    constructor <;> linarith
  have hxm : |x - m| = |x - y| / 2 := by
    rw [show x - m = (x - y) / 2 by dsimp [m]; ring, abs_div]
    norm_num
  have hmy : |m - y| = |x - y| / 2 := by
    rw [show m - y = (x - y) / 2 by dsimp [m]; ring, abs_div]
    norm_num
  have hhalf : |x - m| ≤ N⁻¹ := by rw [hxm]; nlinarith
  have hhalfy : |m - y| ≤ N⁻¹ := by rw [hmy]; nlinarith
  have h₁ := hstep R hR N hN f hf x hx m hm hhalf
  have h₂ := hstep R hR N hN f hf m hm y hy hhalfy
  have hcoef : C * (R * N) ^ D * |x - m| =
      (C * (R * N) ^ D * |x - y|) / 2 := by rw [hxm]; ring
  calc
    ‖lowPass N f x - lowPass N f y‖ₑ =
        ‖(lowPass N f x - lowPass N f m) + (lowPass N f m - lowPass N f y)‖ₑ := by
          congr 1
          ring
    _ ≤ ‖lowPass N f x - lowPass N f m‖ₑ +
          ‖lowPass N f m - lowPass N f y‖ₑ := enorm_add_le _ _
    _ ≤ ENNReal.ofReal (C * (R * N) ^ D * |x - m|) * weightedL1 D f +
          ENNReal.ofReal (C * (R * N) ^ D * |m - y|) * weightedL1 D f :=
        add_le_add h₁ h₂
    _ = ENNReal.ofReal (C * (R * N) ^ D * |x - y|) * weightedL1 D f := by
      rw [hcoef, hmy]
      rw [show C * (R * N) ^ D * (|x - y| / 2) =
        (C * (R * N) ^ D * |x - y|) / 2 by ring]
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring_nf

/-- Difference-quotient form of the weighted derivative-kernel bound in the proof of Lemma 2.4
(`prelim:lem-local-constancy`; Deviation 16 in `docs/ERRATA-AND-DEVIATIONS.md`). -/
theorem norm_lpBlock_sub_le (D : ℝ) (hD : 2 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ j : ℕ, ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R, |x - y| ≤ (2 ^ j : ℝ)⁻¹ →
        ‖lpBlock j f x - lpBlock j f y‖ₑ ≤
          ENNReal.ofReal (C * (R * 2 ^ j) ^ D * |x - y|) * weightedL1 D f := by
  obtain ⟨C, hC, hstep⟩ := norm_lowPass_sub_weighted_two D hD
  let C' : ℝ := C * (2 ^ D + 1) + 1
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨C', hC', ?_⟩
  intro R hR j f hf x hx y hy hxy
  cases j with
  | zero =>
      have hbase := hstep R hR 1 (by norm_num) f hf x hx y hy (by
        calc
          |x - y| ≤ 1 := by simpa using hxy
          _ ≤ 2 * 1⁻¹ := by norm_num [one_div])
      have hcoeff : C * (R * 1) ^ D * |x - y| ≤ C' * (R * 1) ^ D * |x - y| := by
        dsimp [C']
        have hnonneg : 0 ≤ (R * 1) ^ D * |x - y| := by positivity
        gcongr
        nlinarith [mul_nonneg hC.le (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) D)]
      have hfinal := mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal hcoeff) (by positivity : 0 ≤ weightedL1 D f)
      simpa [lpBlock, pow_zero] using hbase.trans hfinal
  | succ j =>
      let M : ℝ := (2 ^ j : ℝ)
      let H : ℝ := (2 ^ (j + 1) : ℝ)
      have hM : 1 ≤ M := by dsimp [M]; exact one_le_two_rpow_nat j
      have hMpos : 0 < M := by linarith
      have hscale : H = 2 * M := by
        dsimp [H, M]
        rw [pow_succ]
        ring
      have hH : 1 ≤ H := by rw [hscale]; nlinarith
      have hHpos : 0 < H := by linarith
      have hHinv : H⁻¹ ≤ M⁻¹ := by
        calc
          H⁻¹ = (2 * M)⁻¹ := by rw [hscale]
          _ ≤ M⁻¹ := (inv_le_inv₀ (mul_pos (by norm_num) hMpos) hMpos).2 (by nlinarith)
      have hhighdist : |x - y| ≤ 2 * H⁻¹ := by
        calc
          |x - y| ≤ H⁻¹ := hxy
          _ ≤ 2 * H⁻¹ := by nlinarith [inv_nonneg.mpr hHpos.le]
      have hlowdist : |x - y| ≤ 2 * M⁻¹ := by
        calc
          |x - y| ≤ H⁻¹ := hxy
          _ ≤ M⁻¹ := hHinv
          _ ≤ 2 * M⁻¹ := by nlinarith [inv_nonneg.mpr hMpos.le]
      have hhigh := hstep R hR H hH f hf x hx y hy hhighdist
      have hlow := hstep R hR M hM f hf x hx y hy hlowdist
      let a : ℂ := lowPass H f x - lowPass H f y
      let b : ℂ := lowPass M f x - lowPass M f y
      have htriangle :
          ‖lpBlock (j + 1) f x - lpBlock (j + 1) f y‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ := by
        change ‖(lowPass H f x - lowPass M f x) -
          (lowPass H f y - lowPass M f y)‖ₑ ≤ _
        calc
          ‖(lowPass H f x - lowPass M f x) -
              (lowPass H f y - lowPass M f y)‖ₑ = ‖a - b‖ₑ := by
            apply congrArg (fun q : ℂ => ‖q‖ₑ)
            dsimp [a, b]
            ring
          _ = ‖a + -b‖ₑ := by
            apply congrArg (fun q : ℂ => ‖q‖ₑ)
            ring
          _ ≤ ‖a‖ₑ + ‖-b‖ₑ := enorm_add_le _ _
          _ = ‖a‖ₑ + ‖b‖ₑ := by simp
      have hbasepos : 0 ≤ (R * M) ^ D * |x - y| := by positivity
      have hscalePow : (R * H) ^ D = 2 ^ D * (R * M) ^ D := by
        rw [hscale, show R * (2 * M) = 2 * (R * M) by ring,
          Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (by positivity)]
      have hcoeff :
          C * (R * H) ^ D * |x - y| + C * (R * M) ^ D * |x - y| ≤
            C' * (R * H) ^ D * |x - y| := by
        dsimp [C']
        have htwo : 1 ≤ (2 : ℝ) ^ D := Real.one_le_rpow (by norm_num) (by linarith)
        have hbase : 0 ≤ (R * M) ^ D * |x - y| := by positivity
        have hfactor : C * (2 ^ D + 1) ≤ (C * (2 ^ D + 1) + 1) * 2 ^ D := by
          have hfactor0 : 0 ≤ C * (2 ^ D + 1) := by positivity
          calc
            C * (2 ^ D + 1) ≤ (C * (2 ^ D + 1) + 1) * 1 := by nlinarith
            _ ≤ (C * (2 ^ D + 1) + 1) * 2 ^ D :=
              mul_le_mul_of_nonneg_left htwo (by positivity)
        calc
          C * (R * H) ^ D * |x - y| + C * (R * M) ^ D * |x - y| =
              C * (2 ^ D + 1) * (R * M) ^ D * |x - y| := by
            rw [hscalePow]
            ring
          _ ≤ (C * (2 ^ D + 1) + 1) * (2 ^ D * (R * M) ^ D) * |x - y| := by
            calc
              C * (2 ^ D + 1) * (R * M) ^ D * |x - y| =
                  C * (2 ^ D + 1) * ((R * M) ^ D * |x - y|) := by ring
              _ ≤ ((C * (2 ^ D + 1) + 1) * 2 ^ D) *
                    ((R * M) ^ D * |x - y|) :=
                mul_le_mul_of_nonneg_right hfactor hbase
              _ = (C * (2 ^ D + 1) + 1) * (2 ^ D * (R * M) ^ D) * |x - y| := by ring
          _ = (C * (2 ^ D + 1) + 1) * (R * H) ^ D * |x - y| := by
            rw [← hscalePow]
      have hsum :
          ENNReal.ofReal (C * (R * H) ^ D * |x - y|) * weightedL1 D f +
            ENNReal.ofReal (C * (R * M) ^ D * |x - y|) * weightedL1 D f ≤
          ENNReal.ofReal (C' * (R * H) ^ D * |x - y|) * weightedL1 D f := by
        calc
          _ = ENNReal.ofReal
                (C * (R * H) ^ D * |x - y| + C * (R * M) ^ D * |x - y|) *
                weightedL1 D f := by
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ ENNReal.ofReal (C' * (R * H) ^ D * |x - y|) * weightedL1 D f :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoeff)
              (by positivity)
      calc
        ‖lpBlock (j + 1) f x - lpBlock (j + 1) f y‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ := htriangle
        _ ≤ ENNReal.ofReal (C * (R * H) ^ D * |x - y|) * weightedL1 D f +
              ENNReal.ofReal (C * (R * M) ^ D * |x - y|) * weightedL1 D f :=
          add_le_add hhigh hlow
        _ ≤ ENNReal.ofReal (C' * (R * H) ^ D * |x - y|) * weightedL1 D f := hsum

/-- A fine finite grid controls the pointwise local supremum of a dyadic block. -/
theorem holderNorm_lpBlock_le_grid (D : ℝ) (hD : 10 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ j : ℕ, ∀ Λ : Finset ℝ, (↑Λ ⊆ Set.Icc (-R) R) →
      (∀ x ∈ Set.Icc (-R) R, ∃ y ∈ Λ, |x - y| ≤ (R * 2 ^ j) ^ (-2 * D)) →
      ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume →
        holderNorm 0 (Set.Icc (-R) R) (lpBlock j f) ≤
          (⨆ y ∈ Λ, ‖lpBlock j f y‖ₑ) +
            ENNReal.ofReal (C * (R * 2 ^ j) ^ (-D)) * weightedL1 D f := by
  obtain ⟨C, hC, hdiff⟩ := norm_lpBlock_sub_le D (by linarith)
  refine ⟨C, hC, ?_⟩
  intro R hR j Λ hΛ hcover f hf
  let N : ℝ := 2 ^ j
  let T : ℝ := R * N
  let δ : ℝ := T ^ (-2 * D)
  have hN : 1 ≤ N := by dsimp [N]; exact one_le_two_rpow_nat j
  have hT : 1 ≤ T := by dsimp [T, N]; nlinarith
  have hTpos : 0 < T := by linarith
  have hTN : N ≤ T := by dsimp [T]; nlinarith
  have hδ : δ ≤ N⁻¹ := by
    have hpow : T ^ (-2 * D) ≤ T ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT (by nlinarith [hD])
    have hTinverse : T ^ (-1 : ℝ) = T⁻¹ := by
      rw [Real.rpow_neg (by linarith : 0 ≤ T), Real.rpow_one]
    rw [hTinverse] at hpow
    change T ^ (-2 * D) ≤ N⁻¹
    exact hpow.trans ((inv_le_inv₀ hTpos (by linarith : 0 < N)).2 hTN)
  have hcoef : C * T ^ D * δ = C * T ^ (-D) := by
    dsimp [δ]
    rw [mul_assoc, show T ^ D * T ^ (-2 * D) = T ^ (-D) by
      rw [← Real.rpow_add hTpos]
      congr 1
      ring]
  rw [holderNorm_zero_eq]
  refine iSup_le fun x => iSup_le fun hx => ?_
  obtain ⟨y, hyΛ, hxy⟩ := hcover x hx
  have hyR : y ∈ Set.Icc (-R) R := hΛ (Finset.mem_coe.mpr hyΛ)
  have hxy' : |x - y| ≤ (2 ^ j : ℝ)⁻¹ := by
    change |x - y| ≤ N⁻¹
    exact hxy.trans hδ
  have hlocal := hdiff R hR j f hf x hx y hyR hxy'
  have hcoeff : C * (R * 2 ^ j) ^ D * |x - y| ≤ C * T ^ (-D) := by
    have hdist : |x - y| ≤ δ := hxy
    have hnonneg : 0 ≤ C * T ^ D := mul_nonneg hC.le (Real.rpow_nonneg (by positivity) D)
    calc
      C * (R * 2 ^ j) ^ D * |x - y| = C * T ^ D * |x - y| := by
        congr 2
      _ ≤ C * T ^ D * δ := mul_le_mul_of_nonneg_left hdist hnonneg
      _ = C * T ^ (-D) := hcoef
  have hlocal' : ‖lpBlock j f x - lpBlock j f y‖ₑ ≤
      ENNReal.ofReal (C * T ^ (-D)) * weightedL1 D f := by
    calc
      ‖lpBlock j f x - lpBlock j f y‖ₑ ≤
          ENNReal.ofReal (C * (R * 2 ^ j) ^ D * |x - y|) * weightedL1 D f := hlocal
      _ ≤ ENNReal.ofReal (C * T ^ (-D)) * weightedL1 D f :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoeff) (by positivity)
  have hpoint : ‖lpBlock j f x‖ₑ ≤
      ‖lpBlock j f y‖ₑ + ENNReal.ofReal (C * T ^ (-D)) * weightedL1 D f := by
    calc
      ‖lpBlock j f x‖ₑ = ‖lpBlock j f y + (lpBlock j f x - lpBlock j f y)‖ₑ := by
        congr 1
        ring
      _ ≤ ‖lpBlock j f y‖ₑ + ‖lpBlock j f x - lpBlock j f y‖ₑ := enorm_add_le _ _
      _ ≤ ‖lpBlock j f y‖ₑ + ENNReal.ofReal (C * T ^ (-D)) * weightedL1 D f :=
        add_le_add le_rfl hlocal'
  calc
    ‖lpBlock j f x‖ₑ ≤
        ‖lpBlock j f y‖ₑ + ENNReal.ofReal (C * T ^ (-D)) * weightedL1 D f := hpoint
    _ ≤ (⨆ y ∈ Λ, ‖lpBlock j f y‖ₑ) +
          ENNReal.ofReal (C * T ^ (-D)) * weightedL1 D f :=
      add_le_add (le_iSup_of_le y (le_iSup_of_le hyΛ le_rfl)) le_rfl
    _ = (⨆ y ∈ Λ, ‖lpBlock j f y‖ₑ) +
          ENNReal.ofReal (C * (R * 2 ^ j) ^ (-D)) * weightedL1 D f := by
      congr 2

end InfiniteVolume
