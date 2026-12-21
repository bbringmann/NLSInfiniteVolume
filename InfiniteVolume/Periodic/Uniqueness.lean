module

public import InfiniteVolume.Periodic.WeakFormulation
import InfiniteVolume.Periodic.NonlinearEstimates
import InfiniteVolume.Periodic.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniqueness for continuous periodic distributional NLS solutions

The coefficient equations and Parseval's identity yield an `L²` energy inequality, to which
Gronwall's lemma applies in both time directions.
-/

public section

open MeasureTheory Filter Topology
open scoped Interval

namespace InfiniteVolume.Periodic

private noncomputable def uniquenessDiff (v w : C(ℝ × ℝ, ℂ)) (t x : ℝ) : ℂ :=
  v (t, x) - w (t, x)

private noncomputable def uniquenessNonlinDiff (p : ℝ) (v w : C(ℝ × ℝ, ℂ))
    (t x : ℝ) : ℂ :=
  nlsNonlin p (v (t, x)) - nlsNonlin p (w (t, x))

private noncomputable def uniquenessEnergy (L : ℝ) (v w : C(ℝ × ℝ, ℂ)) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖uniquenessDiff v w t x‖ ^ 2

private noncomputable def uniquenessDiffCoeff (L : ℝ) (v w : C(ℝ × ℝ, ℂ)) (k : ℤ)
    (t : ℝ) : ℂ :=
  coeff L k (fun x => uniquenessDiff v w t x)

private noncomputable def uniquenessNonlinCoeff (p L : ℝ) (v w : C(ℝ × ℝ, ℂ)) (k : ℤ)
    (t : ℝ) : ℂ :=
  coeff L k (fun x => uniquenessNonlinDiff p v w t x)

private noncomputable def uniquenessFiniteEnergy (L : ℝ) (v w : C(ℝ × ℝ, ℂ))
    (S : Finset ℤ) (t : ℝ) : ℝ :=
  ∑ k ∈ S, ‖uniquenessDiffCoeff L v w k t‖ ^ 2

private lemma continuous_uniquenessDiff (v w : C(ℝ × ℝ, ℂ)) :
    Continuous (fun z : ℝ × ℝ => uniquenessDiff v w z.1 z.2) := by
  exact v.continuous.sub w.continuous

private lemma continuous_uniquenessNonlinDiff (p : ℝ) (hp : 3 ≤ p)
    (v w : C(ℝ × ℝ, ℂ)) :
    Continuous (fun z : ℝ × ℝ => uniquenessNonlinDiff p v w z.1 z.2) := by
  have hN := (contDiff_nlsNonlin p hp).continuous
  exact (hN.comp v.continuous).sub (hN.comp w.continuous)

private lemma coeff_sub_of_continuous (L : ℝ) (k : ℤ) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    coeff L k (fun x => f x - g x) = coeff L k f - coeff L k g := by
  have hneg : coeff L k (fun x => -g x) = -coeff L k g := by
    have hfun : (fun x => -g x) = (-1 : ℂ) • g := by
      funext x
      change -g x = (-1 : ℂ) * g x
      rw [neg_one_mul]
    rw [hfun, coeff_const_smul]
    simp only [neg_one_mul]
  calc
    coeff L k (fun x => f x - g x) = coeff L k (f + fun x => -g x) := by
      congr 1
    _ = coeff L k f + coeff L k (fun x => -g x) := coeff_add L k f _ hf hg.neg
    _ = coeff L k f - coeff L k g := by rw [hneg, sub_eq_add_neg]

private lemma continuous_time_coeff (L : ℝ) (k : ℤ) (u : ℝ × ℝ → ℂ)
    (hu : Continuous u) : Continuous fun t => coeff L k (fun x => u (t, x)) := by
  let F : ℝ → ℝ → ℂ := fun t x => u (t, x) * starRingEnd ℂ (mode L k x)
  have hF : Continuous F.uncurry := by
    change Continuous fun z : ℝ × ℝ => u z * starRingEnd ℂ (mode L k z.2)
    fun_prop
  have hp := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (f := F) (a₀ := 0) hF
  have hpath : Continuous fun t : ℝ => (t, 2 * Real.pi * L) :=
    continuous_id.prodMk continuous_const
  have hcont := hp.comp hpath
  change Continuous fun t => ∫ x in (0 : ℝ)..2 * Real.pi * L,
    u (t, x) * starRingEnd ℂ (mode L k x)
  exact hcont

private lemma continuous_uniquenessDiffCoeff (L : ℝ) (v w : C(ℝ × ℝ, ℂ)) (k : ℤ) :
    Continuous fun t => uniquenessDiffCoeff L v w k t := by
  exact continuous_time_coeff L k (fun z => uniquenessDiff v w z.1 z.2)
    (continuous_uniquenessDiff v w)

private lemma continuous_uniquenessNonlinCoeff (p : ℝ) (hp : 3 ≤ p) (L : ℝ)
    (v w : C(ℝ × ℝ, ℂ)) (k : ℤ) :
    Continuous fun t => uniquenessNonlinCoeff p L v w k t := by
  exact continuous_time_coeff L k (fun z => uniquenessNonlinDiff p v w z.1 z.2)
    (continuous_uniquenessNonlinDiff p hp v w)

private lemma uniquenessDiff_periodic {L : ℝ} (v w : C(ℝ × ℝ, ℂ))
    (hv : ∀ t x, v (t, x + 2 * Real.pi * L) = v (t, x))
    (hw : ∀ t x, w (t, x + 2 * Real.pi * L) = w (t, x)) :
    ∀ t x, uniquenessDiff v w t (x + 2 * Real.pi * L) = uniquenessDiff v w t x := by
  intro t x
  simp only [uniquenessDiff, hv, hw]

private lemma uniquenessNonlinDiff_periodic {p L : ℝ} (v w : C(ℝ × ℝ, ℂ))
    (hv : ∀ t x, v (t, x + 2 * Real.pi * L) = v (t, x))
    (hw : ∀ t x, w (t, x + 2 * Real.pi * L) = w (t, x)) :
    ∀ t x, uniquenessNonlinDiff p v w t (x + 2 * Real.pi * L) =
      uniquenessNonlinDiff p v w t x := by
  intro t x
  simp only [uniquenessNonlinDiff, hv, hw]

private lemma continuous_uniquenessEnergy (L : ℝ) (v w : C(ℝ × ℝ, ℂ)) :
    Continuous (uniquenessEnergy L v w) := by
  let F : ℝ → ℝ → ℝ := fun t x => ‖uniquenessDiff v w t x‖ ^ 2
  have hF : Continuous F.uncurry := by
    change Continuous fun z : ℝ × ℝ => ‖uniquenessDiff v w z.1 z.2‖ ^ 2
    exact (continuous_norm.comp (continuous_uniquenessDiff v w)).pow 2
  have hp := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (f := F) (a₀ := 0) hF
  have hpath : Continuous fun t : ℝ => (t, 2 * Real.pi * L) :=
    continuous_id.prodMk continuous_const
  have hcont := hp.comp hpath
  change Continuous fun t => ∫ x in (0 : ℝ)..2 * Real.pi * L,
    ‖uniquenessDiff v w t x‖ ^ 2
  exact hcont

private lemma uniquenessEnergy_hasSum (L : ℝ) (hL : 0 < L) (v w : C(ℝ × ℝ, ℂ))
    (hv : ∀ t x, v (t, x + 2 * Real.pi * L) = v (t, x))
    (hw : ∀ t x, w (t, x + 2 * Real.pi * L) = w (t, x)) (t : ℝ) :
    HasSum (fun k => ‖uniquenessDiffCoeff L v w k t‖ ^ 2)
      (uniquenessEnergy L v w t) := by
  have hcont : Continuous fun x => uniquenessDiff v w t x := by
    exact (continuous_uniquenessDiff v w).comp (continuous_const.prodMk continuous_id)
  have hper := uniquenessDiff_periodic v w hv hw t
  have hsum := hasSum_norm_coeff_sq L hL (fun x => uniquenessDiff v w t x) hcont hper
  simpa only [uniquenessDiffCoeff, uniquenessDiff, uniquenessEnergy] using hsum

private lemma uniquenessNonlinEnergy_hasSum (p L : ℝ) (hp : 3 ≤ p) (hL : 0 < L)
    (v w : C(ℝ × ℝ, ℂ))
    (hv : ∀ t x, v (t, x + 2 * Real.pi * L) = v (t, x))
    (hw : ∀ t x, w (t, x + 2 * Real.pi * L) = w (t, x)) (t : ℝ) :
    HasSum (fun k => ‖uniquenessNonlinCoeff p L v w k t‖ ^ 2)
      (∫ x in (0 : ℝ)..2 * Real.pi * L,
        ‖uniquenessNonlinDiff p v w t x‖ ^ 2) := by
  have hcont : Continuous fun x => uniquenessNonlinDiff p v w t x := by
    exact (continuous_uniquenessNonlinDiff p hp v w).comp
      (continuous_const.prodMk continuous_id)
  have hper := uniquenessNonlinDiff_periodic (p := p) v w hv hw t
  have hsum := hasSum_norm_coeff_sq L hL
    (fun x => uniquenessNonlinDiff p v w t x) hcont hper
  simpa only [uniquenessNonlinCoeff, uniquenessNonlinDiff] using hsum

private lemma uniquenessDiffCoeff_hasDerivAt (p L : ℝ) (hp : 3 ≤ p) (hL : 0 < L)
    {φ : C(ℝ, ℂ)} (v w : C(ℝ × ℝ, ℂ)) (hv : IsPeriodicNLSSolution p L φ v)
    (hw : IsPeriodicNLSSolution p L φ w) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s => uniquenessDiffCoeff L v w k s)
      (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) *
          uniquenessDiffCoeff L v w k t) -
        Complex.I * uniquenessNonlinCoeff p L v w k t) t := by
  have hcontV : ∀ s, Continuous fun x => v (s, x) := fun s =>
    v.continuous.comp (continuous_const.prodMk continuous_id)
  have hcontW : ∀ s, Continuous fun x => w (s, x) := fun s =>
    w.continuous.comp (continuous_const.prodMk continuous_id)
  have hcoef (s : ℝ) :
      coeff L k (fun x => uniquenessDiff v w s x) =
        coeff L k (fun x => v (s, x)) - coeff L k (fun x => w (s, x)) := by
    exact coeff_sub_of_continuous L k (fun x => v (s, x)) (fun x => w (s, x))
      (hcontV s) (hcontW s)
  have hcoefFun :
      (fun s => uniquenessDiffCoeff L v w k s) =
        fun s => coeff L k (fun x => v (s, x)) - coeff L k (fun x => w (s, x)) := by
    funext s
    exact hcoef s
  have hcoefN :
      coeff L k (fun x => uniquenessNonlinDiff p v w t x) =
        coeff L k (fun x => nlsNonlin p (v (t, x))) -
          coeff L k (fun x => nlsNonlin p (w (t, x))) := by
    apply coeff_sub_of_continuous
    · exact (contDiff_nlsNonlin p hp).continuous.comp
        (v.continuous.comp (continuous_const.prodMk continuous_id))
    · exact (contDiff_nlsNonlin p hp).continuous.comp
        (w.continuous.comp (continuous_const.prodMk continuous_id))
  have hdu := IsPeriodicNLSSolution.hasDerivAt_coeff hp hL hv k t
  have hdw := IsPeriodicNLSSolution.hasDerivAt_coeff hp hL hw k t
  rw [hcoefFun]
  convert hdu.sub hdw using 1
  simp only [uniquenessDiffCoeff, uniquenessNonlinCoeff]
  rw [hcoef t, hcoefN]
  ring

private lemma uniquenessDiffCoeff_normSq_hasDerivAt (p L : ℝ) (hp : 3 ≤ p) (hL : 0 < L)
    {φ : C(ℝ, ℂ)} (v w : C(ℝ × ℝ, ℂ)) (hv : IsPeriodicNLSSolution p L φ v)
    (hw : IsPeriodicNLSSolution p L φ w) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s => ‖uniquenessDiffCoeff L v w k s‖ ^ 2)
      (2 * (star (uniquenessDiffCoeff L v w k t) *
        uniquenessNonlinCoeff p L v w k t).im) t := by
  have hD := uniquenessDiffCoeff_hasDerivAt p L hp hL v w hv hw k t
  have h := hD.norm_sq
  convert h using 1
  rw [real_inner_eq_re_inner, RCLike.inner_apply']
  simp only [uniquenessDiffCoeff, uniquenessNonlinCoeff]
  change 2 * (star (coeff L k (fun x => uniquenessDiff v w t x)) *
      coeff L k (fun x => uniquenessNonlinDiff p v w t x)).im =
    2 * (star (coeff L k (fun x => uniquenessDiff v w t x)) *
      (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) *
          coeff L k (fun x => uniquenessDiff v w t x)) -
        Complex.I * coeff L k (fun x => uniquenessNonlinDiff p v w t x))).re
  simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im]
  ring_nf

private lemma uniquenessNonlinEnergy_le (p L B : ℝ) (hp : 3 ≤ p) (hL : 0 < L)
    (hB : 0 ≤ B)
    (v w : C(ℝ × ℝ, ℂ)) (t : ℝ)
    (hvb : ∀ x, ‖v (t, x)‖ ≤ B) (hwb : ∀ x, ‖w (t, x)‖ ≤ B) :
    (∫ x in (0 : ℝ)..2 * Real.pi * L,
      ‖uniquenessNonlinDiff p v w t x‖ ^ 2) ≤
        (p * B ^ (p - 1)) ^ 2 * uniquenessEnergy L v w t := by
  have hpoint (x : ℝ) :
      ‖uniquenessNonlinDiff p v w t x‖ ^ 2 ≤
        (p * B ^ (p - 1)) ^ 2 * ‖uniquenessDiff v w t x‖ ^ 2 := by
    have hmax : max ‖v (t, x)‖ ‖w (t, x)‖ ≤ B := max_le_iff.mpr ⟨hvb x, hwb x⟩
    have hpow : max ‖v (t, x)‖ ‖w (t, x)‖ ^ (p - 1) ≤ B ^ (p - 1) :=
      Real.rpow_le_rpow (le_trans (norm_nonneg _) (le_max_left _ _)) hmax (by linarith)
    have hcoef : p * max ‖v (t, x)‖ ‖w (t, x)‖ ^ (p - 1) ≤ p * B ^ (p - 1) :=
      mul_le_mul_of_nonneg_left hpow (by linarith)
    have hlip := norm_nlsNonlin_sub_le p hp (v (t, x)) (w (t, x))
    have hnorm : ‖uniquenessNonlinDiff p v w t x‖ ≤
        (p * B ^ (p - 1)) * ‖uniquenessDiff v w t x‖ := by
      dsimp [uniquenessNonlinDiff, uniquenessDiff]
      exact hlip.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
    calc
      ‖uniquenessNonlinDiff p v w t x‖ ^ 2 ≤
          (p * B ^ (p - 1) * ‖uniquenessDiff v w t x‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).2 hnorm
      _ = (p * B ^ (p - 1)) ^ 2 * ‖uniquenessDiff v w t x‖ ^ 2 := by ring
  have hGcont : Continuous fun x => uniquenessNonlinDiff p v w t x := by
    exact (continuous_uniquenessNonlinDiff p hp v w).comp
      (continuous_const.prodMk continuous_id)
  have hDcont : Continuous fun x => uniquenessDiff v w t x := by
    exact (continuous_uniquenessDiff v w).comp (continuous_const.prodMk continuous_id)
  have hGint : IntervalIntegrable (fun x => ‖uniquenessNonlinDiff p v w t x‖ ^ 2)
      volume 0 (2 * Real.pi * L) := (hGcont.norm.pow 2).intervalIntegrable _ _
  have hDint : IntervalIntegrable (fun x => (p * B ^ (p - 1)) ^ 2 *
      ‖uniquenessDiff v w t x‖ ^ 2) volume 0 (2 * Real.pi * L) := by
    exact ((continuous_const.mul (hDcont.norm.pow 2)).intervalIntegrable _ _)
  have hmon := intervalIntegral.integral_mono_on
    (a := (0 : ℝ)) (b := 2 * Real.pi * L)
    (hab := by positivity) (hf := hGint) (hg := hDint)
    (f := fun x => ‖uniquenessNonlinDiff p v w t x‖ ^ 2)
    (g := fun x => (p * B ^ (p - 1)) ^ 2 * ‖uniquenessDiff v w t x‖ ^ 2)
    (fun x _ => hpoint x)
  calc
    (∫ x in (0 : ℝ)..2 * Real.pi * L,
        ‖uniquenessNonlinDiff p v w t x‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..2 * Real.pi * L,
        (p * B ^ (p - 1)) ^ 2 * ‖uniquenessDiff v w t x‖ ^ 2 := hmon
    _ = (p * B ^ (p - 1)) ^ 2 * uniquenessEnergy L v w t := by
      rw [intervalIntegral.integral_const_mul, uniquenessEnergy]

private lemma uniquenessCoeffProductSum_le (p L B : ℝ) (hp : 3 ≤ p) (hL : 0 < L)
    (hB : 0 ≤ B) (v w : C(ℝ × ℝ, ℂ))
    (hvper : ∀ t x, v (t, x + 2 * Real.pi * L) = v (t, x))
    (hwper : ∀ t x, w (t, x + 2 * Real.pi * L) = w (t, x))
    (hvb : ∀ x, ‖v (t, x)‖ ≤ B) (hwb : ∀ x, ‖w (t, x)‖ ≤ B)
    (S : Finset ℤ) :
    ∑ k ∈ S, ‖uniquenessDiffCoeff L v w k t‖ *
      ‖uniquenessNonlinCoeff p L v w k t‖ ≤
        (p * B ^ (p - 1)) * uniquenessEnergy L v w t := by
  let ED := uniquenessEnergy L v w t
  let EG := ∫ x in (0 : ℝ)..2 * Real.pi * L,
    ‖uniquenessNonlinDiff p v w t x‖ ^ 2
  let C := p * B ^ (p - 1)
  have hED : 0 ≤ ED := by
    dsimp [ED, uniquenessEnergy]
    apply intervalIntegral.integral_nonneg_of_forall (by positivity)
    intro x
    positivity
  have hEG : 0 ≤ EG := by
    dsimp [EG]
    apply intervalIntegral.integral_nonneg_of_forall (by positivity)
    intro x
    positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg hB _)
  have hparseD := uniquenessEnergy_hasSum L hL v w hvper hwper t
  have hparseG := uniquenessNonlinEnergy_hasSum p L hp hL v w hvper hwper t
  have hsumD : ∑ k ∈ S, ‖uniquenessDiffCoeff L v w k t‖ ^ 2 ≤ ED := by
    calc
      ∑ k ∈ S, ‖uniquenessDiffCoeff L v w k t‖ ^ 2 ≤
          ∑' k, ‖uniquenessDiffCoeff L v w k t‖ ^ 2 :=
        hparseD.summable.sum_le_tsum S (fun k _ => sq_nonneg _)
      _ = ED := by simpa only [ED] using hparseD.tsum_eq
  have hsumG : ∑ k ∈ S, ‖uniquenessNonlinCoeff p L v w k t‖ ^ 2 ≤ EG := by
    calc
      ∑ k ∈ S, ‖uniquenessNonlinCoeff p L v w k t‖ ^ 2 ≤
          ∑' k, ‖uniquenessNonlinCoeff p L v w k t‖ ^ 2 :=
        hparseG.summable.sum_le_tsum S (fun k _ => sq_nonneg _)
      _ = EG := by simpa only [EG] using hparseG.tsum_eq
  have hEGle : EG ≤ C ^ 2 * ED := by
    dsimp [EG, ED, C]
    exact uniquenessNonlinEnergy_le p L B hp hL hB v w t hvb hwb
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S
    (fun k => ‖uniquenessDiffCoeff L v w k t‖)
    (fun k => ‖uniquenessNonlinCoeff p L v w k t‖)
  have hroot : Real.sqrt ED * Real.sqrt EG ≤ C * ED := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg hC hED)).1
    calc
      (Real.sqrt ED * Real.sqrt EG) ^ 2 = ED * EG := by
        rw [mul_pow, Real.sq_sqrt hED, Real.sq_sqrt hEG]
      _ ≤ ED * (C ^ 2 * ED) := mul_le_mul_of_nonneg_left hEGle hED
      _ = (C * ED) ^ 2 := by ring
  calc
    ∑ k ∈ S, ‖uniquenessDiffCoeff L v w k t‖ *
        ‖uniquenessNonlinCoeff p L v w k t‖ ≤
      Real.sqrt (∑ k ∈ S, ‖uniquenessDiffCoeff L v w k t‖ ^ 2) *
        Real.sqrt (∑ k ∈ S, ‖uniquenessNonlinCoeff p L v w k t‖ ^ 2) := hcs
    _ ≤ Real.sqrt ED * Real.sqrt EG :=
      mul_le_mul (Real.sqrt_le_sqrt hsumD) (Real.sqrt_le_sqrt hsumG)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ C * ED := hroot

private lemma uniquenessFiniteEnergy_hasDerivAt (p L : ℝ) (hp : 3 ≤ p) (hL : 0 < L)
    {φ : C(ℝ, ℂ)} (v w : C(ℝ × ℝ, ℂ)) (hv : IsPeriodicNLSSolution p L φ v)
    (hw : IsPeriodicNLSSolution p L φ w) (S : Finset ℤ) (t : ℝ) :
    HasDerivAt (uniquenessFiniteEnergy L v w S)
      (∑ k ∈ S, 2 * (star (uniquenessDiffCoeff L v w k t) *
        uniquenessNonlinCoeff p L v w k t).im) t := by
  unfold uniquenessFiniteEnergy
  have hsum : HasDerivAt (∑ k ∈ S, fun s => ‖uniquenessDiffCoeff L v w k s‖ ^ 2)
      (∑ k ∈ S, 2 * (star (uniquenessDiffCoeff L v w k t) *
        uniquenessNonlinCoeff p L v w k t).im) t := by
    apply HasDerivAt.sum
    intro k hk
    exact uniquenessDiffCoeff_normSq_hasDerivAt p L hp hL v w hv hw k t
  have hfun : (∑ k ∈ S, fun s => ‖uniquenessDiffCoeff L v w k s‖ ^ 2) =
      (fun s => ∑ k ∈ S, ‖uniquenessDiffCoeff L v w k s‖ ^ 2) := by
    funext s
    simp only [Finset.sum_apply]
  rw [hfun] at hsum
  exact hsum

private lemma uniquenessFiniteEnergy_deriv_bound (p L B : ℝ) (hp : 3 ≤ p) (hL : 0 < L)
    (hB : 0 ≤ B) (v w : C(ℝ × ℝ, ℂ))
    (hvper : ∀ t x, v (t, x + 2 * Real.pi * L) = v (t, x))
    (hwper : ∀ t x, w (t, x + 2 * Real.pi * L) = w (t, x))
    (hvb : ∀ x, ‖v (t, x)‖ ≤ B) (hwb : ∀ x, ‖w (t, x)‖ ≤ B)
    (S : Finset ℤ) :
    ‖∑ k ∈ S, 2 * (star (uniquenessDiffCoeff L v w k t) *
      uniquenessNonlinCoeff p L v w k t).im‖ ≤
        2 * (p * B ^ (p - 1)) * uniquenessEnergy L v w t := by
  have hprod := uniquenessCoeffProductSum_le p L B hp hL hB v w hvper hwper hvb hwb S
  calc
    ‖∑ k ∈ S, 2 * (star (uniquenessDiffCoeff L v w k t) *
        uniquenessNonlinCoeff p L v w k t).im‖ ≤
      ∑ k ∈ S, ‖2 * (star (uniquenessDiffCoeff L v w k t) *
        uniquenessNonlinCoeff p L v w k t).im‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ S, 2 * (‖uniquenessDiffCoeff L v w k t‖ *
        ‖uniquenessNonlinCoeff p L v w k t‖) := by
      apply Finset.sum_le_sum
      intro k hk
      calc
        ‖2 * (star (uniquenessDiffCoeff L v w k t) *
            uniquenessNonlinCoeff p L v w k t).im‖ =
            2 * |(star (uniquenessDiffCoeff L v w k t) *
              uniquenessNonlinCoeff p L v w k t).im| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
        _ ≤ 2 * ‖star (uniquenessDiffCoeff L v w k t) *
            uniquenessNonlinCoeff p L v w k t‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)
        _ = 2 * (‖uniquenessDiffCoeff L v w k t‖ *
            ‖uniquenessNonlinCoeff p L v w k t‖) := by
          rw [norm_mul, norm_star]
    _ = 2 * ∑ k ∈ S, ‖uniquenessDiffCoeff L v w k t‖ *
        ‖uniquenessNonlinCoeff p L v w k t‖ := by rw [Finset.mul_sum]
    _ ≤ 2 * ((p * B ^ (p - 1)) * uniquenessEnergy L v w t) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = 2 * (p * B ^ (p - 1)) * uniquenessEnergy L v w t := by ring

private lemma uniquenessFiniteEnergy_le_integral (p L B T : ℝ) (hp : 3 ≤ p)
    (hL : 0 < L) (hB : 0 ≤ B) {φ : C(ℝ, ℂ)} (v w : C(ℝ × ℝ, ℂ))
    (hv : IsPeriodicNLSSolution p L φ v) (hw : IsPeriodicNLSSolution p L φ w)
    (hvb : ∀ s ∈ Set.Icc (-T) T, ∀ x, ‖v (s, x)‖ ≤ B)
    (hwb : ∀ s ∈ Set.Icc (-T) T, ∀ x, ‖w (s, x)‖ ≤ B)
    (S : Finset ℤ) {t : ℝ} (ht : t ∈ Set.Icc (-T) T) :
    uniquenessFiniteEnergy L v w S t ≤
      2 * (p * B ^ (p - 1)) *
        (if 0 ≤ t then (∫ s in (0 : ℝ)..t, uniquenessEnergy L v w s) else
          ∫ s in t..(0 : ℝ), uniquenessEnergy L v w s) := by
  let D : ℝ → ℝ := uniquenessFiniteEnergy L v w S
  let G : ℝ → ℝ := fun s => ∑ k ∈ S,
    2 * (star (uniquenessDiffCoeff L v w k s) *
      uniquenessNonlinCoeff p L v w k s).im
  have hDderiv (s : ℝ) : HasDerivAt D (G s) s := by
    exact uniquenessFiniteEnergy_hasDerivAt p L hp hL v w hv hw S s
  have hGcont : Continuous G := by
    dsimp [G]
    apply continuous_finsetSum S
    intro k hk
    have hd := continuous_uniquenessDiffCoeff L v w k
    have hg := continuous_uniquenessNonlinCoeff p hp L v w k
    exact continuous_const.mul <| Complex.continuous_im.comp <|
      (continuous_star.comp hd).mul hg
  have hEcont := continuous_uniquenessEnergy L v w
  have hGint (a b : ℝ) : IntervalIntegrable G volume a b :=
    hGcont.intervalIntegrable a b
  have hEint (a b : ℝ) :
      IntervalIntegrable (fun s => (2 * (p * B ^ (p - 1))) * uniquenessEnergy L v w s)
        volume a b := by
    exact (continuous_const.mul hEcont).intervalIntegrable a b
  have h0 : D 0 = 0 := by
    dsimp [D, uniquenessFiniteEnergy]
    have hcoeff (k : ℤ) : uniquenessDiffCoeff L v w k 0 = 0 := by
      have hfun : (fun x => uniquenessDiff v w 0 x) = 0 := by
        funext x
        change v (0, x) - w (0, x) = 0
        rw [hv.2.1, hw.2.1]
        simp only [sub_self]
      simp [uniquenessDiffCoeff, hfun, coeff]
    apply Finset.sum_eq_zero
    intro k hk
    simp only [hcoeff k, norm_zero]
    norm_num
  have hderivBound (s : ℝ) (hs : s ∈ Set.Icc (-T) T) :
      ‖G s‖ ≤ 2 * (p * B ^ (p - 1)) * uniquenessEnergy L v w s := by
    have hvb' : ∀ x, ‖v (s, x)‖ ≤ B := hvb s hs
    have hwb' : ∀ x, ‖w (s, x)‖ ≤ B := hwb s hs
    dsimp [G]
    exact uniquenessFiniteEnergy_deriv_bound p L B hp hL hB v w hv.1 hw.1 hvb' hwb' S
  have hFTC : ∀ t : ℝ,
      (∫ s in (0 : ℝ)..t, G s) = D t - D 0 := by
    intro t'
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      exact hDderiv s
    · exact hGint 0 t'
  by_cases hsign : 0 ≤ t
  · have hmono : (∫ s in (0 : ℝ)..t, G s) ≤
        ∫ s in (0 : ℝ)..t, (2 * (p * B ^ (p - 1))) * uniquenessEnergy L v w s := by
      apply intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := t) (hab := hsign)
        (hf := hGint 0 t) (hg := hEint 0 t)
      intro s hs
      have hsT : s ∈ Set.Icc (-T) T := by
        rcases hs with ⟨hs0, hst⟩
        constructor <;> linarith [ht.1, ht.2]
      have hbound := hderivBound s hsT
      have habs : |G s| ≤ 2 * (p * B ^ (p - 1)) * uniquenessEnergy L v w s := by
        simpa only [Real.norm_eq_abs] using hbound
      exact (le_abs_self (G s)).trans habs
    have hscale : (∫ s in (0 : ℝ)..t,
        (2 * (p * B ^ (p - 1))) * uniquenessEnergy L v w s) =
        2 * (p * B ^ (p - 1)) * (∫ s in (0 : ℝ)..t,
          uniquenessEnergy L v w s) := by
      rw [intervalIntegral.integral_const_mul]
    calc
      D t = (∫ s in (0 : ℝ)..t, G s) := by
        rw [hFTC, h0, sub_zero]
      _ ≤ ∫ s in (0 : ℝ)..t,
          (2 * (p * B ^ (p - 1))) * uniquenessEnergy L v w s := hmono
      _ = 2 * (p * B ^ (p - 1)) *
          (∫ s in (0 : ℝ)..t, uniquenessEnergy L v w s) := hscale
      _ = 2 * (p * B ^ (p - 1)) *
          (if 0 ≤ t then (∫ s in (0 : ℝ)..t, uniquenessEnergy L v w s) else
            ∫ s in t..(0 : ℝ), uniquenessEnergy L v w s) := by
        rw [ite_eq_left hsign]
  · have htneg : t ≤ 0 := le_of_not_ge hsign
    have hmono : (∫ s in t..(0 : ℝ), -G s) ≤
        ∫ s in t..(0 : ℝ), (2 * (p * B ^ (p - 1))) * uniquenessEnergy L v w s := by
      apply intervalIntegral.integral_mono_on (a := t) (b := (0 : ℝ)) (hab := htneg)
        (hf := (hGcont.neg).intervalIntegrable t 0) (hg := hEint t 0)
      intro s hs
      have hsT : s ∈ Set.Icc (-T) T := by
        rcases hs with ⟨hst, hs0⟩
        constructor <;> linarith [ht.1, ht.2]
      have hbound := hderivBound s hsT
      have habs : |G s| ≤ 2 * (p * B ^ (p - 1)) * uniquenessEnergy L v w s := by
        simpa only [Real.norm_eq_abs] using hbound
      exact (neg_le_abs (G s)).trans habs
    have hscale : (∫ s in t..(0 : ℝ),
        (2 * (p * B ^ (p - 1))) * uniquenessEnergy L v w s) =
        2 * (p * B ^ (p - 1)) * (∫ s in t..(0 : ℝ),
          uniquenessEnergy L v w s) := by
      rw [intervalIntegral.integral_const_mul]
    have hFTCneg : D t = ∫ s in t..(0 : ℝ), -G s := by
      calc
        D t = ∫ s in (0 : ℝ)..t, G s := by
          have h := hFTC t
          rw [h0, sub_zero] at h
          exact h.symm
        _ = -∫ s in t..(0 : ℝ), G s := by rw [intervalIntegral.integral_symm]
        _ = ∫ s in t..(0 : ℝ), -G s := by rw [intervalIntegral.integral_neg]
    calc
      D t = (∫ s in t..(0 : ℝ), -G s) := hFTCneg
      _ ≤ ∫ s in t..(0 : ℝ),
          (2 * (p * B ^ (p - 1))) * uniquenessEnergy L v w s := hmono
      _ = 2 * (p * B ^ (p - 1)) *
          (∫ s in t..(0 : ℝ), uniquenessEnergy L v w s) := hscale
      _ = 2 * (p * B ^ (p - 1)) *
          (if 0 ≤ t then (∫ s in (0 : ℝ)..t, uniquenessEnergy L v w s) else
            ∫ s in t..(0 : ℝ), uniquenessEnergy L v w s) := by
        rw [ite_eq_right hsign]

private lemma uniquenessEnergy_le_integral_forward (p L B T : ℝ) (hp : 3 ≤ p)
    (hL : 0 < L) (hB : 0 ≤ B) {φ : C(ℝ, ℂ)} (v w : C(ℝ × ℝ, ℂ))
    (hv : IsPeriodicNLSSolution p L φ v) (hw : IsPeriodicNLSSolution p L φ w)
    (hvb : ∀ s ∈ Set.Icc (-T) T, ∀ x, ‖v (s, x)‖ ≤ B)
    (hwb : ∀ s ∈ Set.Icc (-T) T, ∀ x, ‖w (s, x)‖ ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    uniquenessEnergy L v w t ≤
      2 * (p * B ^ (p - 1)) * (∫ s in (0 : ℝ)..t, uniquenessEnergy L v w s) := by
  have hparse := uniquenessEnergy_hasSum L hL v w hv.1 hw.1 t
  have hfin (S : Finset ℤ) :
      ∑ k ∈ S, ‖uniquenessDiffCoeff L v w k t‖ ^ 2 ≤
        2 * (p * B ^ (p - 1)) * (∫ s in (0 : ℝ)..t, uniquenessEnergy L v w s) := by
    have h := uniquenessFiniteEnergy_le_integral p L B T hp hL hB v w hv hw hvb hwb S
      (t := t) ⟨(show -T ≤ 0 by linarith [ht.1, ht.2]).trans ht.1, ht.2⟩
    simpa only [uniquenessFiniteEnergy, ite_eq_left ht.1] using h
  calc
    uniquenessEnergy L v w t = ∑' k, ‖uniquenessDiffCoeff L v w k t‖ ^ 2 :=
      hparse.tsum_eq.symm
    _ ≤ 2 * (p * B ^ (p - 1)) *
        (∫ s in (0 : ℝ)..t, uniquenessEnergy L v w s) := by
      apply Real.tsum_le_of_sum_le
      · intro k
        positivity
      · exact hfin

private lemma uniquenessEnergy_le_integral_backward (p L B T : ℝ) (hp : 3 ≤ p)
    (hL : 0 < L) (hB : 0 ≤ B) {φ : C(ℝ, ℂ)} (v w : C(ℝ × ℝ, ℂ))
    (hv : IsPeriodicNLSSolution p L φ v) (hw : IsPeriodicNLSSolution p L φ w)
    (hvb : ∀ s ∈ Set.Icc (-T) T, ∀ x, ‖v (s, x)‖ ≤ B)
    (hwb : ∀ s ∈ Set.Icc (-T) T, ∀ x, ‖w (s, x)‖ ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc (-T) 0) (htneg : t < 0) :
    uniquenessEnergy L v w t ≤
      2 * (p * B ^ (p - 1)) * (∫ s in t..(0 : ℝ), uniquenessEnergy L v w s) := by
  have hparse := uniquenessEnergy_hasSum L hL v w hv.1 hw.1 t
  have hfin (S : Finset ℤ) :
      ∑ k ∈ S, ‖uniquenessDiffCoeff L v w k t‖ ^ 2 ≤
        2 * (p * B ^ (p - 1)) * (∫ s in t..(0 : ℝ), uniquenessEnergy L v w s) := by
    have h := uniquenessFiniteEnergy_le_integral p L B T hp hL hB v w hv hw hvb hwb S
      (t := t) ⟨ht.1, ht.2.trans (show 0 ≤ T by linarith [ht.1, ht.2])⟩
    simpa only [uniquenessFiniteEnergy, ite_eq_right (not_le_of_gt htneg)] using h
  calc
    uniquenessEnergy L v w t = ∑' k, ‖uniquenessDiffCoeff L v w k t‖ ^ 2 :=
      hparse.tsum_eq.symm
    _ ≤ 2 * (p * B ^ (p - 1)) *
        (∫ s in t..(0 : ℝ), uniquenessEnergy L v w s) := by
      apply Real.tsum_le_of_sum_le
      · intro k
        positivity
      · exact hfin

private lemma eq_zero_of_integral_gronwall (F : ℝ → ℝ) (T K : ℝ)
    (hFcont : Continuous F) (hFnonneg : ∀ t, 0 ≤ t → 0 ≤ F t)
    (hbound : ∀ t ∈ Set.Icc 0 T, F t ≤ K * (∫ s in (0 : ℝ)..t, F s)) :
    ∀ t ∈ Set.Icc 0 T, F t = 0 := by
  let H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, F s
  have hHderiv (t : ℝ) : HasDerivAt H (F t) t := by
    exact hFcont.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have hHcont : Continuous H :=
    continuous_iff_continuousAt.mpr fun t => (hHderiv t).continuousAt
  have hHzero : H 0 = 0 := by
    simp only [H, intervalIntegral.integral_same]
  have hHnonneg {t : ℝ} (ht : t ∈ Set.Icc 0 T) : 0 ≤ H t := by
    dsimp [H]
    apply intervalIntegral.integral_nonneg ht.1
    intro s hs
    exact hFnonneg s hs.1
  have hderivBound (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖F t‖ ≤ K * ‖H t‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnonneg t ht.1)]
    calc
      F t ≤ K * H t := hbound t ht
      _ = K * ‖H t‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hHnonneg ht)]
  have hgronwall := norm_le_gronwallBound_of_norm_deriv_right_le
    (δ := (0 : ℝ)) (K := K) (ε := 0) (a := 0) (b := T)
    hHcont.continuousOn
    (fun t ht => (hHderiv t).hasDerivWithinAt)
    (by rw [hHzero]; simp only [norm_zero, le_rfl])
    (fun t ht => by simpa only [add_zero] using hderivBound t ⟨ht.1, ht.2.le⟩)
  intro t ht
  have hHnorm : ‖H t‖ ≤ gronwallBound 0 K 0 (t - 0) := hgronwall t ht
  have hHzeroAt : H t = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [gronwallBound_ε0_δ0] using hHnorm
  have hbt := hbound t ht
  change F t ≤ K * H t at hbt
  have hFt : F t ≤ 0 := by simpa only [hHzeroAt, mul_zero] using hbt
  exact le_antisymm hFt (hFnonneg t ht.1)

/-- Theorem 11.1 (U): uniqueness among continuous periodic distributional solutions. -/
theorem periodic_uniqueness (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) (φ : C(ℝ, ℂ))
    (v w : C(ℝ × ℝ, ℂ)) (hv : IsPeriodicNLSSolution p L φ v)
    (hw : IsPeriodicNLSSolution p L φ w) : v = w := by
  ext z
  obtain ⟨t, x⟩ := z
  let T : ℝ := |t| + 1
  have hTpos : 0 < T := by dsimp [T]; positivity
  obtain ⟨Bv, hBv⟩ := exists_bound_of_periodic v (2 * Real.pi * L) (by positivity) hv.1 T
  obtain ⟨Bw, hBw⟩ := exists_bound_of_periodic w (2 * Real.pi * L) (by positivity) hw.1 T
  have hzeroTime : (0 : ℝ) ∈ Set.Icc (-T) T := by constructor <;> linarith
  have hBv_nonneg : 0 ≤ Bv := le_trans (norm_nonneg (v (0, 0))) (hBv 0 hzeroTime 0)
  have hBw_nonneg : 0 ≤ Bw := le_trans (norm_nonneg (w (0, 0))) (hBw 0 hzeroTime 0)
  let B := max Bv Bw
  have hB : 0 ≤ B := le_max_of_le_left hBv_nonneg
  have hvb : ∀ s ∈ Set.Icc (-T) T, ∀ y, ‖v (s, y)‖ ≤ B := by
    intro s hs y
    exact (hBv s hs y).trans (le_max_left Bv Bw)
  have hwb : ∀ s ∈ Set.Icc (-T) T, ∀ y, ‖w (s, y)‖ ≤ B := by
    intro s hs y
    exact (hBw s hs y).trans (le_max_right Bv Bw)
  have hEcont := continuous_uniquenessEnergy L v w
  have hEnonneg (s : ℝ) : 0 ≤ uniquenessEnergy L v w s := by
    dsimp [uniquenessEnergy]
    apply intervalIntegral.integral_nonneg_of_forall (by positivity)
    intro y
    positivity
  have hforward (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      uniquenessEnergy L v w s ≤
        2 * (p * B ^ (p - 1)) * (∫ r in (0 : ℝ)..s, uniquenessEnergy L v w r) := by
    exact uniquenessEnergy_le_integral_forward p L B T hp hL hB v w hv hw hvb hwb hs
  have hforwardZero := eq_zero_of_integral_gronwall (uniquenessEnergy L v w) T
    (2 * (p * B ^ (p - 1))) hEcont (fun s hs => hEnonneg s) hforward
  let Fminus : ℝ → ℝ := fun s => uniquenessEnergy L v w (-s)
  have hFminuscont : Continuous Fminus := by
    exact hEcont.comp continuous_neg
  have hFminusnonneg : ∀ s, 0 ≤ s → 0 ≤ Fminus s := by
    intro s hs
    exact hEnonneg (-s)
  have hFminusbound (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      Fminus s ≤ 2 * (p * B ^ (p - 1)) * (∫ r in (0 : ℝ)..s, Fminus r) := by
    by_cases hs0 : s = 0
    · subst s
      simpa only [Fminus, neg_zero, intervalIntegral.integral_same, mul_zero] using
        hforward 0 ⟨le_rfl, by linarith [hs.2]⟩
    · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have ht : -s ∈ Set.Icc (-T) 0 := by
        constructor <;> linarith [hs.1, hs.2]
      have hback := uniquenessEnergy_le_integral_backward p L B T hp hL hB v w hv hw hvb hwb
        (t := -s) ht (neg_lt_zero.mpr hspos)
      have hchange : (∫ r in (0 : ℝ)..s, uniquenessEnergy L v w (-r)) =
          ∫ r in -s..(0 : ℝ), uniquenessEnergy L v w r := by
        simpa only [neg_zero] using
          (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s)
            (f := uniquenessEnergy L v w))
      dsimp [Fminus]
      calc
        uniquenessEnergy L v w (-s) ≤
            2 * (p * B ^ (p - 1)) * (∫ r in -s..(0 : ℝ), uniquenessEnergy L v w r) := hback
        _ = 2 * (p * B ^ (p - 1)) * (∫ r in (0 : ℝ)..s,
            uniquenessEnergy L v w (-r)) := by rw [hchange.symm]
  have hminusZero := eq_zero_of_integral_gronwall Fminus T
    (2 * (p * B ^ (p - 1))) hFminuscont hFminusnonneg hFminusbound
  have habs : |t| ∈ Set.Icc 0 T := by
    constructor
    · exact abs_nonneg t
    · dsimp [T]
      linarith
  have htimeEnergy : uniquenessEnergy L v w t = 0 := by
    by_cases ht : 0 ≤ t
    · have h := hforwardZero |t| habs
      simpa only [abs_of_nonneg ht] using h
    · have htneg : t < 0 := lt_of_not_ge ht
      have habsneg : -t ∈ Set.Icc 0 T := by simpa only [abs_of_neg htneg] using habs
      have h := hminusZero (-t) habsneg
      simpa only [Fminus, neg_neg] using h
  have hparse := uniquenessEnergy_hasSum L hL v w hv.1 hw.1 t
  have hcoeffzero (k : ℤ) : uniquenessDiffCoeff L v w k t = 0 := by
    have hterm : ‖uniquenessDiffCoeff L v w k t‖ ^ 2 ≤
        ∑' j, ‖uniquenessDiffCoeff L v w j t‖ ^ 2 := by
      have h := hparse.summable.sum_le_tsum ({k} : Finset ℤ) (fun j hj => sq_nonneg _)
      simpa only [Finset.sum_singleton] using h
    have hnormsq : ‖uniquenessDiffCoeff L v w k t‖ ^ 2 = 0 := by
      apply le_antisymm
      · simpa only [hparse.tsum_eq, htimeEnergy] using hterm
      · exact sq_nonneg _
    have hnorm : ‖uniquenessDiffCoeff L v w k t‖ = 0 := by
      nlinarith [sq_nonneg (‖uniquenessDiffCoeff L v w k t‖)]
    exact norm_eq_zero.mp hnorm
  have hcontV : Continuous fun y => v (t, y) :=
    v.continuous.comp (continuous_const.prodMk continuous_id)
  have hcontW : Continuous fun y => w (t, y) :=
    w.continuous.comp (continuous_const.prodMk continuous_id)
  have hcoeff (k : ℤ) : coeff L k (fun y => v (t, y)) = coeff L k (fun y => w (t, y)) := by
    have hsub := coeff_sub_of_continuous L k (fun y => v (t, y)) (fun y => w (t, y))
      hcontV hcontW
    have hdiff := hcoeffzero k
    change coeff L k (fun y => v (t, y) - w (t, y)) = 0 at hdiff
    rw [hsub] at hdiff
    exact sub_eq_zero.mp hdiff
  have hslice := eq_of_coeff_eq L hL (fun y => v (t, y)) (fun y => w (t, y))
    hcontV hcontW (hv.1 t) (hw.1 t) hcoeff
  exact congrFun hslice x

end InfiniteVolume.Periodic

end
