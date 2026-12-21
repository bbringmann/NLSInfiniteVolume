module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import InfiniteVolume.Periodic.Fourier
public import InfiniteVolume.NLS.WeakTime
public import InfiniteVolume.Frozen.Defs.IsPeriodicNLSSolution

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# WeakFormulation

The weak formulation: I8, SF12, the periodized test functions of Proposition 10.3, and
Theorem 11.1 Step 1 of `docs/notes/periodic-flow-strichartz.md`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff SchwartzMap

namespace InfiniteVolume.Periodic

/-- `ψ^{per}(t, x) = ∑_{m ∈ ℤ} ψ(t, x + 2πLm)` (Proposition 10.3). -/
noncomputable def periodize (L : ℝ) (ψ : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∑' m : ℤ, ψ (z.1, z.2 + 2 * Real.pi * L * m)

/-- SF12 (periodic partition of unity). -/
theorem exists_periodic_partition (L : ℝ) (hL : 0 < L) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, χ x ∈ Set.Icc 0 1) ∧
      ∀ x, HasSum (fun m : ℤ ↦ χ (x + 2 * Real.pi * L * m)) 1 := by
  let P := 2 * Real.pi * L
  have hP : 0 < P := by dsimp [P]; positivity
  let b : ContDiffBump (0 : ℝ) := default
  let θ : ℝ → ℝ := b.normed volume
  have hθcd : ContDiff ℝ ∞ θ := b.contDiff_normed
  have hθc : Continuous θ := hθcd.continuous
  have hθint : Integrable θ := b.integrable_normed
  have hθi : ∫ y, θ y = 1 := b.integral_normed
  have hθnonneg (y : ℝ) : 0 ≤ θ y := b.nonneg_normed y
  let F : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, θ y
  have hFder (x : ℝ) : HasDerivAt F (θ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hθc.intervalIntegrable 0 x)
      hθc.aestronglyMeasurable.stronglyMeasurableAtFilter hθc.continuousAt
  have hFder_eq : deriv F = θ := funext fun x ↦ (hFder x).deriv
  have hFcd : ContDiff ℝ ∞ F := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x ↦ (hFder x).differentiableAt, ?_⟩
    rw [hFder_eq]
    exact hθcd
  let χ : ℝ → ℝ := fun x ↦ F (x / P + 1) - F (x / P)
  have hχcd : ContDiff ℝ ∞ χ := by
    dsimp [χ]
    fun_prop
  have hχeq (x : ℝ) : χ x = ∫ y in x / P..x / P + 1, θ y := by
    dsimp [χ, F]
    exact intervalIntegral.integral_interval_sub_left
      (hθc.intervalIntegrable 0 (x / P + 1)) (hθc.intervalIntegrable 0 (x / P))
  have hχnonneg (x : ℝ) : 0 ≤ χ x := by
    rw [hχeq]
    apply intervalIntegral.integral_nonneg_of_forall
    · linarith
    · intro y
      exact hθnonneg y
  have hχle (x : ℝ) : χ x ≤ 1 := by
    rw [hχeq, intervalIntegral.integral_of_le (by linarith : x / P ≤ x / P + 1)]
    calc
      (∫ y in Set.Ioc (x / P) (x / P + 1), θ y) ≤ ∫ y, θ y :=
        integral_mono_measure Measure.restrict_le_self
          (ae_of_all _ hθnonneg) hθint
      _ = 1 := hθi
  have hθzero (y : ℝ) (hy : y ∉ Metric.ball (0 : ℝ) b.rOut) : θ y = 0 := by
    by_contra hy0
    have hy' : y ∈ Function.support θ := by simpa using hy0
    rw [show Function.support θ = Metric.ball (0 : ℝ) b.rOut by
      dsimp [θ]
      exact b.support_normed_eq] at hy'
    exact hy hy'
  have hχzero_left (x : ℝ) (hx : x ≤ -(P * (b.rOut + 1))) : χ x = 0 := by
    rw [hχeq]
    calc
      (∫ y in x / P..x / P + 1, θ y) = ∫ y in x / P..x / P + 1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        have hyI : y ∈ Set.Icc (x / P) (x / P + 1) := by
          simpa only [Set.uIcc_of_le (by linarith : x / P ≤ x / P + 1)] using hy
        have hx' : x ≤ -(b.rOut + 1) * P := by
          calc
            x ≤ -(P * (b.rOut + 1)) := hx
            _ = -(b.rOut + 1) * P := by ring
        have hxdiv : x / P ≤ -(b.rOut + 1) := (div_le_iff₀ hP).2 hx'
        have hyR : y ≤ -b.rOut := by linarith [hyI.2]
        apply hθzero
        intro hyball
        have hyabs : |y| < b.rOut := by
          simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hyball
        have hylo : -y < b.rOut := by
          have := (abs_lt.mp hyabs).1
          linarith
        linarith
      _ = 0 := by simp
  have hχzero_right (x : ℝ) (hx : P * b.rOut ≤ x) : χ x = 0 := by
    rw [hχeq]
    calc
      (∫ y in x / P..x / P + 1, θ y) = ∫ y in x / P..x / P + 1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        have hyI : y ∈ Set.Icc (x / P) (x / P + 1) := by
          simpa only [Set.uIcc_of_le (by linarith : x / P ≤ x / P + 1)] using hy
        have hx' : b.rOut * P ≤ x := by simpa only [mul_comm] using hx
        have hxdiv : b.rOut ≤ x / P := (le_div_iff₀ hP).2 hx'
        have hyR : b.rOut ≤ y := le_trans hxdiv hyI.1
        apply hθzero
        intro hyball
        have hyabs : |y| < b.rOut := by
          simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hyball
        exact not_lt_of_ge (le_trans hyR (le_abs_self y)) hyabs
      _ = 0 := by simp
  have hχsupport : Function.support χ ⊆
      Set.Icc (-(P * (b.rOut + 1))) (P * b.rOut) := by
    intro x hx
    have hxne : χ x ≠ 0 := by simpa using hx
    by_contra hnot
    have hnot' : x < -(P * (b.rOut + 1)) ∨ P * b.rOut < x := by
      simpa only [Set.mem_Icc, not_and_or, not_le] using hnot
    rcases hnot' with hleft | hright
    · exact hxne (hχzero_left x hleft.le)
    · exact hxne (hχzero_right x hright.le)
  have hχcs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hχsupport
  refine ⟨χ, hχcd, hχcs, fun x ↦ ⟨hχnonneg x, hχle x⟩, ?_⟩
  intro x
  let a := x / P
  have hterm (m : ℤ) :
      χ (x + P * m) = ∫ y in a + m..a + m + 1, θ y := by
    rw [hχeq]
    congr 2 <;> dsimp [a] <;> field_simp [hP.ne']
  convert hθint.hasSum_intervalIntegral a using 1
  · funext m
    exact hterm m
  · exact hθi.symm

theorem periodize_add_period (L : ℝ) (ψ : ℝ × ℝ → ℂ) (t x : ℝ) :
    periodize L ψ (t, x + 2 * Real.pi * L) = periodize L ψ (t, x) := by
  change (∑' m : ℤ, ψ (t, x + 2 * Real.pi * L + 2 * Real.pi * L * m)) = _
  calc
    _ = ∑' m : ℤ, ψ (t, x + 2 * Real.pi * L * Equiv.addRight 1 m) := by
      apply tsum_congr
      intro m
      congr 2
      rw [show Equiv.addRight (1 : ℤ) m = m + 1 by rfl]
      push_cast
      ring
    _ = ∑' m : ℤ, ψ (t, x + 2 * Real.pi * L * m) := by
      exact (Equiv.addRight (1 : ℤ)).tsum_eq
        (fun m : ℤ ↦ ψ (t, x + 2 * Real.pi * L * m))

private theorem periodize_eq_finset_sum_on_nhds (L : ℝ) (hL : 0 < L)
    (ψ : ℝ × ℝ → ℂ) (hψc : HasCompactSupport ψ) (z : ℝ × ℝ) :
    ∃ S : Finset ℤ, ∃ U ∈ 𝓝 z,
      (∀ w ∈ U, ∀ m ∉ S, ψ (w.1, w.2 + 2 * Real.pi * L * m) = 0) ∧
      (∀ w ∈ U, periodize L ψ w =
        ∑ m ∈ S, ψ (w.1, w.2 + 2 * Real.pi * L * m)) := by
  classical
  let P := 2 * Real.pi * L
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨R, hR⟩ := hψc.exists_bound_of_continuousOn continuous_snd.continuousOn
  let R' := max R 0
  have hR' (w : ℝ × ℝ) (hw : w ∈ tsupport ψ) : |w.2| ≤ R' := by
    have h := hR w hw
    simpa only [Real.norm_eq_abs] using h.trans (le_max_left R 0)
  let C := (R' + |z.2| + 1) / P
  let q := Int.ceil C
  let S := Finset.Icc (-q) q
  let U := Set.Ioo (z.1 - 1) (z.1 + 1) ×ˢ Set.Ioo (z.2 - 1) (z.2 + 1)
  have hU : U ∈ 𝓝 z := by
    apply (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    exact ⟨by constructor <;> linarith, by constructor <;> linarith⟩
  have hzero (w : ℝ × ℝ) (hw : w ∈ U) (m : ℤ) (hm : m ∉ S) :
      ψ (w.1, w.2 + P * m) = 0 := by
    by_contra hmψ
    have hsupp : (w.1, w.2 + P * m) ∈ tsupport ψ :=
      subset_tsupport ψ (by simpa using hmψ)
    have hterm := hR' (w.1, w.2 + P * m) hsupp
    have hw2 : |w.2| ≤ |z.2| + 1 := by
      have hdist : |w.2 - z.2| < 1 := by
        apply abs_lt.mpr
        constructor
        · have h := hw.2.1
          linarith
        · have h := hw.2.2
          linarith
      calc
        |w.2| ≤ |w.2 - z.2| + |z.2| := by
          simpa only [sub_zero] using abs_sub_le w.2 z.2 0
        _ ≤ |z.2| + 1 := by nlinarith
    have hpm : P * |(m : ℝ)| ≤ R' + |z.2| + 1 := by
      calc
        P * |(m : ℝ)| = |P * (m : ℝ)| := by rw [abs_mul, abs_of_pos hP]
        _ = |(w.2 + P * m) - w.2| := by congr 1; ring
        _ ≤ |w.2 + P * m| + |w.2| := abs_sub _ _
        _ ≤ R' + (|z.2| + 1) := add_le_add hterm hw2
        _ = R' + |z.2| + 1 := by ring
    have hpm' : |(m : ℝ)| * P ≤ R' + |z.2| + 1 := by
      simpa only [mul_comm] using hpm
    have hmC : |(m : ℝ)| ≤ C := (le_div_iff₀ hP).2 (by simpa [C] using hpm')
    have hmabs : |(m : ℝ)| ≤ (q : ℝ) := hmC.trans (Int.le_ceil C)
    have hmI : (m : ℝ) ∈ Set.Icc (-(q : ℝ)) (q : ℝ) := abs_le.mp hmabs
    have hmlo : -q ≤ m := by exact_mod_cast hmI.1
    have hmhi : m ≤ q := by exact_mod_cast hmI.2
    have hmS : m ∈ S := Finset.mem_Icc.mpr ⟨hmlo, hmhi⟩
    exact hm hmS
  refine ⟨S, U, hU, fun w hw m hm ↦ ?_, fun w hw ↦ ?_⟩
  · simpa [P] using hzero w hw m hm
  · change (∑' m : ℤ, ψ (w.1, w.2 + P * m)) = _
    rw [tsum_eq_sum]
    intro m hm
    exact hzero w hw m hm

private theorem hasFDerivAt_translate (P : ℝ) (m : ℤ) (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1, w.2 + P * m))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := by
  convert (hasFDerivAt_id z).add_const (0, P * m) using 1
  · ext w
    · simp
    · rfl

theorem contDiff_periodize (L : ℝ) (hL : 0 < L) (ψ : ℝ × ℝ → ℂ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (periodize L ψ) ∧ ∀ z v,
      fderiv ℝ (periodize L ψ) z v =
        periodize L (fun z' ↦ fderiv ℝ ψ z' v) z := by
  classical
  let P := 2 * Real.pi * L
  have hψdiff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hcont : ContDiff ℝ ∞ (periodize L ψ) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    obtain ⟨S, U, hU, _, hEq⟩ := periodize_eq_finset_sum_on_nhds L hL ψ hψc z
    let G : ℝ × ℝ → ℂ := fun w ↦ ∑ m ∈ S, ψ (w.1, w.2 + P * m)
    have hG : ContDiff ℝ ∞ G := by
      dsimp [G]
      fun_prop
    apply hG.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hU] with w hw
    simpa [G, P] using hEq w hw
  refine ⟨hcont, ?_⟩
  intro z v
  obtain ⟨S, U, hU, hzero, hEq⟩ :=
    periodize_eq_finset_sum_on_nhds L hL ψ hψc z
  let G : ℝ × ℝ → ℂ := fun w ↦ ∑ m ∈ S, ψ (w.1, w.2 + P * m)
  have hfdtranslate (m : ℤ) :
      fderiv ℝ (fun w : ℝ × ℝ ↦ ψ (w.1, w.2 + P * m)) z =
        fderiv ℝ ψ (z.1, z.2 + P * m) := by
    let T : ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, w.2 + P * m)
    have hψd : DifferentiableAt ℝ ψ (z.1, z.2 + P * m) :=
      hψdiff.differentiableAt
    have hcomp := hψd.hasFDerivAt.comp z (hasFDerivAt_translate P m z)
    simpa [T, Function.comp_def, ContinuousLinearMap.comp_id] using hcomp.fderiv
  have hzeroDeriv (m : ℤ) (hm : m ∉ S) :
      fderiv ℝ ψ (z.1, z.2 + P * m) = 0 := by
    let T : ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, w.2 + P * m)
    have hT : (fun w : ℝ × ℝ ↦ ψ (T w)) =ᶠ[𝓝 z]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [hU] with w hw
      simpa [T, P] using hzero w hw m hm
    have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hT
    have hconst : fderiv ℝ (fun _ : ℝ × ℝ ↦ (0 : ℂ)) z = 0 := by
      change fderiv ℝ (Function.const (ℝ × ℝ) (0 : ℂ)) z = 0
      rw [fderiv_const]
      rfl
    rw [hconst] at hfd
    calc
      fderiv ℝ ψ (z.1, z.2 + P * m) =
          fderiv ℝ (fun w : ℝ × ℝ ↦ ψ (T w)) z := by
            symm
            exact hfdtranslate m
      _ = 0 := hfd
  have hlocal : periodize L ψ =ᶠ[𝓝 z] G := by
    filter_upwards [hU] with w hw
    exact hEq w hw
  have hGfd : fderiv ℝ G z =
      ∑ m ∈ S, fderiv ℝ (fun w : ℝ × ℝ ↦ ψ (w.1, w.2 + P * m)) z := by
    dsimp [G]
    rw [show (fun w : ℝ × ℝ ↦ ∑ m ∈ S, ψ (w.1, w.2 + P * m)) =
        ∑ m ∈ S, (fun w : ℝ × ℝ ↦ ψ (w.1, w.2 + P * m)) by
      ext w
      simp]
    rw [fderiv_sum (fun m hm ↦ ?_)]
    let T : ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, w.2 + P * m)
    have hψAt : DifferentiableAt ℝ ψ (T z) := hψdiff.differentiableAt
    exact hψAt.comp z (hasFDerivAt_translate P m z).differentiableAt
  have hGfd' : fderiv ℝ G z =
      ∑ m ∈ S, fderiv ℝ ψ (z.1, z.2 + P * m) := by
    simp_rw [hfdtranslate] at hGfd
    exact hGfd
  have hGfd_apply : fderiv ℝ G z v =
      ∑ m ∈ S, fderiv ℝ ψ (z.1, z.2 + P * m) v := by
    rw [hGfd']
    simp
  have hsum : (∑' m : ℤ, fderiv ℝ ψ (z.1, z.2 + P * m) v) =
      ∑ m ∈ S, fderiv ℝ ψ (z.1, z.2 + P * m) v := by
    apply tsum_eq_sum
    intro m hm
    rw [hzeroDeriv m hm]
    simp
  calc
    fderiv ℝ (periodize L ψ) z v = fderiv ℝ G z v := by
      exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℂ => D v) hlocal.fderiv_eq
    _ = ∑ m ∈ S, fderiv ℝ ψ (z.1, z.2 + P * m) v := hGfd_apply
    _ = ∑' m : ℤ, fderiv ℝ ψ (z.1, z.2 + P * m) v := hsum.symm

/-- I8(a),(c): the space-time integral against a compactly supported `ψ` of a function that is
periodic in `x` is the integral over `ℝ × [0, 2πL]` against `ψ^{per}`. -/
theorem integral_mul_eq_integral_periodize (L : ℝ) (hL : 0 < L)
    (g : C(ℝ × ℝ, ℂ))
    (hg : ∀ t x, g (t, x + 2 * Real.pi * L) = g (t, x))
    (ψ : ℝ × ℝ → ℂ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, g z * ψ z =
      ∫ t, ∫ x in (0 : ℝ)..2 * Real.pi * L, g (t, x) * periodize L ψ (t, x) := by
  classical
  let P := 2 * Real.pi * L
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨R, hR⟩ := hψc.exists_bound_of_continuousOn continuous_snd.continuousOn
  let R' := max R 0
  have hR' (z : ℝ × ℝ) (hz : z ∈ tsupport ψ) : |z.2| ≤ R' := by
    have h := hR z hz
    simpa only [Real.norm_eq_abs] using h.trans (le_max_left R 0)
  let C := (R' + P) / P
  let q := Int.ceil C
  let S := Finset.Icc (-q) q
  have hshiftzero (t x : ℝ) (hx : x ∈ Set.Icc 0 P) (m : ℤ) (hm : m ∉ S) :
      ψ (t, x + P * m) = 0 := by
    by_contra hψ0
    have hbound := hR' (t, x + P * m)
      (subset_tsupport ψ (by simpa using hψ0))
    have hxabs : |x| ≤ P := by
      rw [abs_of_nonneg hx.1]
      exact hx.2
    have hpm : P * |(m : ℝ)| ≤ R' + P := by
      calc
        P * |(m : ℝ)| = |P * (m : ℝ)| := by rw [abs_mul, abs_of_pos hP]
        _ = |(x + P * m) - x| := by congr 1; ring
        _ ≤ |x + P * m| + |x| := abs_sub _ _
        _ ≤ R' + P := add_le_add hbound hxabs
    have hpm' : |(m : ℝ)| * P ≤ R' + P := by simpa only [mul_comm] using hpm
    have hmC : |(m : ℝ)| ≤ C := (le_div_iff₀ hP).2 (by simpa [C] using hpm')
    have hmabs : |(m : ℝ)| ≤ (q : ℝ) := hmC.trans (Int.le_ceil C)
    have hmI : (m : ℝ) ∈ Set.Icc (-(q : ℝ)) (q : ℝ) := abs_le.mp hmabs
    have hmlo : -q ≤ m := by exact_mod_cast hmI.1
    have hmhi : m ≤ q := by exact_mod_cast hmI.2
    exact hm (Finset.mem_Icc.mpr ⟨hmlo, hmhi⟩)
  have hperiodizeFinite (t x : ℝ) (hx : x ∈ Set.Icc 0 P) :
      periodize L ψ (t, x) = ∑ m ∈ S, ψ (t, x + P * m) := by
    change (∑' m : ℤ, ψ (t, x + P * m)) = _
    rw [tsum_eq_sum]
    intro m hm
    exact hshiftzero t x hx m hm
  have hslice (t : ℝ) :
      ∫ x, g (t, x) * ψ (t, x) =
        ∫ x in (0 : ℝ)..P, g (t, x) * periodize L ψ (t, x) := by
    let f : ℝ → ℂ := fun x ↦ g (t, x) * ψ (t, x)
    have hfcont : Continuous f := by
      dsimp [f]
      fun_prop
    have hfsupport : Function.support f ⊆ Set.Icc (-R') R' := by
      intro x hx
      have hfx : f x ≠ 0 := by simpa using hx
      have hψx : ψ (t, x) ≠ 0 := by
        intro hzero
        exact hfx (by simp [f, hzero])
      have hb := hR' (t, x) (subset_tsupport ψ (by simpa using hψx))
      exact abs_le.mp hb
    have hfcs : HasCompactSupport f :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hfsupport
    have hfint : Integrable f := hfcont.integrable_of_hasCompactSupport hfcs
    let fscale : ℝ → ℂ := fun y ↦ P • f (P * y)
    have hfscalecont : Continuous fscale := by
      dsimp [fscale]
      fun_prop
    have hfscalesupport : Function.support fscale ⊆
        Set.Icc (-(R' / P)) (R' / P) := by
      intro y hy
      have hfy : f (P * y) ≠ 0 := by
        intro hzero
        apply hy
        simp [fscale, hzero]
      have hψy : ψ (t, P * y) ≠ 0 := by
        intro hzero
        exact hfy (by simp [f, hzero])
      have hb := hR' (t, P * y) (subset_tsupport ψ (by simpa using hψy))
      have hyabs : |y| ≤ R' / P := by
        apply (le_div_iff₀ hP).2
        calc
          |y| * P = |y * P| := by rw [abs_mul, abs_of_pos hP]
          _ = |P * y| := by rw [mul_comm]
          _ ≤ R' := hb
      exact abs_le.mp hyabs
    have hfscalecs : HasCompactSupport fscale :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hfscalesupport
    have hfscaleint : Integrable fscale := hfscalecont.integrable_of_hasCompactSupport hfscalecs
    have hscaleTotal : (∫ y, fscale y) = ∫ x, f x := by
      dsimp [fscale]
      calc
        (∫ y, P • f (P * y)) = P • ∫ y, f (P * y) := integral_smul P _
        _ = P • ((P⁻¹) • ∫ x, f x) := by
          rw [MeasureTheory.Measure.integral_comp_mul_left]
          congr 2
          exact abs_of_pos (inv_pos.mpr hP)
        _ = ∫ x, f x := by
          simp only [smul_smul, mul_inv_cancel₀ hP.ne', one_smul]
    have hscaleCell (m : ℤ) :
        (∫ y in (m : ℝ)..(m : ℝ) + 1, fscale y) =
          ∫ x in P * m..P * m + P, f x := by
      calc
        (∫ y in (m : ℝ)..(m : ℝ) + 1, fscale y) =
            P • ∫ y in (m : ℝ)..(m : ℝ) + 1, f (P * y) := by
              rw [intervalIntegral.integral_smul]
        _ = P • (P⁻¹ • ∫ x in P * (m : ℝ)..P * ((m : ℝ) + 1), f x) := by
              rw [intervalIntegral.integral_comp_mul_left f hP.ne']
        _ = ∫ x in P * m..P * m + P, f x := by
              simp only [smul_smul, mul_inv_cancel₀ hP.ne', one_smul]
              congr 1
              ring
    have hcellHas : HasSum (fun m : ℤ ↦ ∫ x in P * m..P * m + P, f x)
        (∫ x, f x) := by
      convert hfscaleint.hasSum_intervalIntegral (0 : ℝ) using 1
      · funext m
        simpa only [zero_add] using (hscaleCell m).symm
      · exact hscaleTotal.symm
    have hcellzero (m : ℤ) (hm : m ∉ S) :
        ∫ x in P * m..P * m + P, f x = 0 := by
      have hzero : ∀ x ∈ Set.uIcc (P * m) (P * m + P), f x = 0 := by
        intro x hx
        have hxI := hx
        rw [Set.uIcc_of_le (by nlinarith [hP])] at hxI
        have hyI : x - P * m ∈ Set.Icc 0 P := by
          constructor <;> nlinarith [hxI.1, hxI.2]
        have hψzero := hshiftzero t (x - P * m) hyI m hm
        have hxeq : (x - P * m) + P * m = x := by ring
        have hψx : ψ (t, x) = 0 := by simpa [hxeq] using hψzero
        simp [f, hψx]
      calc
        (∫ x in P * m..P * m + P, f x) = ∫ x in P * m..P * m + P, (0 : ℂ) :=
          intervalIntegral.integral_congr hzero
        _ = 0 := by simp
    have htotal : ∫ x, f x = ∑ m ∈ S, ∫ x in P * m..P * m + P, f x := by
      calc
        ∫ x, f x = ∑' m : ℤ, ∫ x in P * m..P * m + P, f x := hcellHas.tsum_eq.symm
        _ = ∑ m ∈ S, ∫ x in P * m..P * m + P, f x := tsum_eq_sum hcellzero
    have hfinite :
        ∫ x in (0 : ℝ)..P, g (t, x) * periodize L ψ (t, x) =
          ∑ m ∈ S, ∫ x in (0 : ℝ)..P, g (t, x) * ψ (t, x + P * m) := by
      calc
        _ = ∫ x in (0 : ℝ)..P, ∑ m ∈ S, g (t, x) * ψ (t, x + P * m) := by
          apply intervalIntegral.integral_congr
          intro x hx
          have hxI : x ∈ Set.Icc 0 P := by
            simpa only [Set.uIcc_of_le hP.le] using hx
          change g (t, x) * periodize L ψ (t, x) = _
          rw [hperiodizeFinite t x hxI, Finset.mul_sum]
        _ = ∑ m ∈ S, ∫ x in (0 : ℝ)..P, g (t, x) * ψ (t, x + P * m) :=
          intervalIntegral.integral_finsetSum (fun m hm ↦ by
            have hcont : Continuous (fun x : ℝ ↦ g (t, x) * ψ (t, x + P * m)) := by
              fun_prop
            exact hcont.intervalIntegrable _ _)
    have hshift (m : ℤ) :
        ∫ x in (0 : ℝ)..P, g (t, x) * ψ (t, x + P * m) =
          ∫ x in P * m..P * m + P, f x := by
      have hper : Function.Periodic (fun y : ℝ ↦ g (t, y)) P := hg t
      have hgm (x : ℝ) : g (t, x + P * m) = g (t, x) := by
        simpa only [mul_comm] using hper.int_mul m x
      calc
        _ = ∫ x in (0 : ℝ)..P, f (x + P * m) := by
          apply intervalIntegral.integral_congr
          intro x hx
          simp [f, hgm]
        _ = ∫ x in (0 : ℝ) + P * m..P + P * m, f x :=
          intervalIntegral.integral_comp_add_right f (P * m)
        _ = ∫ x in P * m..P * m + P, f x := by
          simp only [zero_add, add_comm P (P * m)]
    calc
      ∫ x, f x = ∑ m ∈ S, ∫ x in P * m..P * m + P, f x := htotal
      _ = ∑ m ∈ S, ∫ x in (0 : ℝ)..P, g (t, x) * ψ (t, x + P * m) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [hshift]
      _ = ∫ x in (0 : ℝ)..P, g (t, x) * periodize L ψ (t, x) := hfinite.symm
  let H : ℝ × ℝ → ℂ := fun z ↦ g z * ψ z
  have hHcont : Continuous H := by
    dsimp [H]
    fun_prop
  have hHcs : HasCompactSupport H := hψc.mul_left
  have hHint : Integrable H := hHcont.integrable_of_hasCompactSupport hHcs
  have hHint' : Integrable H (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod ℝ ℝ] using hHint
  calc
    (∫ z, g z * ψ z) = ∫ z, H z := by rfl
    _ = ∫ t, ∫ x, H (t, x) := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact integral_prod H hHint'
    _ = ∫ t, ∫ x in (0 : ℝ)..P, g (t, x) * periodize L ψ (t, x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun t ↦ by simpa only [H] using hslice t)

private noncomputable def spatialPeriodize (L : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' m : ℤ, f (x + 2 * Real.pi * L * m)

private theorem spatialPeriodize_local_sum (L : ℝ) (hL : 0 < L) (f : ℝ → ℂ)
    (hfc : HasCompactSupport f) (x : ℝ) :
    ∃ S : Finset ℤ, ∃ U ∈ 𝓝 x,
      (∀ y ∈ U, ∀ m ∉ S, f (y + 2 * Real.pi * L * m) = 0) ∧
      (∀ y ∈ U, spatialPeriodize L f y = ∑ m ∈ S, f (y + 2 * Real.pi * L * m)) := by
  classical
  let P := 2 * Real.pi * L
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨R, hR⟩ := hfc.exists_bound_of_continuousOn continuous_id.continuousOn
  let R' := max R 0
  have hR' (y : ℝ) (hy : y ∈ tsupport f) : |y| ≤ R' := by
    have h := hR y hy
    change |y| ≤ max R 0
    simpa only [Real.norm_eq_abs, id] using h.trans (le_max_left R 0)
  let C := (R' + |x| + 1) / P
  let q := Int.ceil C
  let S := Finset.Icc (-q) q
  let U := Set.Ioo (x - 1) (x + 1)
  have hU : U ∈ 𝓝 x := by
    apply isOpen_Ioo.mem_nhds
    constructor <;> linarith
  have hzero (y : ℝ) (hy : y ∈ U) (m : ℤ) (hm : m ∉ S) :
      f (y + P * m) = 0 := by
    by_contra hne
    have hsupp : y + P * m ∈ tsupport f := subset_tsupport f (by simpa using hne)
    have hterm := hR' (y + P * m) hsupp
    have hyx : |y - x| < 1 := by
      apply abs_lt.mpr
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hyabs : |y| ≤ |x| + 1 := by
      calc
        |y| ≤ |y - x| + |x| := by simpa only [sub_zero] using abs_sub_le y x 0
        _ ≤ |x| + 1 := by linarith
    have hpm : P * |(m : ℝ)| ≤ R' + |x| + 1 := by
      calc
        P * |(m : ℝ)| = |P * (m : ℝ)| := by rw [abs_mul, abs_of_pos hP]
        _ = |(y + P * m) - y| := by congr 1; ring
        _ ≤ |y + P * m| + |y| := abs_sub _ _
        _ ≤ R' + |x| + 1 := by nlinarith [hterm, hyabs]
    have hpm' : |(m : ℝ)| * P ≤ R' + |x| + 1 := by
      simpa only [mul_comm] using hpm
    have hmC : |(m : ℝ)| ≤ C := (le_div_iff₀ hP).2 (by simpa [C] using hpm')
    have hmabs : |(m : ℝ)| ≤ (q : ℝ) := hmC.trans (Int.le_ceil C)
    have hmI : (m : ℝ) ∈ Set.Icc (-(q : ℝ)) (q : ℝ) := abs_le.mp hmabs
    have hmlo : -q ≤ m := by exact_mod_cast hmI.1
    have hmhi : m ≤ q := by exact_mod_cast hmI.2
    exact hm (Finset.mem_Icc.mpr ⟨hmlo, hmhi⟩)
  refine ⟨S, U, hU, fun y hy m hm ↦ ?_, fun y hy ↦ ?_⟩
  · simpa [P] using hzero y hy m hm
  · change (∑' m : ℤ, f (y + P * m)) = _
    rw [tsum_eq_sum]
    intro m hm
    exact hzero y hy m hm

private theorem contDiff_spatialPeriodize (L : ℝ) (hL : 0 < L) (f : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ContDiff ℝ ∞ (spatialPeriodize L f) ∧
      ∀ x, deriv (spatialPeriodize L f) x = spatialPeriodize L (deriv f) x := by
  classical
  let P := 2 * Real.pi * L
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hcont : ContDiff ℝ ∞ (spatialPeriodize L f) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨S, U, hU, _, hEq⟩ := spatialPeriodize_local_sum L hL f hfc x
    let G : ℝ → ℂ := fun y ↦ ∑ m ∈ S, f (y + P * m)
    have hG : ContDiff ℝ ∞ G := by
      dsimp [G]
      fun_prop
    apply hG.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hU] with y hy
    simpa [G, P] using hEq y hy
  refine ⟨hcont, ?_⟩
  intro x
  obtain ⟨S, U, hU, hzero, hEq⟩ := spatialPeriodize_local_sum L hL f hfc x
  let G : ℝ → ℂ := fun y ↦ ∑ m ∈ S, f (y + P * m)
  have hterm (m : ℤ) :
      HasDerivAt (fun y : ℝ ↦ f (y + P * m)) (deriv f (x + P * m)) x := by
    have hfd : DifferentiableAt ℝ f (x + P * m) := hdiff.differentiableAt
    exact hfd.hasDerivAt.comp_add_const x (P * m)
  have hzeroDeriv (m : ℤ) (hm : m ∉ S) : deriv f (x + P * m) = 0 := by
    have hT : (fun y : ℝ ↦ f (y + P * m)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hU] with y hy
      simpa [P] using hzero y hy m hm
    have hfd := hT.deriv_eq
    calc
      deriv f (x + P * m) = deriv (fun y : ℝ ↦ f (y + P * m)) x :=
        (hterm m).deriv.symm
      _ = 0 := by simpa only [deriv_const] using hfd
  have hlocal : spatialPeriodize L f =ᶠ[𝓝 x] G := by
    filter_upwards [hU] with y hy
    exact hEq y hy
  have hGder : HasDerivAt G (∑ m ∈ S, deriv f (x + P * m)) x := by
    have hsumder : HasDerivAt (∑ m ∈ S, fun y : ℝ ↦ f (y + P * m))
        (∑ m ∈ S, deriv f (x + P * m)) x := by
      apply HasDerivAt.sum
      intro m hm
      exact hterm m
    have hfun : (fun y : ℝ ↦ ∑ m ∈ S, f (y + P * m)) =
        ∑ m ∈ S, fun y : ℝ ↦ f (y + P * m) := by
      funext y
      simp
    change HasDerivAt (fun y : ℝ ↦ ∑ m ∈ S, f (y + P * m)) _ _
    rw [hfun]
    exact hsumder
  have hsum : (∑' m : ℤ, deriv f (x + P * m)) =
      ∑ m ∈ S, deriv f (x + P * m) := by
    apply tsum_eq_sum
    intro m hm
    rw [hzeroDeriv m hm]
  calc
    deriv (spatialPeriodize L f) x = deriv G x := hlocal.deriv_eq
    _ = ∑ m ∈ S, deriv f (x + P * m) := hGder.deriv
    _ = ∑' m : ℤ, deriv f (x + P * m) := hsum.symm

private theorem integral_mul_spatialPeriodize (L : ℝ) (hL : 0 < L) (g : C(ℝ, ℂ))
    (hg : ∀ x, g (x + 2 * Real.pi * L) = g x) (f : ℝ → ℂ) (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    ∫ x, g x * f x = ∫ x in (0 : ℝ)..2 * Real.pi * L, g x * spatialPeriodize L f x := by
  let b : ContDiffBump (0 : ℝ) := default
  let θ : ℝ → ℝ := b.normed volume
  have hθcd : ContDiff ℝ ∞ θ := b.contDiff_normed
  have hθc : Continuous θ := hθcd.continuous
  have hθcs : HasCompactSupport θ := b.hasCompactSupport_normed
  have hθint : Integrable θ := b.integrable_normed
  have hθi : ∫ t, θ t = 1 := b.integral_normed
  let H : C(ℝ × ℝ, ℂ) := ⟨fun z ↦ g z.2, by fun_prop⟩
  let Ψ : ℝ × ℝ → ℂ := fun z ↦ (θ z.1 : ℂ) * f z.2
  have hHperiodic (t x : ℝ) : H (t, x + 2 * Real.pi * L) = H (t, x) := by
    exact hg x
  have hΨc : Continuous Ψ := by
    dsimp [Ψ]
    fun_prop
  have hΨcs : HasCompactSupport Ψ := by
    apply HasCompactSupport.of_support_subset_isCompact (hθcs.prod hfc)
    intro z hz
    constructor
    · apply subset_tsupport θ
      by_contra hzθ
      have hzero : θ z.1 = 0 := by simpa using hzθ
      exact hz (by simp [Ψ, hzero])
    · apply subset_tsupport f
      by_contra hzf
      have hzero : f z.2 = 0 := by simpa using hzf
      exact hz (by simp [Ψ, hzero])
  have hperiodize (t x : ℝ) :
      periodize L Ψ (t, x) = (θ t : ℂ) * spatialPeriodize L f x := by
    simp [periodize, Ψ, spatialPeriodize, tsum_mul_left]
  have hfull := integral_mul_eq_integral_periodize L hL H hHperiodic Ψ hΨc hΨcs
  let K : ℝ × ℝ → ℂ := fun z ↦ H z * Ψ z
  have hKc : Continuous K := by
    dsimp [K]
    fun_prop
  have hKcs : HasCompactSupport K := hΨcs.mul_left
  have hKint : Integrable K := hKc.integrable_of_hasCompactSupport hKcs
  have hKint' : Integrable K (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod ℝ ℝ] using hKint
  have hleft : (∫ z, H z * Ψ z) =
      (∫ t, θ t * (∫ x, g x * f x)) := by
    calc
      (∫ z, H z * Ψ z) = ∫ t, ∫ x, H (t, x) * Ψ (t, x) := by
        rw [Measure.volume_eq_prod ℝ ℝ]
        exact integral_prod K hKint'
      _ = ∫ t, θ t * (∫ x, g x * f x) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun t ↦ by
          change (∫ x, H (t, x) * Ψ (t, x)) = _
          calc
            _ = ∫ x, (θ t : ℂ) * (g x * f x) := by
              apply integral_congr_ae
              exact ae_of_all _ (fun x ↦ by simp [H, Ψ]; ring)
            _ = _ := integral_const_mul _ _)
  have hright : (∫ t, ∫ x in (0 : ℝ)..2 * Real.pi * L,
      H (t, x) * periodize L Ψ (t, x)) =
      (∫ t, θ t * (∫ x in (0 : ℝ)..2 * Real.pi * L,
        g x * spatialPeriodize L f x)) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun t ↦ by
      change (∫ x in (0 : ℝ)..2 * Real.pi * L,
        H (t, x) * periodize L Ψ (t, x)) = _
      calc
        _ = ∫ x in (0 : ℝ)..2 * Real.pi * L,
            (θ t : ℂ) * (g x * spatialPeriodize L f x) := by
          apply intervalIntegral.integral_congr
          intro x hx
          simp [H, hperiodize]
          ring
        _ = _ := intervalIntegral.integral_const_mul _ _)
  have hθi' : ∫ t, (θ t : ℂ) = 1 := by
    rw [integral_complex_ofReal, hθi]
    norm_num
  rw [hleft, hright, integral_mul_const, integral_mul_const, hθi'] at hfull
  simpa using hfull

private theorem hasDerivAt_mode_for_weak (L : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (mode L k) (Complex.I * ((k : ℝ) / L : ℂ) * mode L k x) x := by
  let a : ℝ := (k : ℝ) / L
  let g : ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (a • ContinuousLinearMap.id ℝ ℝ)
  have hlin : HasDerivAt (fun y : ℝ ↦ ((a * y : ℝ) : ℂ)) (a : ℂ) x := by
    convert (ContinuousLinearMap.hasDerivAt g : HasDerivAt (⇑g) (g 1) x) using 1
    · ext y
      simp [g, Complex.ofRealCLM_apply]
    · simp [g, Complex.ofRealCLM_apply]
  have harg : HasDerivAt (fun y : ℝ ↦ ((a * y : ℝ) : ℂ) * Complex.I)
      ((a : ℂ) * Complex.I) x := by
    convert hlin.mul_const Complex.I using 1
  have hexp := harg.cexp
  have hmode := hexp.const_mul (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  convert hmode using 1
  · ext y
    simp only [mode, ContinuousMap.coe_mk]
    congr 1
  · simp only [mode, ContinuousMap.coe_mk]
    rw [Complex.ofReal_div, Complex.ofReal_intCast]
    ring

/-- Theorem 11.1, Step 1 (the coefficient ODE): the Fourier coefficients of a
continuous periodic distributional solution are `C¹` and solve the coefficient ODE. -/
theorem IsPeriodicNLSSolution.hasDerivAt_coeff {p L : ℝ} (hp : 3 ≤ p) (hL : 0 < L)
    {φ : C(ℝ, ℂ)} {u : C(ℝ × ℝ, ℂ)} (hu : IsPeriodicNLSSolution p L φ u)
    (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ coeff L k fun x ↦ u (s, x))
      (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * coeff L k (fun x ↦ u (t, x))) -
        Complex.I * coeff L k (fun x ↦ nlsNonlin p (u (t, x)))) t := by
  classical
  let P := 2 * Real.pi * L
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨χ, hχcd, hχcs, hχrange, hχsum⟩ := exists_periodic_partition L hL
  let ebar : ℝ → ℂ := fun x ↦ starRingEnd ℂ (mode L k x)
  have hmodecd : ContDiff ℝ ∞ (mode L k) := by
    let a : ℝ := (k : ℝ) / L
    let c : ℂ := (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    have hlinear : ContDiff ℝ ∞ (fun x : ℝ ↦ a * x) := contDiff_const.mul contDiff_id
    have harg : ContDiff ℝ ∞ (fun x : ℝ ↦ ((a * x : ℝ) : ℂ) * Complex.I) := by
      exact (hlinear.continuousLinearMap_comp Complex.ofRealCLM).mul contDiff_const
    change ContDiff ℝ ∞ (fun x : ℝ ↦ c * Complex.exp (((a * x : ℝ) : ℂ) * Complex.I))
    exact contDiff_const.mul harg.cexp
  have hbarcd : ContDiff ℝ ∞ ebar := by
    change ContDiff ℝ ∞ (Complex.conjCLE.toContinuousLinearMap ∘ mode L k)
    exact hmodecd.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  have hbarperiod : Function.Periodic ebar P := by
    intro x
    have hmode := periodic_mode L hL k x
    simpa [ebar, P] using congrArg (starRingEnd ℂ) hmode
  have hfreqbar (x : ℝ) :
      HasDerivAt ebar (-Complex.I * ((k : ℝ) / L : ℂ) * ebar x) x := by
    have hm : HasDerivAt (fun y ↦ starRingEnd ℂ (mode L k y))
        (starRingEnd ℂ (Complex.I * ((k : ℝ) / L : ℂ) * mode L k x)) x :=
      HasDerivAt.star (hasDerivAt_mode_for_weak L k x)
    convert hm using 1
    simp [ebar, Complex.conj_I, Complex.conj_ofReal]
  have hbarDeriv : deriv ebar = fun x ↦ -Complex.I * ((k : ℝ) / L : ℂ) * ebar x := by
    funext x
    exact (hfreqbar x).deriv
  have hbarSecond (x : ℝ) :
      deriv (deriv ebar) x = -((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * ebar x := by
    rw [hbarDeriv, deriv_const_mul _ (hfreqbar x).differentiableAt, (hfreqbar x).deriv]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  let χℂ : ℝ → ℂ := fun x ↦ (χ x : ℂ)
  have hχℂcd : ContDiff ℝ ∞ χℂ := by
    change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ χ)
    exact hχcd.continuousLinearMap_comp Complex.ofRealCLM
  have hχℂcs : HasCompactSupport χℂ := by
    change IsCompact (tsupport χℂ)
    have hsupp : Function.support χℂ = Function.support χ := by
      ext x
      simp [χℂ]
    have hts : tsupport χℂ = tsupport χ := by
      change closure (Function.support χℂ) = closure (Function.support χ)
      rw [hsupp]
    rw [hts]
    exact hχcs
  let ηfun : ℝ → ℂ := fun x ↦ χℂ x * ebar x
  have hηcd : ContDiff ℝ ∞ ηfun := hχℂcd.mul hbarcd
  have hηcs : HasCompactSupport ηfun := hχℂcs.mul_right
  let η : 𝓢(ℝ, ℂ) := hηcs.toSchwartzMap hηcd
  have hηeq : (η : ℝ → ℂ) = ηfun := rfl
  have hηperiod (x : ℝ) : spatialPeriodize L ηfun x = ebar x := by
    have hχsumℂ : HasSum (fun m : ℤ ↦ (χ (x + P * m) : ℂ)) 1 := by
      convert (hχsum x).map Complex.ofRealCLM Complex.ofRealCLM.continuous using 1
      · funext m
        simp [P, Complex.ofRealCLM_apply]
      · simp
    have hscaled := hχsumℂ.mul_left (ebar x)
    have hηsum : HasSum (fun m : ℤ ↦ ηfun (x + P * m)) (ebar x) := by
      convert hscaled using 1
      · funext m
        have hshift := hbarperiod.int_mul m x
        have hshift' : ebar (x + P * m) = ebar x := by
          simpa only [mul_comm] using hshift
        change χℂ (x + P * m) * ebar (x + P * m) = ebar x * (χ (x + P * m) : ℂ)
        rw [hshift']
        ring
      · simp
    simpa only [spatialPeriodize] using hηsum.tsum_eq
  have hperfun : spatialPeriodize L ηfun = ebar := funext hηperiod
  have hperiodizeDeriv := (contDiff_spatialPeriodize L hL ηfun hηcd hηcs).2
  have hηprime_period (x : ℝ) :
      spatialPeriodize L (deriv ηfun) x = deriv ebar x := by
    have h := hperiodizeDeriv x
    rw [hperfun] at h
    exact h.symm
  have hηprime_cd : ContDiff ℝ ∞ (deriv ηfun) := hηcd.deriv'
  have hηprime_cs : HasCompactSupport (deriv ηfun) := hηcs.deriv
  have hperiodizeSecond :=
    (contDiff_spatialPeriodize L hL (deriv ηfun) hηprime_cd hηprime_cs).2
  have hηsecond_period (x : ℝ) :
      spatialPeriodize L (deriv (deriv ηfun)) x =
        -((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * ebar x := by
    have h := hperiodizeSecond x
    rw [show spatialPeriodize L (deriv ηfun) = deriv ebar by
      funext y
      exact hηprime_period y] at h
    rw [hbarSecond] at h
    exact h.symm
  have hiter (x : ℝ) : iteratedDeriv 2 η x = deriv (deriv ηfun) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hηeq]
  have hηcontinuous : Continuous ηfun := hηcd.continuous
  have hperU (s : ℝ) : Function.Periodic (u.curry s) P := by
    intro x
    change u (s, x + P) = u (s, x)
    simpa [P] using hu.1 s x
  have hpairing (s : ℝ) :
      (∫ x, u (s, x) * η x) = coeff L k (fun x ↦ u (s, x)) := by
    have h := integral_mul_spatialPeriodize L hL (u.curry s) (hperU s) ηfun hηcontinuous hηcs
    calc
      (∫ x, u (s, x) * η x) = ∫ x, (u.curry s x) * ηfun x := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x ↦ by rfl)
      _ = ∫ x in (0 : ℝ)..P, (u.curry s x) * spatialPeriodize L ηfun x := h
      _ = coeff L k (fun x ↦ u (s, x)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        change (u.curry s) x * spatialPeriodize L ηfun x =
          u (s, x) * starRingEnd ℂ (mode L k x)
        rw [hηperiod x]
        rfl
  let ηsecond : ℝ → ℂ := fun x ↦ deriv (deriv ηfun) x
  have hηsecondcd : ContDiff ℝ ∞ ηsecond := hηcd.deriv'.deriv'
  have hηsecondcs : HasCompactSupport ηsecond := hηcs.deriv.deriv
  have hpairingSecond (s : ℝ) :
      (∫ x, u (s, x) * iteratedDeriv 2 η x) =
        -((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * coeff L k (fun x ↦ u (s, x)) := by
    have h := integral_mul_spatialPeriodize L hL (u.curry s) (hperU s)
      ηsecond hηsecondcd.continuous hηsecondcs
    calc
      (∫ x, u (s, x) * iteratedDeriv 2 η x) = ∫ x, (u.curry s x) * ηsecond x := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x ↦ by
          change u (s, x) * iteratedDeriv 2 η x = (u.curry s x) * ηsecond x
          rw [hiter x]
          rfl)
      _ = ∫ x in (0 : ℝ)..P, (u.curry s x) * spatialPeriodize L ηsecond x := h
      _ = ∫ x in (0 : ℝ)..P,
          (-((((k : ℝ) / L) ^ 2 : ℝ) : ℂ)) * ((u.curry s x) * ebar x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        change (u.curry s) x *
          spatialPeriodize L (fun y ↦ deriv (deriv ηfun) y) x = _
        rw [hηsecond_period x]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        rfl
  let nls : C(ℝ × ℝ, ℂ) :=
    ⟨fun z ↦ nlsNonlin p (u z), (continuous_nlsNonlin p (by linarith)).comp u.continuous⟩
  have hperNls (s : ℝ) : Function.Periodic (nls.curry s) P := by
    intro x
    change nlsNonlin p (u (s, x + P)) = nlsNonlin p (u (s, x))
    simpa [P] using congrArg (nlsNonlin p) (hu.1 s x)
  have hpairingNonlin (s : ℝ) :
      (∫ x, nlsNonlin p (u (s, x)) * η x) =
        coeff L k (fun x ↦ nlsNonlin p (u (s, x))) := by
    have h := integral_mul_spatialPeriodize L hL (nls.curry s) (hperNls s)
      ηfun hηcontinuous hηcs
    calc
      (∫ x, nlsNonlin p (u (s, x)) * η x) = ∫ x, (nls.curry s x) * ηfun x := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x ↦ by rfl)
      _ = ∫ x in (0 : ℝ)..P, (nls.curry s x) * spatialPeriodize L ηfun x := h
      _ = coeff L k (fun x ↦ nlsNonlin p (u (s, x))) := by
        apply intervalIntegral.integral_congr
        intro x hx
        change (nls.curry s) x * spatialPeriodize L ηfun x =
          nlsNonlin p (u (s, x)) * starRingEnd ℂ (mode L k x)
        rw [hηperiod x]
        rfl
  let F : ℝ → ℂ := fun s ↦
    -(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * coeff L k (fun x ↦ u (s, x))) -
      Complex.I * coeff L k (fun x ↦ nlsNonlin p (u (s, x)))
  have hFcont : Continuous F := by
    have huCoeff : Continuous (fun s ↦ coeff L k (fun x ↦ u (s, x))) := by
      convert (continuous_coeff L k).comp u.curry.continuous using 1
      funext s
      congr 1
    have hnlsCoeff : Continuous (fun s ↦ coeff L k (fun x ↦ nlsNonlin p (u (s, x)))) := by
      convert (continuous_coeff L k).comp nls.curry.continuous using 1
      funext s
      congr 1
    change Continuous (fun s ↦
      -(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * coeff L k (fun x ↦ u (s, x))) -
        Complex.I * coeff L k (fun x ↦ nlsNonlin p (u (s, x))))
    have hlin : Continuous (fun s ↦
        Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * coeff L k (fun x ↦ u (s, x))) := by
      fun_prop
    have hnonlin : Continuous (fun s ↦
        Complex.I * coeff L k (fun x ↦ nlsNonlin p (u (s, x)))) := by
      fun_prop
    exact hlin.neg.sub hnonlin
  have hcoeffDiff (s t : ℝ) :
      coeff L k (fun x ↦ u (t, x)) - coeff L k (fun x ↦ u (s, x)) =
        ∫ τ in s..t, F τ := by
    have hweak := integral_mul_schwartz_sub_of_solution p (by linarith : 1 ≤ p) u hu.2.2
      (fun T ↦ exists_bound_of_periodic u P hP (hu.1) T) η s t
    rw [hpairing t, hpairing s] at hweak
    have hkernel :
        (fun τ ↦ Complex.I * (∫ y, u (τ, y) * iteratedDeriv 2 η y) -
          Complex.I * (∫ y, nlsNonlin p (u (τ, y)) * η y)) = F := by
      funext τ
      rw [hpairingSecond τ, hpairingNonlin τ]
      dsimp [F]
      ring
    rw [hkernel] at hweak
    exact hweak
  let G : ℝ → ℂ := fun s ↦ coeff L k (fun x ↦ u (s, x))
  have hG_eq_primitive (s : ℝ) : G s = G 0 + ∫ τ in (0 : ℝ)..s, F τ := by
    have h := hcoeffDiff 0 s
    exact (sub_eq_iff_eq_add.mp h).trans (by rw [add_comm])
  have hprimitive : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, F τ) (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hFcont.intervalIntegrable 0 t)
      hFcont.aestronglyMeasurable.stronglyMeasurableAtFilter hFcont.continuousAt
  have hresult := hprimitive.const_add (G 0)
  have hGfun : (fun s ↦ coeff L k (fun x ↦ u (s, x))) =
      fun s ↦ G 0 + ∫ τ in (0 : ℝ)..s, F τ := by
    funext s
    exact hG_eq_primitive s
  rw [hGfun]
  exact hresult

end InfiniteVolume.Periodic

end
