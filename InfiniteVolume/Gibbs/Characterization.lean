module

public import InfiniteVolume.Frozen.Defs.Gibbs
import InfiniteVolume.GFF.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Proof of the frozen statement `InfiniteVolume.gibbs_characterization`

Implementation module for `InfiniteVolume/Frozen/Gibbs/Characterization.lean`. It exports
`InfiniteVolume.Gibbs.gibbs_characterization` with exactly the type of the frozen statement. It
must never import the frozen file.
-/

public section

open MeasureTheory

namespace InfiniteVolume.Gibbs

private lemma gibbsPotential_nonneg (p L : ℝ) (hp : 1 < p) (hL : 0 < L)
    (φ : C(ℝ, ℂ)) : 0 ≤ InfiniteVolume.gibbsPotential p L φ := by
  unfold InfiniteVolume.gibbsPotential
  have h_end : (0 : ℝ) ≤ 2 * Real.pi * L := by positivity
  have h_integral :
      0 ≤ ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖φ x‖ ^ (p + 1) := by
    apply intervalIntegral.integral_nonneg h_end
    intro x hx
    positivity
  positivity

private lemma continuous_gibbsPotential (p L : ℝ) (hp : 1 < p) :
    Continuous (fun φ : C(ℝ, ℂ) ↦ InfiniteVolume.gibbsPotential p L φ) := by
  have h_eval : Continuous (fun z : C(ℝ, ℂ) × ℝ ↦ z.1 z.2) := continuous_eval
  have h_integrand : Continuous (fun z : C(ℝ, ℂ) × ℝ ↦ ‖z.1 z.2‖ ^ (p + 1)) := by
    exact h_eval.norm.rpow continuous_const (by
      intro z
      right
      linarith)
  unfold InfiniteVolume.gibbsPotential
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      h_integrand 0 (2 * Real.pi * L))

/-- Characterization of the finite-volume Gibbs measure as a normalized exponential tilt. -/
theorem gibbs_characterization (p L : ℝ) (hp : 1 < p) (hL : 0 < L) :
    IsProbabilityMeasure (gibbs p L) ∧
    ∃ Z : ℝ, 0 < Z ∧ Z ≤ 1 ∧ Z = ∫ φ, Real.exp (-gibbsPotential p L φ) ∂gff L ∧
      gibbs p L = (gff L).withDensity
        fun φ ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (-gibbsPotential p L φ)) := by
  have h_potential : ∀ φ : C(ℝ, ℂ), 0 ≤ InfiniteVolume.gibbsPotential p L φ :=
    fun φ ↦ gibbsPotential_nonneg p L hp hL φ
  have h_gff_probability : IsProbabilityMeasure (InfiniteVolume.gff L) := by
    unfold InfiniteVolume.gff
    infer_instance
  let _ : IsProbabilityMeasure (InfiniteVolume.gff L) := h_gff_probability
  have h_exp_measurable :
      Measurable (fun φ : C(ℝ, ℂ) ↦ Real.exp (-InfiniteVolume.gibbsPotential p L φ)) :=
    (Real.continuous_exp.comp (continuous_gibbsPotential p L hp).neg).measurable
  have h_exp_integrable :
      Integrable (fun φ : C(ℝ, ℂ) ↦ Real.exp (-InfiniteVolume.gibbsPotential p L φ))
        (InfiniteVolume.gff L) := by
    apply (integrable_const (1 : ℝ)).mono' h_exp_measurable.aestronglyMeasurable
    filter_upwards with φ
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
      (Real.exp_le_exp.mpr (neg_nonpos.mpr (h_potential φ))).trans_eq Real.exp_zero
  let Z : ℝ := ∫ φ, Real.exp (-InfiniteVolume.gibbsPotential p L φ) ∂InfiniteVolume.gff L
  have hZ : Z = ∫ φ, Real.exp (-InfiniteVolume.gibbsPotential p L φ) ∂InfiniteVolume.gff L := rfl
  have hZ_pos : 0 < Z := by
    exact integral_exp_pos h_exp_integrable
  have hZ_le : Z ≤ 1 := by
    calc
      Z ≤ ∫ φ, (1 : ℝ) ∂InfiniteVolume.gff L := by
        apply integral_mono h_exp_integrable (integrable_const 1)
        intro φ
        exact (Real.exp_le_exp.mpr (neg_nonpos.mpr (h_potential φ))).trans_eq Real.exp_zero
      _ = 1 := by simp
  have h_gibbs_probability : IsProbabilityMeasure (InfiniteVolume.gibbs p L) := by
    change IsProbabilityMeasure
      ((InfiniteVolume.gff L).tilted (fun φ ↦ -InfiniteVolume.gibbsPotential p L φ))
    exact MeasureTheory.isProbabilityMeasure_tilted h_exp_integrable
  refine ⟨h_gibbs_probability, Z, hZ_pos, hZ_le, hZ, ?_⟩
  change (InfiniteVolume.gff L).tilted
      (fun φ ↦ -InfiniteVolume.gibbsPotential p L φ) = _
  rw [Measure.tilted]
  congr 1
  funext φ
  congr 1
  rw [hZ, div_eq_mul_inv]
  ring

end InfiniteVolume.Gibbs

end
