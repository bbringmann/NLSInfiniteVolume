module

public import InfiniteVolume.GFF.Coefficients
public import InfiniteVolume.Frozen.Gibbs.Characterization
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Basic properties of the finite-volume Gibbs measure and potential
-/

public section

open MeasureTheory ProbabilityTheory Topology

namespace InfiniteVolume

/-- Almost every Gibbs sample inherits the spatial periodicity of the GFF. -/
theorem ae_periodic_gibbs (p L : ℝ) (hp : 1 < p) (hL : 0 < L) :
    ∀ᵐ φ : C(ℝ, ℂ) ∂gibbs p L, Function.Periodic (⇑φ) (2 * Real.pi * L) := by
  obtain ⟨_, Z, hZpos, hZle, hZ, hmap⟩ := gibbs_characterization p L hp hL
  have hAC : gibbs p L ≪ gff L := by
    rw [hmap]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  exact hAC.ae_le (ae_periodic_gff L hL)

/-- Continuity of the Gibbs potential as a function of the field. -/
theorem continuous_gibbsPotential (p L : ℝ) (hp : 1 < p) :
    Continuous (gibbsPotential p L) := by
  have h_eval : Continuous (fun z : C(ℝ, ℂ) × ℝ ↦ z.1 z.2) := continuous_eval
  have h_integrand : Continuous (fun z : C(ℝ, ℂ) × ℝ ↦ ‖z.1 z.2‖ ^ (p + 1)) := by
    exact h_eval.norm.rpow continuous_const (by
      intro z
      right
      linarith)
  unfold gibbsPotential
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      h_integrand 0 (2 * Real.pi * L))

/-- Convexity of the Gibbs potential on the periodic fields. -/
theorem convexOn_gibbsPotential (p L : ℝ) (hp : 1 < p) (hL : 0 < L) :
    ConvexOn ℝ {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) (2 * Real.pi * L)}
      (gibbsPotential p L) := by
  let T : ℝ := 2 * Real.pi * L
  have hT_eq : T = 2 * Real.pi * L := rfl
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hperiodic :
      Convex ℝ {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) T} := by
    intro φ hφ ψ hψ a b ha hb hab
    change Function.Periodic (⇑φ) T at hφ
    change Function.Periodic (⇑ψ) T at hψ
    change Function.Periodic (⇑(a • φ + b • ψ)) T
    intro x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply]
    rw [hφ x, hψ x]
  have hpow : 1 ≤ p + 1 := by linarith
  have hconvexPow := convexOn_rpow hpow
  refine ⟨?_, ?_⟩
  · simpa [T] using hperiodic
  · intro φ hφ ψ hψ a b ha hb hab
    have hpoint (x : ℝ) :
        ‖(a • φ + b • ψ) x‖ ^ (p + 1) ≤
          a * ‖φ x‖ ^ (p + 1) + b * ‖ψ x‖ ^ (p + 1) := by
      have hnorm : ‖(a • φ + b • ψ) x‖ ≤ a * ‖φ x‖ + b * ‖ψ x‖ := by
        calc
          ‖(a • φ + b • ψ) x‖ ≤ ‖a • φ x‖ + ‖b • ψ x‖ := norm_add_le _ _
          _ = a * ‖φ x‖ + b * ‖ψ x‖ := by
            simp [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      have hjensen := hconvexPow.2 (show ‖φ x‖ ∈ Set.Ici (0 : ℝ) from norm_nonneg _)
        (show ‖ψ x‖ ∈ Set.Ici (0 : ℝ) from norm_nonneg _) ha hb hab
      calc
        ‖(a • φ + b • ψ) x‖ ^ (p + 1) ≤ (a * ‖φ x‖ + b * ‖ψ x‖) ^ (p + 1) :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)
        _ ≤ a * ‖φ x‖ ^ (p + 1) + b * ‖ψ x‖ ^ (p + 1) := by
          simpa [smul_eq_mul] using hjensen
    have hf : IntervalIntegrable (fun x : ℝ ↦ ‖(a • φ + b • ψ) x‖ ^ (p + 1))
        volume 0 T := by
      have hcont : Continuous (fun x : ℝ ↦ ‖(a • φ + b • ψ) x‖ ^ (p + 1)) :=
        (continuous_norm.comp (a • φ + b • ψ).continuous).rpow_const
          (fun _ ↦ Or.inr (by linarith))
      exact hcont.intervalIntegrable 0 T
    have hφi : IntervalIntegrable (fun x : ℝ ↦ ‖φ x‖ ^ (p + 1)) volume 0 T := by
      have hcont : Continuous (fun x : ℝ ↦ ‖φ x‖ ^ (p + 1)) :=
        (continuous_norm.comp φ.continuous).rpow_const (fun _ ↦ Or.inr (by linarith))
      exact hcont.intervalIntegrable 0 T
    have hψi : IntervalIntegrable (fun x : ℝ ↦ ‖ψ x‖ ^ (p + 1)) volume 0 T := by
      have hcont : Continuous (fun x : ℝ ↦ ‖ψ x‖ ^ (p + 1)) :=
        (continuous_norm.comp ψ.continuous).rpow_const (fun _ ↦ Or.inr (by linarith))
      exact hcont.intervalIntegrable 0 T
    have hright : IntervalIntegrable
        (fun x : ℝ ↦ a * ‖φ x‖ ^ (p + 1) + b * ‖ψ x‖ ^ (p + 1)) volume 0 T := by
      exact (hφi.const_mul a).add (hψi.const_mul b)
    have hint := intervalIntegral.integral_mono_on (a := 0) (b := T) hT hf hright
      (fun x hx ↦ hpoint x)
    unfold gibbsPotential
    dsimp [T] at hint ⊢
    calc
      1 / (p + 1) * ∫ x in 0..2 * Real.pi * L, ‖(a • φ + b • ψ) x‖ ^ (p + 1) ≤
          1 / (p + 1) *
            ∫ x in 0..2 * Real.pi * L,
              a * ‖φ x‖ ^ (p + 1) + b * ‖ψ x‖ ^ (p + 1) := by
        exact mul_le_mul_of_nonneg_left hint (by positivity)
      _ = a * gibbsPotential p L φ + b * gibbsPotential p L ψ := by
        rw [intervalIntegral.integral_add (hφi.const_mul a) (hψi.const_mul b)]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rw [gibbsPotential, gibbsPotential]
        rw [← hT_eq]
        ring

end InfiniteVolume

end
