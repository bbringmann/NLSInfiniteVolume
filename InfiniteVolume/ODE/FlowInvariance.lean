module

public import InfiniteVolume.ODE.Liouville
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Measure preservation for divergence-free global flows

The change-of-variables formula applies to the global flow and its invariant densities.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace InfiniteVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The flow preserves every add-Haar measure when the vector field has zero divergence. -/
theorem measurePreserving_odeFlow [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R})
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ X x) = 0) (t : ℝ) :
    MeasurePreserving (odeFlow X t) μ μ := by
  let ψ : E → E := odeFlow X t
  have hmeas : Measurable ψ :=
    (contDiff_odeFlow X hX M hM hMX hMc t).continuous.measurable
  have hzero (x : E) : odeFlow X 0 x = x :=
    (odeFlow_spec X hX M hM hMX hMc x).1
  have hleft (x : E) : odeFlow X (-t) (odeFlow X t x) = x := by
    rw [← odeFlow_add X hX M hM hMX hMc (-t) t x]
    rw [show -t + t = 0 by ring]
    exact hzero x
  have hright (x : E) : odeFlow X t (odeFlow X (-t) x) = x := by
    rw [← odeFlow_add X hX M hM hMX hMc t (-t) x]
    rw [show t + -t = 0 by ring]
    exact hzero x
  have hinj : Function.Injective ψ := by
    intro x y hxy
    change odeFlow X t x = odeFlow X t y at hxy
    calc
      x = odeFlow X (-t) (odeFlow X t x) := (hleft x).symm
      _ = odeFlow X (-t) (odeFlow X t y) := congrArg (odeFlow X (-t)) hxy
      _ = y := hleft y
  have hsurj : Function.Surjective ψ := by
    intro y
    exact ⟨odeFlow X (-t) y, hright y⟩
  have hderiv (x : E) : HasFDerivAt ψ (fderiv ℝ ψ x) x := by
    exact (contDiff_odeFlow X hX M hM hMX hMc t).differentiable one_ne_zero x |>.hasFDerivAt
  have hwithin : ∀ x ∈ Set.univ, HasFDerivWithinAt ψ (fderiv ℝ ψ x) Set.univ x := by
    intro x hx
    exact (hderiv x).hasFDerivWithinAt
  have hchange := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar μ
    MeasurableSet.univ.nullMeasurableSet hwithin (fun x hx y hy hxy => hinj hxy)
  have hdet : (fun x : E => ENNReal.ofReal |(fderiv ℝ ψ x).det|) = fun _ => 1 := by
    funext x
    rw [show ψ = odeFlow X t from rfl]
    rw [det_fderiv_odeFlow X hX M hM hMX hMc hdiv t x]
    simp
  rw [hdet, withDensity_const, one_smul, Measure.restrict_univ,
    Set.image_univ_of_surjective hsurj, Measure.restrict_univ] at hchange
  change MeasurePreserving ψ μ μ
  exact ⟨hmeas, hchange⟩

/-- Invariance of a density `ρ` with `ρ ∘ Ψ_t = ρ` (no integrability needed). -/
theorem map_withDensity_odeFlow [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R})
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ X x) = 0) (t : ℝ) (ρ : E → ℝ≥0∞)
    (hρ : Measurable ρ) (hinv : ∀ a, ρ (odeFlow X t a) = ρ a) :
    (μ.withDensity ρ).map (odeFlow X t) = μ.withDensity ρ := by
  let f : E → E := odeFlow X t
  have hpres := measurePreserving_odeFlow μ X hX M hM hMX hMc hdiv t
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hpres.measurable hs]
  rw [withDensity_apply ρ (hs.preimage hpres.measurable), withDensity_apply ρ hs]
  have hρeq : (fun x : E => ρ x) =ᵐ[μ.restrict (f ⁻¹' s)] (fun x => ρ (f x)) :=
    Filter.Eventually.of_forall fun x => (hinv x).symm
  rw [lintegral_congr_ae hρeq]
  exact hpres.setLIntegral_comp_preimage hs hρ

end InfiniteVolume

end
