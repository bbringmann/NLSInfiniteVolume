module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Frozen definition: solutions of the NLS in the sense of space-time distributions

Equation (1.1) of `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex` (line 54) in one space
dimension, `i ∂ₜ u + ∂ₓ² u = |u|^{p-1} u` on `ℝ × ℝ`, in the sense of space-time distributions
(Theorem 1.1, line 98).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace InfiniteVolume

/-- `u : C(ℝ × ℝ, ℂ)`, a function of `(t, x)`, solves `i ∂ₜ u + ∂ₓ² u = |u|^{p-1} u` in the sense
of space-time distributions: for every smooth compactly supported test function `ψ`,
`∬ u (-i ∂ₜψ + ∂ₓ²ψ) = ∬ |u|^{p-1} u ψ`. -/
def IsDistributionalNLSSolution (p : ℝ) (u : C(ℝ × ℝ, ℂ)) : Prop :=
  ∀ ψ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ z, u z * (-Complex.I * fderiv ℝ ψ z (1, 0) +
        fderiv ℝ (fun w ↦ fderiv ℝ ψ w (0, 1)) z (0, 1)) =
      ∫ z, ((‖u z‖ ^ (p - 1) : ℝ) : ℂ) * u z * ψ z

end InfiniteVolume

end
