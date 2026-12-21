module

public import InfiniteVolume.Frozen.Defs.IsDistributionalNLSSolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Frozen definition: global `2πL`-periodic solutions of the NLS

"The unique global solution of (1.2) with initial data `φ`" in Theorem 1.1 (line 92) of
`sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`, represented by the solution class of
Deviation 4 in `docs/ERRATA-AND-DEVIATIONS.md`: a continuous function on `ℝ × ℝ`, `2πL`-periodic in
`x`, with initial datum `φ`, solving the NLS in the sense of space-time distributions. Uniqueness in
this class, existence for `μ_L`-almost every datum and invariance are separate theorems.
-/

@[expose] public section

namespace InfiniteVolume

/-- `u` is a global `2πL`-periodic solution of `i ∂ₜ u + ∂ₓ² u = |u|^{p-1} u` with initial
datum `φ`: `u` is continuous on `ℝ × ℝ` (a function of `(t, x)`), `2πL`-periodic in `x`,
`u(0, ·) = φ`, and `u` solves the equation in the sense of space-time distributions. -/
def IsPeriodicNLSSolution (p L : ℝ) (φ : C(ℝ, ℂ)) (u : C(ℝ × ℝ, ℂ)) : Prop :=
  (∀ t x, u (t, x + 2 * Real.pi * L) = u (t, x)) ∧ (∀ x, u (0, x) = φ x) ∧
    IsDistributionalNLSSolution p u

end InfiniteVolume

end
