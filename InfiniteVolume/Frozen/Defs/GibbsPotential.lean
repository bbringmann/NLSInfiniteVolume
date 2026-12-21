module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Frozen definition: the potential in the density of the Gibbs measure `μ_L`

Source `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`, (1.4), lines 77–80:
`dμ_L/dg_L(φ) = 𝒵_L⁻¹ exp(-(1/(p+1)) ∫_{𝕋_L} |φ|^{p+1} dx)`. The integral over `𝕋_L = ℝ/2πLℤ`
is taken over one period `[0, 2πL]` (Lebesgue measure, total mass `2πL`).
-/

@[expose] public section

namespace InfiniteVolume

/-- The potential `V_L(φ) = (1/(p+1)) ∫_0^{2πL} |φ(x)|^{p+1} dx` of the Gibbs measure (1.4). -/
noncomputable def gibbsPotential (p L : ℝ) (φ : C(ℝ, ℂ)) : ℝ :=
  1 / (p + 1) * ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖φ x‖ ^ (p + 1)

end InfiniteVolume

end
