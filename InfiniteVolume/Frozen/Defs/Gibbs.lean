module

public import InfiniteVolume.Frozen.Defs.Gff
public import InfiniteVolume.Frozen.Defs.GibbsPotential
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Frozen definition: the finite-volume Gibbs measure `μ_L`

Source `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`, (1.4), lines 77–80:
`dμ_L/dg_L(φ) = 𝒵_L⁻¹ exp(-(1/(p+1)) ∫_{𝕋_L} |φ|^{p+1} dx)`. `Measure.tilted` is exactly this
normalized exponential tilt; the characterization theorem `InfiniteVolume.gibbs_characterization`
shows that for `p > 1`, `L > 0` it is a probability measure with density `𝒵_L⁻¹ e^{-V_L}` and
`0 < 𝒵_L ≤ 1`.
-/

@[expose] public section

open MeasureTheory

namespace InfiniteVolume

/-- The Gibbs measure `μ_L` of (1.4): the Gaussian free field `g_L` tilted by `e^{-V_L}`,
normalized, where `V_L = gibbsPotential p L`. -/
noncomputable def gibbs (p L : ℝ) : Measure C(ℝ, ℂ) :=
  (gff L).tilted fun φ ↦ -gibbsPotential p L φ

end InfiniteVolume

end
