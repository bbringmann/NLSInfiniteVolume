-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import InfiniteVolume.Frozen.Defs.Gibbs
import InfiniteVolume.Gibbs.Characterization

/-!
# Frozen statement: characterization of the Gibbs measure `μ_L`

Source `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`, (1.4), lines 77–80.
-/

public section

open MeasureTheory

namespace InfiniteVolume

/-- **Characterization of the Gibbs measure** (source (1.4), lines 77–80). For `p > 1` and
`L > 0`, `μ_L = gibbs p L` is a probability measure, and `dμ_L = 𝒵_L⁻¹ e^{-V_L} dg_L` with
`𝒵_L = ∫ e^{-V_L} dg_L ∈ (0, 1]`. -/
theorem gibbs_characterization (p L : ℝ) (hp : 1 < p) (hL : 0 < L) :
    IsProbabilityMeasure (gibbs p L) ∧
    ∃ Z : ℝ, 0 < Z ∧ Z ≤ 1 ∧ Z = ∫ φ, Real.exp (-gibbsPotential p L φ) ∂gff L ∧
      gibbs p L = (gff L).withDensity
        fun φ ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (-gibbsPotential p L φ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact InfiniteVolume.Gibbs.gibbs_characterization p L hp hL
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end InfiniteVolume

end
-- FROZEN_ANCHOR_SUFFIX_END
