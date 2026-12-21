-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import InfiniteVolume.Frozen.Defs.GffPartialSum
public import InfiniteVolume.Frozen.Defs.StdComplexGaussian
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.CompactOpen
import InfiniteVolume.GFF.SeriesConverges

/-!
# Frozen statement: the random Fourier series of the periodic Gaussian free field converges

Well-definedness of the Gaussian free field `g_L` of
`sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`, (1.3), lines 72–76: under independent
standard complex Gaussian coefficients, the partial sums of the series converge almost surely
in `C(ℝ, ℂ)` (compact-open topology). It must be proved before `g_L` can be defined as the law
of the limit.
-/

public section

open MeasureTheory Filter Topology

namespace InfiniteVolume

/-- **Convergence of the series defining the Gaussian free field** (well-definedness of (1.3),
source lines 72–76). For `L > 0` and independent standard complex Gaussian coefficients
`(g_k)_{k ∈ ℤ}`, the symmetric partial sums `gffPartialSum L g (2^m)` converge in `C(ℝ, ℂ)`
as `m → ∞`, almost surely. -/
theorem gff_series_converges_ae (L : ℝ) (hL : 0 < L) :
    ∀ᵐ g ∂(Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian),
      ∃ f : C(ℝ, ℂ), Tendsto (fun m : ℕ ↦ gffPartialSum L g (2 ^ m)) atTop (𝓝 f) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact InfiniteVolume.GFF.gff_series_converges_ae L hL
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end InfiniteVolume

end
-- FROZEN_ANCHOR_SUFFIX_END
