module

public import InfiniteVolume.Frozen.Defs.GffPartialSum
public import InfiniteVolume.Frozen.Defs.StdComplexGaussian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.CompactOpen

/-!
# Frozen definition: the `2πL`-periodic Gaussian free field `g_L`

Source `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`, (1.3), lines 72–76:
`g_L = Law((2πL)^{-1/2} ∑_{n ∈ ℤ_L} g_n ⟨n⟩⁻¹ e^{inx})`. The series is summed along the symmetric
partial sums `|k| ≤ 2^m` (Deviation 1 in `docs/ERRATA-AND-DEVIATIONS.md`); it converges almost
surely in `C(ℝ, ℂ)` by the frozen theorem `InfiniteVolume.gff_series_converges_ae`. The
characterization theorem `InfiniteVolume.gff_characterization` shows that this measure is the law of
the almost-sure limit, on any probability space carrying the coefficients.
-/

@[expose] public section

open MeasureTheory Filter

namespace InfiniteVolume

/-- The Gaussian free field `g_L` of (1.3): the law, as a measure on `C(ℝ, ℂ)`, of the limit of
the partial sums `gffPartialSum L g (2^m)` under independent standard complex Gaussian
coefficients `g`. -/
noncomputable def gff (L : ℝ) : Measure C(ℝ, ℂ) :=
  (Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian).map
    fun g ↦ limUnder atTop fun m : ℕ ↦ gffPartialSum L g (2 ^ m)

end InfiniteVolume

end
