-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import InfiniteVolume.Frozen.Defs.Gff
public import Mathlib.Probability.Independence.Basic
import InfiniteVolume.GFF.Characterization

/-!
# Frozen statement: characterization of the Gaussian free field `g_L`

`g_L` is the law of the series (1.3) of `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`,
lines 72–76: on the canonical product space the limit of the partial sums exists almost surely,
is almost everywhere measurable and has law `gff L`; and on any probability space carrying
independent standard complex Gaussian coefficients, every almost-sure limit of the partial sums
has law `gff L`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace InfiniteVolume

universe u

/-- **Characterization of the Gaussian free field** (source (1.3), lines 72–76). For `L > 0`:
(1) on the product space of independent standard complex Gaussian coefficients there is an
almost everywhere measurable `F` to which the partial sums `gffPartialSum L g (2^m)` converge
almost surely, and its law is `gff L`; (2) on every probability space, if `g k`, `k ∈ ℤ`, are
independent with law `stdComplexGaussian` and the partial sums converge almost surely to `F`,
then the law of `F` is `gff L`. -/
theorem gff_characterization (L : ℝ) (hL : 0 < L) :
    (∃ F : (ℤ → ℂ) → C(ℝ, ℂ),
        AEMeasurable F (Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian) ∧
        (∀ᵐ g ∂(Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian),
          Tendsto (fun m : ℕ ↦ gffPartialSum L g (2 ^ m)) atTop (𝓝 (F g))) ∧
        (Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian).map F = gff L) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : ℤ → Ω → ℂ), (∀ k, Measurable (g k)) → (∀ k, P.map (g k) = stdComplexGaussian) →
      iIndepFun g P →
      ∀ F : Ω → C(ℝ, ℂ),
        (∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ gffPartialSum L (fun k ↦ g k ω) (2 ^ m)) atTop
          (𝓝 (F ω))) →
        P.map F = gff L :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact InfiniteVolume.GFF.gff_characterization L hL
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end InfiniteVolume

end
-- FROZEN_ANCHOR_SUFFIX_END
