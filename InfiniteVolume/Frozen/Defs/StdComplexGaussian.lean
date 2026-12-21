module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Frozen definition: the standard complex Gaussian

Source `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`, line 76: the coefficients of the
Gaussian free field are `g_n = X_n + iY_n` with `X_n`, `Y_n` independent and `N(0,1)`-distributed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace InfiniteVolume

/-- The standard complex Gaussian: the law of `X + iY` for independent `X, Y ∼ N(0, 1)`
(source line 76). In particular `E|g|² = 2`. -/
noncomputable def stdComplexGaussian : Measure ℂ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.measurableEquivRealProd.symm

end InfiniteVolume

end
