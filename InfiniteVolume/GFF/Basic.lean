module

public import InfiniteVolume.Frozen.Defs.StdComplexGaussian

/-!
# Basic facts about the standard complex Gaussian

`stdComplexGaussian` is a probability measure. This is what makes
`Measure.infinitePi (fun _ ↦ stdComplexGaussian)` the genuine product measure (Mathlib's
`infinitePi` is the zero measure unless every factor is a probability measure).
-/

public section

open MeasureTheory ProbabilityTheory

namespace InfiniteVolume

instance isProbabilityMeasure_stdComplexGaussian : IsProbabilityMeasure stdComplexGaussian := by
  unfold stdComplexGaussian
  infer_instance

end InfiniteVolume

end
