module

public import InfiniteVolume.Frozen.Gibbs.Characterization
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Frozen definition: the Gibbs measure `μ_L` as a bundled probability measure

`InfiniteVolume.gibbs p L` as an element of `ProbabilityMeasure C(ℝ, ℂ)` (the space carrying
the topology of weak convergence), for `p > 1` and `L > 0`. Used to state the weak convergence
`μ_L → μ` (source line 81; Deviation 3 in `docs/ERRATA-AND-DEVIATIONS.md`).
-/

@[expose] public section

open MeasureTheory

namespace InfiniteVolume

/-- `μ_L = gibbs p L` as a probability measure on `C(ℝ, ℂ)`, for `p > 1` and `L > 0`. -/
noncomputable def gibbsPM (p L : ℝ) (hp : 1 < p) (hL : 0 < L) : ProbabilityMeasure C(ℝ, ℂ) :=
  ⟨gibbs p L, (gibbs_characterization p L hp hL).1⟩

end InfiniteVolume

end
