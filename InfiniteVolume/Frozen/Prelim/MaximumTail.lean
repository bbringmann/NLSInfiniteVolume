-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import InfiniteVolume.Prelim.MaximumTail

/-!
# Frozen statement: maximum tail estimate

Lemma `prelim:lem-maximum-tail` of `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`,
lines 416–426.
-/

public section

open MeasureTheory

namespace InfiniteVolume

/-- **Maximum tail estimate** (Lemma `prelim:lem-maximum-tail`, source lines 416–426).

Let `J` be a non-empty finite index set and `X j`, `j ∈ J`, random variables. Let `A ≥ 0`,
`B > 0`, `β > 0`, `γ > 0`, `q > 0`. If for all `t ≥ 0`
`max_j P(|X j| ≥ β^(-1/q) (A + t)^(1/q)) ≤ B e^(-γ t)`,
then for all `t > 0`
`P(max_j |X j| ≥ β^(-1/q) (A + γ⁻¹ log |J| + t)^(1/q)) ≤ B e^(-γ t)`.
Measurability of the `X j` is not assumed. -/
theorem maximum_tail_estimate
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {J : Type*} [Fintype J] [Nonempty J] (X : J → Ω → ℝ)
    (A B β γ q : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (hβ : 0 < β) (hγ : 0 < γ) (hq : 0 < q)
    (hX : ∀ t : ℝ, 0 ≤ t → ∀ j : J,
      P {ω | β ^ (-1 / q) * (A + t) ^ (1 / q) ≤ |X j ω|} ≤
        ENNReal.ofReal (B * Real.exp (-γ * t))) :
    ∀ t : ℝ, 0 < t →
      P {ω | β ^ (-1 / q) * (A + γ⁻¹ * Real.log (Fintype.card J) + t) ^ (1 / q) ≤
          ⨆ j : J, |X j ω|} ≤
        ENNReal.ofReal (B * Real.exp (-γ * t)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact InfiniteVolume.Prelim.maximum_tail_estimate P X A B β γ q hA hB hβ hγ hq hX
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end InfiniteVolume

end
-- FROZEN_ANCHOR_SUFFIX_END
