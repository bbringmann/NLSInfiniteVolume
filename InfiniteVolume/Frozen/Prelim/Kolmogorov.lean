-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.UnitInterval
import InfiniteVolume.Prelim.Kolmogorov

/-!
# Frozen statement: Kolmogorov's continuity theorem (quantitative form)

Lemma `prelim:lem-kolmogorov` of `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`,
lines 446–456.
-/

public section

open MeasureTheory

namespace InfiniteVolume

universe u v

/-- **Kolmogorov's continuity theorem** (Lemma `prelim:lem-kolmogorov`, source lines
446–456), with a constant uniform in the moment order.

For `0 < α < β < 1` there is `C = C(α, β) > 0` such that for every `q ≥ 1`, every Banach
space `E`, every continuous `E`-valued process `(X t)_{t ∈ [0,1]}` and every `A > 0`:
if `E[(‖X t - X s‖ / |t - s|^(β + 1/q))^q]^(1/q) ≤ A` for all `0 ≤ s < t ≤ 1`, then
`E[sup_{0 ≤ s < t ≤ 1} (‖X t - X s‖ / |t - s|^α)^q]^(1/q) ≤ C A`. -/
theorem kolmogorov_continuity_estimate (α β : ℝ) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ q : ℝ, 1 ≤ q →
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : unitInterval → Ω → E) (A : ℝ), 0 < A →
        (∀ ω, Continuous fun t ↦ X t ω) →
        (∀ t, AEStronglyMeasurable (X t) P) →
        (∀ s t : unitInterval, s < t →
          (∫⁻ ω, (‖X t ω - X s ω‖ₑ / ENNReal.ofReal (((t : ℝ) - s) ^ (β + 1 / q))) ^ q ∂P)
              ^ (1 / q) ≤ ENNReal.ofReal A) →
        (∫⁻ ω, ⨆ (s : unitInterval) (t : unitInterval) (_ : s < t),
            (‖X t ω - X s ω‖ₑ / ENNReal.ofReal (((t : ℝ) - s) ^ α)) ^ q ∂P) ^ (1 / q) ≤
          ENNReal.ofReal (C * A) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact InfiniteVolume.Prelim.kolmogorov_continuity_estimate α β hα hαβ hβ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end InfiniteVolume

end
-- FROZEN_ANCHOR_SUFFIX_END
