-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import InfiniteVolume.Frozen.Defs.GibbsPM
public import InfiniteVolume.Frozen.Defs.HolderNorm
import InfiniteVolume.Main.Coupling

/-!
# Frozen statement: Proposition 3.11 (`measure:prop-coupling`, existence of the coupling)

Source `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`, lines 933–943. The infinite-volume
measure `μ` is the weak limit of `μ_{2^n}` in `ProbabilityMeasure C(ℝ, ℂ)`; the proposition asserts
that this limit exists (Deviation 3 in `docs/ERRATA-AND-DEVIATIONS.md`). Dyadic `L = 2^n`, `n ∈ ℕ`.
-/

public section

open MeasureTheory Filter Topology

namespace InfiniteVolume

/-- **Proposition (Coupling)** (source lines 933–943). Let `p > 1`. There are constants
`C ≥ 1`, `c, η > 0` depending only on `p`, the weak limit `μ` of the Gibbs measures
`μ_{2^n}` exists, and there are a probability space and random continuous functions `φ_L`
(`L = 2^n`) and `φ` with `Law(φ_L) = μ_L`, `Law(φ) = μ` and, for all dyadic `L`,
`P(‖φ - φ_L‖_{C⁰([-L^η, L^η])} > L^{-η}) ≤ C exp(-c L^η)`. -/
theorem exists_gibbs_coupling (p : ℝ) (hp : 1 < p) :
    ∃ C c η : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < η ∧
    ∃ μ : ProbabilityMeasure C(ℝ, ℂ),
      Tendsto (fun n : ℕ ↦ gibbsPM p (2 ^ n) hp (by positivity)) atTop (𝓝 μ) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ (φL : ℕ → Ω → C(ℝ, ℂ)) (φ : Ω → C(ℝ, ℂ)),
      (∀ n, Measurable (φL n)) ∧ Measurable φ ∧
      (∀ n, P.map (φL n) = gibbs p (2 ^ n)) ∧ P.map φ = (μ : Measure C(ℝ, ℂ)) ∧
      ∀ n : ℕ, P {ω | ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η)) <
          holderNorm 0 (Set.Icc (-((2 : ℝ) ^ n) ^ η) (((2 : ℝ) ^ n) ^ η))
            (fun x ↦ φ ω x - φL n ω x)} ≤
        ENNReal.ofReal (C * Real.exp (-c * ((2 : ℝ) ^ n) ^ η)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact InfiniteVolume.Main.exists_gibbs_coupling p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end InfiniteVolume

end
-- FROZEN_ANCHOR_SUFFIX_END
