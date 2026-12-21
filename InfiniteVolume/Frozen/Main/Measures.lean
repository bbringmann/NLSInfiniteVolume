-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import InfiniteVolume.Frozen.Defs.Gibbs
public import InfiniteVolume.Frozen.Defs.HolderNorm
import InfiniteVolume.Main.Measures

/-!
# Frozen statement: Theorem 1.3 (Measures)

Theorem `intro:thm-measure` of `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex`,
lines 144–149, for real `L ≥ 10` (Deviation 10 in `docs/ERRATA-AND-DEVIATIONS.md`). The norm
`‖φ‖_{L^∞([-R, R])}` of a continuous `φ` is `holderNorm 0 (Set.Icc (-R) R) φ` (source line 188;
Deviation 9).
-/

public section

open MeasureTheory

namespace InfiniteVolume

/-- **Theorem 1.3 (Measures)** (source lines 144–149). Let `p > 1`. There are constants
`C, c > 0`, depending only on `p`, such that for all `R ≥ 10`, `λ ≥ 1` (written `t`) and real
`L ≥ 10`,
`μ_L(‖φ‖_{L^∞([-R, R])} ≥ C (log R + λ)^{2/(p+3)}) ≤ C exp(-c λ)`. -/
theorem gibbs_tail_estimate (p : ℝ) (hp : 1 < p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ R : ℝ, 10 ≤ R → ∀ t : ℝ, 1 ≤ t → ∀ L : ℝ, 10 ≤ L →
        gibbs p L {φ | ENNReal.ofReal (C * (Real.log R + t) ^ (2 / (p + 3))) ≤
            holderNorm 0 (Set.Icc (-R) R) φ} ≤
          ENNReal.ofReal (C * Real.exp (-c * t)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact InfiniteVolume.Main.gibbs_tail_estimate p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end InfiniteVolume

end
-- FROZEN_ANCHOR_SUFFIX_END
