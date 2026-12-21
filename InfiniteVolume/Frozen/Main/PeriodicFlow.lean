-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import InfiniteVolume.Frozen.Defs.Gibbs
public import InfiniteVolume.Frozen.Defs.IsPeriodicNLSSolution
public import Mathlib.Topology.CompactOpen
import InfiniteVolume.Main.PeriodicFlow

/-!
# Frozen statement: the periodic flow (root theorem)

Implicit in Theorem 1.1 of `sources/Bringmann_Staffilani_Infinite_Volume_NLS.tex` ("let `u_L` be the
unique global solution of (1.2) with initial data `u_L(0) = φ_L`", line 92) and in the invariance of
`μ_L` under (1.2) used in Sections 4–6 (lines 1207, 1240, 1285, 1331, 1829). Represented as in
Deviations 4 and 22 of `docs/ERRATA-AND-DEVIATIONS.md` (the proof is written out in
`docs/notes/periodic-flow-strichartz.md`): uniqueness of continuous periodic distributional
solutions, `μ_L`-almost sure existence with a measurable solution map, and invariance of `μ_L` under
every time slice, for real `3 ≤ p ≤ 5` and `L > 0`.
-/

public section

open MeasureTheory

namespace InfiniteVolume

/-- **The periodic flow** (root theorem; Deviations 4 and 22). For real `3 ≤ p ≤ 5`
and `L > 0`: (1) for every datum `φ` there is at most one global `2πL`-periodic solution
(`IsPeriodicNLSSolution p L φ`); (2) there are a measurable set `A` of full `μ_L`-measure and a
measurable map `Φ` such that `Φ φ` is such a solution for every `φ ∈ A`; (3) for every `t ∈ ℝ`,
the law of `φ ↦ (Φ φ)(t, ·)` under `μ_L` is `μ_L`. -/
theorem periodic_flow (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (L : ℝ) (hL : 0 < L) :
    (∀ (φ : C(ℝ, ℂ)) (v w : C(ℝ × ℝ, ℂ)),
        IsPeriodicNLSSolution p L φ v → IsPeriodicNLSSolution p L φ w → v = w) ∧
    ∃ (A : Set C(ℝ, ℂ)) (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)),
      MeasurableSet A ∧ gibbs p L Aᶜ = 0 ∧ Measurable Φ ∧
      (∀ φ ∈ A, IsPeriodicNLSSolution p L φ (Φ φ)) ∧
      ∀ t : ℝ, (gibbs p L).map (fun φ ↦ (Φ φ).curry t) = gibbs p L :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact InfiniteVolume.Main.periodic_flow p hp3 hp5 L hL
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end InfiniteVolume

end
-- FROZEN_ANCHOR_SUFFIX_END
