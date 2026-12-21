module

public import InfiniteVolume.Frozen.Defs.GibbsPM
public import InfiniteVolume.Frozen.Defs.HolderNorm
public import InfiniteVolume.Frozen.Defs.IsPeriodicNLSSolution
public import InfiniteVolume.Frozen.Defs.SpaceTimeHolderNorm
public import Mathlib.Topology.CompactOpen
import InfiniteVolume.Frozen.Main.PeriodicFlow
import InfiniteVolume.Dynamics.Conditional

/-!
# Proof of the frozen statement `InfiniteVolume.invariant_gibbs_dynamics`

Implementation module for `InfiniteVolume/Frozen/Main/Dynamics.lean`. It exports
`InfiniteVolume.Main.invariant_gibbs_dynamics` with exactly the type of the frozen statement.

Proof: the reduction `InfiniteVolume.Dynamics.dynamics_of_periodic_flow` (Sections 4–6 of the
paper; Deviation 25 in `docs/ERRATA-AND-DEVIATIONS.md`), applied to the frozen theorem
`InfiniteVolume.periodic_flow` (`InfiniteVolume/Frozen/Main/PeriodicFlow.lean`). Only the frozen
file `InfiniteVolume/Frozen/Main/Dynamics.lean` imports this module, and the module never imports
it.
-/

public section

open MeasureTheory Filter Topology

namespace InfiniteVolume.Main

universe u

/-- **Theorem 1.1 (Dynamics)** (source lines 83–99). Let `3 ≤ p ≤ 5` and let `C ≥ 1`, `η > 0`
be the constants of the coupling hypothesis. There are `C'(α, T) ≥ 1` and `η'(α, T) > 0`
(depending only on `α, C, η, T` and `p`) such that: whenever `μ` is the weak limit of the
Gibbs measures `μ_{2^n}`, `(Ω, P)` is a probability space, `φ_L` (`L = 2^n`) and `φ` are random
continuous functions with `Law(φ_L) = μ_L`, `Law(φ) = μ` and
`P(‖φ - φ_L‖_{C⁰([-L^η, L^η])} > L^{-η}) ≤ C L^{-η}`, and `u_L` is almost surely the global
`2πL`-periodic solution with datum `φ_L`, there is a measurable `u` such that almost surely
`u_L → u` in `C⁰_t C^α_x([-T, T] × [a, b])` for all `α ∈ [0, 1/2)`, `T ≥ 1` and `a, b`;
`P(‖u - u_L‖_{C⁰_t C^α_x([-T, T] × [-L^{η'}, L^{η'}])} > L^{-η'}) ≤ C' L^{-η'}` for all dyadic
`L`; almost surely `u` solves the NLS in the sense of space-time distributions and
`u(0) = φ`; and `Law(u(t)) = μ` for all `t ∈ ℝ`. -/
theorem invariant_gibbs_dynamics (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (C η : ℝ) (hC : 1 ≤ C)
    (hη : 0 < η) :
    ∃ C' η' : ℝ → ℝ → ℝ,
      (∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ, 1 ≤ T → 1 ≤ C' α T ∧ 0 < η' α T) ∧
    ∀ μ : ProbabilityMeasure C(ℝ, ℂ),
      Tendsto (fun n : ℕ ↦ gibbsPM p (2 ^ n) (by linarith) (by positivity)) atTop (𝓝 μ) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φL : ℕ → Ω → C(ℝ, ℂ)) (φ : Ω → C(ℝ, ℂ)) (uL : ℕ → Ω → C(ℝ × ℝ, ℂ)),
      (∀ n, Measurable (φL n)) → Measurable φ →
      (∀ n, P.map (φL n) = gibbs p (2 ^ n)) → P.map φ = (μ : Measure C(ℝ, ℂ)) →
      (∀ n : ℕ, P {ω | ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η)) <
          holderNorm 0 (Set.Icc (-((2 : ℝ) ^ n) ^ η) (((2 : ℝ) ^ n) ^ η))
            (fun x ↦ φ ω x - φL n ω x)} ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ (-η))) →
      (∀ n, ∀ᵐ ω ∂P, IsPeriodicNLSSolution p (2 ^ n) (φL n ω) (uL n ω)) →
      ∃ u : Ω → C(ℝ × ℝ, ℂ), Measurable u ∧
        (∀ᵐ ω ∂P, ∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ, 1 ≤ T → ∀ a b : ℝ,
          Tendsto (fun n ↦ spaceTimeHolderNorm α T (Set.Icc a b)
            (fun z ↦ u ω z - uL n ω z)) atTop (𝓝 0)) ∧
        (∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ, 1 ≤ T → ∀ n : ℕ,
          P {ω | ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η' α T)) <
              spaceTimeHolderNorm α T
                (Set.Icc (-((2 : ℝ) ^ n) ^ η' α T) (((2 : ℝ) ^ n) ^ η' α T))
                (fun z ↦ u ω z - uL n ω z)} ≤
            ENNReal.ofReal (C' α T * ((2 : ℝ) ^ n) ^ (-η' α T))) ∧
        (∀ᵐ ω ∂P, IsDistributionalNLSSolution p (u ω)) ∧
        (∀ᵐ ω ∂P, ∀ x, u ω (0, x) = φ ω x) ∧
        ∀ t : ℝ, P.map (fun ω ↦ (u ω).curry t) = (μ : Measure C(ℝ, ℂ)) :=
  InfiniteVolume.Dynamics.dynamics_of_periodic_flow InfiniteVolume.periodic_flow
    p hp3 hp5 C η hC hη

end InfiniteVolume.Main

end
