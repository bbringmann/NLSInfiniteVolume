module

public import InfiniteVolume.Coupling.Limit
public import InfiniteVolume.Frozen.Defs.GibbsPM
public import InfiniteVolume.Frozen.Defs.HolderNorm

/-!
# Proof of the frozen statement `InfiniteVolume.exists_gibbs_coupling`

Implementation module for `InfiniteVolume/Frozen/Main/Coupling.lean`: it exports
`InfiniteVolume.Main.exists_gibbs_coupling` with exactly the type of the frozen statement,
proved by a glued chain of couplings (Deviation 18 in `docs/ERRATA-AND-DEVIATIONS.md`:
`Coupling.exists_dyadic_coupling_chain`, `Coupling.coupling_tail_of_ceNorm`,
`Coupling.tendsto_gibbsPM_of_ae_tendsto`). It never imports the frozen file.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Main

/-- Proof of the frozen statement `InfiniteVolume.exists_gibbs_coupling`
(Proposition 3.11, `measure:prop-coupling`, by a glued chain of couplings; Deviation 18). -/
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
        ENNReal.ofReal (C * Real.exp (-c * ((2 : ℝ) ^ n) ^ η)) := by
  obtain ⟨C, c, hC, hc, Ω, _, P, hP, X, Y, hX, hY, hlaw, hlim, hmom⟩ :=
    Coupling.exists_dyadic_coupling_chain p hp
  obtain ⟨C', c', η, hC', hc', hη, htail⟩ := Coupling.coupling_tail_of_ceNorm C c hC hc
  have := hP
  exact ⟨C', c', η, hC', hc', hη, ⟨P.map Y, inferInstance⟩,
    Coupling.tendsto_gibbsPM_of_ae_tendsto p hp P X Y hX hY hlaw hlim, Ω, inferInstance, P, hP,
    X, Y, hX, hY, hlaw, rfl, fun n ↦ htail P Y (X n) n hY (hX n) (hmom n)⟩

end InfiniteVolume.Main
