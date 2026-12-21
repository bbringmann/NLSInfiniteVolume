module

public import InfiniteVolume.NLS.WeakTime
public import InfiniteVolume.Uniform.Flow
public import InfiniteVolume.Frozen.Defs.GibbsPM
public import InfiniteVolume.Frozen.Defs.SpaceTimeHolderNorm
import InfiniteVolume.Dynamics.Adjacent
import InfiniteVolume.Dynamics.Limit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Infinite-volume dynamics conditional on the periodic-flow root

Assemble the measurable periodic approximations and their limit. Uniqueness is used only
for the almost-sure identification with the periodic solutions in the theorem's conclusion.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

namespace InfiniteVolume.Dynamics

private theorem measurable_slice {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → C(ℝ × ℝ, ℂ)) (hf : Measurable f) (t : ℝ) :
    Measurable (fun ω ↦ (f ω).curry t) :=
  ((continuous_eval_const t).comp ContinuousMap.continuous_curry).measurable.comp hf

private theorem initial_value_of_tendsto (v : ℕ → C(ℝ × ℝ, ℂ))
    (w : C(ℝ × ℝ, ℂ)) (φL : ℕ → C(ℝ, ℂ)) (φ : C(ℝ, ℂ))
    (hv : Tendsto v atTop (𝓝 w)) (hφ : Tendsto φL atTop (𝓝 φ))
    (hinit : ∀ n x, v n (0, x) = φL n x) : ∀ x, w (0, x) = φ x := by
  intro x
  have hvx := ((continuous_eval_const (0, x)).tendsto w).comp hv
  have hφx := ((continuous_eval_const x).tendsto φ).comp hφ
  have heq : (fun n ↦ v n (0, x)) = fun n ↦ φL n x := funext fun n ↦ hinit n x
  change Tendsto (fun n ↦ v n (0, x)) atTop (𝓝 (w (0, x))) at hvx
  rw [heq] at hvx
  exact tendsto_nhds_unique hvx hφx

/-- Theorem 1.1 with precisely the periodic-flow root as its only additional premise. -/
theorem dynamics_of_periodic_flow
    (hflow : ∀ (p : ℝ) (_hp3 : 3 ≤ p) (_hp5 : p ≤ 5) (L : ℝ) (_hL : 0 < L),
      (∀ (φ : C(ℝ, ℂ)) (v w : C(ℝ × ℝ, ℂ)),
          IsPeriodicNLSSolution p L φ v → IsPeriodicNLSSolution p L φ w → v = w) ∧
      ∃ (A : Set C(ℝ, ℂ)) (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)),
        MeasurableSet A ∧ gibbs p L Aᶜ = 0 ∧ Measurable Φ ∧
        (∀ φ ∈ A, IsPeriodicNLSSolution p L φ (Φ φ)) ∧
        ∀ t : ℝ, (gibbs p L).map (fun φ ↦ (Φ φ).curry t) = gibbs p L)
    (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (C η : ℝ) (hC : 1 ≤ C) (hη : 0 < η) :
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
        ∀ t : ℝ, P.map (fun ω ↦ (u ω).curry t) = (μ : Measure C(ℝ, ℂ)) := by
  classical
  -- Choose the constants before the probability space or any realization of the flow.
  let params := fun (α T : ℝ) (h : α ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ 1 ≤ T) ↦
    adjacent_volume_tail p hp3 hp5 C η hC hη α h.1.1 h.1.2 T h.2
  let C₀ : ℝ → ℝ → ℝ := fun α T ↦
    if h : α ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ 1 ≤ T then (params α T h).choose else 1
  let a₀ : ℝ → ℝ → ℝ := fun α T ↦
    if h : α ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ 1 ≤ T then
      (params α T h).choose_spec.choose else 1
  have hCa : ∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ, 1 ≤ T →
      1 ≤ C₀ α T ∧ 0 < a₀ α T := by
    intro α hα T hT
    have hv : α ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ 1 ≤ T := ⟨hα, hT⟩
    simp only [C₀, a₀, dite_eq_left hv]
    exact ⟨(params α T hv).choose_spec.choose_spec.1,
      (params α T hv).choose_spec.choose_spec.2.1⟩
  obtain ⟨C', η', hparams, hlimit⟩ := exists_limit_of_adjacent C₀ a₀ hCa
  refine ⟨C', η', hparams, ?_⟩
  intro μ hμ Ω _ P _ φL φ uL hφL _hφ hlaws _hφlaw hcoup huL
  have hroot (n : ℕ) := hflow p hp3 hp5 (2 ^ n) (by positivity)
  choose A Φ hA hAc hΦ hsol hinv using fun n ↦ (hroot n).2
  have hflow' (n : ℕ) : IsGibbsFlow p (2 ^ n) (Φ n) :=
    isGibbsFlow_of_flow p (2 ^ n) (A n) (Φ n) (hA n) (hAc n) (hΦ n) (hsol n) (hinv n)
  let v : ℕ → Ω → C(ℝ × ℝ, ℂ) := fun n ω ↦ Φ n (φL n ω)
  have hv (n : ℕ) : Measurable (v n) := (hΦ n).comp (hφL n)
  have hvsol (n : ℕ) : ∀ᵐ ω ∂P, IsPeriodicNLSSolution p (2 ^ n) (φL n ω) (v n ω) := by
    have hm : ∀ᵐ ψ ∂P.map (φL n), ψ ∈ A n := by
      rw [hlaws n]
      exact ae_iff.mpr (hAc n)
    filter_upwards [ae_of_ae_map (hφL n).aemeasurable hm] with ω hω
    exact hsol n (φL n ω) hω
  -- This is the only use of uniqueness: identify the given periodic solutions.
  have heq (n : ℕ) : ∀ᵐ ω ∂P, uL n ω = v n ω := by
    filter_upwards [huL n, hvsol n] with ω hu hv
    exact (hroot n).1 (φL n ω) (uL n ω) (v n ω) hu hv
  have hall : ∀ᵐ ω ∂P, ∀ n, uL n ω = v n ω := ae_all_iff.mpr heq
  have hbounds : ∀ α ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ T : ℝ, 1 ≤ T → ∀ n : ℕ,
      P {ω | ENNReal.ofReal (C₀ α T * ((2 : ℝ) ^ (n + 1)) ^ (-a₀ α T)) <
        spaceTimeHolderNorm α T
          (Set.Icc (-((2 : ℝ) ^ (n + 1)) ^ a₀ α T) (((2 : ℝ) ^ (n + 1)) ^ a₀ α T))
          (fun z ↦ v (n + 1) ω z - v n ω z)} ≤
        ENNReal.ofReal (C₀ α T * ((2 : ℝ) ^ (n + 1)) ^ (-a₀ α T)) := by
    intro α hα T hT n
    have hv' : α ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ 1 ≤ T := ⟨hα, hT⟩
    simp only [C₀, a₀, dite_eq_left hv']
    exact (params α T hv').choose_spec.choose_spec.2.2 Ω P φL φ Φ hφL hlaws hflow' hcoup n
  obtain ⟨w, hw, hwlim, hholder, hquant⟩ := hlimit Ω P v hv hbounds
  refine ⟨w, hw, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hholder, hall] with ω hω he
    intro α hα T hT a b
    simpa only [he] using hω α hα T hT a b
  · intro α hα T hT n
    have hmeasure :
        P {ω | ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η' α T)) <
            spaceTimeHolderNorm α T
              (Set.Icc (-((2 : ℝ) ^ n) ^ η' α T) (((2 : ℝ) ^ n) ^ η' α T))
              (fun z ↦ w ω z - uL n ω z)} =
          P {ω | ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-η' α T)) <
            spaceTimeHolderNorm α T
              (Set.Icc (-((2 : ℝ) ^ n) ^ η' α T) (((2 : ℝ) ^ n) ^ η' α T))
              (fun z ↦ w ω z - v n ω z)} := by
      apply measure_congr
      filter_upwards [heq n] with ω hω
      simp only [hω]
    rw [hmeasure]
    exact hquant α hα T hT n
  · filter_upwards [hwlim, ae_all_iff.mpr hvsol] with ω hω hs
    exact isDistributionalNLSSolution_of_tendsto p (by linarith) (fun n ↦ v n ω) (w ω)
      (fun n ↦ (hs n).2.2) hω
  · filter_upwards [hwlim, ae_tendsto_of_coupling P φL φ C η hη hcoup,
      ae_all_iff.mpr hvsol] with ω hω hφω hs
    exact initial_value_of_tendsto (fun n ↦ v n ω) (w ω) (fun n ↦ φL n ω) (φ ω)
      hω hφω (fun n ↦ (hs n).2.1)
  · intro t
    let ν : ℕ → ProbabilityMeasure C(ℝ, ℂ) := fun n ↦
      gibbsPM p (2 ^ n) (by linarith) (by positivity)
    apply map_eq_of_tendsto_ae P μ ν hμ
      (fun n ω ↦ (v n ω).curry t) (fun ω ↦ (w ω).curry t)
      (fun n ↦ (measurable_slice (v n) (hv n) t).aemeasurable)
      (measurable_slice w hw t).aemeasurable
    · intro n
      change P.map ((fun ψ ↦ (Φ n ψ).curry t) ∘ φL n) = gibbs p (2 ^ n)
      rw [← Measure.map_map (measurable_slice (Φ n) (hΦ n) t) (hφL n), hlaws n]
      exact hinv n t
    · filter_upwards [hwlim] with ω hω
      exact (((continuous_eval_const t).comp ContinuousMap.continuous_curry).tendsto (w ω)).comp hω

end InfiniteVolume.Dynamics
