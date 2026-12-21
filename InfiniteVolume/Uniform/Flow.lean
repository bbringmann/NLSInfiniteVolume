module

public import InfiniteVolume.Frozen.Defs.Gibbs
public import InfiniteVolume.Frozen.Defs.IsPeriodicNLSSolution

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Map

/-!
# Gibbs flows

`IsGibbsFlow p L Φ`: the premises that parts (2)–(3) of the frozen root `periodic_flow`
(`InfiniteVolume/Frozen/Main/PeriodicFlow.lean`) supply for one solution map `Φ`. It is the premise
of the intermediate results of Sections 4–6 (Deviation 25 in `docs/ERRATA-AND-DEVIATIONS.md`) and
is discharged from the root's statement inside the conditional reduction. This module never imports
the root. The characterization `isGibbsFlow_iff` pins the definition.
-/

@[expose] public section

open MeasureTheory

namespace InfiniteVolume

/-- The premises supplied by parts (2)–(3) of the frozen root `periodic_flow` for one solution
map `Φ`: measurable, a.e. a global `2πL`-periodic solution with datum `φ`, and every time slice
preserves `μ_L`. Premise of the intermediate results of Sections 4–6 (Deviation 25). -/
def IsGibbsFlow (p L : ℝ) (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)) : Prop :=
  Measurable Φ ∧ (∀ᵐ φ ∂gibbs p L, IsPeriodicNLSSolution p L φ (Φ φ)) ∧
    ∀ t : ℝ, (gibbs p L).map (fun φ ↦ (Φ φ).curry t) = gibbs p L

end InfiniteVolume

end

public section

namespace InfiniteVolume

open MeasureTheory
open scoped ENNReal

theorem isGibbsFlow_of_flow (p L : ℝ) (A : Set C(ℝ, ℂ))
    (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ))
    (hA : MeasurableSet A) (hAc : gibbs p L Aᶜ = 0) (hΦ : Measurable Φ)
    (hsol : ∀ φ ∈ A, IsPeriodicNLSSolution p L φ (Φ φ))
    (hinv : ∀ t : ℝ, (gibbs p L).map (fun φ ↦ (Φ φ).curry t) = gibbs p L) :
    IsGibbsFlow p L Φ := by
  have _hAcompl : MeasurableSet Aᶜ := hA.compl
  refine ⟨hΦ, ?_, hinv⟩
  rw [ae_iff]
  refine measure_mono_null ?_ hAc
  intro φ hφ
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at hφ ⊢
  intro hφA
  exact hφ (hsol φ hφA)

/-- `IsGibbsFlow` is exactly parts (2)–(3) of the frozen root for one `Φ`. -/
theorem isGibbsFlow_iff (p L : ℝ) (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)) :
    IsGibbsFlow p L Φ ↔
      ∃ A : Set C(ℝ, ℂ), MeasurableSet A ∧ gibbs p L Aᶜ = 0 ∧ Measurable Φ ∧
      (∀ φ ∈ A, IsPeriodicNLSSolution p L φ (Φ φ)) ∧
      ∀ t : ℝ, (gibbs p L).map (fun φ ↦ (Φ φ).curry t) = gibbs p L := by
  constructor
  · rintro ⟨hΦ, hsol, hinv⟩
    have hnull : gibbs p L {φ | ¬ IsPeriodicNLSSolution p L φ (Φ φ)} = 0 := by
      rwa [← ae_iff]
    obtain ⟨N, hbad, hN, hN0⟩ := exists_measurable_superset_of_null hnull
    refine ⟨Nᶜ, hN.compl, ?_, hΦ, ?_, hinv⟩
    · simpa using hN0
    · intro φ hφ
      by_contra hnot
      exact hφ (hbad hnot)
  · rintro ⟨A, hA, hAc, hΦ, hsol, hinv⟩
    exact isGibbsFlow_of_flow p L A Φ hA hAc hΦ hsol hinv

/-- One-time invariance for events (no measurability of `S` needed; `Measure.le_map_apply`). -/
theorem IsGibbsFlow.gibbs_slice_le {p L : ℝ} {Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)}
    (hΦ : IsGibbsFlow p L Φ) (t : ℝ) (S : Set C(ℝ, ℂ)) :
    gibbs p L {φ | (Φ φ).curry t ∈ S} ≤ gibbs p L S := by
  have hs : AEMeasurable (fun φ : C(ℝ, ℂ) ↦ (Φ φ).curry t) (gibbs p L) := by
    have hslice : Measurable (fun u : C(ℝ × ℝ, ℂ) ↦ u.curry t) :=
      ((continuous_eval_const t).comp ContinuousMap.continuous_curry).measurable
    exact (hslice.comp hΦ.1).aemeasurable
  calc
    gibbs p L {φ | (Φ φ).curry t ∈ S} ≤ (gibbs p L).map (fun φ ↦ (Φ φ).curry t) S :=
      Measure.le_map_apply hs S
    _ = gibbs p L S := congrArg (fun μ : Measure C(ℝ, ℂ) => μ S) (hΦ.2.2 t)

/-- One-time invariance for moments. -/
theorem IsGibbsFlow.lintegral_slice_eq {p L : ℝ} {Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)}
    (hΦ : IsGibbsFlow p L Φ) (t : ℝ) (G : C(ℝ, ℂ) → ℝ≥0∞)
    (hG : AEMeasurable G (gibbs p L)) :
    ∫⁻ φ, G ((Φ φ).curry t) ∂gibbs p L = ∫⁻ φ, G φ ∂gibbs p L := by
  have hs : AEMeasurable (fun φ : C(ℝ, ℂ) ↦ (Φ φ).curry t) (gibbs p L) := by
    have hslice : Measurable (fun u : C(ℝ × ℝ, ℂ) ↦ u.curry t) :=
      ((continuous_eval_const t).comp ContinuousMap.continuous_curry).measurable
    exact (hslice.comp hΦ.1).aemeasurable
  calc
    ∫⁻ φ, G ((Φ φ).curry t) ∂gibbs p L =
        ∫⁻ ψ, G ψ ∂(gibbs p L).map (fun φ ↦ (Φ φ).curry t) := by
      symm
      exact lintegral_map' (by simpa only [hΦ.2.2 t] using hG) hs
    _ = ∫⁻ φ, G φ ∂gibbs p L := by rw [hΦ.2.2 t]

end InfiniteVolume

end
