module

public import InfiniteVolume.Frozen.Defs.Gibbs
public import InfiniteVolume.Frozen.Defs.IsPeriodicNLSSolution
public import Mathlib.Topology.CompactOpen
import InfiniteVolume.Gibbs.Basic
import InfiniteVolume.Periodic.Globalization
import InfiniteVolume.Periodic.Invariance
import InfiniteVolume.Periodic.JointContinuity
import InfiniteVolume.Periodic.Measurability
import InfiniteVolume.Periodic.Uniqueness
import InfiniteVolume.Periodic.WeakSolution

/-!
# Proof of the frozen statement `InfiniteVolume.periodic_flow`

Implementation module for `InfiniteVolume/Frozen/Main/PeriodicFlow.lean`. It exports
`InfiniteVolume.Main.periodic_flow` with exactly the type of the frozen statement (Theorem P of
`docs/notes/periodic-flow-strichartz.md`; Deviation 22 in `docs/ERRATA-AND-DEVIATIONS.md`).

Only the frozen file imports this module, and the module never imports the frozen file.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Topology
open scoped BoundedContinuousFunction

namespace InfiniteVolume.Main

private theorem measurable_periodicContinuousMap_aux (T : ℝ) :
    MeasurableSet {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) T} := by
  have hclosed : IsClosed {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) T} := by
    simpa only [Function.Periodic, Set.ofPred_forall] using
      (isClosed_iInter fun x : ℝ ↦
        isClosed_eq (f := fun φ : C(ℝ, ℂ) ↦ φ (x + T)) (g := fun φ ↦ φ x)
          (continuous_eval_const (x + T)) (continuous_eval_const x))
  exact hclosed.measurableSet

/-- **The periodic flow** (proof of the frozen `InfiniteVolume.periodic_flow`), with exactly the
type of the frozen statement. -/
theorem periodic_flow (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (L : ℝ) (hL : 0 < L) :
    (∀ (φ : C(ℝ, ℂ)) (v w : C(ℝ × ℝ, ℂ)),
        IsPeriodicNLSSolution p L φ v → IsPeriodicNLSSolution p L φ w → v = w) ∧
    ∃ (A : Set C(ℝ, ℂ)) (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)),
      MeasurableSet A ∧ gibbs p L Aᶜ = 0 ∧ Measurable Φ ∧
      (∀ φ ∈ A, IsPeriodicNLSSolution p L φ (Φ φ)) ∧
      ∀ t : ℝ, (gibbs p L).map (fun φ ↦ (Φ φ).curry t) = gibbs p L := by
  classical
  refine ⟨?_, ?_⟩
  · intro φ v w hv hw
    exact InfiniteVolume.Periodic.periodic_uniqueness p hp3 L hL φ v w hv hw
  · obtain ⟨A₀, hA₀meas, hA₀null, hA₀global⟩ :=
      InfiniteVolume.Periodic.exists_globalDomain p hp3 hp5 L hL
    let T := 2 * Real.pi * L
    let A := A₀ ∩ InfiniteVolume.Periodic.contSet p L
    have hcont := InfiniteVolume.Periodic.ae_mem_contSet p hp3 hp5 L hL
    have hcontnull : gibbs p L (InfiniteVolume.Periodic.contSet p L)ᶜ = 0 :=
      ae_iff.mp hcont
    have hAmeas : MeasurableSet A :=
      hA₀meas.inter (InfiniteVolume.Periodic.measurableSet_contSet p hp3 L hL)
    have hAnull : gibbs p L Aᶜ = 0 := by
      change gibbs p L (A₀ ∩ InfiniteVolume.Periodic.contSet p L)ᶜ = 0
      rw [Set.compl_inter]
      exact measure_union_null hA₀null hcontnull
    let Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ) := fun φ ↦
      if hφ : φ ∈ A then
        (hA₀global φ hφ.1).exists_continuous_sum hp3 hp5 hL hφ.2 |>.choose
      else 0
    have hΦspec (φ : C(ℝ, ℂ)) (hφ : φ ∈ A) :
        (∀ t x, HasSum (fun j ↦ InfiniteVolume.Periodic.solBlock p L j t x φ)
          (Φ φ (t, x))) ∧
        (∀ t x, Φ φ (t, x + T) = Φ φ (t, x)) ∧
        (∀ t k, InfiniteVolume.Periodic.coeff L k (fun x ↦ Φ φ (t, x)) =
          InfiniteVolume.Periodic.solCoeff p L t φ k) ∧
        ∀ x, Φ φ (0, x) = φ x := by
      simp only [Φ, dite_eq_left hφ]
      exact (hA₀global φ hφ.1).exists_continuous_sum hp3 hp5 hL hφ.2 |>.choose_spec
    have hsum : ∀ φ ∈ A, ∀ t x,
        HasSum (fun j ↦ InfiniteVolume.Periodic.solBlock p L j t x φ) (Φ φ (t, x)) := by
      intro φ hφ t x
      exact (hΦspec φ hφ).1 t x
    have hzero : ∀ φ ∉ A, Φ φ = 0 := by
      intro φ hφ
      simp only [Φ, dite_eq_right hφ]
    have hΦmeas : Measurable Φ :=
      InfiniteVolume.Periodic.measurable_of_hasSum_solBlock p hp3 L hL A hAmeas Φ hsum hzero
    have hAae : ∀ᵐ φ ∂gibbs p L, φ ∈ A := by
      apply ae_iff.mpr
      exact hAnull
    have hsolution : ∀ φ ∈ A, IsPeriodicNLSSolution p L φ (Φ φ) := by
      intro φ hφ
      have hspec := hΦspec φ hφ
      exact InfiniteVolume.Periodic.isPeriodicNLSSolution_of_hasDerivAt_coeff hp3 hL φ
        (Φ φ) hspec.2.1 hspec.2.2.2 (fun k t ↦
          (hA₀global φ hφ.1).hasDerivAt_coeff hp3 hp5 hL (Φ φ) hspec.2.1
            hspec.2.2.1 k t)
    have hinvariant : ∀ t : ℝ,
        (gibbs p L).map (fun φ ↦ (Φ φ).curry t) = gibbs p L := by
      intro t
      let slice : C(ℝ, ℂ) → C(ℝ, ℂ) := fun φ ↦ (Φ φ).curry t
      have hslice : Measurable slice :=
        ((continuous_eval_const t).comp ContinuousMap.continuous_curry).measurable.comp hΦmeas
      have hslicePeriodic :
          ∀ᵐ ψ : C(ℝ, ℂ) ∂(gibbs p L).map slice, Function.Periodic ψ T := by
        rw [MeasureTheory.ae_map_iff hslice.aemeasurable (measurable_periodicContinuousMap_aux T)]
        filter_upwards [hAae] with φ hφ
        intro x
        exact (hΦspec φ hφ).2.1 t x
      have hcoeffEq :
          (fun φ ↦ InfiniteVolume.Periodic.coeffVec L (slice φ)) =ᵐ[gibbs p L]
            (fun φ k ↦ InfiniteVolume.Periodic.solCoeff p L t φ k) := by
        filter_upwards [hAae] with φ hφ
        funext k
        exact (hΦspec φ hφ).2.2.1 t k
      have hcoefflaw :
          ((gibbs p L).map slice).map (InfiniteVolume.Periodic.coeffVec L) =
            (gibbs p L).map (InfiniteVolume.Periodic.coeffVec L) := by
        calc
          ((gibbs p L).map slice).map (InfiniteVolume.Periodic.coeffVec L) =
              (gibbs p L).map (fun φ ↦ InfiniteVolume.Periodic.coeffVec L (slice φ)) := by
            rw [Measure.map_map (InfiniteVolume.Periodic.continuous_coeffVec L).measurable
              hslice]
            rfl
          _ = (gibbs p L).map
              (fun φ k ↦ InfiniteVolume.Periodic.solCoeff p L t φ k) :=
            Measure.map_congr hcoeffEq
          _ = (gibbs p L).map (InfiniteVolume.Periodic.coeffVec L) :=
            InfiniteVolume.Periodic.map_solCoeff_gibbs p hp3 hp5 L hL t
      exact InfiniteVolume.Periodic.eq_of_map_coeffVec_eq L hL ((gibbs p L).map slice)
        (gibbs p L) hslicePeriodic
        (InfiniteVolume.ae_periodic_gibbs p L (by linarith) hL) hcoefflaw
    exact ⟨A, Φ, hAmeas, hAnull, hΦmeas, hsolution, hinvariant⟩

end InfiniteVolume.Main

end
