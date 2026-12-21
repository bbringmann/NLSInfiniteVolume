module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite-dimensional marginals determine a law

Equality of bounded continuous cylinder integrals determines finite measures on a countable
product of complex lines.
-/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace InfiniteVolume

private theorem integral_eq_of_integral_cylinder_eq {ι : Type*} [Countable ι]
    (enc : Encodable ι)
    (ρ₁ ρ₂ : Measure (ι → ℂ)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ∀ (J : Finset ι) (f : (J → ℂ) →ᵇ ℝ),
      ∫ a, f (fun j ↦ a j) ∂ρ₁ = ∫ a, f (fun j ↦ a j) ∂ρ₂)
    (g : (ι → ℂ) →ᵇ ℝ) :
    ∫ a, g a ∂ρ₁ = ∫ a, g a ∂ρ₂ := by
  classical
  let J : ℕ → Finset ι := fun n =>
    (Finset.range n).biUnion (fun m => (enc.decode m).toFinset)
  let e : ∀ n, C((J n → ℂ), ι → ℂ) := fun n =>
    ⟨fun a i => if hi : i ∈ J n then a ⟨i, hi⟩ else 0,
      continuous_pi fun i => by
        split_ifs with hi
        · exact continuous_apply (⟨i, hi⟩ : J n)
        · exact continuous_const⟩
  let r : ∀ n, C((ι → ℂ), (J n → ℂ)) := fun n =>
    ⟨fun a j => a j.1, continuous_pi fun j => continuous_apply j.1⟩
  let φ : ℕ → (ι → ℂ) →ᵇ ℝ := fun n => g.compContinuous ((e n).comp (r n))
  let F : ℕ → (ι → ℂ) → ℝ := fun n a => φ n a
  have hFn (n : ℕ) : ∫ a, F n a ∂ρ₁ = ∫ a, F n a ∂ρ₂ := by
    simpa only [F, φ, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, e, r] using h (J n) (g.compContinuous (e n))
  obtain ⟨C, hC⟩ := g.map_bounded'
  have hC0 : 0 ≤ C := by
    have := hC (0 : ι → ℂ) 0
    simpa using this
  let B : ℝ := C + |g 0|
  have hBound (n : ℕ) (a : ι → ℂ) : ‖F n a‖ ≤ B := by
    have hd : |F n a - g 0| ≤ C := by
      simpa [F, φ, BoundedContinuousFunction.compContinuous_apply, Real.dist_eq] using
        hC ((e n).comp (r n) a) 0
    rw [Real.norm_eq_abs]
    calc
      |F n a| = |(F n a - g 0) + g 0| := by congr 1; ring
      _ ≤ |F n a - g 0| + |g 0| := abs_add_le _ _
      _ ≤ B := by exact add_le_add hd le_rfl
  have hBoundInt₁ : Integrable (fun _ : ι → ℂ => B) ρ₁ := integrable_const B
  have hBoundInt₂ : Integrable (fun _ : ι → ℂ => B) ρ₂ := integrable_const B
  have hMeas₁ (n : ℕ) : AEStronglyMeasurable (F n) ρ₁ := by
    exact ((φ n).continuous.measurable.aestronglyMeasurable)
  have hMeas₂ (n : ℕ) : AEStronglyMeasurable (F n) ρ₂ := by
    exact ((φ n).continuous.measurable.aestronglyMeasurable)
  have hCoord (a : ι → ℂ) (i : ι) :
      ∀ᶠ n : ℕ in atTop, e n (r n a) i = a i := by
    filter_upwards [Filter.eventually_atTop.2 ⟨enc.encode i + 1, fun n hn => hn⟩]
      with n hn
    have hi : i ∈ J n := by
      change i ∈ (Finset.range n).biUnion (fun m => (enc.decode m).toFinset)
      rw [Finset.mem_biUnion]
      refine ⟨enc.encode i, Finset.mem_range.mpr hn, ?_⟩
      simp [enc.encodek]
    change (if hx : i ∈ J n then (r n a) ⟨i, hx⟩ else 0) = a i
    rw [dite_eq_left hi]
    rfl
  have hProduct (a : ι → ℂ) :
      Tendsto (fun n => e n (r n a)) atTop (𝓝 a) := by
    rw [tendsto_pi_nhds]
    intro i
    exact tendsto_nhds_of_eventually_eq (hCoord a i)
  have hPoint (a : ι → ℂ) : Tendsto (fun n => F n a) atTop (𝓝 (g a)) := by
    have hc := g.continuous.continuousAt.tendsto.comp (hProduct a)
    convert hc using 1; rfl
  have hlim₁ : Tendsto (fun n => ∫ a, F n a ∂ρ₁) atTop (𝓝 (∫ a, g a ∂ρ₁)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B) hMeas₁ hBoundInt₁
      (fun n => Filter.Eventually.of_forall fun a => hBound n a)
      (Filter.Eventually.of_forall hPoint)
  have hlim₂ : Tendsto (fun n => ∫ a, F n a ∂ρ₂) atTop (𝓝 (∫ a, g a ∂ρ₂)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B) hMeas₂ hBoundInt₂
      (fun n => Filter.Eventually.of_forall fun a => hBound n a)
      (Filter.Eventually.of_forall hPoint)
  have hseq : (fun n => ∫ a, F n a ∂ρ₁) = fun n => ∫ a, F n a ∂ρ₂ := by
    funext n
    exact hFn n
  rw [← hseq] at hlim₂
  exact tendsto_nhds_unique hlim₁ hlim₂

theorem measure_eq_of_integral_cylinder_eq {ι : Type*} [Countable ι]
    (ρ₁ ρ₂ : Measure (ι → ℂ)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ∀ (J : Finset ι) (f : (J → ℂ) →ᵇ ℝ),
      ∫ a, f (fun j ↦ a j) ∂ρ₁ = ∫ a, f (fun j ↦ a j) ∂ρ₂) :
    ρ₁ = ρ₂ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  exact integral_eq_of_integral_cylinder_eq (Encodable.ofCountable ι) ρ₁ ρ₂ h g

end InfiniteVolume
