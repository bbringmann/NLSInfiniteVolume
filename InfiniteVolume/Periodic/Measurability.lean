module

public import InfiniteVolume.Periodic.Fourier
public import InfiniteVolume.Periodic.Globalization
public import InfiniteVolume.Periodic.Invariance
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measurability of the periodic coefficient law and solution map

Section 12 of `docs/notes/periodic-flow-strichartz.md`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace InfiniteVolume.Periodic

/-- Lemma 12.1: laws on `C(ℝ, ℂ)` concentrated on periodic functions are determined by the law
of the coefficient vector (proof by Lusin–Souslin, `Continuous.measurableEmbedding`; Deviation 22
in `docs/ERRATA-AND-DEVIATIONS.md`). -/
theorem eq_of_map_coeffVec_eq (L : ℝ) (hL : 0 < L) (ρ₁ ρ₂ : Measure C(ℝ, ℂ))
    (h₁ : ∀ᵐ φ : C(ℝ, ℂ) ∂ρ₁, Function.Periodic φ (2 * Real.pi * L))
    (h₂ : ∀ᵐ φ : C(ℝ, ℂ) ∂ρ₂, Function.Periodic φ (2 * Real.pi * L))
    (h : ρ₁.map (coeffVec L) = ρ₂.map (coeffVec L)) : ρ₁ = ρ₂ := by
  classical
  let P : Set C(ℝ, ℂ) := {φ | Function.Periodic φ (2 * Real.pi * L)}
  have hPclosed : IsClosed P := by
    simpa only [P, Function.Periodic, Set.ofPred_forall] using
      (isClosed_iInter fun x : ℝ ↦
        isClosed_eq (continuous_eval_const (x + 2 * Real.pi * L))
          (continuous_eval_const x))
  let _ : PolishSpace P := hPclosed.polishSpace
  let f : P → ℤ → ℂ := fun φ ↦ coeffVec L φ.1
  have hf : Continuous f := (continuous_coeffVec L).comp continuous_subtype_val
  have hfinj : Function.Injective f := by
    intro φ ψ hφψ
    have hcoeff (k : ℤ) : coeff L k φ.1 = coeff L k ψ.1 := by
      exact congrFun hφψ k
    have hfun : (φ.1 : ℝ → ℂ) = ψ.1 :=
      eq_of_coeff_eq L hL φ.1 ψ.1 φ.1.continuous ψ.1.continuous
        φ.2 ψ.2 hcoeff
    apply Subtype.ext
    ext x
    exact congrFun hfun x
  have hfemb : MeasurableEmbedding f := hf.measurableEmbedding hfinj
  ext B hB
  let E : Set P := {φ | (φ.1 : C(ℝ, ℂ)) ∈ B}
  let F : Set (ℤ → ℂ) := f '' E
  have hEmeas : MeasurableSet E := by
    change MeasurableSet ((fun φ : P ↦ (φ.1 : C(ℝ, ℂ))) ⁻¹' B)
    exact hB.preimage continuous_subtype_val.measurable
  have hFmeas : MeasurableSet F := hfemb.measurableSet_image.mpr hEmeas
  have hmap_eq (ρ : Measure C(ℝ, ℂ))
      (hρ : ∀ᵐ φ : C(ℝ, ℂ) ∂ρ, Function.Periodic φ (2 * Real.pi * L)) :
      ρ B = (ρ.map (coeffVec L)) F := by
    have hBae : B =ᵐ[ρ] B ∩ P := by
      filter_upwards [hρ] with φ hφ
      apply propext
      simp only [Set.mem_inter_iff, P]
      exact ⟨fun hφB ↦ ⟨hφB, hφ⟩, fun hφB ↦ hφB.1⟩
    have himage_ae : (coeffVec L) ⁻¹' F =ᵐ[ρ] B ∩ P := by
      filter_upwards [hρ] with φ hφ
      change (coeffVec L φ ∈ F) = (φ ∈ B ∩ P)
      apply propext
      constructor
      · intro hφF
        obtain ⟨ψ, hψE, hψf⟩ := hφF
        have hψeq : ψ = (⟨φ, hφ⟩ : P) := hfemb.injective hψf
        have hval : ψ.1 = φ := congrArg Subtype.val hψeq
        have hψB : (ψ.1 : C(ℝ, ℂ)) ∈ B := by
          change (ψ.1 : C(ℝ, ℂ)) ∈ B at hψE
          exact hψE
        have hφB : φ ∈ B := by simpa only [hval] using hψB
        exact ⟨hφB, hφ⟩
      · rintro ⟨hφB, hφP⟩
        refine ⟨⟨φ, hφP⟩, hφB, rfl⟩
    calc
      ρ B = ρ (B ∩ P) := measure_congr hBae
      _ = ρ ((coeffVec L) ⁻¹' F) := (measure_congr himage_ae).symm
      _ = (ρ.map (coeffVec L)) F :=
        (Measure.map_apply (continuous_coeffVec L).measurable hFmeas).symm
  calc
    ρ₁ B = (ρ₁.map (coeffVec L)) F := hmap_eq ρ₁ h₁
    _ = (ρ₂.map (coeffVec L)) F := by rw [h]
    _ = ρ₂ B := (hmap_eq ρ₂ h₂).symm

private theorem measurable_solBlock_eval_slice_aux (p : ℝ) (hp : 3 ≤ p) (L : ℝ)
    (hL : 0 < L) (j : ℕ) (t x : ℝ) :
    Measurable fun φ : C(ℝ, ℂ) ↦ solBlock p L j t x φ := by
  classical
  unfold solBlock
  apply Finset.measurable_fun_sum
  intro k hk
  exact (measurable_solCoeff p hp L hL t k).mul_const (mode L k x)

/-- Lemma 12.2: the solution map, defined by the block series on a Borel set `A` and by `0`
off `A`, is Borel. -/
theorem measurable_of_hasSum_solBlock (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L)
    (A : Set C(ℝ, ℂ)) (hA : MeasurableSet A) (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ))
    (hΦ : ∀ φ ∈ A, ∀ t x, HasSum (fun j ↦ solBlock p L j t x φ) (Φ φ (t, x)))
    (h0 : ∀ φ ∉ A, Φ φ = 0) : Measurable Φ := by
  classical
  apply ContinuousMap.measurable_iff_eval.2
  intro z
  let partialSums : ℕ → C(ℝ, ℂ) → ℂ := fun n φ ↦
    if φ ∈ A then ∑ j ∈ Finset.range n, solBlock p L j z.1 z.2 φ else 0
  have hpartial (n : ℕ) : Measurable (partialSums n) := by
    have hsum : Measurable fun φ : C(ℝ, ℂ) ↦
        ∑ j ∈ Finset.range n, solBlock p L j z.1 z.2 φ := by
      apply Finset.measurable_fun_sum
      intro j hj
      exact measurable_solBlock_eval_slice_aux p hp L hL j z.1 z.2
    change Measurable (fun φ ↦
      if φ ∈ A then ∑ j ∈ Finset.range n, solBlock p L j z.1 z.2 φ else 0)
    exact Measurable.ite hA hsum measurable_const
  have hpoint (φ : C(ℝ, ℂ)) :
      Tendsto (fun n ↦ partialSums n φ) atTop (𝓝 (Φ φ z)) := by
    by_cases hφ : φ ∈ A
    · have hsum := (hΦ φ hφ z.1 z.2).tendsto_sum_nat
      simpa only [partialSums, ite_eq_left hφ] using hsum
    · have hzero : Φ φ = 0 := h0 φ hφ
      rw [hzero]
      simpa only [partialSums, ite_eq_right hφ, ContinuousMap.zero_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (𝓝 0))
  have hlimit : Tendsto partialSums atTop (𝓝 fun φ ↦ Φ φ z) :=
    tendsto_pi_nhds.mpr hpoint
  exact measurable_of_tendsto_metrizable hpartial hlimit

end InfiniteVolume.Periodic

end
